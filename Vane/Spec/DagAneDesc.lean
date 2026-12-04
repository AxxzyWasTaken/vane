import Vane.Ane.Types
import Vane.Spec.Machine
import Vane.Spec.PeAneDesc
import Vane.Spec.NeActAneDesc

/-!
# Shared multi-task PE + NE Act DAG `AneProgram` descriptor and semantics (spec-owned)

Leaf specification module defining `DagNodeOp`, `DagAneInput`, `DagAneNode`, `DagAneDesc`, the
decidable multi-task DAG extractor `extractDagAne?`, and the pure DAG evaluator `DagAneDesc.eval` /
`dagAneSem` (independent of HWX, L2 SRAM, and BAR 3 scratch). For NE LUT activations, the 10 PWL
ops (`copy`, `relu`, `relu6`, `clip`, `abs`, `sign`, `threshold`, `thresholdedRelu`, `clampMax`,
`clampMin`) have independent closed-form specifications, whereas the 15 `.generalLut` ops are
formally verified bit-exact against Vane's compiled 128-byte ANE LUT table
(`decodeLutBytes (buildLutTable spec)`).

Does not import `Vane.Backend.SyncAndEmit`, so `Vane.Backend.ValidateDag` and
`Vane.Spec.FrozenBackendDag` share the exact same descriptor and extractor with zero duplication.
-/

namespace Vane.Spec

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Tiling
open Vane.Conv
open Vane.IR
open Vane.Ane
open Vane.Spec.Machine

/-- Pure exact fp16 reciprocal `1 / n` (zero `Float`), matching
    `floatToF16CanonicalZero (1.0 / Float.ofNat n)` for all `1 ≤ n ≤ 16384`. -/
def invF16 (n : Nat) : UInt16 :=
  F16Exact.round16 (F16Exact.inv11 n)

/-- Pure exact 24-bit binary32 reciprocal `1 / n` as `F16Exact` (zero `Float`), matching
    `F16Exact.ofF32Bits (floatToF32Bits (1.0 / Float.ofNat n))` bit-for-bit for all `1 ≤ n < 2^24`
    (larger `n` can differ by 1 ULP from binary64→binary32 double-rounding, e.g. `n = 943201287`). -/
def invF32Exact (n : Nat) : F16Exact :=
  if n == 0 then ⟨false, 0, 0⟩
  else
    let b := Nat.log2 n
    if n == 2 ^ b then ⟨false, 8388608, -(b : Int) - 23⟩
    else
      let num := 2 ^ (b + 24)
      let q := (2 * num + n) / (2 * n)
      if q == 16777216 then ⟨false, 8388608, -(b : Int) - 23⟩
      else ⟨false, q, -(b : Int) - 24⟩

/-- Pure zero-`Float` `PeReduceKind` descriptor for `(op, count, eps)` matching
    `Vane.Pool.buildPeReduceTaskMulti` and `Machine.decodePeReduceKind`. -/
def peReduceKindOf (op : ReduceOp) (count : Nat) (eps : UInt16) : PeReduceKind :=
  let reducer : Nat := match op with
    | .max => 2
    | .min => 3
    | _ => 0
  let preOp : Nat := match op with
    | .l1 => 0x1c
    | .sumSquare | .l2 | .rsqrtSumSquare | .rsqrtMeanSquare => 0x01
    | _ => 0
  let postOp : Nat := match op with
    | .invSum => 1
    | .rsqrtSumSquare | .rsqrtMeanSquare => 2
    | .l2 => 3
    | _ => 0
  let scale? : Option F16Exact := if op.usesScale then some (invF32Exact count) else none
  let eps? : Option F16Exact :=
    if op.usesEps && (eps &&& 0x7fff) != 0 then
      (F16Exact.ofF32Bits (f16ToF32Bits eps)).toOption
    else none
  { reducer := reducer, preOp := preOp, postOp := postOp, scale? := scale?, eps? := eps? }

/-- Pure zero-`Float` tensor evaluator for `.peReduce` matching all 5 cases of
    `peReduceAxes inDims.c inDims.h rc rh`. -/
def peReduceEvalTensor (inDims outDims : TensorDims) (rc rh : Bool) (kind : PeReduceKind)
    (t : Tensor UInt16 inDims) : Tensor UInt16 outDims :=
  let ax := peReduceAxes inDims.c inDims.h rc rh
  fun ch r _ =>
    let readIn (h d x : Nat) : UInt16 :=
      let (inC, inH) : Nat × Nat :=
        match rc, rh with
        | false, false => (ch.val, r.val)
        | false, true => (ch.val, h)
        | true, false => (h, r.val)
        | true, true => if inDims.c > inDims.h then (h, d) else (d, h)
      if hc : inC < inDims.c ∧ inH < inDims.h ∧ x < inDims.w then
        t ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    evalPeReduceCell ax.sH ax.sD inDims.w kind readIn

/-- Total channel count of a list of input tensor dimensions for C-axis concatenation. -/
def cConcatSumC : List TensorDims → Nat
  | [] => 0
  | d :: ds => d.c + cConcatSumC ds

/-- Unpack a little-endian fp16 `ByteArray` into an `Array UInt16` of length `bs.size / 2`. -/
def f16BytesToWords (bs : ByteArray) : Array UInt16 :=
  Array.ofFn (n := bs.size / 2) fun i =>
    let lo := bs[2 * i.val]'(by omega)
    let hi := bs[2 * i.val + 1]'(by omega)
    lo.toUInt16 ||| (hi.toUInt16 <<< 8)

/-- Spec-owned fused post-convolution activation descriptor (`none`, `relu`, or any modelled
    128-byte NE LUT: the 8 closed-form PWL LUT ops or the 15 `.generalLut` ops verified bit-exact
    against `decodeLutBytes (buildLutTable spec)`). -/
inductive ConvActDesc where
  | none
  | relu
  | lut (op : NeActOpDesc)
  deriving Repr, BEq, DecidableEq

/-- Parameter well-formedness for a `ConvActDesc`. -/
def ConvActDesc.Valid : ConvActDesc → Prop
  | .none => True
  | .relu => True
  | .lut op => op.Valid ∧ op ≠ .copy ∧ op ≠ .relu

/-- Pure mathematical fp16 semantics of a fused convolution post-op (using `evalPostConv`, so
    any LUT input shift is folded into the conv bias and not re-applied after MAC). -/
def ConvActDesc.eval : ConvActDesc → UInt16 → UInt16
  | .none, u => u
  | .relu, u => neRelu u
  | .lut op, u => op.evalPostConv u

/-- Optional pre-LUT input shift word for a fused convolution activation. -/
def ConvActDesc.inputShift? : ConvActDesc → Option UInt16
  | .none => Option.none
  | .relu => Option.none
  | .lut op => op.inputShift?

/-- Shift one fp16 bias word by `shiftBits`, returning `none` if the sum overflows fp16 finite
    range (matching `Vane.Conv.resolveConvBias` bit-for-bit). -/
def shiftBiasWord? (shiftBits orig : UInt16) : Option UInt16 :=
  let updated := floatToF16CanonicalZero (f16ToFloat orig + f16ToFloat shiftBits)
  if (updated &&& 0x7c00) == 0x7c00 then none else some updated

/-- Shift a list of fp16 bias words elementwise by `shiftBits`. -/
def shiftBiasWordsList? (shiftBits : UInt16) : List UInt16 → Option (List UInt16)
  | [] => some []
  | w :: ws =>
    match shiftBiasWord? shiftBits w, shiftBiasWordsList? shiftBits ws with
    | some u, some us => some (u :: us)
    | _, _ => none

/-- Compute the effective post-shift convolution bias array (`Option (Array UInt16)`), matching
    `Vane.Conv.resolveConvBias` bit-for-bit:
    - When `act.inputShift? = none`: returns `some bias?` unchanged.
    - When `act.inputShift? = some shiftBits`: requires `f16IsFinite shiftBits`; if `bias? = none`,
      synthesizes `Array.replicate cout shiftBits`; if `bias? = some bs`, requires `bs.size = cout`
      and shifts every channel with `shiftBiasWord? shiftBits`. -/
def effectiveConvBias? (cout : Nat) (bias? : Option (Array UInt16)) (act : ConvActDesc) :
    Option (Option (Array UInt16)) :=
  match act.inputShift? with
  | none => some bias?
  | some shiftBits =>
    if !f16IsFinite shiftBits then none
    else match bias? with
      | none => some (some (Array.replicate cout shiftBits))
      | some bs =>
        if bs.size != cout then none
        else (shiftBiasWordsList? shiftBits bs.toList).map fun ws => some ws.toArray

/-- Extract a modelled `ConvActDesc` from a `ConvActivation` (`none`, `relu`, or any modelled
    128-byte NE LUT: closed-form PWL or `.generalLut`). -/
def extractConvAct? : ConvActivation → Option ConvActDesc
  | .none => some .none
  | .relu => some .relu
  | .lut lspec =>
    match extractNeActOp? (.lut lspec) with
    | some op =>
      match op with
      | .copy | .relu => none
      | _ => some (.lut op)
    | none => none

/-- Decidable instance for `BcastValid` so pure DAG evaluation can dispatch on broadcast legality. -/
instance instDecidableBcastValid (d out : TensorDims) : Decidable (BcastValid d out) := by
  unfold BcastValid
  infer_instance

/-- Spec-owned operation descriptor for unary nodes in a modelled multi-task PE + NE Act DAG. -/
inductive DagNodeOp where
  | peAbs
  | peSquare
  | peChain (inScale bias scale : Option UInt16)
  | neAct (op : NeActOpDesc)
  deriving Repr, BEq, DecidableEq

/-- Parameter well-formedness for a unary `DagNodeOp`. -/
def DagNodeOp.Valid : DagNodeOp → Prop
  | .peAbs => True
  | .peSquare => True
  | .peChain inScale bias scale => (inScale.isSome || bias.isSome || scale.isSome) = true
  | .neAct op => op.Valid

/-- Spec-owned descriptor of one graph input in a `DagAneDesc`. -/
structure DagAneInput where
  id : ValueId
  dims : TensorDims
  deriving Repr, BEq, DecidableEq

/-- Spec-owned descriptor of one node in a multi-task PE + NE Act + NE Conv + Pool + C-View DAG. -/
inductive DagAneNode where
  | unary (inId outId : ValueId) (dims : TensorDims) (op : DagNodeOp)
  | binary (xId zId outId : ValueId) (xDims zDims outDims : TensorDims) (op : PeBinOp) (rev : Bool)
  | neConv
      (inId outId : ValueId)
      (inDims outDims : TensorDims)
      (kh kw sy sx pt pl : Nat)
      (isDw : Bool)
      (weights : Array UInt16)
      (bias? : Option (Array UInt16))
      (act : ConvActDesc)
  | pePool
      (inId outId : ValueId)
      (inDims outDims : TensorDims)
      (kh kw sy sx pt pl : Nat)
      (kind : PePoolKind)
  | nePool
      (inId outId : ValueId)
      (inDims outDims : TensorDims)
      (kh kw sy sx pt pl : Nat)
      (kind : NePoolKind)
  | cSlice
      (inId outId : ValueId)
      (inDims outDims : TensorDims)
      (cStart : Nat)
  | cConcat
      (inIds : List ValueId)
      (outId : ValueId)
      (inDims : List TensorDims)
      (outDims : TensorDims)
  | peReduce
      (inId outId : ValueId)
      (inDims outDims : TensorDims)
      (rc rh : Bool)
      (kind : PeReduceKind)
  | neChannelReduce
      (inId outId : ValueId)
      (inDims outDims : TensorDims)
      (kind : NeChannelReduceKind)
  deriving Repr, BEq, DecidableEq

/-- Output `ValueId` defined by a `DagAneNode`. -/
def DagAneNode.outId : DagAneNode → ValueId
  | .unary _ outId _ _ => outId
  | .binary _ _ outId _ _ _ _ _ => outId
  | .neConv _ outId _ _ _ _ _ _ _ _ _ _ _ _ => outId
  | .pePool _ outId _ _ _ _ _ _ _ _ _ => outId
  | .nePool _ outId _ _ _ _ _ _ _ _ _ => outId
  | .cSlice _ outId _ _ _ => outId
  | .cConcat _ outId _ _ => outId
  | .peReduce _ outId _ _ _ _ _ => outId
  | .neChannelReduce _ outId _ _ _ => outId

/-- Output 3D dimensions of a `DagAneNode`. -/
def DagAneNode.outDims : DagAneNode → TensorDims
  | .unary _ _ dims _ => dims
  | .binary _ _ _ _ _ outDims _ _ => outDims
  | .neConv _ _ _ outDims _ _ _ _ _ _ _ _ _ _ => outDims
  | .pePool _ _ _ outDims _ _ _ _ _ _ _ => outDims
  | .nePool _ _ _ outDims _ _ _ _ _ _ _ => outDims
  | .cSlice _ _ _ outDims _ => outDims
  | .cConcat _ _ _ outDims => outDims
  | .peReduce _ _ _ outDims _ _ _ => outDims
  | .neChannelReduce _ _ _ outDims _ => outDims

/-- Input `ValueId`s read by a `DagAneNode`. -/
def DagAneNode.inIds : DagAneNode → List ValueId
  | .unary inId _ _ _ => [inId]
  | .binary xId zId _ _ _ _ _ _ => [xId, zId]
  | .neConv inId _ _ _ _ _ _ _ _ _ _ _ _ _ => [inId]
  | .pePool inId _ _ _ _ _ _ _ _ _ _ => [inId]
  | .nePool inId _ _ _ _ _ _ _ _ _ _ => [inId]
  | .cSlice inId _ _ _ _ => [inId]
  | .cConcat inIds _ _ _ => inIds
  | .peReduce inId _ _ _ _ _ _ => [inId]
  | .neChannelReduce inId _ _ _ _ => [inId]

/-- Spec-owned descriptor of an unstripped multi-task (`N ≥ 1`) PE + NE Act + NE Conv `AneProgram` DAG. -/
structure DagAneDesc where
  inputs : Array DagAneInput
  nodes : Array DagAneNode
  outId : ValueId
  outDims : TensorDims
  deriving Repr, BEq, DecidableEq

/-- Look up the shape bound to `v` in an association list. -/
def lookupShape (env : List (ValueId × TensorDims)) (v : ValueId) : Option TensorDims :=
  match env with
  | [] => none
  | (k, d) :: rest => if k == v then some d else lookupShape rest v

/-- Convert an input descriptor list into its initial shape environment. -/
def dagInputShapeEnv : List DagAneInput → List (ValueId × TensorDims)
  | [] => []
  | inp :: rest => (inp.id, inp.dims) :: dagInputShapeEnv rest

/-- Look up a list of `ValueId`s in a shape environment. -/
def lookupShapeList (env : List (ValueId × TensorDims)) : List ValueId → Option (List TensorDims)
  | [] => some []
  | v :: vs =>
    match lookupShape env v, lookupShapeList env vs with
    | some d, some ds => some (d :: ds)
    | _, _ => none

/-- Well-formedness of one `DagAneNode` relative to the shape environment of prior definitions. -/
def DagAneNode.Valid (env : List (ValueId × TensorDims)) : DagAneNode → Prop
  | .unary inId outId dims op =>
    0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some dims ∧
    op.Valid
  | .binary xId zId outId xDims zDims outDims _ _ =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env xId = some xDims ∧
    lookupShape env zId = some zDims ∧
    outDims = bcastDims xDims zDims ∧
    BcastValid xDims outDims ∧ BcastValid zDims outDims
  | .neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some inDims ∧
    0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
    1 ≤ kh ∧ kh ≤ 16 ∧ 1 ≤ kw ∧ kw ≤ 8 ∧
    (sy = 1 ∨ sy = 2) ∧ (sx = 1 ∨ sx = 2) ∧
    pt < kh ∧ pl < kw ∧
    (isDw = true → inDims.c = outDims.c ∧ 1 < inDims.c ∧ ¬(kh = 1 ∧ kw = 1 ∧ sy = 1 ∧ sx = 1)) ∧
    (kh = 2 → pt = 0 → (outDims.h - 1) * sy + 2 ≤ inDims.h) ∧
    (kw = 2 → pl = 0 → (outDims.w - 1) * sx + 2 ≤ inDims.w) ∧
    weights.size = outDims.c * (if isDw then 1 else inDims.c) * (kh * kw) ∧
    (∀ b, bias? = some b → b.size = outDims.c) ∧
    act.Valid ∧
    (effectiveConvBias? outDims.c bias? act).isSome = true
  | .pePool inId outId inDims outDims kh kw sy sx pt pl _ =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some inDims ∧
    0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
    outDims.c = inDims.c ∧
    1 ≤ kh ∧ kh ≤ 5 ∧ 1 ≤ kw ∧ kw ≤ 5 ∧
    (sy = 1 ∨ sy = 2) ∧ (sx = 1 ∨ sx = 2) ∧
    pt < kh ∧ pl < kw
  | .nePool inId outId inDims outDims kh kw sy sx pt pl _ =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some inDims ∧
    0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
    outDims.c = inDims.c ∧
    1 ≤ kh ∧ kh ≤ 15 ∧ 1 ≤ kw ∧ kw ≤ 8 ∧
    (sy = 1 ∨ sy = 2) ∧ (sx = 1 ∨ sx = 2) ∧
    pt < kh ∧ pl < kw
  | .cSlice inId outId inDims outDims cStart =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some inDims ∧
    0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
    outDims.h = inDims.h ∧ outDims.w = inDims.w ∧
    cStart + outDims.c ≤ inDims.c
  | .cConcat inIds outId inDims outDims =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    inIds.length ≥ 2 ∧
    inIds.length = inDims.length ∧
    (∀ p ∈ inIds.zip inDims,
      lookupShape env p.1 = some p.2 ∧
      0 < p.2.c ∧ p.2.h = outDims.h ∧ p.2.w = outDims.w) ∧
    cConcatSumC inDims = outDims.c
  | .peReduce inId outId inDims outDims rc rh _ =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some inDims ∧
    0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
    inDims.c ≤ 65535 ∧ inDims.h ≤ 65535 ∧ inDims.w ≤ 65535 ∧
    outDims.c = (if rc then 1 else inDims.c) ∧
    outDims.h = (if rh then 1 else inDims.h) ∧
    outDims.w = 1
  | .neChannelReduce inId outId inDims outDims _ =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some inDims ∧
    0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
    inDims.c ≤ 65535 ∧
    outDims.c = 1 ∧ outDims.h = inDims.h ∧ outDims.w = inDims.w

/-- Structural well-formedness of a topological node list, threading `env` to `envOut`. -/
def DagNodesValid : List (ValueId × TensorDims) → List DagAneNode → List (ValueId × TensorDims) → Prop
  | env, [], envOut => envOut = env
  | env, nd :: rest, envOut =>
    nd.Valid env ∧ DagNodesValid ((nd.outId, nd.outDims) :: env) rest envOut

/-- Complete well-formedness invariant guaranteed by `extractDagAne?`. -/
def DagAneDesc.Valid (desc : DagAneDesc) : Prop :=
  desc.inputs.size ≥ 1 ∧ desc.inputs.size ≤ 3 ∧
  desc.nodes.size ≥ 1 ∧
  (desc.inputs.toList.map (·.id)).Nodup ∧
  (∀ inp ∈ desc.inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) ∧
  ∃ envFinal,
    DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal ∧
    lookupShape (dagInputShapeEnv desc.inputs.toList) desc.outId = none ∧
    lookupShape envFinal desc.outId = some desc.outDims

/-- Check padding validity for a modelled NE convolution node. -/
def neConvPadValid (cs : ConvSpec) (cMode : Conv3x3Mode) (kh kw sh sw cin cout hin win : Nat)
    (pad : PadMode) : Bool :=
  if cs.is1x1 then
    cMode == .dense && (pad == .same || pad == .valid || pad == .explicit 0 0 0 0)
  else
    (cMode != .depthwise || cin == cout) &&
    match pad with
    | .same => true
    | .valid => hin >= kh && win >= kw
    | .strip pt pb =>
      kh == 3 && kw == 3 && sh == 1 && sw == 1 && pt <= 1 && pb <= 1 && hin + pt + pb >= 3
    | .explicit pt pl pb pr =>
      pt < kh && pl < kw && pb < kh && pr < kw &&
      hin + pt + pb >= kh && win + pl + pr >= kw

/-- Check bias byte buffer length for a modelled NE convolution node. -/
def neConvBiasBytesOk (bias? : Option ByteArray) (cout : Nat) : Bool :=
  match bias? with
  | none => true
  | some b => b.size == 2 * cout

/-- Check full geometry, padding, and buffer sizes for a modelled NE convolution node. -/
def neConvGeomOk (inDims outDims : TensorDims) (cMode : Conv3x3Mode)
    (kh kw sh sw cin cout : Nat) (pad : PadMode)
    (wBytes : ByteArray) (bias? : Option ByteArray) : Bool :=
  let cs : ConvSpec := {
    kernelSize := max kh kw, mode := cMode, h := inDims.h, w := inDims.w,
    cin := cin, cout := cout, stride := max sh sw, pad := pad,
    kh? := some kh, kw? := some kw, sy? := some sh, sx? := some sw
  }
  let padValid := neConvPadValid cs cMode kh kw sh sw cin cout inDims.h inDims.w pad
  let ho := cs.outH
  let wo := cs.outW
  let pt := cs.padTop
  let pl := cs.padLeft
  let isDw := !(kh == 1 && kw == 1 && sh == 1 && sw == 1) && cMode == .depthwise && cin > 1
  let cinW := if isDw then 1 else cin
  let biasOk := neConvBiasBytesOk bias? cout
  inDims.c == cin && outDims.c == cout && outDims.h == ho && outDims.w == wo &&
  1 <= kh && kh <= 16 && 1 <= kw && kw <= 8 &&
  (sh == 1 || sh == 2) && (sw == 1 || sw == 2) &&
  padValid && pt < kh && pl < kw &&
  !(kh == 2 && pt == 0 && (ho - 1) * sh + 2 > inDims.h) &&
  !(kw == 2 && pl == 0 && (wo - 1) * sw + 2 > inDims.w) &&
  wBytes.size == 2 * (cout * cinW * (kh * kw)) &&
  biasOk

/-- Extract distinct positive-4D fp16 graph inputs in graph-input order. -/
def extractDagInputs : List (ValueId × String × TensorType) → Option (List DagAneInput)
  | [] => some []
  | (id, _, ty) :: rest =>
    if ty.dtype != .fp16 then none
    else match parseDims4D? ty.shape, extractDagInputs rest with
    | some d, some inps =>
      if inps.any (fun inp => inp.id == id) then none
      else some ({ id := id, dims := d } :: inps)
    | _, _ => none

/-- Extract one modelled fp16 PE or standalone NE activation node against the current shape environment. -/
def extractDagNode (env : List (ValueId × TensorDims)) (nd : IRNode AneOp) :
    Option (DagAneNode × List (ValueId × TensorDims)) :=
  match nd.outputs.toList with
  | [(outId, outTy)] =>
    if outTy.dtype != .fp16 then none
    else if (lookupShape env outId).isSome then none
    else match parseDims4D? outTy.shape with
      | none => none
      | some outDims =>
        match nd.op with
        | .pe (.unary op) _ =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId with
            | some inDims =>
              if inDims != outDims then none
              else match op with
                | .abs => some (.unary inId outId outDims .peAbs, (outId, outDims) :: env)
                | .square => some (.unary inId outId outDims .peSquare, (outId, outDims) :: env)
                | .chain inScale bias scale =>
                  if inScale.isSome || bias.isSome || scale.isSome then
                    some (.unary inId outId outDims (.peChain inScale bias scale), (outId, outDims) :: env)
                  else none
                | .binary .. => none
            | none => none
          | _ => none
        | .pe (.binary op rev) _ =>
          match nd.inputs.toList with
          | [xId, zId] =>
            match lookupShape env xId, lookupShape env zId with
            | some xDims, some zDims =>
              if bcastCompatible xDims zDims outDims then
                some (.binary xId zId outId xDims zDims outDims op rev, (outId, outDims) :: env)
              else none
            | _, _ => none
          | _ => none
        | .neAct (.act spec) _ _ =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId with
            | some inDims =>
              if inDims != outDims then none
              else match extractNeActOp? spec with
                | some op => some (.unary inId outId outDims (.neAct op), (outId, outDims) :: env)
                | none => none
            | none => none
          | _ => none
        | .neConv kh kw sh sw pad mode cin cout (.fp16 wBytes) bias? act _ _ _ =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId, mode.toConv3x3Mode?, extractConvAct? act with
            | some inDims, some cMode, some actDesc =>
              let bWords? := bias?.map f16BytesToWords
              if neConvGeomOk inDims outDims cMode kh kw sh sw cin cout pad wBytes bias? &&
                 (effectiveConvBias? cout bWords? actDesc).isSome then
                let cs : ConvSpec := {
                  kernelSize := max kh kw, mode := cMode, h := inDims.h, w := inDims.w,
                  cin := cin, cout := cout, stride := max sh sw, pad := pad,
                  kh? := some kh, kw? := some kw, sy? := some sh, sx? := some sw
                }
                let pt := cs.padTop
                let pl := cs.padLeft
                let isDw := !(kh == 1 && kw == 1 && sh == 1 && sw == 1) && cMode == .depthwise && cin > 1
                let wWords := f16BytesToWords wBytes
                some (.neConv inId outId inDims outDims kh kw sh sw pt pl isDw wWords bWords? actDesc,
                  (outId, outDims) :: env)
              else none
            | _, _, _ => none
          | _ => none
        | .pe (.pool op kh kw sh sw pad excl) _ =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId with
            | some inDims =>
              match poolAxisGeom inDims.h kh sh pad true, poolAxisGeom inDims.w kw sw pad false with
              | .ok gh, .ok gw =>
                if 1 <= kh && kh <= 5 && 1 <= kw && kw <= 5 &&
                   (gh.sEff == 1 || gh.sEff == 2) && (gw.sEff == 1 || gw.sEff == 2) &&
                   gh.padBefore < kh && gw.padBefore < kw &&
                   outDims.c == inDims.c && outDims.h == gh.out && outDims.w == gw.out then
                  let kind : PePoolKind := match op with | .max => .max | .avg => .avg excl
                  some (.pePool inId outId inDims outDims kh kw gh.sEff gw.sEff gh.padBefore gw.padBefore kind,
                    (outId, outDims) :: env)
                else none
              | _, _ => none
            | none => none
          | _ => none
        | .neAct (.nePool op kh kw sh sw pad excl) _ _ =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId with
            | some inDims =>
              match poolAxisGeom inDims.h kh sh pad true, poolAxisGeom inDims.w kw sw pad false with
              | .ok gh, .ok gw =>
                let avgPadOk : Bool := match op with
                  | .max => true
                  | .avg => !excl || (gh.padBefore == 0 && gh.padAfter == 0 &&
                                      gw.padBefore == 0 && gw.padAfter == 0)
                if 1 <= kh && kh <= 15 && 1 <= kw && kw <= 8 &&
                   (gh.sEff == 1 || gh.sEff == 2) && (gw.sEff == 1 || gw.sEff == 2) &&
                   gh.padBefore < kh && gw.padBefore < kw &&
                   outDims.c == inDims.c && outDims.h == gh.out && outDims.w == gw.out &&
                   avgPadOk then
                  let kind : NePoolKind := match op with
                    | .max => .max
                    | .avg => .avg (invF16 (kh * kw))
                  some (.nePool inId outId inDims outDims kh kw gh.sEff gw.sEff gh.padBefore gw.padBefore kind,
                    (outId, outDims) :: env)
                else none
              | _, _ => none
            | none => none
          | _ => none
        | .pe (.reduce op axes eps) _ =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId with
            | some inDims =>
              let epsOk : Bool := !op.usesEps ||
                (f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0))
              let expOutC := if axes.reduceC then 1 else inDims.c
              let expOutH := if axes.reduceH then 1 else inDims.h
              if !axes.isEmpty && (axes.reduceW || inDims.w == 1) && epsOk &&
                 inDims.c <= 65535 && inDims.h <= 65535 && inDims.w <= 65535 &&
                 outDims.c == expOutC && outDims.h == expOutH && outDims.w == 1 then
                let count := (if axes.reduceC then inDims.c else 1) *
                  (if axes.reduceH then inDims.h else 1) * inDims.w
                let kind := peReduceKindOf op count eps
                some (.peReduce inId outId inDims outDims axes.reduceC axes.reduceH kind,
                  (outId, outDims) :: env)
              else none
            | none => none
          | _ => none
        | .neAct (.channelReduce op) _ _ =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId with
            | some inDims =>
              let kind? : Option NeChannelReduceKind := match op with
                | .max => some .max
                | .min => some .min
                | .sum => some (.sum 0x3c00)
                | .mean => if inDims.c <= 16384 then some (.sum (invF16 inDims.c)) else none
                | _ => none
              match kind? with
              | some kind =>
                if inDims.c <= 65535 &&
                   outDims.c == 1 && outDims.h == inDims.h && outDims.w == inDims.w then
                  some (.neChannelReduce inId outId inDims outDims kind, (outId, outDims) :: env)
                else none
              | none => none
            | none => none
          | _ => none
        | .dmaView desc lbl =>
          if lbl == "concat" && desc.concatAxis? == some 1 && nd.inputs.size >= 2 && !desc.transposeCW && desc.batchN == 1 then
            match lookupShapeList env nd.inputs.toList with
            | some inDims =>
              if desc.concatInShapes.size == nd.inputs.size &&
                 (desc.concatInShapes.toList.zip inDims).all
                   (fun p => p.1.n == 1 && p.1.c == p.2.c && p.1.h == p.2.h && p.1.w == p.2.w) &&
                 desc.outShape == { n := 1, c := outDims.c, h := outDims.h, w := outDims.w } &&
                 inDims.all (fun d => d.h == outDims.h && d.w == outDims.w) &&
                 cConcatSumC inDims == outDims.c then
                some (.cConcat nd.inputs.toList outId inDims outDims, (outId, outDims) :: env)
              else none
            | none => none
          else if lbl == "slice" && desc.concatAxis? == none && nd.inputs.size == 1 && !desc.transposeCW &&
                  desc.batchN == 1 && desc.d == 1 &&
                  desc.inShape.n == 1 && desc.outShape.n == 1 &&
                  desc.inShape.h == desc.outShape.h && desc.inShape.w == desc.outShape.w &&
                  desc.outShape.c <= desc.inShape.c && desc.dstBaseOff == 0 then
            match nd.inputs.toList with
            | [inId] =>
              match lookupShape env inId with
              | some inDims =>
                let srcRow := desc.srcStrides.getD 2 0
                let srcPlane := desc.srcStrides.getD 1 0
                let plane := surfPlane inDims
                let rowOk := (outDims.h == 1 && srcRow == 0) || srcRow == surfRow inDims
                let planeOk := (outDims.c == 1 && srcPlane == 0) || srcPlane == plane
                if desc.inShape == { n := 1, c := inDims.c, h := inDims.h, w := inDims.w } &&
                   desc.outShape == { n := 1, c := outDims.c, h := outDims.h, w := outDims.w } &&
                   inDims.h == outDims.h && inDims.w == outDims.w &&
                   rowOk && planeOk && plane > 0 && desc.srcBaseOff % plane == 0 then
                  let cStart := desc.srcBaseOff / plane
                  if cStart + outDims.c <= inDims.c then
                    some (.cSlice inId outId inDims outDims cStart, (outId, outDims) :: env)
                  else none
                else none
              | none => none
            | _ => none
          else none
        | _ => none
  | _ => none

/-- Extract a topological sequence of modelled DAG nodes. -/
def extractDagNodes (env : List (ValueId × TensorDims)) :
    List (IRNode AneOp) → Option (List DagAneNode × List (ValueId × TensorDims))
  | [] => some ([], env)
  | nd :: rest =>
    match extractDagNode env nd with
    | none => none
    | some (dNode, env') =>
      match extractDagNodes env' rest with
      | none => none
      | some (dNodes, envFinal) => some (dNode :: dNodes, envFinal)

/-- Spec-owned decidable extractor for multi-task (`N ≥ 1`) PE + NE Act `AneProgram` DAGs
    (`1..3` input surfaces, `1` output surface, no donations, positive 4D `[1, C, H, W]` shapes,
    fresh SSA outputs). -/
def extractDagAne? (prog : AneProgram) : Option DagAneDesc :=
  if !prog.donations.isEmpty then none
  else if prog.graph.nodes.size < 1 || prog.graph.inputs.size < 1 || prog.graph.inputs.size > 3 then none
  else match prog.graph.outputs.toList with
    | [outId] =>
      match extractDagInputs prog.graph.inputs.toList with
      | none => none
      | some inps =>
        let env0 := dagInputShapeEnv inps
        match extractDagNodes env0 prog.graph.nodes.toList with
        | none => none
        | some (dNodes, envFinal) =>
          if (lookupShape env0 outId).isSome then none
          else match lookupShape envFinal outId with
            | none => none
            | some outDims =>
              some {
                inputs := inps.toArray
                nodes := dNodes.toArray
                outId := outId
                outDims := outDims
              }
    | _ => none

/-- Spec-owned descriptor of one graph output in a `MultiDagAneDesc`. -/
structure DagAneOutput where
  id : ValueId
  dims : TensorDims
  deriving Repr, BEq, DecidableEq

/-- Spec-owned descriptor of a multi-output (`K ≥ 1`) multi-task (`N ≥ 1`) PE + NE Act + NE Conv +
    Pool + C-View `AneProgram` DAG. -/
structure MultiDagAneDesc where
  inputs : Array DagAneInput
  nodes : Array DagAneNode
  outputs : Array DagAneOutput
  deriving Repr, BEq, DecidableEq

/-- Extract graph outputs against initial and final shape environments, requiring every output
    to be produced by a graph node (not directly a graph input) and bound in `envFinal`. -/
def extractDagOutputs (env0 envFinal : List (ValueId × TensorDims)) :
    List ValueId → Option (List DagAneOutput)
  | [] => some []
  | outId :: rest =>
    if (lookupShape env0 outId).isSome then none
    else match lookupShape envFinal outId, extractDagOutputs env0 envFinal rest with
      | some d, some outs => some ({ id := outId, dims := d } :: outs)
      | _, _ => none

/-- Spec-owned decidable extractor for multi-output (`K ≥ 1`) multi-task (`N ≥ 1`) modelled
    `AneProgram` DAGs (`1..3` input surfaces, `≥ 1` outputs, any `prog.donations`, positive 4D
    `[1, C, H, W]` shapes, fresh SSA outputs). -/
def extractMultiDagAne? (prog : AneProgram) : Option MultiDagAneDesc :=
  if prog.graph.nodes.size < 1 || prog.graph.inputs.size < 1 ||
     prog.graph.inputs.size > 3 || prog.graph.outputs.size < 1 then none
  else match extractDagInputs prog.graph.inputs.toList with
    | none => none
    | some inps =>
      let env0 := dagInputShapeEnv inps
      match extractDagNodes env0 prog.graph.nodes.toList with
      | none => none
      | some (dNodes, envFinal) =>
        match extractDagOutputs env0 envFinal prog.graph.outputs.toList with
        | none => none
        | some outs =>
          some {
            inputs := inps.toArray
            nodes := dNodes.toArray
            outputs := outs.toArray
          }

/-- Decidable predicate asserting `prog` is a modelled multi-output `AneProgram` DAG. -/
def MultiDagAneProgram (prog : AneProgram) : Prop :=
  (extractMultiDagAne? prog).isSome = true

instance (prog : AneProgram) : Decidable (MultiDagAneProgram prog) :=
  inferInstanceAs (Decidable ((extractMultiDagAne? prog).isSome = true))

/-- Extract the `MultiDagAneDesc` witnessed by `h : MultiDagAneProgram prog`. -/
def multiDagAneDesc (prog : AneProgram) (h : MultiDagAneProgram prog) : MultiDagAneDesc :=
  (extractMultiDagAne? prog).get h

/-- Cumulative packed byte offset of logical output `oi` inside the single ABI v3 HWX output
    surface (sum of `surfSpan outs[j].dims` for `j < oi`, matching `MemoryPlan.packOutputSlots`). -/
def packedOutOffset (outs : Array DagAneOutput) (oi : Nat) : Nat :=
  let rec go (j acc : Nat) : Nat :=
    if h : j < min oi outs.size then
      have hj : j < outs.size := Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)
      go (j + 1) (acc + surfSpan outs[j].dims)
    else acc
  termination_by min oi outs.size - j
  go 0 0

/-- Total packed byte size of all logical outputs in `outs`. -/
def packedOutTotalBytes (outs : Array DagAneOutput) : Nat :=
  packedOutOffset outs outs.size

/-- Read element `(ch, r, col)` from a `Machine.Surface UInt16` at 64B-aligned byte offset
    `byteOff`. Reduces definitionally to `elem d s ch r col` when `byteOff = 0`. -/
def elemAt (d : TensorDims) (byteOff : Nat) (s : Machine.Surface UInt16)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) : Option UInt16 :=
  s.getD ((byteOff + surfOffset d ch.val r.val col.val) / 2) none

/-- Complete well-formedness invariant guaranteed by `extractMultiDagAne?`. -/
def MultiDagAneDesc.Valid (desc : MultiDagAneDesc) : Prop :=
  desc.inputs.size ≥ 1 ∧ desc.inputs.size ≤ 3 ∧
  desc.nodes.size ≥ 1 ∧
  desc.outputs.size ≥ 1 ∧
  (desc.inputs.toList.map (·.id)).Nodup ∧
  (∀ inp ∈ desc.inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) ∧
  ∃ envFinal,
    DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal ∧
    ∀ out ∈ desc.outputs.toList,
      lookupShape (dagInputShapeEnv desc.inputs.toList) out.id = none ∧
      lookupShape envFinal out.id = some out.dims

/-- Decidable predicate asserting `prog` is a modelled multi-task PE + NE Act DAG `AneProgram`. -/
def DagAneProgram (prog : AneProgram) : Prop :=
  (extractDagAne? prog).isSome = true

instance (prog : AneProgram) : Decidable (DagAneProgram prog) :=
  inferInstanceAs (Decidable ((extractDagAne? prog).isSome = true))

/-- Extract the `DagAneDesc` witnessed by `h : DagAneProgram prog`. -/
def dagAneDesc (prog : AneProgram) (h : DagAneProgram prog) : DagAneDesc :=
  (extractDagAne? prog).get h

-- ============================================================================
-- Pure DAG Evaluator (Independent of HWX, L2, and BAR 3)
-- ============================================================================

/-- Dependent tuple of input tensors indexed by graph-input position. -/
def DagAneDesc.Inputs (desc : DagAneDesc) : Type :=
  (i : Fin desc.inputs.size) → Tensor UInt16 desc.inputs[i].dims

/-- Encode DAG input tensors into HWX input surfaces in graph-input order. -/
def DagAneDesc.inputSurfaces (desc : DagAneDesc) (xs : desc.Inputs) :
    Array (Machine.Surface UInt16) :=
  Array.ofFn fun i : Fin desc.inputs.size => surfaceOf desc.inputs[i].dims (xs i)

/-- Value environment mapping `ValueId`s to shaped fp16 tensors during pure DAG evaluation. -/
abbrev DagVal := Sigma (Tensor UInt16)
abbrev DagEnv := List (ValueId × DagVal)

/-- Look up the shaped fp16 tensor bound to `v` in `env`. -/
def lookupDagVal (env : DagEnv) (v : ValueId) : Option DagVal :=
  match env with
  | [] => none
  | (k, val) :: rest => if k == v then some val else lookupDagVal rest v

/-- Initialize the pure DAG value environment from graph inputs. -/
def initDagEnv (desc : DagAneDesc) (xs : desc.Inputs) : DagEnv :=
  List.ofFn fun i : Fin desc.inputs.size =>
    (desc.inputs[i].id, ⟨desc.inputs[i].dims, xs i⟩)

/-- Pure mathematical scalar semantics of a unary `DagNodeOp` on an fp16 bit pattern. -/
def evalDagUnaryOp : DagNodeOp → UInt16 → UInt16
  | .peAbs, u => peF16Unary .abs u
  | .peSquare, u => peF16Unary .square u
  | .peChain inScale bias scale, u =>
    peF16Chain
      (inScale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
      (bias.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
      (scale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
      u
  | .neAct op, u => op.eval u

/-- Look up all input tensors for a C-axis concatenation node, checking shape agreement. -/
def lookupDagConcatInputs (env : DagEnv) (hOut wOut : Nat) :
    List ValueId → List TensorDims → Option (List (Σ d : TensorDims, Tensor UInt16 d))
  | [], [] => some []
  | v :: vs, d :: ds =>
    match lookupDagVal env v, lookupDagConcatInputs env hOut wOut vs ds with
    | some ⟨d', t⟩, some rest =>
      if h : d' = d ∧ d.h = hOut ∧ d.w = wOut then
        some (⟨d, h.1 ▸ t⟩ :: rest)
      else none
    | _, _ => none
  | _, _ => none

/-- Look up channel `ch` across a list of C-axis concatenated tensors of uniform `(hOut, wOut)`. -/
def evalConcatPixel (hOut wOut : Nat) :
    List (Σ d : TensorDims, Tensor UInt16 d) → Nat → Fin hOut → Fin wOut → UInt16
  | [], _, _, _ => 0x0000
  | ⟨d, t⟩ :: rest, ch, r, col =>
    if h : ch < d.c ∧ d.h = hOut ∧ d.w = wOut then
      t ⟨ch, h.1⟩ ⟨r.val, h.2.1.symm ▸ r.isLt⟩ ⟨col.val, h.2.2.symm ▸ col.isLt⟩
    else
      evalConcatPixel hOut wOut rest (ch - d.c) r col

/-- Evaluate one `DagAneNode` in the pure mathematical value environment. -/
def evalDagNode (env : DagEnv) : DagAneNode → Option DagEnv
  | .unary inId outId dims op =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = dims then
        let t' : Tensor UInt16 dims := h ▸ t
        some ((outId, ⟨dims, fun ch r col => evalDagUnaryOp op (t' ch r col)⟩) :: env)
      else none
    | none => none
  | .binary xId zId outId xDims zDims outDims op rev =>
    match lookupDagVal env xId, lookupDagVal env zId with
    | some ⟨dx, tx⟩, some ⟨dz, tz⟩ =>
      if h : dx = xDims ∧ dz = zDims ∧ outDims = bcastDims xDims zDims then
        if hb : BcastValid xDims outDims ∧ BcastValid zDims outDims then
          let tx' : Tensor UInt16 xDims := h.1 ▸ tx
          let tz' : Tensor UInt16 zDims := h.2.1 ▸ tz
          let outT : Tensor UInt16 outDims := fun ch r col =>
            let a := tx'.bget hb.1 ch r col
            let b := tz'.bget hb.2 ch r col
            if rev then peF16Binary (peBinOpToMachine op) b a
            else peF16Binary (peBinOpToMachine op) a b
          some ((outId, ⟨outDims, outT⟩) :: env)
        else none
      else none
    | _, _ => none
  | .neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act =>
    match lookupDagVal env inId, effectiveConvBias? outDims.c bias? act with
    | some ⟨d, t⟩, some effBias? =>
      if h : d = inDims then
        let t' : Tensor UInt16 inDims := h ▸ t
        let cinW := if isDw then 1 else inDims.c
        let taps := kh * kw
        let readIn (ch y x : Nat) : UInt16 :=
          if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            t' ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        let weightAt (oc ci tp : Nat) : UInt16 :=
          weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
        let biasAt (oc : Nat) : UInt16 :=
          match effBias? with
          | none => 0x0000
          | some b => b.getD oc 0x0000
        let outT : Tensor UInt16 outDims := fun ch r col =>
          act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw sy sx pt pl isDw
            readIn weightAt biasAt ch.val r.val col.val)
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | _, _ => none
  | .pePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = inDims then
        let t' : Tensor UInt16 inDims := h ▸ t
        let readIn (ch y x : Nat) : UInt16 :=
          if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            t' ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        let outT : Tensor UInt16 outDims := fun ch r col =>
          evalPePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | none => none
  | .nePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = inDims then
        let t' : Tensor UInt16 inDims := h ▸ t
        let readIn (ch y x : Nat) : UInt16 :=
          if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            t' ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        let outT : Tensor UInt16 outDims := fun ch r col =>
          evalNePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | none => none
  | .cSlice inId outId inDims outDims cStart =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = inDims ∧ outDims.h = inDims.h ∧ outDims.w = inDims.w ∧ cStart + outDims.c ≤ inDims.c then
        let t' : Tensor UInt16 inDims := h.1 ▸ t
        let outT : Tensor UInt16 outDims := fun ch r col =>
          t' ⟨cStart + ch.val, by omega⟩ ⟨r.val, h.2.1 ▸ r.isLt⟩ ⟨col.val, h.2.2.1 ▸ col.isLt⟩
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | none => none
  | .cConcat inIds outId inDims outDims =>
    match lookupDagConcatInputs env outDims.h outDims.w inIds inDims with
    | some ts =>
      let outT : Tensor UInt16 outDims := fun ch r col =>
        evalConcatPixel outDims.h outDims.w ts ch.val r col
      some ((outId, ⟨outDims, outT⟩) :: env)
    | none => none
  | .peReduce inId outId inDims outDims rc rh kind =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = inDims then
        let t' : Tensor UInt16 inDims := h ▸ t
        let outT := peReduceEvalTensor inDims outDims rc rh kind t'
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | none => none
  | .neChannelReduce inId outId inDims outDims kind =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = inDims then
        let t' : Tensor UInt16 inDims := h ▸ t
        let readIn (ch y x : Nat) : UInt16 :=
          if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            t' ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        let outT : Tensor UInt16 outDims := fun _ r col =>
          evalNeChannelReducePixel inDims.c kind readIn r.val col.val
        some ((outId, ⟨outDims, outT⟩) :: env)
      else none
    | none => none

/-- Evaluate a list of `DagAneNode`s sequentially in `env`. -/
def evalDagNodes (env : DagEnv) : List DagAneNode → Option DagEnv
  | [] => some env
  | nd :: rest =>
    match evalDagNode env nd with
    | none => none
    | some env' => evalDagNodes env' rest

/-- Pure mathematical evaluation of a `DagAneDesc`, returning the output tensor if well-formed. -/
def DagAneDesc.evalTensor (desc : DagAneDesc) (xs : desc.Inputs) :
    Option (Tensor UInt16 desc.outDims) :=
  match evalDagNodes (initDagEnv desc xs) desc.nodes.toList with
  | none => none
  | some envFinal =>
    match lookupDagVal envFinal desc.outId with
    | some ⟨d, t⟩ => if h : d = desc.outDims then some (h ▸ t) else none
    | none => none

-- ============================================================================
-- Validity & Totality Proofs (Zero Float Reasoning)
-- ============================================================================

private theorem parseDims4D_pos_dag {sh : Array Nat} {d : TensorDims}
    (h : parseDims4D? sh = some d) : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w := by
  unfold parseDims4D? at h
  split at h
  · split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2⟩
    · cases h
  · cases h

private theorem extractDagInputs_props :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput},
      extractDagInputs raw = some inps →
      inps.length = raw.length ∧
      (inps.map (·.id)).Nodup ∧
      (∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
  | [], _, h => by cases h; exact ⟨rfl, List.nodup_nil, by intro _ hmem; cases hmem⟩
  | (id, nm, ty) :: rest, inps, h => by
    unfold extractDagInputs at h
    split at h
    · cases h
    · cases hd : parseDims4D? ty.shape with
      | none => simp [hd] at h
      | some d =>
        cases hr : extractDagInputs rest with
        | none => simp [hd, hr] at h
        | some inps' =>
          simp only [hd, hr] at h
          split at h
          · cases h
          · rename_i hnot
            cases h
            have ⟨hlen, hnd, hpos⟩ := extractDagInputs_props hr
            have hnotMem : id ∉ inps'.map (·.id) := by
              intro hmem
              rw [List.mem_map] at hmem
              rcases hmem with ⟨inp, hinp, hid⟩
              apply hnot
              rw [List.any_eq_true]
              exact ⟨inp, hinp, beq_iff_eq.mpr hid⟩
            refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hnotMem, hnd⟩, ?_⟩
            intro inp hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact parseDims4D_pos_dag hd
            · exact hpos inp hmem'

private theorem lookupShape_pos_of_all {env : List (ValueId × TensorDims)}
    (hall : ∀ p ∈ env, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
    {v : ValueId} {d : TensorDims} (hl : lookupShape env v = some d) :
    0 < d.c ∧ 0 < d.h ∧ 0 < d.w := by
  induction env with
  | nil => cases hl
  | cons p rest ih =>
    unfold lookupShape at hl
    split at hl
    · cases hl; exact hall p (List.mem_cons_self ..)
    · exact ih (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hl

private theorem dagInputShapeEnv_pos {inps : List DagAneInput}
    (h : ∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) :
    ∀ p ∈ dagInputShapeEnv inps, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
  induction inps with
  | nil => intro _ hm; cases hm
  | cons inp rest ih =>
    intro p hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h inp (List.mem_cons_self ..)
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) p hm'

theorem tensorDims_eq_of_beq {a b : TensorDims} (h : (a == b) = true) : a = b := by
  cases a; cases b
  simp only [BEq.beq, instBEqTensorDims.beq, Bool.and_eq_true] at h
  rcases h with ⟨hc, hh, hw⟩
  rw [Nat.eq_of_beq_eq_true hc, Nat.eq_of_beq_eq_true hh, Nat.eq_of_beq_eq_true hw]

private theorem tensorDims_eq_of_not_bne {a b : TensorDims} (h : ¬((a != b) = true)) : a = b := by
  apply tensorDims_eq_of_beq
  cases hb : (a == b)
  · exfalso; apply h; simp [bne, hb]
  · rfl

private theorem extractConvAct_valid_dag {act : ConvActivation} {desc : ConvActDesc}
    (h : extractConvAct? act = some desc) : desc.Valid := by
  cases act with
  | none => cases h; trivial
  | relu => cases h; trivial
  | lut lspec =>
    unfold extractConvAct? at h
    cases hop : extractNeActOp? (.lut lspec) with
    | none => simp [hop] at h
    | some op =>
      simp only [hop] at h
      have hv := extractNeActOp_valid hop
      cases op <;> simp at h <;> subst h <;> exact ⟨hv, by simp, by simp⟩

private theorem f16BytesToWords_size (bs : ByteArray) :
    (f16BytesToWords bs).size = bs.size / 2 := by
  simp [f16BytesToWords]

private theorem lookupShapeList_props {env : List (ValueId × TensorDims)}
    (hall : ∀ p ∈ env, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) :
    ∀ {vs : List ValueId} {ds : List TensorDims},
      lookupShapeList env vs = some ds →
      vs.length = ds.length ∧
      (∀ p ∈ vs.zip ds, lookupShape env p.1 = some p.2 ∧ 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
  | [], _, h => by cases h; exact ⟨rfl, fun _ hm => by cases hm⟩
  | v :: vs, _, h => by
    unfold lookupShapeList at h
    cases hv : lookupShape env v with
    | none => simp [hv] at h
    | some d =>
      cases hr : lookupShapeList env vs with
      | none => simp [hv, hr] at h
      | some ds' =>
        simp only [hv, hr, Option.some.injEq] at h
        subst h
        have ⟨hlen, hrest⟩ := lookupShapeList_props hall hr
        refine ⟨by simp [hlen], fun p hm => ?_⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨hv, lookupShape_pos_of_all hall hv⟩
        · exact hrest p hm'

private theorem extractDagNode_valid {env : List (ValueId × TensorDims)} {nd : IRNode AneOp}
    {dNode : DagAneNode} {env' : List (ValueId × TensorDims)}
    (hall : ∀ p ∈ env, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
    (h : extractDagNode env nd = some (dNode, env')) :
    dNode.Valid env ∧ env' = (dNode.outId, dNode.outDims) :: env ∧
    (∀ p ∈ env', 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) := by
  unfold extractDagNode at h
  split at h
  · rename_i outId outTy _
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hfresh
        have hfreshNone : lookupShape env outId = none := by
          cases hl : lookupShape env outId with
          | none => rfl
          | some _ => simp [hl] at hfresh
        split at h
        · cases h
        · rename_i outDims hout
          have houtPos := parseDims4D_pos_dag hout
          split at h
          · -- pe unary
            rename_i op _ _
            split at h
            · rename_i inId _
              split at h
              · rename_i inDims hin
                split at h
                · cases h
                · rename_i hdeq
                  have hdeq' : inDims = outDims := tensorDims_eq_of_not_bne hdeq
                  subst hdeq'
                  split at h
                  · cases h
                    refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin, trivial⟩, rfl, ?_⟩
                    intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact houtPos
                    · exact hall p hm'
                  · cases h
                    refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin, trivial⟩, rfl, ?_⟩
                    intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact houtPos
                    · exact hall p hm'
                  · rename_i inScale bias scale
                    split at h
                    · rename_i hany
                      cases h
                      refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin, hany⟩, rfl, ?_⟩
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact houtPos
                      · exact hall p hm'
                    · cases h
                  · cases h
              · cases h
            · cases h
          · -- pe binary
            rename_i op rev _ _
            split at h
            · rename_i xId zId _
              split at h
              · rename_i xDims zDims hx hz
                split at h
                · rename_i hbc
                  cases h
                  have hxp := lookupShape_pos_of_all hall hx
                  have hzp := lookupShape_pos_of_all hall hz
                  unfold bcastCompatible at hbc
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbc
                  rcases hbc with ⟨⟨⟨⟨⟨⟨⟨⟨hoc, hoh⟩, how⟩, hxc⟩, hxh⟩, hxw⟩, hzc⟩, hzh⟩, hzw⟩
                  have houtEq : outDims = bcastDims xDims zDims := by
                    cases outDims; simp [bcastDims] at hoc hoh how ⊢; exact ⟨hoc, hoh, how⟩
                  refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hx, hz, houtEq,
                    ⟨hxp.1, hxp.2.1, hxp.2.2, hxc, hxh, hxw⟩,
                    ⟨hzp.1, hzp.2.1, hzp.2.2, hzc, hzh, hzw⟩⟩, rfl, ?_⟩
                  intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                  · exact houtPos
                  · exact hall p hm'
                · cases h
              · cases h
            · cases h
          · -- neAct
            rename_i spec _ _ _
            split at h
            · rename_i inId _
              split at h
              · rename_i inDims hin
                split at h
                · cases h
                · rename_i hdeq
                  have hdeq' : inDims = outDims := tensorDims_eq_of_not_bne hdeq
                  subst hdeq'
                  split at h
                  · rename_i actOp hact
                    cases h
                    refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                      extractNeActOp_valid hact⟩, rfl, ?_⟩
                    intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact houtPos
                    · exact hall p hm'
                  · cases h
              · cases h
            · cases h
          · -- neConv
            rename_i kh kw sh sw pad mode cin cout wBytes bias? act _ _ _ _
            split at h
            · rename_i inId _
              split at h
              · rename_i inDims cMode actDesc hin hmode hact
                dsimp only at h
                split at h
                · rename_i hgeomAll
                  cases h
                  simp only [Bool.and_eq_true] at hgeomAll
                  rcases hgeomAll with ⟨hgeom, heffBias⟩
                  unfold neConvGeomOk at hgeom
                  dsimp only at hgeom
                  have hinPos := lookupShape_pos_of_all hall hin
                  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
                    beq_iff_eq, decide_eq_true_eq] at hgeom
                  rcases hgeom with
                    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hcin, hcout⟩, hho⟩, hwo⟩, hkh1⟩, hkh16⟩, hkw1⟩, hkw8⟩,
                      hsh⟩, hsw⟩, hpadV⟩, hpt⟩, hpl⟩, hkh2⟩, hkw2⟩, hwSz⟩, hbOk⟩
                  let cs : ConvSpec := {
                    kernelSize := max kh kw, mode := cMode, h := inDims.h, w := inDims.w,
                    cin := cin, cout := cout, stride := max sh sw, pad := pad,
                    kh? := some kh, kw? := some kw, sy? := some sh, sx? := some sw
                  }
                  have hDwProp :
                      ((!(kh == 1 && kw == 1 && sh == 1 && sw == 1) && cMode == .depthwise && cin > 1) = true →
                        inDims.c = outDims.c ∧ 1 < inDims.c ∧ ¬(kh = 1 ∧ kw = 1 ∧ sh = 1 ∧ sw = 1)) := by
                    intro hdw
                    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hdw
                    rcases hdw with ⟨⟨hnot1x1, hcm⟩, hcinGt1⟩
                    have hnotAll : ¬(kh = 1 ∧ kw = 1 ∧ sh = 1 ∧ sw = 1) := by
                      intro ⟨h1, h2, h3, h4⟩; subst h1 h2 h3 h4; simp at hnot1x1
                    have hcc : cin = cout := by
                      have h1x1F : cs.is1x1 = false := by
                        simp only [cs, ConvSpec.is1x1, ConvSpec.kh, ConvSpec.kw, ConvSpec.sy, ConvSpec.sx]
                        exact hnot1x1
                      dsimp only [cs] at h1x1F
                      unfold neConvPadValid at hpadV
                      rw [h1x1F] at hpadV
                      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
                        beq_iff_eq] at hpadV
                      rcases hpadV.1 with hne | hEq
                      · simp [bne, hcm] at hne
                      · exact hEq
                    exact ⟨by omega, by omega, hnotAll⟩
                  have hkh2' : kh = 2 → cs.padTop = 0 → (outDims.h - 1) * sh + 2 ≤ inDims.h := by
                    intro hk hp
                    rw [hho]
                    dsimp only [cs] at hp ⊢
                    subst hk
                    simp only [hp, beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not,
                      Nat.not_lt] at hkh2
                    exact hkh2
                  have hkw2' : kw = 2 → cs.padLeft = 0 → (outDims.w - 1) * sw + 2 ≤ inDims.w := by
                    intro hk hp
                    rw [hwo]
                    dsimp only [cs] at hp ⊢
                    subst hk
                    simp only [hp, beq_self_eq_true, Bool.true_and, decide_eq_false_iff_not,
                      Nat.not_lt] at hkw2
                    exact hkw2
                  have hwWordsSz : (f16BytesToWords wBytes).size =
                      outDims.c * (if (!(kh == 1 && kw == 1 && sh == 1 && sw == 1) && cMode == .depthwise && cin > 1)
                        then 1 else inDims.c) * (kh * kw) := by
                    rw [f16BytesToWords_size, hwSz, hcout, hcin]
                    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
                    omega
                  have hbWordsSz : ∀ b, bias?.map f16BytesToWords = some b → b.size = outDims.c := by
                    intro b hb
                    cases hbi : bias? with
                    | none => simp [hbi] at hb
                    | some bs =>
                      simp only [hbi, Option.map_some, Option.some.injEq] at hb
                      simp only [neConvBiasBytesOk, hbi, beq_iff_eq] at hbOk
                      rw [← hb, f16BytesToWords_size, hbOk, hcout]; omega
                  refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                    hinPos.1, hinPos.2.1, hinPos.2.2,
                    hkh1, hkh16, hkw1, hkw8, hsh, hsw, hpt, hpl, hDwProp, hkh2', hkw2',
                    hwWordsSz, hbWordsSz, extractConvAct_valid_dag hact,
                    by rw [hcout]; exact heffBias⟩, rfl, ?_⟩
                  intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                  · exact houtPos
                  · exact hall p hm'
                · cases h
              · cases h
            · cases h
          · -- pePool
            rename_i op kh kw sh sw pad excl _ _
            split at h
            · rename_i inId _
              split at h
              · rename_i inDims hin
                split at h
                · rename_i gh gw _ _
                  split at h
                  · rename_i hcond
                    cases h
                    have hinPos := lookupShape_pos_of_all hall hin
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                    rcases hcond with
                      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hkh1, hkh5⟩, hkw1⟩, hkw5⟩, hsy⟩, hsx⟩, hpt⟩, hpl⟩, hoc⟩, _⟩, _⟩
                    refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                      hinPos.1, hinPos.2.1, hinPos.2.2, hoc,
                      hkh1, hkh5, hkw1, hkw5, hsy, hsx, hpt, hpl⟩, rfl, ?_⟩
                    intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact houtPos
                    · exact hall p hm'
                  · cases h
                · cases h
              · cases h
            · cases h
          · -- nePool
            rename_i op kh kw sh sw pad excl _ _ _
            split at h
            · rename_i inId _
              split at h
              · rename_i inDims hin
                split at h
                · rename_i gh gw _ _
                  cases op <;> dsimp only at h <;> split at h
                  · rename_i hcond
                    cases h
                    have hinPos := lookupShape_pos_of_all hall hin
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                    rcases hcond with
                      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hkh1, hkh15⟩, hkw1⟩, hkw8⟩, hsy⟩, hsx⟩, hpt⟩, hpl⟩, hoc⟩, _⟩, _⟩, _⟩
                    refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                      hinPos.1, hinPos.2.1, hinPos.2.2, hoc,
                      hkh1, hkh15, hkw1, hkw8, hsy, hsx, hpt, hpl⟩, rfl, ?_⟩
                    intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact houtPos
                    · exact hall p hm'
                  · cases h
                  · rename_i hcond
                    cases h
                    have hinPos := lookupShape_pos_of_all hall hin
                    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                    rcases hcond with
                      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hkh1, hkh15⟩, hkw1⟩, hkw8⟩, hsy⟩, hsx⟩, hpt⟩, hpl⟩, hoc⟩, _⟩, _⟩, _⟩
                    refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                      hinPos.1, hinPos.2.1, hinPos.2.2, hoc,
                      hkh1, hkh15, hkw1, hkw8, hsy, hsx, hpt, hpl⟩, rfl, ?_⟩
                    intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact houtPos
                    · exact hall p hm'
                  · cases h
                · cases h
              · cases h
            · cases h
          · -- peReduce
            rename_i op axes eps _ _
            split at h
            · rename_i inId _
              split at h
              · rename_i inDims hin
                dsimp only at h
                by_cases hcond :
                  (!axes.isEmpty && (axes.reduceW || inDims.w == 1) &&
                    (!op.usesEps || (f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0))) &&
                    inDims.c <= 65535 && inDims.h <= 65535 && inDims.w <= 65535 &&
                    outDims.c == (if axes.reduceC then 1 else inDims.c) &&
                    outDims.h == (if axes.reduceH then 1 else inDims.h) && outDims.w == 1) = true
                · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                  rcases h with ⟨rfl, rfl⟩
                  have hinPos := lookupShape_pos_of_all hall hin
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                  rcases hcond with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hcMax⟩, hhMax⟩, hwMax⟩, hoc⟩, hoh⟩, how⟩
                  refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                    hinPos.1, hinPos.2.1, hinPos.2.2, hcMax, hhMax, hwMax, hoc, hoh, how⟩, rfl, ?_⟩
                  intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                  · exact houtPos
                  · exact hall p hm'
                · simp only [hcond] at h; cases h
              · cases h
            · cases h
          · -- neChannelReduce
            rename_i op _ _ _
            split at h
            · rename_i inId _
              split at h
              · rename_i inDims hin
                dsimp only at h
                cases hkind : (match op with
                  | .max => some NeChannelReduceKind.max
                  | .min => some .min
                  | .sum => some (.sum 0x3c00)
                  | .mean => if inDims.c <= 16384 then some (.sum (invF16 inDims.c)) else none
                  | _ => none) with
                | none => rw [hkind] at h; cases h
                | some kind =>
                  rw [hkind] at h
                  by_cases hcond :
                    (inDims.c <= 65535 &&
                     outDims.c == 1 && outDims.h == inDims.h && outDims.w == inDims.w) = true
                  · simp only [hcond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
                    rcases h with ⟨rfl, rfl⟩
                    have hinPos := lookupShape_pos_of_all hall hin
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
                    rcases hcond with ⟨⟨⟨hcMax, hoc⟩, hoh⟩, how⟩
                    refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                      hinPos.1, hinPos.2.1, hinPos.2.2, hcMax, hoc, hoh, how⟩, rfl, ?_⟩
                    intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact houtPos
                    · exact hall p hm'
                  · simp only [hcond] at h; cases h
              · cases h
            · cases h
          · -- dmaView (cConcat or cSlice)
            rename_i desc lbl _
            split at h
            · rename_i hcatCond
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcatCond
              rcases hcatCond with ⟨⟨⟨⟨_, _⟩, hsz⟩, _⟩, _⟩
              split at h
              · rename_i inDims hluList
                split at h
                · rename_i hcatOk
                  cases h
                  simp only [Bool.and_eq_true, beq_iff_eq] at hcatOk
                  rcases hcatOk with ⟨⟨⟨⟨_, _⟩, _⟩, hallHW⟩, hsumC⟩
                  have ⟨hlen, hzip⟩ := lookupShapeList_props hall hluList
                  have hhw : ∀ d ∈ inDims, d.h = outDims.h ∧ d.w = outDims.w := by
                    intro d hd
                    have h1 := List.all_eq_true.mp hallHW d hd
                    simp only [Bool.and_eq_true, beq_iff_eq] at h1
                    exact h1
                  refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone,
                    by simpa using hsz, hlen, ?_, hsumC⟩, rfl, ?_⟩
                  · intro p hp
                    have ⟨hlu, hc, _, _⟩ := hzip p hp
                    have ⟨hh, hw⟩ := hhw p.2 (List.of_mem_zip hp).2
                    exact ⟨hlu, hc, hh, hw⟩
                  · intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact houtPos
                    · exact hall p hm'
                · cases h
              · cases h
            · split at h
              · split at h
                · rename_i inId _
                  split at h
                  · rename_i inDims hin
                    dsimp only at h
                    split at h
                    · rename_i hslCond
                      split at h
                      · rename_i hcBound
                        cases h
                        have hinPos := lookupShape_pos_of_all hall hin
                        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hslCond
                        refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                          hinPos.1, hinPos.2.1, hinPos.2.2,
                          hslCond.1.1.1.1.1.2.symm, hslCond.1.1.1.1.2.symm, hcBound⟩, rfl, ?_⟩
                        intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                        · exact houtPos
                        · exact hall p hm'
                      · cases h
                    · cases h
                  · cases h
                · cases h
              · cases h
          · cases h
  · cases h

private theorem extractDagNodes_valid :
    ∀ {env : List (ValueId × TensorDims)} {raw : List (IRNode AneOp)}
      {dNodes : List DagAneNode} {envFinal : List (ValueId × TensorDims)},
      (∀ p ∈ env, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) →
      extractDagNodes env raw = some (dNodes, envFinal) →
      dNodes.length = raw.length ∧ DagNodesValid env dNodes envFinal
  | env, [], dNodes, envFinal, _, h => by
    cases h; exact ⟨rfl, rfl⟩
  | env, nd :: rest, dNodes, envFinal, hall, h => by
    unfold extractDagNodes at h
    cases h1 : extractDagNode env nd with
    | none => simp [h1] at h
    | some pair1 =>
      rcases pair1 with ⟨dNode, env'⟩
      simp only [h1] at h
      cases h2 : extractDagNodes env' rest with
      | none => simp [h2] at h
      | some pair2 =>
        rcases pair2 with ⟨dRest, envF⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ⟨hndV, henv', hall'⟩ := extractDagNode_valid hall h1
        subst henv'
        have ⟨hlen, hrestV⟩ := extractDagNodes_valid hall' h2
        exact ⟨by simp [hlen], hndV, hrestV⟩

/-- Every `DagAneDesc` produced by `extractDagAne?` satisfies `DagAneDesc.Valid`. -/
theorem extractDagAne_valid {prog : AneProgram} {desc : DagAneDesc}
    (h : extractDagAne? prog = some desc) : desc.Valid := by
  unfold extractDagAne? at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hsz
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hsz
      rcases hsz with ⟨⟨hNodesGe, hInsGe⟩, hInsLe⟩
      split at h
      · rename_i outId _
        cases hi : extractDagInputs prog.graph.inputs.toList with
        | none => simp [hi] at h
        | some inps =>
          simp only [hi] at h
          cases hn : extractDagNodes (dagInputShapeEnv inps) prog.graph.nodes.toList with
          | none => simp [hn] at h
          | some pair =>
            rcases pair with ⟨dNodes, envFinal⟩
            simp only [hn] at h
            split at h
            · cases h
            · rename_i hnotIn0
              have hnotIn0' : lookupShape (dagInputShapeEnv inps) outId = none := by
                cases hl : lookupShape (dagInputShapeEnv inps) outId with
                | none => rfl
                | some _ => simp [hl] at hnotIn0
              cases ho : lookupShape envFinal outId with
              | none => simp [ho] at h
              | some outDims =>
                simp only [ho, Option.some.injEq] at h
                subst h
                have ⟨hInLen, hInNd, hInPos⟩ := extractDagInputs_props hi
                have ⟨hNdLen, hNdV⟩ := extractDagNodes_valid (dagInputShapeEnv_pos hInPos) hn
                have hInSz : inps.toArray.size = prog.graph.inputs.size := by
                  simpa [Array.length_toList] using hInLen
                have hNdSz : dNodes.toArray.size = prog.graph.nodes.size := by
                  simpa [Array.length_toList] using hNdLen
                refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
                  by simpa using hInNd, by simpa using hInPos,
                  envFinal, by simpa using hNdV, by simpa using hnotIn0', ho⟩
      · cases h

theorem dagAneDesc_valid (prog : AneProgram) (h : DagAneProgram prog) :
    (dagAneDesc prog h).Valid :=
  extractDagAne_valid (Option.some_get h).symm

/-- Agreement between the static shape environment and the dynamic value environment. -/
def EnvShapesMatch (sEnv : List (ValueId × TensorDims)) (vEnv : DagEnv) : Prop :=
  ∀ v d, lookupShape sEnv v = some d → ∃ t : Tensor UInt16 d, lookupDagVal vEnv v = some ⟨d, t⟩

private theorem lookupDagVal_ofFn {n : Nat} (f : Fin n → DagAneInput)
    (g : (i : Fin n) → Tensor UInt16 (f i).dims) (v : ValueId) (d : TensorDims) :
    lookupShape (dagInputShapeEnv (List.ofFn f)) v = some d →
    ∃ t : Tensor UInt16 d,
      lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) v =
        some ⟨d, t⟩ := by
  induction n with
  | zero => intro hl; simp [List.ofFn, dagInputShapeEnv, lookupShape] at hl
  | succ k ih =>
    intro hl
    rw [List.ofFn_succ, dagInputShapeEnv, lookupShape] at hl
    rw [List.ofFn_succ, lookupDagVal]
    by_cases hEq : (f 0).id == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
      subst hl; exact ⟨g 0, rfl⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
      exact ih (fun i => f i.succ) (fun i => g i.succ) hl

private theorem array_toList_eq_ofFn {α : Type} (a : Array α) :
    a.toList = List.ofFn (fun i : Fin a.size => a[i]) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

theorem initDagEnv_shapesMatch (desc : DagAneDesc) (xs : desc.Inputs) :
    EnvShapesMatch (dagInputShapeEnv desc.inputs.toList) (initDagEnv desc xs) := by
  intro v d hl
  rw [array_toList_eq_ofFn desc.inputs] at hl
  exact lookupDagVal_ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) xs v d hl

private theorem lookupDagConcatInputs_valid {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {hOut wOut : Nat} (hm : EnvShapesMatch sEnv vEnv) :
    ∀ {inIds : List ValueId} {inDims : List TensorDims},
      inIds.length = inDims.length →
      (∀ p ∈ inIds.zip inDims,
        lookupShape sEnv p.1 = some p.2 ∧ 0 < p.2.c ∧ p.2.h = hOut ∧ p.2.w = wOut) →
      ∃ ts, lookupDagConcatInputs vEnv hOut wOut inIds inDims = some ts
  | [], [], _, _ => ⟨[], rfl⟩
  | [], _ :: _, hlen, _ => by cases hlen
  | _ :: _, [], hlen, _ => by cases hlen
  | v :: vs, d :: ds, hlen, hall => by
    have ⟨hl, _, hh, hw⟩ : lookupShape sEnv v = some d ∧ 0 < d.c ∧ d.h = hOut ∧ d.w = wOut :=
      hall (v, d) (List.mem_cons_self ..)
    obtain ⟨t, ht⟩ := hm v d hl
    obtain ⟨rest, hrest⟩ := lookupDagConcatInputs_valid hm (by simpa using hlen)
      (fun p hp => hall p (List.mem_cons_of_mem _ hp))
    refine ⟨⟨d, t⟩ :: rest, ?_⟩
    unfold lookupDagConcatInputs
    rw [ht, hrest]
    have hCond : d.h = hOut ∧ d.w = wOut := ⟨hh, hw⟩
    simp [hCond]

theorem evalDagNode_valid {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv} {nd : DagAneNode}
    (hm : EnvShapesMatch sEnv vEnv) (hv : nd.Valid sEnv) :
    ∃ vEnv', evalDagNode vEnv nd = some vEnv' ∧
      EnvShapesMatch ((nd.outId, nd.outDims) :: sEnv) vEnv' := by
  cases nd with
  | unary inId outId dims op =>
    rcases hv with ⟨_, _, _, _, hin, _⟩
    obtain ⟨t, ht⟩ := hm inId dims hin
    refine ⟨(outId, ⟨dims, fun ch r col => evalDagUnaryOp op (t ch r col)⟩) :: vEnv, ?_, ?_⟩
    · simp [evalDagNode, ht]
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl
        exact ⟨fun ch r col => evalDagUnaryOp op (t ch r col), rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl
  | binary xId zId outId xDims zDims outDims op rev =>
    rcases hv with ⟨_, _, _, _, hx, hz, houtEq, hbx, hbz⟩
    obtain ⟨tx, htx⟩ := hm xId xDims hx
    obtain ⟨tz, htz⟩ := hm zId zDims hz
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let a := tx.bget hbx ch r col
      let b := tz.bget hbz ch r col
      if rev then peF16Binary (peBinOpToMachine op) b a
      else peF16Binary (peBinOpToMachine op) a b
    have hcond : xDims = xDims ∧ zDims = zDims ∧ outDims = bcastDims xDims zDims := ⟨rfl, rfl, houtEq⟩
    have hb : BcastValid xDims outDims ∧ BcastValid zDims outDims := ⟨hbx, hbz⟩
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
    · dsimp only [evalDagNode]
      rw [htx, htz]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond), dite_eq_left_of_eq_true (eq_true hb)]
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl
        exact ⟨outT, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act =>
    rcases hv with ⟨_, _, _, _, hin, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heffSome⟩
    obtain ⟨t, ht⟩ := hm inId inDims hin
    cases heff : effectiveConvBias? outDims.c bias? act with
    | none => simp [heff] at heffSome
    | some effBias? =>
      let cinW := if isDw then 1 else inDims.c
      let taps := kh * kw
      let readIn (ch y x : Nat) : UInt16 :=
        if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
          t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
        else 0x0000
      let weightAt (oc ci tp : Nat) : UInt16 :=
        weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
      let biasAt (oc : Nat) : UInt16 :=
        match (generalizing := false) effBias? with
        | none => 0x0000
        | some b => b.getD oc 0x0000
      let outT : Tensor UInt16 outDims := fun ch r col =>
        act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw sy sx pt pl isDw
          readIn weightAt biasAt ch.val r.val col.val)
      refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
      · simp only [evalDagNode, ht, heff, ↓reduceDIte]; rfl
      · intro v d hl
        dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
        unfold lookupShape at hl
        unfold lookupDagVal
        by_cases hEq : outId == v
        · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
          subst hl
          exact ⟨outT, rfl⟩
        · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
          exact hm v d hl
  | pePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    rcases hv with ⟨_, _, _, _, hin, _⟩
    obtain ⟨t, ht⟩ := hm inId inDims hin
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      evalPePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
    · simp only [evalDagNode, ht, ↓reduceDIte]; rfl
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl; exact ⟨outT, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl
  | nePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    rcases hv with ⟨_, _, _, _, hin, _⟩
    obtain ⟨t, ht⟩ := hm inId inDims hin
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      evalNePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
    · simp only [evalDagNode, ht, ↓reduceDIte]; rfl
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl; exact ⟨outT, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl
  | cSlice inId outId inDims outDims cStart =>
    rcases hv with ⟨_, _, _, _, hin, _, _, _, hh, hw, hcb⟩
    obtain ⟨t, ht⟩ := hm inId inDims hin
    let outT : Tensor UInt16 outDims := fun ch r col =>
      t ⟨cStart + ch.val, by omega⟩ ⟨r.val, hh ▸ r.isLt⟩ ⟨col.val, hw ▸ col.isLt⟩
    have hcond : inDims = inDims ∧ outDims.h = inDims.h ∧ outDims.w = inDims.w ∧ cStart + outDims.c ≤ inDims.c :=
      ⟨rfl, hh, hw, hcb⟩
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
    · dsimp only [evalDagNode]; rw [ht]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond)]
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl; exact ⟨outT, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl
  | cConcat inIds outId inDims outDims =>
    rcases hv with ⟨_, _, _, _, _, hlen, hall, _⟩
    obtain ⟨ts, hts⟩ := lookupDagConcatInputs_valid hm hlen hall
    let outT : Tensor UInt16 outDims := fun ch r col =>
      evalConcatPixel outDims.h outDims.w ts ch.val r col
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
    · simp only [evalDagNode, hts]; rfl
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl; exact ⟨outT, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl
  | peReduce inId outId inDims outDims rc rh kind =>
    rcases hv with ⟨_, _, _, _, hin, _⟩
    obtain ⟨t, ht⟩ := hm inId inDims hin
    let outT := peReduceEvalTensor inDims outDims rc rh kind t
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
    · simp only [evalDagNode, ht, ↓reduceDIte]; rfl
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl; exact ⟨outT, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl
  | neChannelReduce inId outId inDims outDims kind =>
    rcases hv with ⟨_, _, _, _, hin, _⟩
    obtain ⟨t, ht⟩ := hm inId inDims hin
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let outT : Tensor UInt16 outDims := fun _ r col =>
      evalNeChannelReducePixel inDims.c kind readIn r.val col.val
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
    · simp only [evalDagNode, ht, ↓reduceDIte]; rfl
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl; exact ⟨outT, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl

theorem evalDagNodes_valid :
    ∀ {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv} {nodes : List DagAneNode},
      EnvShapesMatch sEnv vEnv →
      DagNodesValid sEnv nodes sEnvOut →
      ∃ vEnvOut, evalDagNodes vEnv nodes = some vEnvOut ∧ EnvShapesMatch sEnvOut vEnvOut
  | sEnv, sEnvOut, vEnv, [], hm, hv => by
    subst hv; exact ⟨vEnv, rfl, hm⟩
  | sEnv, sEnvOut, vEnv, nd :: rest, hm, ⟨hnd, hrest⟩ => by
    obtain ⟨vEnv', hev, hm'⟩ := evalDagNode_valid hm hnd
    obtain ⟨vEnvOut, hrestEv, hmOut⟩ := evalDagNodes_valid hm' hrest
    exact ⟨vEnvOut, by simp [evalDagNodes, hev, hrestEv], hmOut⟩

/-- Pure DAG evaluation succeeds for every well-formed `DagAneDesc`. -/
theorem DagAneDesc.evalTensor_isSome (desc : DagAneDesc) (hv : desc.Valid) (xs : desc.Inputs) :
    (desc.evalTensor xs).isSome = true := by
  rcases hv with ⟨_, _, _, _, _, envFinal, hNodesV, _, hOut⟩
  obtain ⟨vEnvOut, hEv, hmOut⟩ := evalDagNodes_valid (initDagEnv_shapesMatch desc xs) hNodesV
  obtain ⟨t, ht⟩ := hmOut desc.outId desc.outDims hOut
  simp [DagAneDesc.evalTensor, hEv, ht]

/-- Pure mathematical fp16 tensor output of a validated `DagAneDesc`. -/
def DagAneDesc.eval (desc : DagAneDesc) (hv : desc.Valid) (xs : desc.Inputs) :
    Tensor UInt16 desc.outDims :=
  (desc.evalTensor xs).get (desc.evalTensor_isSome hv xs)

/-- Output 3D `(C, H, W)` dimensions of a `DagAneProgram`. -/
def dagAneOutDims (prog : AneProgram) (h : DagAneProgram prog) : TensorDims :=
  (dagAneDesc prog h).outDims

/-- Input tensors (in graph-input order) for a `DagAneProgram`. -/
def DagAneInputs (prog : AneProgram) (h : DagAneProgram prog) : Type :=
  (dagAneDesc prog h).Inputs

/-- Input surfaces (in HWX input-surface order) for a `DagAneProgram`. -/
def dagAneInputSurfaces (prog : AneProgram) (h : DagAneProgram prog)
    (xs : DagAneInputs prog h) : Array (Machine.Surface UInt16) :=
  (dagAneDesc prog h).inputSurfaces xs

/-- Exact pure mathematical fp16 semantics of a `DagAneProgram` at coordinate `(ch, r, col)`. -/
def dagAneSem (prog : AneProgram) (h : DagAneProgram prog)
    (xs : DagAneInputs prog h)
    (ch : Fin (dagAneOutDims prog h).c) (r : Fin (dagAneOutDims prog h).h)
    (col : Fin (dagAneOutDims prog h).w) : UInt16 :=
  (dagAneDesc prog h).eval (dagAneDesc_valid prog h) xs ch r col

-- ============================================================================
-- Multi-Output DAG Validity & Pure Mathematical Evaluator (`MultiDagAneDesc`)
-- ============================================================================

private theorem extractDagOutputs_props :
    ∀ {env0 envFinal : List (ValueId × TensorDims)} {raw : List ValueId} {outs : List DagAneOutput},
      extractDagOutputs env0 envFinal raw = some outs →
      outs.length = raw.length ∧
      ∀ out ∈ outs, lookupShape env0 out.id = none ∧ lookupShape envFinal out.id = some out.dims
  | _, _, [], _, h => by cases h; exact ⟨rfl, by intro _ hm; cases hm⟩
  | env0, envFinal, outId :: rest, outs, h => by
    unfold extractDagOutputs at h
    split at h
    · cases h
    · rename_i hnotIn0
      have hnotIn0' : lookupShape env0 outId = none := by
        cases hl : lookupShape env0 outId with
        | none => rfl
        | some _ => simp [hl] at hnotIn0
      cases ho : lookupShape envFinal outId with
      | none => simp [ho] at h
      | some d =>
        cases hr : extractDagOutputs env0 envFinal rest with
        | none => simp [ho, hr] at h
        | some outs' =>
          simp only [ho, hr, Option.some.injEq] at h
          subst h
          have ⟨hlen, hall⟩ := extractDagOutputs_props hr
          refine ⟨by simp [hlen], ?_⟩
          intro out hm
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact ⟨hnotIn0', ho⟩
          · exact hall out hm'

/-- Every `MultiDagAneDesc` produced by `extractMultiDagAne?` satisfies `MultiDagAneDesc.Valid`. -/
theorem extractMultiDagAne_valid {prog : AneProgram} {desc : MultiDagAneDesc}
    (h : extractMultiDagAne? prog = some desc) : desc.Valid := by
  unfold extractMultiDagAne? at h
  split at h
  · cases h
  · rename_i hsz
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hsz
    rcases hsz with ⟨⟨⟨hNodesGe, hInsGe⟩, hInsLe⟩, hOutsGe⟩
    cases hi : extractDagInputs prog.graph.inputs.toList with
    | none => simp [hi] at h
    | some inps =>
      simp only [hi] at h
      cases hn : extractDagNodes (dagInputShapeEnv inps) prog.graph.nodes.toList with
      | none => simp [hn] at h
      | some pair =>
        rcases pair with ⟨dNodes, envFinal⟩
        simp only [hn] at h
        cases ho : extractDagOutputs (dagInputShapeEnv inps) envFinal prog.graph.outputs.toList with
        | none => simp [ho] at h
        | some outs =>
          simp only [ho, Option.some.injEq] at h
          subst h
          have ⟨hInLen, hInNd, hInPos⟩ := extractDagInputs_props hi
          have ⟨hNdLen, hNdV⟩ := extractDagNodes_valid (dagInputShapeEnv_pos hInPos) hn
          have ⟨hOutLen, hOutProps⟩ := extractDagOutputs_props ho
          have hInSz : inps.toArray.size = prog.graph.inputs.size := by
            simpa [Array.length_toList] using hInLen
          have hNdSz : dNodes.toArray.size = prog.graph.nodes.size := by
            simpa [Array.length_toList] using hNdLen
          have hOutSz : outs.toArray.size = prog.graph.outputs.size := by
            simpa [Array.length_toList] using hOutLen
          refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
            by dsimp only; omega, by simpa using hInNd, by simpa using hInPos,
            envFinal, by simpa using hNdV, by simpa using hOutProps⟩

theorem multiDagAneDesc_valid (prog : AneProgram) (h : MultiDagAneProgram prog) :
    (multiDagAneDesc prog h).Valid :=
  extractMultiDagAne_valid (Option.some_get h).symm

/-- Dependent tuple of input tensors indexed by graph-input position for `MultiDagAneDesc`. -/
def MultiDagAneDesc.Inputs (desc : MultiDagAneDesc) : Type :=
  (i : Fin desc.inputs.size) → Tensor UInt16 desc.inputs[i].dims

/-- Encode multi-output DAG input tensors into HWX input surfaces in graph-input order. -/
def MultiDagAneDesc.inputSurfaces (desc : MultiDagAneDesc) (xs : desc.Inputs) :
    Array (Machine.Surface UInt16) :=
  Array.ofFn fun i : Fin desc.inputs.size => surfaceOf desc.inputs[i].dims (xs i)

/-- Initialize the pure DAG value environment from graph inputs of a `MultiDagAneDesc`. -/
def initMultiDagEnv (desc : MultiDagAneDesc) (xs : desc.Inputs) : DagEnv :=
  List.ofFn fun i : Fin desc.inputs.size =>
    (desc.inputs[i].id, ⟨desc.inputs[i].dims, xs i⟩)

private theorem initMultiDagEnv_shapesMatch (desc : MultiDagAneDesc) (xs : desc.Inputs) :
    EnvShapesMatch (dagInputShapeEnv desc.inputs.toList) (initMultiDagEnv desc xs) := by
  intro v d hl
  rw [array_toList_eq_ofFn] at hl
  exact lookupDagVal_ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) xs v d hl

/-- Pure mathematical evaluation of output `oi` of a `MultiDagAneDesc`. -/
def MultiDagAneDesc.evalTensor (desc : MultiDagAneDesc) (xs : desc.Inputs)
    (oi : Fin desc.outputs.size) : Option (Tensor UInt16 desc.outputs[oi].dims) :=
  match evalDagNodes (initMultiDagEnv desc xs) desc.nodes.toList with
  | none => none
  | some envFinal =>
    match lookupDagVal envFinal desc.outputs[oi].id with
    | some ⟨d, t⟩ => if h : d = desc.outputs[oi].dims then some (h ▸ t) else none
    | none => none

/-- Pure multi-output DAG evaluation succeeds on every output `oi` for well-formed `MultiDagAneDesc`. -/
theorem MultiDagAneDesc.evalTensor_isSome (desc : MultiDagAneDesc) (hv : desc.Valid)
    (xs : desc.Inputs) (oi : Fin desc.outputs.size) :
    (desc.evalTensor xs oi).isSome = true := by
  rcases hv with ⟨_, _, _, _, _, _, envFinal, hNodesV, hOuts⟩
  obtain ⟨vEnvOut, hEv, hmOut⟩ := evalDagNodes_valid (initMultiDagEnv_shapesMatch desc xs) hNodesV
  have hMem : desc.outputs[oi.val] ∈ desc.outputs.toList := Array.getElem_mem_toList oi.isLt
  have hOut := (hOuts desc.outputs[oi.val] hMem).2
  obtain ⟨t, ht⟩ := hmOut desc.outputs[oi.val].id desc.outputs[oi.val].dims hOut
  simp [MultiDagAneDesc.evalTensor, hEv, ht]

/-- Pure mathematical fp16 tensor evaluation of all outputs of a validated `MultiDagAneDesc`. -/
def MultiDagAneDesc.eval (desc : MultiDagAneDesc) (hv : desc.Valid) (xs : desc.Inputs)
    (oi : Fin desc.outputs.size) : Tensor UInt16 desc.outputs[oi].dims :=
  (desc.evalTensor xs oi).get (desc.evalTensor_isSome hv xs oi)

/-- Logical output descriptors of a `MultiDagAneProgram`. -/
def multiDagAneOuts (prog : AneProgram) (h : MultiDagAneProgram prog) : Array DagAneOutput :=
  (multiDagAneDesc prog h).outputs

/-- Input tensors (in graph-input order) for a `MultiDagAneProgram`. -/
def MultiDagAneInputs (prog : AneProgram) (h : MultiDagAneProgram prog) : Type :=
  (multiDagAneDesc prog h).Inputs

/-- Input surfaces (in HWX input-surface order) for a `MultiDagAneProgram`. -/
def multiDagAneInputSurfaces (prog : AneProgram) (h : MultiDagAneProgram prog)
    (xs : MultiDagAneInputs prog h) : Array (Machine.Surface UInt16) :=
  (multiDagAneDesc prog h).inputSurfaces xs

/-- Exact pure mathematical fp16 semantics of a `MultiDagAneProgram` at output `oi` and
    coordinate `(ch, r, col)`. -/
def multiDagAneSem (prog : AneProgram) (h : MultiDagAneProgram prog)
    (xs : MultiDagAneInputs prog h)
    (oi : Fin (multiDagAneOuts prog h).size)
    (ch : Fin (multiDagAneOuts prog h)[oi].dims.c)
    (r : Fin (multiDagAneOuts prog h)[oi].dims.h)
    (col : Fin (multiDagAneOuts prog h)[oi].dims.w) : UInt16 :=
  (multiDagAneDesc prog h).eval (multiDagAneDesc_valid prog h) xs oi ch r col

end Vane.Spec