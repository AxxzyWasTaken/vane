import Vane.Binary
import Vane.Float16
import Vane.TaskStream
import Vane.Hwx
import Vane.Register
import Vane.Verify

/-!
# Core machine model (spec-owned, frozen)

What a compiled program consisting of exactly one Planar Engine task computes: a one-source
task with op `abs` or `square`, a one-source chain (`inScale`, `bias`, `scale` constants), or a
two-source task with op `add`, `sub`, `mul`, `max` or `min` and per-axis broadcast. The task is
decoded from the HWX bytes with the same decoders and layouts `Vane.Verify` uses. Everything
outside this scope is rejected with `unsupported by the core machine model: ...`.

A surface holds one cell per fp16 element: cell `i` is the element at byte offset `2 * i`.
`none` means the cell holds no value (it was never written, or was not provided).
Tiling and strip parameters are ignored: they do not change the result, and their legality is
the verifier's concern.
-/

namespace Vane.Spec.Machine

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify

/-- The scalar operations the PE ops need. -/
class PeScalar (α : Type) where
  abs : α → α
  mul : α → α → α
  /-- Rounding applied when the PE writes a result (identity for exact arithmetic). -/
  roundOut : α → α
  add : α → α → α
  sub : α → α → α
  max : α → α → α
  min : α → α → α
  /-- The value of a chain constant, as a function of its binary32 register word. -/
  const : UInt32 → α
  /-- Rounding applied to the result of each chain step (identity for exact arithmetic). -/
  step : α → α

/-- fp16 bit patterns ↔ scalar, needed only to run on raw surface bytes. -/
class Fp16Codec (α : Type) where
  ofF16 : UInt16 → α
  toF16 : α → UInt16

/-- One cell per fp16 element; cell `i` is the element at byte offset `2 * i`. -/
abbrev Surface (α : Type) := Array (Option α)

def unsupported {β : Type} (what : String) : Except String β :=
  .error s!"unsupported by the core machine model: {what}"

/-- A strided DMA port: byte offset of `(ch, y, x)` is `base + ch * plane + y * row + 2 * x`. -/
structure Port where
  base : Nat
  row : Nat
  plane : Nat
  deriving Repr

def Port.offset (p : Port) (ch y x : Nat) : Nat :=
  p.base + ch * p.plane + y * p.row + 2 * x

/-- The coordinate `(ch, y, x)` inside `c × h × w` whose offset is byte `b`, if any.
    Unique when `row ≥ 2 * w` and `plane ≥ h * row`, which `run` checks. -/
def Port.coordOf (p : Port) (c h w b : Nat) : Option (Nat × Nat × Nat) :=
  if b < p.base then none else
    let j := b - p.base
    let ch := j / p.plane
    let y := j % p.plane / p.row
    let xb := j % p.plane % p.row
    if ch < c ∧ y < h ∧ xb % 2 = 0 ∧ xb / 2 < w then some (ch, y, xb / 2) else none

/-- Every one-source unary PE register the model knows. Any other register is unsupported. -/
def knownRegs : List Nat := [
  regWin, regHin, regCin, regWout, regHout, regCout, regBatchN, regTH,
  regPeCommon, regPeTile, regTargetCfg, regPeOp,
  regSrc1Cfg, regSrc2Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride,
  regSrc1RowBytesA, regSrc1RowBytesB,
  regResCfg, regResBase, regResChanStride, regResRowStride, regResRowBytesA, regResRowBytesB,
  regSrc1Dep, regSrc1DmaCfg, regSrc1BaseLo, regSrc1BaseHi,
  regSrc1DmaRowStride, regSrc1DmaPlaneStride, regSrc1Fmt,
  regResDep, regResBaseLo, regResBaseHi, regResDmaRowStride, regResDmaPlaneStride, regResFmt,
  regKernelStage, regOut0, regOut1, regOut2, regOut3, regOut4, regOut5]

/-- The modelled unary ops, decoded from `peOp` (`0x4500`). -/
inductive UnaryOp where
  | abs
  | square
  deriving Repr, DecidableEq

def UnaryOp.apply {α : Type} [PeScalar α] : UnaryOp → α → α
  | .abs, v => PeScalar.roundOut (PeScalar.abs v)
  | .square, v => PeScalar.roundOut (PeScalar.mul v v)

/-- The registers of a one-source chain task: the constants replace `peOp`. -/
def chainRegs : List Nat := regPeBias :: regPeScale :: regPeInScale :: knownRegs

/-- Every two-source PE register the model knows. -/
def binaryRegs : List Nat := knownRegs ++ [
  regPeBcast, regSrc2Base, regSrc2ChanStride, regSrc2RowStride, regSrc2RowBytesA, regSrc2RowBytesB,
  regSrc2Dep, regSrc2DmaCfg, regSrc2BaseLo, regSrc2BaseHi,
  regSrc2DmaRowStride, regSrc2DmaPlaneStride, regSrc2Fmt]

/-- The modelled two-source ops, decoded from `peOp` (`0x4500`). -/
inductive BinaryOp where
  | add | sub | mul | max | min
  deriving Repr, DecidableEq

def BinaryOp.ofWord? (v : UInt32) : Option BinaryOp :=
  if v == peOpAddValue then some .add
  else if v == peOpSubValue then some .sub
  else if v == peOpMulValue then some .mul
  else if v == peOpMaxValue then some .max
  else if v == peOpMinValue then some .min
  else none

/-- `a` is the element of hardware source 1, `b` of hardware source 2. -/
def BinaryOp.apply {α : Type} [PeScalar α] : BinaryOp → α → α → α
  | .add, a, b => PeScalar.roundOut (PeScalar.add a b)
  | .sub, a, b => PeScalar.roundOut (PeScalar.sub a b)
  | .mul, a, b => PeScalar.roundOut (PeScalar.mul a b)
  | .max, a, b => PeScalar.roundOut (PeScalar.max a b)
  | .min, a, b => PeScalar.roundOut (PeScalar.min a b)

/-- A one-source chain: `inScale`, then `bias`, then `scale`, each present step followed by the
    intermediate rounding; the result is rounded for writeback. -/
def chainApply {α : Type} [PeScalar α] (inScale bias scale : Option α) (v : α) : α :=
  let t := match inScale with | some k => PeScalar.step (PeScalar.mul v k) | none => v
  let t := match bias with | some k => PeScalar.step (PeScalar.add t k) | none => t
  let t := match scale with | some k => PeScalar.step (PeScalar.mul t k) | none => t
  PeScalar.roundOut t

/-- The fp16 word whose widening `f16ToF32Bits` a binary32 register word is, if it is one.
    Spec-owned inverse of `Vane.Float16.f16ToF32Bits` on its image: zeros, subnormals and normals
    map back exactly; a non-finite word maps to the fp16 word with the same sign and the top ten
    fraction bits (for a NaN that includes the quiet bit the widening always sets). -/
def f32ToF16 (w : UInt32) : UInt16 :=
  let sign : UInt16 := if w >>> 31 == 1 then 0x8000 else 0
  let e := ((w >>> 23) &&& 0xff).toNat
  let f := (w &&& 0x7fffff).toNat
  if e == 0xff then sign ||| (0x7c00 + (f >>> 13)).toUInt16
  else if e > 142 then sign ||| 0x7c00
  else if e ≥ 113 then sign ||| ((e - 112) * 1024 + (f >>> 13)).toUInt16
  else sign ||| ((0x800000 + f) >>> (126 - e)).toUInt16

/-- `true` iff `w` is in the image of `f16ToF32Bits`, the only words a chain constant register
    can hold in a compiled program. -/
def isWidenedF16 (w : UInt32) : Bool := f16ToF32Bits (f32ToF16 w) == w

def reg (ws : Array DecodedWrite) (addr : Nat) (name : String) : Except String UInt32 :=
  match ws.find? (·.byteAddr == addr) with
  | some w => .ok w.value
  | none => .error s!"missing register {name} ({toHex addr})"

/-- Resolve a DMA port's BAR-relative base and strides to the surface it targets. -/
def decodePort (info : HwxInfo) (ws : Array DecodedWrite) (lo hi rowA planeA : Nat)
    (dir : SurfaceDirection) (name : String) : Except String (ValidatedSurface × Port) := do
  let some wLo := ws.find? (·.byteAddr == lo) | .error s!"{name}: missing base low register"
  let some wHi := ws.find? (·.byteAddr == hi) | .error s!"{name}: missing base high register"
  let some slot := wLo.barSlot | .error s!"{name}: base register carries no BAR slot"
  if wHi.barSlot != some slot then .error s!"{name}: base low/high BAR slot mismatch"
  let s ← match ← resolveBarTarget info slot with
    | .surface s => pure s
    | .scratch _ => unsupported s!"{name} bound to DRAM scratch"
    | .kernel _ => unsupported s!"{name} bound to the kernel section"
    | .configZero => .error s!"{name}: BAR slot {slot} has zero base"
  if s.direction != dir then unsupported s!"{name} bound to a non-{dir.name} surface"
  let row := (← reg ws rowA s!"{name} row stride").toNat
  let plane := (← reg ws planeA s!"{name} plane stride").toNat
  pure (s, { base := (wHi.value.toNat <<< 32) ||| wLo.value.toNat, row := row, plane := plane })

/-- Bounds and layout checks for a `c × h × w` access through `p` into surface `s`
    (alignment as the reference model requires it; extent rounded up to a 64-byte DMA line). -/
def checkPort (s : ValidatedSurface) (p : Port) (c h w : Nat) (name : String) : Except String Unit := do
  if p.base % 64 != 0 || p.row % 64 != 0 || p.plane % 64 != 0 then
    .error s!"{name}: base or strides not 64-byte aligned"
  if p.row < 2 * w || p.plane < h * p.row then
    .error s!"{name}: strides overlap (row {p.row}, plane {p.plane}) for {c}x{h}x{w}"
  let ext := alignUp (2 * w + (h - 1) * p.row + (c - 1) * p.plane) 64
  if p.base + ext > min s.span.toNat s.sect.size.toNat then
    .error s!"{name}: out of bounds: [{p.base}, {p.base + ext}) exceeds surface '{s.shortName}'"

/-- `true` iff `f ch y x` holds for every coordinate of `c × h × w`. -/
def allCoords (c h w : Nat) (f : Nat → Nat → Nat → Bool) : Bool :=
  (List.range c).all fun ch => (List.range h).all fun y => (List.range w).all fun x => f ch y x

/-- A chain constant register: absent, or a widened fp16 word. -/
def chainConst {α : Type} [PeScalar α] (ws : Array DecodedWrite) (addr : Nat) (name : String) : Except String (Option α) :=
  match ws.find? (·.byteAddr == addr) with
  | none => pure none
  | some w =>
    if isWidenedF16 w.value then pure (some (PeScalar.const w.value))
    else unsupported s!"{name} word {toHex w.value.toNat} is not a widened fp16 constant"

/-- The common dimension block: `(C, H, W)`, equal on input and output, batch 1. -/
def decodeDims (ws : Array DecodedWrite) : Except String (Nat × Nat × Nat) := do
  let w := (← decodeFieldChecked (dim16Layout "Win") (← reg ws regWin "Win") "val").toNat
  let h := (← decodeFieldChecked (dim16Layout "Hin") (← reg ws regHin "Hin") "val").toNat
  let c := (← reg ws regCin "Cin").toNat
  let wo := (← decodeFieldChecked (dim16Layout "Wout") (← reg ws regWout "Wout") "val").toNat
  let ho := (← decodeFieldChecked (dim16Layout "Hout") (← reg ws regHout "Hout") "val").toNat
  let co := (← reg ws regCout "Cout").toNat
  if w == 0 || h == 0 || c == 0 then .error s!"empty PE dims {c}x{h}x{w}"
  if (wo, ho, co) != (w, h, c) then unsupported "output dims differ from input dims"
  if let some b := ws.find? (·.byteAddr == regBatchN) then
    if b.value != 1 then unsupported s!"batch N = {b.value}"
  pure (c, h, w)

/-- Source 1 and the result go through DMA at `P = 1` in the fp16 formats. -/
def checkIo (ws : Array DecodedWrite) : Except String Unit := do
  let srcCfg := portCfgMultiLayout "src1Cfg"
  let srcWord ← reg ws regSrc1Cfg "src1Cfg"
  if (← decodeFieldChecked srcCfg srcWord "mode") != portModeDma then unsupported "L2-resident source port"
  if (← decodeFieldChecked srcCfg srcWord "P") != 1 then unsupported "source port P != 1"
  let resWord ← reg ws regResCfg "resCfg"
  if (← decodeFieldChecked resCfgMultiLayout resWord "mode") != portModeDma then
    unsupported "L2-resident result port"
  if (← decodeFieldChecked resCfgMultiLayout resWord "P") != 1 then unsupported "result port P != 1"
  if (← reg ws regSrc1Fmt "src1Fmt") != srcFmtWordP1 then unsupported "source DMA format"
  if (← reg ws regResFmt "resFmt") != resFmtWordP1 then unsupported "result DMA format"

/-- A one-source task applying `f` to every element; `known` is its register set. -/
def runOneSrc {α : Type} (info : HwxInfo) (ws : Array DecodedWrite) (inputs : Array (Surface α))
    (known : List Nat) (f : α → α) : Except String (Array (Surface α)) := do
  if let some w := ws.find? (fun w => !known.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the one-source PE register set"
  let (c, h, w) ← decodeDims ws
  checkIo ws
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  let ins := info.surfaces.filter (·.direction == .input)
  let outs := info.surfaces.filter (·.direction == .output)
  if ins.size != 1 || outs.size != 1 then
    unsupported s!"{ins.size} input and {outs.size} output surfaces (exactly one each is modelled)"
  let (sIn, src) ← decodePort info ws regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride
    regSrc1DmaPlaneStride .input "source port"
  let (sOut, dst) ← decodePort info ws regResBaseLo regResBaseHi regResDmaRowStride
    regResDmaPlaneStride .output "result port"
  checkPort sIn src c h w "source port"
  checkPort sOut dst c h w "result port"
  let some inp := inputs[0]? | .error "no input surface given"
  if inputs.size != 1 then .error s!"{inputs.size} input surfaces given, the program has 1"
  if inp.size != sIn.span.toNat / 2 then
    .error s!"input surface has {inp.size} cells, surface '{sIn.shortName}' needs {sIn.span.toNat / 2}"
  let read (ch y x : Nat) : Option α := inp.getD (src.offset ch y x / 2) none
  if !allCoords c h w (fun ch y x => (read ch y x).isSome) then
    .error "input element read by the task holds no value"
  let out : Surface α := Array.ofFn (n := sOut.span.toNat / 2) fun i =>
    match dst.coordOf c h w (2 * i.val) with
    | some (ch, y, x) => (read ch y x).map f
    | none => none
  pure #[out]

/-- Shape of a two-source task's hardware source from the output shape and its three broadcast
    flags in `peBcast` (`pfx` is `"src1"` or `"src2"`): a flagged axis has size 1. -/
def srcDims (bcast : UInt32) (pfx : String) (c h w : Nat) : Except String (Nat × Nat × Nat) := do
  let fc ← decodeFieldChecked peBcastLayout bcast (pfx ++ "C")
  let fh ← decodeFieldChecked peBcastLayout bcast (pfx ++ "H")
  let fw ← decodeFieldChecked peBcastLayout bcast (pfx ++ "W")
  pure (if fc == 1 then 1 else c, if fh == 1 then 1 else h, if fw == 1 then 1 else w)

/-- Index read along an axis of size `n` for output index `i`: an axis of size 1 reads index 0. -/
def bcastIdx (n i : Nat) : Nat := if n == 1 then 0 else i

/-- The given input surface that holds surface `s` (inputs are in HWX input-surface order). -/
def inputFor {α : Type} (ins : Array ValidatedSurface) (inputs : Array (Surface α)) (s : ValidatedSurface) :
    Except String (Surface α) :=
  match (ins.zip inputs).find? (fun p => p.1.sect.addr == s.sect.addr) with
  | some p => pure p.2
  | none => .error s!"no input given for surface '{s.shortName}'"

/-- A two-source task: output `(ch, y, x)` is the op applied to the elements of hardware
    sources 1 and 2 at the broadcast index. -/
def runTwoSrc {α : Type} [PeScalar α] (info : HwxInfo) (ws : Array DecodedWrite) (inputs : Array (Surface α)) :
    Except String (Array (Surface α)) := do
  let op ← match ws.find? (·.byteAddr == regPeOp) with
    | none => .error "two-source PE task without a peOp register"
    | some w => match BinaryOp.ofWord? w.value with
      | some op => pure op
      | none => unsupported s!"two-source peOp {toHex w.value.toNat}"
  if let some w := ws.find? (fun w => !binaryRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the two-source PE register set"
  let (c, h, w) ← decodeDims ws
  let bcast ← reg ws regPeBcast "peBcast"
  let (c1, h1, w1) ← srcDims bcast "src1" c h w
  let (c2, h2, w2) ← srcDims bcast "src2" c h w
  checkIo ws
  if (← reg ws regSrc2Cfg "src2Cfg") != src2CfgEnabledValue then unsupported "second source port not DMA at P = 1"
  if (← reg ws regSrc2Fmt "src2Fmt") != srcFmtWordP1 then unsupported "second source DMA format"
  let ins := info.surfaces.filter (·.direction == .input)
  let outs := info.surfaces.filter (·.direction == .output)
  if ins.size != 2 || outs.size != 1 then
    unsupported s!"{ins.size} input and {outs.size} output surfaces (two inputs and one output are modelled)"
  let (s1, p1) ← decodePort info ws regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride
    regSrc1DmaPlaneStride .input "source 1 port"
  let (s2, p2) ← decodePort info ws regSrc2BaseLo regSrc2BaseHi regSrc2DmaRowStride
    regSrc2DmaPlaneStride .input "source 2 port"
  let (sOut, dst) ← decodePort info ws regResBaseLo regResBaseHi regResDmaRowStride
    regResDmaPlaneStride .output "result port"
  checkPort s1 p1 c1 h1 w1 "source 1 port"
  checkPort s2 p2 c2 h2 w2 "source 2 port"
  checkPort sOut dst c h w "result port"
  if inputs.size != 2 then .error s!"{inputs.size} input surfaces given, the program has 2"
  if !(ins.zip inputs).all (fun p => p.2.size == p.1.span.toNat / 2) then
    .error "an input surface does not have the cell count of its HWX surface"
  let inp1 ← inputFor ins inputs s1
  let inp2 ← inputFor ins inputs s2
  let read1 (ch y x : Nat) := inp1.getD (p1.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none
  let read2 (ch y x : Nat) := inp2.getD (p2.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none
  if !allCoords c h w (fun ch y x => (read1 ch y x).isSome && (read2 ch y x).isSome) then
    .error "input element read by the task holds no value"
  let out : Surface α := Array.ofFn (n := sOut.span.toNat / 2) fun i =>
    match dst.coordOf c h w (2 * i.val) with
    | some (ch, y, x) => (read1 ch y x).bind fun a => (read2 ch y x).map fun b => op.apply a b
    | none => none
  pure #[out]

/-- Run a program on input surfaces (in HWX input-surface order), returning the output surfaces.
    The task stream is decoded from `hwx` itself; `info` is its validated container summary. -/
def run {α : Type} [PeScalar α] (hwx : ByteArray) (info : HwxInfo) (inputs : Array (Surface α)) :
    Except String (Array (Surface α)) := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  let some task := tasks[0]? | .error "program has no task"
  if tasks.size != 1 then unsupported s!"{tasks.size} tasks (only a single task is modelled)"
  let ws := task.writes
  if !(ws.map (·.byteAddr)).toList.Nodup then .error "duplicate register write"
  if classifyTask task != .peOp then unsupported "task is not a PE elementwise task"
  let mode ← decodeFieldChecked peCommonLayout (← reg ws regPeCommon "peCommon") "mode"
  if mode == peCommonTwoSrcValue then runTwoSrc info ws inputs
  else if mode != peCommonOneSrcValue then unsupported s!"PE mode {toHex mode.toNat}"
  else match ws.find? (·.byteAddr == regPeOp) with
    | none =>
      let inScale ← chainConst ws regPeInScale "peInScale"
      let bias ← chainConst ws regPeBias "peBias"
      let scale ← chainConst ws regPeScale "peScale"
      if inScale.isNone && bias.isNone && scale.isNone then .error "PE chain task without a constant"
      runOneSrc info ws inputs chainRegs (chainApply inScale bias scale)
    | some w =>
      if w.value == peOpAbsValue then runOneSrc info ws inputs knownRegs UnaryOp.abs.apply
      else if w.value == peOpSquareValue then runOneSrc info ws inputs knownRegs UnaryOp.square.apply
      else unsupported s!"peOp {toHex w.value.toNat}"

/-! ## Executable fp16 instance (PE datapath arithmetic as measured on H16 and H17) -/

/-- Exact dyadic value `(-1)^neg * mag * 2^exp`. -/
structure F16Exact where
  neg : Bool
  mag : Nat
  exp : Int
  deriving Repr, DecidableEq

/-- How the PE datapath reads an fp16 word: exponents 0..30 as IEEE binary16; exponent-31
    patterns (IEEE inf/NaN) as the finite extended binade `±(1 + frac/1024) * 2^16`. -/
def F16Exact.ofBits (h : UInt16) : F16Exact :=
  let e := ((h >>> 10) &&& 0x1f).toNat
  let f := (h &&& 0x3ff).toNat
  if e == 0 then ⟨h >>> 15 == 1, f, -24⟩ else ⟨h >>> 15 == 1, 1024 + f, (e : Int) - 25⟩

/-- `m * 2^k` rounded to the nearest integer, ties away from zero. -/
def scaleRna (m : Nat) (k : Int) : Nat :=
  if k ≥ 0 then m * 2 ^ k.toNat else (m + 2 ^ (-k).toNat / 2) / 2 ^ (-k).toNat

/-- PE result rounding to an fp16 word: 11-bit significand, ties away from zero, at the value's
    own exponent; overflow to ±inf at `|y| ≥ 65520`; a subnormal result is that 11-bit value
    rounded again onto the `2^-24` grid (ties away); `-0` becomes `+0`. -/
def F16Exact.round16 (v : F16Exact) : UInt16 :=
  if v.mag == 0 then 0 else
    let sign := if v.neg then 0x8000 else 0
    let l := Nat.log2 v.mag
    let e : Int := l + v.exp
    let n1 := scaleRna v.mag (10 - (l : Int))
    let (n, e) := if n1 == 2048 then (1024, e + 1) else (n1, e)
    if e ≥ 16 then (sign + 0x7c00).toUInt16
    else if e ≥ -14 then (sign + (e + 15).toNat * 1024 + (n - 1024)).toUInt16
    else
      let n2 := scaleRna n (e + 14)
      if n2 == 0 then 0 else (sign + n2).toUInt16

/-- The signed significand of `v` at exponent `e` (exact for `e ≤ v.exp`). -/
def F16Exact.sigAt (v : F16Exact) (e : Int) : Int :=
  let m : Int := v.mag * 2 ^ (v.exp - e).toNat
  if v.neg then -m else m

/-- Exact sum. -/
def F16Exact.add (a b : F16Exact) : F16Exact :=
  let e := min a.exp b.exp
  let s := a.sigAt e + b.sigAt e
  ⟨decide (s < 0), s.natAbs, e⟩

/-- `a ≤ b` as values (`-0` and `+0` are equal). -/
def F16Exact.le (a b : F16Exact) : Bool :=
  let e := min a.exp b.exp
  decide (a.sigAt e ≤ b.sigAt e)

/-- The largest magnitude the PE datapath holds inside a chain, `2^128`. It stands for a bound
    that is not observable: with fp16 inputs and widened fp16 constants every bound from `2^64`
    up gives the same outputs (device probe of 2026-11-29, H16 and H17). -/
def F16Exact.top : F16Exact := ⟨false, 1, 128⟩

/-- PE chain intermediate rounding: 11-bit significand at the value's own exponent, ties away
    from zero, with no lower exponent bound, then clamped to `[-top, top]`. With finite constants
    no step reaches `top` (device probe of 2026-11-29, H16 and H17). -/
def F16Exact.round11 (v : F16Exact) : F16Exact :=
  if v.mag == 0 then v else
    let l := Nat.log2 v.mag
    let r : F16Exact := ⟨v.neg, scaleRna v.mag (10 - (l : Int)), v.exp + l - 10⟩
    if F16Exact.top.le { r with neg := false } then { F16Exact.top with neg := v.neg } else r

/-- Value of a chain constant whose register word is non-finite (the widening of the fp16
    infinity or NaN pattern `h`): `+top` or `-top` by the sign bit; every NaN pattern behaves as
    the infinity of its sign (device probe of 2026-11-29, H16 and H17). -/
def F16Exact.nonFiniteConst (h : UInt16) : F16Exact := { F16Exact.top with neg := h >>> 15 == 1 }

/-- Value of a chain constant register word: the exact value of the fp16 word it widens, or
    `±top` for a non-finite word. -/
def F16Exact.ofReg (w : UInt32) : F16Exact :=
  let h := f32ToF16 w
  if (h &&& 0x7c00) == 0x7c00 then F16Exact.nonFiniteConst h else F16Exact.ofBits h

instance : PeScalar F16Exact where
  abs v := { v with neg := false }
  mul a b := ⟨a.neg != b.neg, a.mag * b.mag, a.exp + b.exp⟩
  roundOut v := F16Exact.ofBits (F16Exact.round16 v)
  add := F16Exact.add
  sub a b := F16Exact.add a { b with neg := !b.neg }
  max a b := if b.le a then a else b
  min a b := if a.le b then a else b
  const := F16Exact.ofReg
  step := F16Exact.round11

instance : Fp16Codec F16Exact where
  ofF16 := F16Exact.ofBits
  toF16 := F16Exact.round16

/-- Raw little-endian fp16 surface bytes (the `vane-runner` file format) to a surface. -/
def surfaceOfBytes {α : Type} [Fp16Codec α] (bs : ByteArray) : Except String (Surface α) :=
  if bs.size % 2 != 0 then .error s!"surface byte length {bs.size} is odd" else
    .ok (Array.ofFn (n := bs.size / 2) fun i =>
      some (Fp16Codec.ofF16 ((bs.get! (2 * i.val)).toUInt16 ||| ((bs.get! (2 * i.val + 1)).toUInt16 <<< 8))))

/-- A surface to raw little-endian fp16 bytes; a cell with no value is written as `0x0000`. -/
def bytesOfSurface {α : Type} [Fp16Codec α] (s : Surface α) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := 2 * s.size) fun j =>
    let word : UInt16 := match s.getD (j.val / 2) none with | some v => Fp16Codec.toF16 v | none => 0
    if j.val % 2 == 0 then word.toUInt8 else (word >>> 8).toUInt8)

/-! ## Standalone Neural Engine (NE) activation semantics (as measured on H16 and H17) -/

/-- NE fp16 normalization: maps `-0.0` (`0x8000`) to `+0.0` (`0x0000`), maps every exponent-31
    pattern (Inf and all NaNs) to signed infinity `u &&& 0xfc00`, and preserves all normals and
    subnormals unchanged. -/
def neNorm (u : UInt16) : UInt16 :=
  if u == 0x8000 then 0x0000
  else if (u &&& 0x7c00) == 0x7c00 then u &&& 0xfc00
  else u

/-- Sign-magnitude integer ordering on fp16 bit patterns, strictly injective on `neNorm` outputs:
    `-Inf = -31744`, `-minSubnormal = -1`, `+0.0 = 0`, `+minSubnormal = +1`, `+Inf = +31744`. -/
def f16Ord (u : UInt16) : Int :=
  let mag : Int := (u &&& 0x7fff).toNat
  if (u &&& 0x8000) != 0 then -mag else mag

/-- Standalone NE `relu` activation: normalize `u`, then zero out negative values. -/
def neRelu (u : UInt16) : UInt16 :=
  let x := neNorm u
  if (x &&& 0x8000) != 0 then 0x0000 else x

/-- Exact piecewise-linear 128-byte NE LUT (`k = 0x40`, `mode ∈ {0x0001, 0x0021}`,
    `li = ri = 0`, `ls ∈ {0, +1, -1}`, `rs ∈ {0, +1}`, constant sample table `y[0..32] = f0`). -/
structure PwlLut where
  lo : UInt16
  hi : UInt16
  outLo : UInt16
  outHi : UInt16
  f0 : UInt16
  ls : UInt16
  rs : UInt16
  mode : UInt16
  deriving Repr, DecidableEq

/-- Bit-exact evaluation of an exact PWL NE LUT on an fp16 input word. -/
def PwlLut.eval (t : PwlLut) (u : UInt16) : UInt16 :=
  let x0 := neNorm u
  let x := if t.mode == 0x0021 then x0 &&& 0x7fff else x0
  if f16Ord x ≤ f16Ord t.lo then t.outLo
  else if f16Ord x ≥ f16Ord t.hi then t.outHi
  else if x == 0x0000 then t.f0
  else
    let slope := if (x &&& 0x8000) != 0 then t.ls else t.rs
    if slope == 0x0000 then 0x0000
    else if slope == 0x3c00 then x
    else x ^^^ 0x8000

/-- Decode and validate a 128-byte exact PWL LUT from `__KERN_0` at `lutOff`. -/
def decodePwlLut (kBytes : ByteArray) (lutOff : Nat) : Except String PwlLut := do
  if lutOff + 128 > kBytes.size then
    .error s!"LUT: range [{lutOff}, {lutOff + 128}) exceeds __KERN_0 size {kBytes.size}"
  let rd (i : Nat) : Except String UInt16 := readU16LE kBytes (lutOff + 2 * i)
  let lo ← rd 0
  let hi ← rd 1
  let outLo ← rd 2
  let outHi ← rd 3
  let f0 ← rd 4
  let ls ← rd 37
  let li ← rd 38
  let rs ← rd 39
  let ri ← rd 40
  let k ← rd 41
  let mode ← rd 42
  if k != 0x0040 then
    unsupported s!"LUT scale k = {toHex k.toNat} (only exact PWL k = 0x40 is modelled)"
  if mode != 0x0001 && mode != 0x0021 then
    unsupported s!"LUT mode = {toHex mode.toNat} (only exact PWL modes 0x0001 and 0x0021 are modelled)"
  if li != 0 || ri != 0 then
    unsupported s!"LUT intercepts li = {toHex li.toNat}, ri = {toHex ri.toNat} (only zero intercepts are modelled)"
  if ls != 0x0000 && ls != 0x3c00 && ls != 0xbc00 then
    unsupported s!"LUT left slope ls = {toHex ls.toNat} (only 0, +1, -1 are modelled)"
  if rs != 0x0000 && rs != 0x3c00 then
    unsupported s!"LUT right slope rs = {toHex rs.toNat} (only 0, +1 are modelled)"
  for i in [5 : 37] do
    let y ← rd i
    if y != f0 then
      unsupported s!"LUT sample word {i} ({toHex y.toNat}) differs from f0 ({toHex f0.toNat})"
  for i in [43 : 64] do
    let r ← rd i
    if r != 0 then
      .error s!"LUT reserved word {i} is non-zero ({toHex r.toNat})"
  if neNorm lo != lo || neNorm hi != hi || neNorm outLo != outLo || neNorm outHi != outHi ||
      neNorm f0 != f0 then
    unsupported "LUT boundary/output words must be normalized fp16 values"
  if f16Ord lo > f16Ord hi then
    .error s!"LUT lo ({toHex lo.toNat}) > hi ({toHex hi.toNat})"
  if lo == hi && outLo != outHi then
    .error s!"LUT lo == hi ({toHex lo.toNat}) with outLo ({toHex outLo.toNat}) != outHi ({toHex outHi.toNat})"
  pure { lo := lo, hi := hi, outLo := outLo, outHi := outHi, f0 := f0, ls := ls, rs := rs, mode := mode }

/-- Every register a single-task non-LUT standalone NE activation task may write. -/
def neActRegs : List Nat := [
  regWin, regHin, regCin, regWout, regHout, regCout, regBatchN, regDwGroups, regTH,
  regNeCommon, regNeTile, regTargetCfg,
  regSrc1Cfg, regSrc2Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride,
  regSrc1RowBytesA, regSrc1RowBytesB,
  regResCfg, regResBase, regResChanStride, regResRowStride, regResRowBytesA, regResRowBytesB,
  regSrc1Dep, regSrc1DmaCfg, regSrc1BaseLo, regSrc1BaseHi,
  regSrc1DmaRowStride, regSrc1DmaPlaneStride, regSrc1Fmt,
  regResDep, regResBaseLo, regResBaseHi, regResDmaRowStride, regResDmaPlaneStride, regResFmt,
  regNeOp, regNeScale, regKernelStage, regOut0, regOut1, regOut2, regOut3, regOut4, regOut5]

/-- Every register a single-task LUT standalone NE activation task may write. -/
def neActLutRegs : List Nat :=
  neActRegs ++ [regNeCfg, regLutCfg, regLutSize, regLutBaseLo, regLutBaseHi]

/-- Decode and validate the 128-byte `__KERN_0` LUT descriptor and table for a standalone NE
    activation task. -/
def decodeLutTable (hwx : ByteArray) (info : HwxInfo) (ws : Array DecodedWrite) :
    Except String PwlLut := do
  if (← reg ws regNeCfg "neCfg") != neActCfgValue then
    unsupported "NE LUT neCfg mismatch"
  let lutCfg ← reg ws regLutCfg "lutCfg"
  if (← decodeFieldChecked chunkSlotLayout lutCfg "enable") != 1 ||
     (← decodeFieldChecked chunkSlotLayout lutCfg "on20") != 1 ||
     (← decodeFieldChecked chunkSlotLayout lutCfg "task") != 0 then
    unsupported "unsupported NE LUT lutCfg"
  if (← reg ws regLutSize "lutSize") != 128 then
    unsupported "NE LUT size != 128"
  let some wLo := ws.find? (·.byteAddr == regLutBaseLo) | .error "LUT: missing lutBaseLo register"
  let some wHi := ws.find? (·.byteAddr == regLutBaseHi) | .error "LUT: missing lutBaseHi register"
  let some slot := wLo.barSlot | .error "LUT: lutBaseLo carries no BAR slot"
  if wHi.barSlot != some slot then .error "LUT: lutBaseLo/Hi BAR slot mismatch"
  let kSec ← match ← resolveBarTarget info slot with
    | .kernel k => pure k
    | _ => unsupported "LUT BAR slot does not target __KERN_0"
  if !info.relocPatchOffsets.contains wLo.payloadOffset.toUInt32 then
    .error "LUT: missing Mach-O relocation for lutBaseLo"
  let lutOff := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
  if lutOff % 64 != 0 then .error s!"LUT: offset {lutOff} is not 64-byte aligned"
  if lutOff + 128 > kSec.size.toNat then
    .error s!"LUT: range [{lutOff}, {lutOff + 128}) exceeds __KERN_0 size {kSec.size}"
  let kBytes ← readSlice hwx kSec.offset.toNat kSec.size.toNat
  decodePwlLut kBytes lutOff

/-- Run a standalone single-task NE activation program on raw fp16 word surfaces. -/
def runNeAct (hwx : ByteArray) (info : HwxInfo) (inputs : Array (Surface UInt16)) :
    Except String (Array (Surface UInt16)) := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  let some task := tasks[0]? | .error "program has no task"
  if tasks.size != 1 then unsupported s!"{tasks.size} tasks (only a single task is modelled)"
  let ws := task.writes
  if !(ws.map (·.byteAddr)).toList.Nodup then .error "duplicate register write"
  if classifyTask task != .neAct then unsupported "task is not a standalone NE activation task"
  if (← decodeFieldChecked dwGroupsLayout (← reg ws regDwGroups "dwGroups") "perGroupIn") != 1 then
    unsupported "NE activation dwGroups perGroupIn != 1"
  let neCom ← reg ws regNeCommon "neCommon"
  if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
     (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
    unsupported "NE activation neCommon kind != 0 or wide3x3 != 0"
  if (← decodeFieldChecked neTileLayout (← reg ws regNeTile "neTile") "ocg") != 0 then
    unsupported "NE activation neTile ocg != 0"
  let neOp ← reg ws regNeOp "neOp"
  if (← decodeFieldChecked neActOpLayout neOp "noShift") != 1 then
    unsupported "NE activation with input shift enabled"
  let relu ← decodeFieldChecked neActOpLayout neOp "relu"
  let lut ← decodeFieldChecked neActOpLayout neOp "lut"
  if relu == 1 && lut == 1 then
    unsupported "NE activation with both relu and lut enabled"
  if (← decodeFieldChecked neScaleLayout (← reg ws regNeScale "neScale") "val") != fp16OneBits then
    unsupported "NE activation pre-LUT scale != 1.0"
  if lut == 0 && relu == 0 then
    runOneSrc info ws inputs neActRegs neNorm
  else if lut == 0 && relu == 1 then
    runOneSrc info ws inputs neActRegs neRelu
  else if lut == 1 && relu == 0 then
    let pwl ← decodeLutTable hwx info ws
    runOneSrc info ws inputs neActLutRegs pwl.eval
  else
    unsupported "NE activation neOp mode"

instance : Fp16Codec UInt16 where
  ofF16 := id
  toF16 := id

/-- Validate an HWX and run it with the fp16 instance on raw surface bytes, dispatching across
    single-task PE elementwise (`run`) and standalone NE activation (`runNeAct`) tasks. -/
def runBytes (hwx : ByteArray) (inputs : Array ByteArray) : Except String (Array ByteArray) := do
  let info ← validateHwx hwx
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  let some task := tasks[0]? | .error "program has no task"
  if tasks.size != 1 then unsupported s!"{tasks.size} tasks (only a single task is modelled)"
  match classifyTask task with
  | .peOp =>
    let ins ← inputs.mapM (surfaceOfBytes (α := F16Exact))
    let outs ← run hwx info ins
    pure (outs.map bytesOfSurface)
  | .neAct =>
    let ins ← inputs.mapM (surfaceOfBytes (α := UInt16))
    let outs ← runNeAct hwx info ins
    pure (outs.map bytesOfSurface)
  | _ => unsupported "task is neither a PE elementwise task nor a standalone NE activation task"

end Vane.Spec.Machine
