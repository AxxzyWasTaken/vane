import Vane.Binary
import Vane.TaskStream
import Vane.Hwx
import Vane.Register
import Vane.Verify

/-!
# Core machine model (spec-owned, frozen)

What a compiled program consisting of exactly one one-source Planar Engine task with op `abs`
or `square` computes. The task is decoded from the HWX bytes with the same decoders and layouts
`Vane.Verify` uses. Everything outside this scope is rejected with
`unsupported by the core machine model: ...`.

A surface holds one cell per fp16 element: cell `i` is the element at byte offset `2 * i`.
`none` means the cell holds no value (it was never written, or was not provided).
Tiling and strip parameters are ignored: they do not change the result, and their legality is
the verifier's concern.
-/

namespace Vane.Spec.Machine

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify

/-- The scalar operations the PE unary ops need. -/
class PeScalar (α : Type) where
  abs : α → α
  mul : α → α → α
  /-- Rounding applied when the PE writes a result (identity for exact arithmetic). -/
  roundOut : α → α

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
  if mode == peCommonTwoSrcValue then unsupported "two-source PE task"
  if mode != peCommonOneSrcValue then unsupported s!"PE mode {toHex mode.toNat}"
  let op ← match ws.find? (·.byteAddr == regPeOp) with
    | none => unsupported "PE chain op (no peOp register)"
    | some w =>
      if w.value == peOpAbsValue then pure UnaryOp.abs
      else if w.value == peOpSquareValue then pure UnaryOp.square
      else unsupported s!"peOp {toHex w.value.toNat}"
  if let some w := ws.find? (fun w => !knownRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the one-source unary PE register set"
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
  let srcCfg := portCfgMultiLayout "src1Cfg"
  let srcWord ← reg ws regSrc1Cfg "src1Cfg"
  if (← decodeFieldChecked srcCfg srcWord "mode") != portModeDma then unsupported "L2-resident source port"
  if (← decodeFieldChecked srcCfg srcWord "P") != 1 then unsupported "source port P != 1"
  let resWord ← reg ws regResCfg "resCfg"
  if (← decodeFieldChecked resCfgMultiLayout resWord "mode") != portModeDma then
    unsupported "L2-resident result port"
  if (← decodeFieldChecked resCfgMultiLayout resWord "P") != 1 then unsupported "result port P != 1"
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  if (← reg ws regSrc1Fmt "src1Fmt") != srcFmtWordP1 then unsupported "source DMA format"
  if (← reg ws regResFmt "resFmt") != resFmtWordP1 then unsupported "result DMA format"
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
    | some (ch, y, x) => (read ch y x).map op.apply
    | none => none
  pure #[out]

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

instance : PeScalar F16Exact where
  abs v := { v with neg := false }
  mul a b := ⟨a.neg != b.neg, a.mag * b.mag, a.exp + b.exp⟩
  roundOut v := F16Exact.ofBits (F16Exact.round16 v)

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

/-- Validate an HWX and run it with the fp16 instance on raw surface bytes. -/
def runBytes (hwx : ByteArray) (inputs : Array ByteArray) : Except String (Array ByteArray) := do
  let info ← validateHwx hwx
  let ins ← inputs.mapM (surfaceOfBytes (α := F16Exact))
  let outs ← run hwx info ins
  pure (outs.map bytesOfSurface)

end Vane.Spec.Machine
