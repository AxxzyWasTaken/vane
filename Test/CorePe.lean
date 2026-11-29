import Test.Harness
import Vane.Spec.FrozenPe

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Program
open Vane.Verify
open Vane.Pe

-- ===========================================================================
-- Core v0.1 Tests: chain and binary in the machine model, fp16 instance, `PeSupported`
-- ===========================================================================

namespace CorePeTests

open Vane.Spec.Machine (F16Exact PeScalar Fp16Codec BinaryOp chainApply f32ToF16 isWidenedF16)

/-! ## Independent Float reference (PE datapath as measured on H16 and H17) -/

/-- How the PE datapath reads an fp16 word: exponent 31 is the finite binade `2^16`. -/
private def refVal (w : UInt16) : Float :=
  if (w &&& 0x7c00) == 0x7c00 then
    let mag := (1.0 + (w &&& 0x3ff).toNat.toFloat / 1024.0) * 65536.0
    if (w &&& 0x8000) != 0 then -mag else mag
  else f16ToFloat w

/-- `2^128`, the bound every chain step clamps to. -/
private def refTop : Float := Vane.Float16.ldexp 1.0 128

/-- 11-bit significand at the value's own exponent, ties away, no lower exponent bound, clamped
    to `[-2^128, 2^128]`. -/
private def refRound11 (y : Float) : Float :=
  if y == 0.0 then 0.0 else
    let (m, e) := frexpPos (Float.abs y)
    let q := Vane.Float16.ldexp (Float.floor (m * 2048.0 + 0.5)) (e - 11)
    let q := if q > refTop then refTop else q
    if y < 0.0 then -q else q

/-- Writeback: 11 bits, then the fp16 grid (ties away), overflow to infinity, `-0` to `+0`. -/
private def refOut (y : Float) : UInt16 :=
  let h := floatToF16Rounded (refRound11 y) true
  if h == 0x8000 then 0 else h

/-- Value of a chain constant: of the fp16 word when finite, else `±2^128` by the sign bit. -/
private def refConst (c : UInt16) : Float :=
  if (c &&& 0x7c00) == 0x7c00 then (if (c &&& 0x8000) != 0 then -refTop else refTop) else refVal c

private def refChain (inScale bias scale : Option UInt16) (w : UInt16) : UInt16 :=
  let t := refVal w
  let t := match inScale with | some c => refRound11 (t * refConst c) | none => t
  let t := match bias with | some c => refRound11 (t + refConst c) | none => t
  let t := match scale with | some c => refRound11 (t * refConst c) | none => t
  refOut t

/-- `x op z` on words, or `z op x` when `rev`. -/
private def refBinary (op : PeBinOp) (rev : Bool) (x z : UInt16) : UInt16 :=
  let a := if rev then refVal z else refVal x
  let b := if rev then refVal x else refVal z
  refOut (match op with
    | .add => a + b
    | .sub => a - b
    | .mul => a * b
    | .max => if a >= b then a else b
    | .min => if a <= b then a else b)

/-! ## The fp16 instance on words -/

private def simChain (inScale bias scale : Option UInt16) (w : UInt16) : UInt16 :=
  let k (c : UInt16) : F16Exact := PeScalar.const (f16ToF32Bits c)
  Fp16Codec.toF16 (chainApply (inScale.map k) (bias.map k) (scale.map k) (Fp16Codec.ofF16 w : F16Exact))

private def machineOp : PeBinOp → BinaryOp
  | .add => .add | .sub => .sub | .mul => .mul | .max => .max | .min => .min

private def simBinary (op : PeBinOp) (rev : Bool) (x z : UInt16) : UInt16 :=
  let a : F16Exact := Fp16Codec.ofF16 (if rev then z else x)
  let b : F16Exact := Fp16Codec.ofF16 (if rev then x else z)
  Fp16Codec.toF16 ((machineOp op).apply a b)

private def edgeWords : Array UInt16 := #[
  0x0000, 0x0001, 0x0002, 0x03ff, 0x0400, 0x0401, 0x07ff, 0x1784, 0x3555, 0x3800, 0x3bff, 0x3c00,
  0x3c01, 0x3e00, 0x4000, 0x4248, 0x5640, 0x7800, 0x7bfe, 0x7bff, 0x7c00, 0x7c01, 0x7dff, 0x7e00,
  0x7e01, 0x7fff, 0x8000, 0x8001, 0x83ff, 0x8400, 0xb800, 0xbc00, 0xbc01, 0xc000, 0xd640, 0xfbff,
  0xfc00, 0xfc01, 0xfe00, 0xffff]

private def rndWord (i : Nat) : UInt16 := ((i * 2654435761 + 12345) / 65536 % 65536).toUInt16

/-- Deterministic pseudo-random fp16 words; every 5th element is an edge word. -/
private def inputWord (seed i : Nat) : UInt16 :=
  if i % 5 == 3 then edgeWords[(i / 5 + seed) % edgeWords.size]! else rndWord (i + 7919 * seed)

/-- Chain constants: one, minus one, zeros, tiny, small, ordinary, large, non-finite. -/
private def chainConsts : Array UInt16 := #[
  0x3c00, 0xbc00, 0x0000, 0x8000, 0x0001, 0x8003, 0x0400, 0x1784, 0x3555, 0xc248, 0x5640,
  0x7bff, 0xfbff, 0x7c00, 0xfc00, 0x7c01, 0x7e01, 0xfe00, 0x7fff]

/-- Every subset of the three steps, the constants drawn from `chainConsts` by `i`. -/
private def chainOps (i : Nat) : List (Option UInt16 × Option UInt16 × Option UInt16) :=
  let c (j : Nat) := chainConsts[(i + j) % chainConsts.size]!
  (List.range 8).map fun m =>
    (if m % 2 == 1 then some (c 0) else none, if m / 2 % 2 == 1 then some (c (3 * i + 1)) else none,
     if m / 4 == 1 then some (c (5 * i + 2)) else none)

private def allBinOps : List PeBinOp := [.add, .sub, .mul, .max, .min]

/-! ## Programs -/

private def surfaceBytes (d : TensorDims) (seed : Nat) : ByteArray := Id.run do
  let row := alignUp (2 * d.w) 64
  let mut bs := zeroBytes (d.c * d.h * row)
  for ch in [:d.c] do
    for y in [:d.h] do
      for x in [:d.w] do
        let off := ch * d.h * row + y * row + 2 * x
        let wd := inputWord seed ((ch * d.h + y) * d.w + x)
        bs := bs.set! off wd.toUInt8
        bs := bs.set! (off + 1) (wd >>> 8).toUInt8
  return bs

private def wordAt (d : TensorDims) (seed ch y x : Nat) : UInt16 :=
  inputWord seed (((if d.c == 1 then 0 else ch) * d.h + (if d.h == 1 then 0 else y)) * d.w +
    (if d.w == 1 then 0 else x))

/-- Compare every byte of the output surface (row padding must be zero) with `expect`. -/
private def checkOutput (what : String) (o : TensorDims) (out : ByteArray)
    (expect : Nat → Nat → Nat → UInt16) : Except String Unit := do
  let row := alignUp (2 * o.w) 64
  if out.size != o.c * o.h * row then throw s!"{what}: output {out.size}B, expected {o.c * o.h * row}B"
  for ch in [:o.c] do
    for y in [:o.h] do
      for x in [:row / 2] do
        let off := ch * o.h * row + y * row + 2 * x
        let got := (out.get! off).toUInt16 ||| ((out.get! (off + 1)).toUInt16 <<< 8)
        let exp := if x < o.w then expect ch y x else 0
        if got != exp then
          throw s!"{what}: ({ch},{y},{x}) got {toHex got.toNat}, expected {toHex exp.toNat}"

private def checkChainProgram (tgt : Target) (ins bias scale : Option UInt16) (d : TensorDims)
    (ov : Option PeTiling := none) : Except String Unit := do
  let c ← compilePe tgt (.chain ins bias scale) d ov
  let outs ← Vane.Spec.Machine.runBytes c.hwx #[surfaceBytes d 1]
  let #[out] := outs | throw s!"expected one output surface, got {outs.size}"
  checkOutput s!"{tgt.name} chain {repr ins} {repr bias} {repr scale} {repr d}" d out
    (fun ch y x => refChain ins bias scale (wordAt d 1 ch y x))

private def checkBinaryProgram (tgt : Target) (op : PeBinOp) (xd zd : TensorDims) (rev : Bool)
    (ov : Option PeTiling := none) : Except String Unit := do
  let c ← compilePe tgt (.binary op xd zd rev) xd ov
  let outs ← Vane.Spec.Machine.runBytes c.hwx #[surfaceBytes xd 1, surfaceBytes zd 2]
  let #[out] := outs | throw s!"expected one output surface, got {outs.size}"
  checkOutput s!"{tgt.name} {op.name} x={repr xd} z={repr zd} rev={rev}" (Vane.Spec.bcastDims xd zd) out
    (fun ch y x => refBinary op rev (wordAt xd 1 ch y x) (wordAt zd 2 ch y x))

/-- The 27 broadcast patterns of an output shape: per axis both equal, `x` is 1, or `z` is 1. -/
private def bcastPatterns (o : TensorDims) : List (TensorDims × TensorDims) :=
  (List.range 27).map fun p =>
    let ax (n m : Nat) : Nat × Nat := match m % 3 with | 0 => (n, n) | 1 => (1, n) | _ => (n, 1)
    let (xc, zc) := ax o.c p
    let (xh, zh) := ax o.h (p / 3)
    let (xw, zw) := ax o.w (p / 9)
    (⟨xc, xh, xw⟩, ⟨zc, zh, zw⟩)

/-- Check the `S_pe` conclusion on one compiled program for a given scalar instance, and that
    `peSem` gives a value at every output index. -/
private def checkS {α : Type} [PeScalar α] [DecidableEq α] (tgt : Target) (op : PeOp) (d : TensorDims)
    (ov : Option PeTiling) (xs : Vane.Spec.PeInputs α op d) : Except String Unit := do
  let c ← compilePe tgt op d ov
  let outs ← Vane.Spec.Machine.run c.hwx c.info (Vane.Spec.peInputSurfaces op d xs)
  let #[y] := outs | throw s!"expected one output surface, got {outs.size}"
  let o := Vane.Spec.peOutDims op d
  if o != c.outDims then throw s!"peOutDims {repr o} != compiled out dims {repr c.outDims}"
  for ch in List.finRange o.c do
    for r in List.finRange o.h do
      for col in List.finRange o.w do
        let want := Vane.Spec.peSem op d xs ch r col
        if want.isNone then throw s!"peSem has no value at ({ch},{r},{col}) for {tgt.name} {repr op}"
        if Vane.Spec.elem o y ch r col != want then
          throw s!"S_pe fails at ({ch},{r},{col}) for {tgt.name} {repr op} {repr d}"

private def f16Tensor (d : TensorDims) (seed : Nat) : Vane.Spec.Tensor F16Exact d :=
  fun ch y x => F16Exact.ofBits (inputWord seed ((ch.val * d.h + y.val) * d.w + x.val))

private def ratTensor (d : TensorDims) (seed : Nat) : Vane.Spec.Tensor Rat d :=
  fun ch y x => ((ch.val * 7 + y.val * 3 + x.val + seed : Nat) : Rat) / 4 - 5

/-! ## `PeSupported` against `compilePe` -/

private def supported (tgt : Target) (op : PeOp) (d : TensorDims) : Bool :=
  decide (Vane.Spec.PeSupported tgt op d)

private def agree (tgt : Target) (op : PeOp) (d : TensorDims) : Except String Unit :=
  let spec := supported tgt op d
  let ok := (compilePe tgt op d).isOk
  if spec == ok then .ok ()
  else .error s!"{tgt.name} {repr op} {repr d}: PeSupported={spec} but compilePe ok={ok}"

/-- Largest `n ∈ [lo, hi]` reached by bisection with `p n`; when `p lo`, `p` fails at `n + 1`
    unless `n = hi`. -/
private def maxTrue (p : Nat → Bool) (lo hi : Nat) : Nat := Id.run do
  let mut a := lo
  let mut b := hi
  while a < b do
    let m := (a + b + 1) / 2
    if p m then a := m else b := m - 1
  return a

/-- Apply broadcast pattern `p` (see `bcastPatterns`) to an output shape. -/
private def pattern (p : Nat) (o : TensorDims) : TensorDims × TensorDims :=
  (bcastPatterns o)[p % 27]!

/-- `agree` at the largest supported value of one axis and next to it, for the binary op whose
    output shape is `mk n` under pattern `p`. -/
private def agreeAtBoundary (tgt : Target) (op : PeBinOp) (p : Nat) (rev : Bool)
    (mk : Nat → TensorDims) : Except String Unit := do
  let opOf (n : Nat) : PeOp := let (xd, zd) := pattern p (mk n); .binary op xd zd rev
  let nMax := maxTrue (fun n => supported tgt (opOf n) ⟨1, 1, 1⟩) 1 65535
  for n in [1, nMax, nMax + 1, 65535] do
    if n ≤ 65535 then agree tgt (opOf n) ⟨1, 1, 1⟩

/-- `PeSupported tgt op d` must be `want`, and `compilePe` must succeed exactly when it is. -/
private def expectDomain (what : String) (tgt : Target) (op : PeOp) (d : TensorDims) (want : Bool) :
    Except String Unit := do
  let spec := supported tgt op d
  let ok := (compilePe tgt op d).isOk
  if spec != want then
    throw s!"{what}: {tgt.name} {repr op} {repr d}: PeSupported={spec}, expected {want}"
  if ok != want then
    throw s!"{what}: {tgt.name} {repr op} {repr d}: compilePe ok={ok}, expected {want}"

private def bothTargets : List Target := [.h16, .h17]

/-- Boundary points of `PeOneSrcSupported`: for each conjunct a shape where it holds with equality
    (supported) and the next shape, which fails that conjunct and no other. Sizes in bytes:
    a surface row is `alignUp (2 * W) 64`, a surface `C * H * row` rounded up to 16 KiB.

    - (A): `21844 × 192 × 32` is 16383 pages per surface, and `2 * 16383 * 0x4000 + 0x8000` is
      exactly `0x20000000`; `16384 × 256 × 32` is 16384 pages, `0x8000` bytes over.
    - (B), no staged result: `32736 * 64 + 2048 = 0x200000`.
    - (B), H16 with a last strip of 24 (`W = 88`, `56`): `128 * 16384 = 0x200000`, and
      `alignUp (18706 * 112) 64 + 2048 = 0x200000`. The same shapes are supported on H17, and on
      H16 at `W = 64` (last strip 32), where the other branch applies. -/
private def oneSrcBoundary : List (String × List Target × TensorDims × Bool) := [
  ("1 ≤ C", bothTargets, ⟨1, 2, 2⟩, true), ("1 ≤ C", bothTargets, ⟨0, 2, 2⟩, false),
  ("C ≤ 65535", bothTargets, ⟨65535, 1, 1⟩, true), ("C ≤ 65535", bothTargets, ⟨65536, 1, 1⟩, false),
  ("1 ≤ H", bothTargets, ⟨2, 1, 2⟩, true), ("1 ≤ H", bothTargets, ⟨2, 0, 2⟩, false),
  ("H ≤ 65535", bothTargets, ⟨1, 65535, 1⟩, true), ("H ≤ 65535", bothTargets, ⟨1, 65536, 1⟩, false),
  ("1 ≤ W", bothTargets, ⟨2, 2, 1⟩, true), ("1 ≤ W", bothTargets, ⟨2, 2, 0⟩, false),
  ("W ≤ 65535", bothTargets, ⟨1, 1, 65535⟩, true), ("W ≤ 65535", bothTargets, ⟨1, 1, 65536⟩, false),
  ("(A) 512 MiB address space", bothTargets, ⟨21844, 192, 32⟩, true),
  ("(A) 512 MiB address space", bothTargets, ⟨16384, 256, 32⟩, false),
  ("(B) 2 MiB L2, direct", bothTargets, ⟨32736, 1, 32⟩, true),
  ("(B) 2 MiB L2, direct", bothTargets, ⟨32737, 1, 32⟩, false),
  ("(B) 2 MiB L2, H16 last strip 24, 128 * C", [.h16], ⟨16384, 1, 88⟩, true),
  ("(B) 2 MiB L2, H16 last strip 24, 128 * C", [.h16], ⟨16385, 1, 88⟩, false),
  ("(B) 2 MiB L2, H16 last strip 24, k = 6", [.h16], ⟨18706, 1, 56⟩, true),
  ("(B) 2 MiB L2, H16 last strip 24, k = 6", [.h16], ⟨18707, 1, 56⟩, false),
  ("(B) the last-strip rule is H16 only", [.h17], ⟨16385, 1, 88⟩, true),
  ("(B) the last-strip rule is H16 only", [.h17], ⟨18707, 1, 56⟩, true),
  ("(B) the last-strip rule needs a last strip of 24", [.h16], ⟨16385, 1, 64⟩, true)]

/-- Boundary points of `PeTwoSrcSupported` as `(x shape, z shape)`: for each conjunct a pair where
    it holds with equality (supported) and the next pair, which fails that conjunct and no other.

    - (A1): the output of `4096 × 1 × 1` and `1 × 1024 × 32` is exactly `0x10000000` bytes; that of
      `1985 × 1 × 1` and `1 × 2113 × 32` is 64 bytes more, one page over after rounding.
    - (A2): `256 × 10922 × 32` twice is three surfaces of 10922 pages, with `__TEXT` exactly
      `0x20000000`; `8191 × 512 × 32` with `1 × 512 × 32` is `16382 + 2 + 16382` pages, the same
      total; `16383 × 256 × 32` with `1 × 256 × 32` is one page more.
    - (B): the L2 footprint is exactly `0x200000` at strip exponent 5 with the full height
      (`16368 × 1 × 64` twice), at exponent 5 with tile height 1 (`16368 × 2 × 56` twice on H17;
      the full height does not fit), and at exponent 6 where H16 stages the result at exponent 5
      (`18705 × H × 56` with `1 × 1 × 56`, `H = 1` and `2`). With a staged result at exponent 5
      (`C × 1 × 56` twice on H16) the footprint is `192 * C`, which passes `0x200000` between
      10922 and 10923 without meeting it. Exponents 7 and 8 never fit where 6 does not. -/
private def twoSrcBoundary : List (String × List Target × TensorDims × TensorDims × Bool) := [
  ("1 ≤ C of x", bothTargets, ⟨1, 2, 2⟩, ⟨1, 2, 2⟩, true), ("1 ≤ C of x", bothTargets, ⟨0, 2, 2⟩, ⟨1, 2, 2⟩, false),
  ("1 ≤ H of x", bothTargets, ⟨2, 1, 2⟩, ⟨2, 1, 2⟩, true), ("1 ≤ H of x", bothTargets, ⟨2, 0, 2⟩, ⟨2, 1, 2⟩, false),
  ("1 ≤ W of x", bothTargets, ⟨2, 2, 1⟩, ⟨2, 2, 1⟩, true), ("1 ≤ W of x", bothTargets, ⟨2, 2, 0⟩, ⟨2, 2, 1⟩, false),
  ("C of x ≤ 65535", bothTargets, ⟨65535, 1, 1⟩, ⟨1, 1, 1⟩, true),
  ("C of x ≤ 65535", bothTargets, ⟨65536, 1, 1⟩, ⟨1, 1, 1⟩, false),
  ("H of x ≤ 65535", bothTargets, ⟨1, 65535, 1⟩, ⟨1, 1, 1⟩, true),
  ("H of x ≤ 65535", bothTargets, ⟨1, 65536, 1⟩, ⟨1, 1, 1⟩, false),
  ("W of x ≤ 65535", bothTargets, ⟨1, 1, 65535⟩, ⟨1, 1, 1⟩, true),
  ("W of x ≤ 65535", bothTargets, ⟨1, 1, 65536⟩, ⟨1, 1, 1⟩, false),
  ("1 ≤ C of z", bothTargets, ⟨1, 2, 2⟩, ⟨0, 2, 2⟩, false),
  ("1 ≤ H of z", bothTargets, ⟨2, 1, 2⟩, ⟨2, 0, 2⟩, false),
  ("1 ≤ W of z", bothTargets, ⟨2, 2, 1⟩, ⟨2, 2, 0⟩, false),
  ("C of z ≤ 65535", bothTargets, ⟨1, 1, 1⟩, ⟨65535, 1, 1⟩, true),
  ("C of z ≤ 65535", bothTargets, ⟨1, 1, 1⟩, ⟨65536, 1, 1⟩, false),
  ("H of z ≤ 65535", bothTargets, ⟨1, 1, 1⟩, ⟨1, 65535, 1⟩, true),
  ("H of z ≤ 65535", bothTargets, ⟨1, 1, 1⟩, ⟨1, 65536, 1⟩, false),
  ("W of z ≤ 65535", bothTargets, ⟨1, 1, 1⟩, ⟨1, 1, 65535⟩, true),
  ("W of z ≤ 65535", bothTargets, ⟨1, 1, 1⟩, ⟨1, 1, 65536⟩, false),
  ("C broadcast: equal", bothTargets, ⟨3, 2, 2⟩, ⟨3, 2, 2⟩, true),
  ("C broadcast: x is 1", bothTargets, ⟨1, 2, 2⟩, ⟨3, 2, 2⟩, true),
  ("C broadcast: z is 1", bothTargets, ⟨3, 2, 2⟩, ⟨1, 2, 2⟩, true),
  ("C broadcast", bothTargets, ⟨2, 2, 2⟩, ⟨3, 2, 2⟩, false), ("C broadcast", bothTargets, ⟨3, 2, 2⟩, ⟨2, 2, 2⟩, false),
  ("H broadcast: equal", bothTargets, ⟨2, 3, 2⟩, ⟨2, 3, 2⟩, true),
  ("H broadcast: x is 1", bothTargets, ⟨2, 1, 2⟩, ⟨2, 3, 2⟩, true),
  ("H broadcast: z is 1", bothTargets, ⟨2, 3, 2⟩, ⟨2, 1, 2⟩, true),
  ("H broadcast", bothTargets, ⟨2, 2, 2⟩, ⟨2, 3, 2⟩, false), ("H broadcast", bothTargets, ⟨2, 3, 2⟩, ⟨2, 2, 2⟩, false),
  ("W broadcast: equal", bothTargets, ⟨2, 2, 3⟩, ⟨2, 2, 3⟩, true),
  ("W broadcast: x is 1", bothTargets, ⟨2, 2, 1⟩, ⟨2, 2, 3⟩, true),
  ("W broadcast: z is 1", bothTargets, ⟨2, 2, 3⟩, ⟨2, 2, 1⟩, true),
  ("W broadcast", bothTargets, ⟨2, 2, 2⟩, ⟨2, 2, 3⟩, false), ("W broadcast", bothTargets, ⟨2, 2, 3⟩, ⟨2, 2, 2⟩, false),
  ("(A1) 256 MiB output", bothTargets, ⟨4096, 1, 1⟩, ⟨1, 1024, 32⟩, true),
  ("(A1) 256 MiB output", bothTargets, ⟨1985, 1, 1⟩, ⟨1, 2113, 32⟩, false),
  ("(A2) 512 MiB address space", bothTargets, ⟨256, 10922, 32⟩, ⟨256, 10922, 32⟩, true),
  ("(A2) 512 MiB address space", bothTargets, ⟨256, 10923, 32⟩, ⟨256, 10923, 32⟩, false),
  ("(A2) 512 MiB address space, broadcast", bothTargets, ⟨8191, 512, 32⟩, ⟨1, 512, 32⟩, true),
  ("(A2) 512 MiB address space, broadcast", bothTargets, ⟨16383, 256, 32⟩, ⟨1, 256, 32⟩, false),
  ("(B) 2 MiB L2, k = 5, full height", bothTargets, ⟨16368, 1, 64⟩, ⟨16368, 1, 64⟩, true),
  ("(B) 2 MiB L2, k = 5, full height", bothTargets, ⟨16369, 1, 64⟩, ⟨16369, 1, 64⟩, false),
  ("(B) 2 MiB L2, k = 5, tile height 1", [.h17], ⟨16368, 2, 56⟩, ⟨16368, 2, 56⟩, true),
  ("(B) 2 MiB L2, k = 5, tile height 1", [.h17], ⟨16369, 2, 56⟩, ⟨16369, 2, 56⟩, false),
  ("(B) 2 MiB L2, k = 6, full height", [.h16], ⟨18705, 1, 56⟩, ⟨1, 1, 56⟩, true),
  ("(B) 2 MiB L2, k = 6, full height", [.h16], ⟨18706, 1, 56⟩, ⟨1, 1, 56⟩, false),
  ("(B) 2 MiB L2, k = 6, tile height 1", [.h16], ⟨18705, 2, 56⟩, ⟨1, 1, 56⟩, true),
  ("(B) 2 MiB L2, k = 6, tile height 1", [.h16], ⟨18706, 2, 56⟩, ⟨1, 1, 56⟩, false),
  ("(B) 2 MiB L2, k = 5, staged result", [.h16], ⟨10922, 1, 56⟩, ⟨10922, 1, 56⟩, true),
  ("(B) 2 MiB L2, k = 5, staged result", [.h16], ⟨10923, 1, 56⟩, ⟨10923, 1, 56⟩, false),
  ("(B) the staged result is H16 only", [.h17], ⟨10923, 1, 56⟩, ⟨10923, 1, 56⟩, true),
  ("(B) the staged result is H16 only", [.h17], ⟨18706, 1, 56⟩, ⟨1, 1, 56⟩, true)]

private def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

private def pickDim (s : Nat) : Nat :=
  let r := s / 65536
  let cands := #[1, 1, 1, 2, 3, 7, 8, 9, 16, 24, 31, 32, 33, 56, 57, 64, 65, 88, 100, 128, 255, 256, 257,
    512, 513, 1000, 2047, 2048, 4096, 8191, 16384, 16385, 32768, 65535]
  match r % 4 with
  | 0 | 1 => cands[(r / 4) % cands.size]!
  | 2 => 1 + (r / 4) % 300
  | _ => 1 + (r / 4) % 65535

def runCorePeTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  tasks := tasks.push (fun () => checkOk "core-pe: f32ToF16 inverts f16ToF32Bits on its image (all 65536 words)" (do
    for i in [:65536] do
      let h := i.toUInt16
      let w := f16ToF32Bits h
      if !isWidenedF16 w then throw s!"widening of {toHex i} is not accepted"
      let back := f32ToF16 w
      let want := if (h &&& 0x7c00) == 0x7c00 && (h &&& 0x3ff) != 0 then h ||| 0x0200 else h
      if back != want then throw s!"f32ToF16 (f16ToF32Bits {toHex i}) = {toHex back.toNat}, expected {toHex want.toNat}"
    for w in [(0x3f800001 : UInt32), 0x00000001, 0x007fffff, 0x33000000, 0x32800000, 0x47800000, 0x7f000000,
              0x7f800001, 0x7fa00000, 0x7fc00001, 0x3f801000, 0x33800001, 0x80000001] do
      if isWidenedF16 w then throw s!"{toHex w.toNat} is accepted but is not a widened fp16 word"))

  tasks := tasks.push (fun () => checkErr "core-pe neg: a chain register word that is not a widened fp16 word is unsupported" (do
    let ws : Array DecodedWrite := #[{ byteAddr := regPeBias, value := 0x3f800001, payloadOffset := 0, barSlot := none }]
    Vane.Spec.Machine.chainConst (α := F16Exact) ws regPeBias "peBias") "is not a widened fp16 constant")

  tasks := tasks.push (fun () => checkOk "core-pe: fp16 chain agrees with the Float reference (every step subset, 19 constants, all 65536 inputs)" (do
    for i in [:chainConsts.size] do
      for (ins, bias, scale) in chainOps i do
        for j in [:65536] do
          let w := j.toUInt16
          if simChain ins bias scale w != refChain ins bias scale w then
            throw s!"chain {repr ins} {repr bias} {repr scale} on {toHex j}: sim {toHex (simChain ins bias scale w).toNat} != ref {toHex (refChain ins bias scale w).toNat}"))

  tasks := tasks.push (fun () => checkOk "core-pe: fp16 chain with non-finite constants matches the device (probe of 2026-11-29, H16 and H17)" (do
    let n : Option UInt16 := none
    let golden : List (Option UInt16 × Option UInt16 × Option UInt16 × List (UInt16 × UInt16)) := [
      (some 0x7c00, n, n, [(0x0000, 0x0000), (0x8000, 0x0000), (0x0001, 0x7c00), (0x8001, 0xfc00), (0x3c00, 0x7c00), (0xbc00, 0xfc00)]),
      (some 0x7e00, n, n, [(0x0000, 0x0000), (0x8000, 0x0000), (0x0001, 0x7c00), (0x8001, 0xfc00), (0x3c00, 0x7c00), (0xbc00, 0xfc00)]),
      (some 0x7c01, n, n, [(0x0000, 0x0000), (0x8000, 0x0000), (0x0001, 0x7c00), (0x8001, 0xfc00), (0x3c00, 0x7c00), (0xbc00, 0xfc00)]),
      (some 0x7fff, n, n, [(0x0000, 0x0000), (0x8000, 0x0000), (0x0001, 0x7c00), (0x8001, 0xfc00), (0x3c00, 0x7c00), (0xbc00, 0xfc00)]),
      (some 0xfc00, n, n, [(0x0001, 0xfc00), (0x8001, 0x7c00)]),
      (some 0xfe00, n, n, [(0x0001, 0xfc00), (0x8001, 0x7c00)]),
      (some 0x7c00, some 0xfc00, n, [(0x0000, 0xfc00), (0x0001, 0xfc00), (0x3800, 0xfc00), (0x3c00, 0x0000), (0xbc00, 0xfc00),
        (0x4000, 0x0000), (0xc000, 0xfc00)]),
      (some 0x7c00, some 0x7c00, some 0x0149, [(0x0001, 0x7c00), (0xb800, 0x7c00), (0x3c00, 0x7c00), (0xbc00, 0x0000), (0xc000, 0x0000)]),
      (some 0x7c00, n, some 0x0001, [(0x0001, 0x7c00), (0x0000, 0x0000)])]
    for (ins, bias, scale, cases) in golden do
      for (w, want) in cases do
        if simChain ins bias scale w != want then
          throw s!"chain {repr ins} {repr bias} {repr scale} on {toHex w.toNat}: {toHex (simChain ins bias scale w).toNat} != device {toHex want.toNat}"
    for j in [:65536] do
      let w := j.toUInt16
      if simChain (some 0x7c00) none (some 0x0000) w != 0 then throw s!"7c00 / - / 0000 on {toHex j} is not 0"
      if simChain none (some 0x7c00) (some 0x0000) w != 0 then throw s!"- / 7c00 / 0000 on {toHex j} is not 0"
      if simChain (some 0x7e00) none none w != simChain (some 0x7c00) none none w then throw s!"7e00 differs from 7c00 on {toHex j}"
      if simChain (some 0xfe00) none none w != simChain (some 0xfc00) none none w then throw s!"fe00 differs from fc00 on {toHex j}"))

  tasks := tasks.push (fun () => checkOk "core-pe: fp16 chain constants that share a register word mean the same (0x7c01 and 0x7e01)" (do
    for j in [:65536] do
      let w := j.toUInt16
      if simChain (some 0x7c01) none none w != simChain (some 0x7e01) none none w then throw s!"inScale differs on {toHex j}"
      if simChain none (some 0xfc01) (some 0x7dff) w != simChain none (some 0xfe01) (some 0x7fff) w then
        throw s!"bias/scale differ on {toHex j}"))

  tasks := tasks.push (fun () => checkOk "core-pe: fp16 chain keeps intermediates beyond the fp16 range (no saturation, no subnormal grid)" (do
    -- 65504 * 65504 = 2047^2 * 2^10 rounds to 2046 * 2^21 (about 2^32); times 2^-24 that is 255.75.
    let big := simChain (some 0x7bff) none (some 0x0001) 0x7bff
    if big != 0x5bfe || big != refChain (some 0x7bff) none (some 0x0001) 0x7bff then
      throw s!"large intermediate: {toHex big.toNat}"
    -- 0x1784 squared is 56.48 * 2^-24: the step keeps 56.5 * 2^-24, where the fp16 grid has 57
    -- (0x0039). Scaled back by 65504 the two differ.
    let tiny := simChain (some 0x1784) none (some 0x7bff) 0x1784
    if tiny != refChain (some 0x1784) none (some 0x7bff) 0x1784 || tiny == simChain none none (some 0x7bff) 0x0039 then
      throw s!"tiny intermediate: {toHex tiny.toNat}"))

  for op in allBinOps do
    tasks := tasks.push (fun () => checkOk s!"core-pe: fp16 {op.name} agrees with the Float reference (edge pairs and 200000 random pairs, both operand orders)" (do
      for rev in [false, true] do
        for x in edgeWords do
          for z in edgeWords do
            if simBinary op rev x z != refBinary op rev x z then
              throw s!"{op.name} rev={rev} {toHex x.toNat} {toHex z.toNat}: sim {toHex (simBinary op rev x z).toNat} != ref {toHex (refBinary op rev x z).toNat}"
        for i in [:100000] do
          let x := rndWord (2 * i)
          let z := if i % 3 == 0 then edgeWords[i / 3 % edgeWords.size]! else rndWord (2 * i + 1)
          if simBinary op rev x z != refBinary op rev x z then
            throw s!"{op.name} rev={rev} {toHex x.toNat} {toHex z.toNat}: sim {toHex (simBinary op rev x z).toNat} != ref {toHex (refBinary op rev x z).toNat}"))

  let chainShapes : Array TensorDims := #[
    { c := 1, h := 1, w := 1 }, { c := 1, h := 200, w := 3 }, { c := 3, h := 5, w := 513 },
    { c := 2, h := 3, w := 2000 }, { c := 64, h := 8, w := 8 }]
  for tgt in Target.all do
    tasks := tasks.push (fun () => checkOk s!"core-pe ({tgt.name}): sim chain matches the Float reference (every step subset, one/many strips)" (do
      for i in [:chainShapes.size] do
        for (ins, bias, scale) in chainOps (4 * i) ++ chainOps (4 * i + 9) do
          if ins.isSome || bias.isSome || scale.isSome then
            checkChainProgram tgt ins bias scale chainShapes[i]!
      for op in [PeOp.linearActivation 0x4248 0xbc00, .scalarAdd 0x3555, .scalarSub 0x3555, .scalarRSub 0x4000,
                 .scalarMul 0xc248] do
        let .chain ins bias scale := op | throw "not a chain"
        checkChainProgram tgt ins bias scale { c := 3, h := 5, w := 33 }
      let .chain ins bias scale ← PeOp.scalarDiv 0x4200 | throw "not a chain"
      checkChainProgram tgt ins bias scale { c := 3, h := 5, w := 33 }))
  tasks := tasks.push (fun () => checkOk "core-pe (h16): sim chain matches the Float reference on staged and small tilings" (do
    checkChainProgram .h16 (some 0x4248) (some 0xbc00) (some 0x3555) { c := 4, h := 8, w := 56 } (some { k := 5, tileHeight := 8 })
    checkChainProgram .h16 none (some 0x3c00) none { c := 2, h := 6, w := 100 } (some { k := 4, tileHeight := 2 })))

  for tgt in Target.all do
    for op in allBinOps do
      tasks := tasks.push (fun () => checkOk s!"core-pe ({tgt.name}): sim {op.name} matches the Float reference (27 broadcast patterns, rev, one/many strips)" (do
        for o in [({ c := 3, h := 5, w := 33 } : TensorDims), { c := 2, h := 3, w := 600 }] do
          for (xd, zd) in bcastPatterns o do
            for rev in [false, true] do
              checkBinaryProgram tgt op xd zd rev
        checkBinaryProgram tgt op ⟨1, 1, 1⟩ ⟨1, 1, 1⟩ false
        checkBinaryProgram tgt op ⟨64, 8, 8⟩ ⟨64, 1, 1⟩ true
        checkBinaryProgram tgt op ⟨1, 1, 2000⟩ ⟨2, 3, 2000⟩ false))
  tasks := tasks.push (fun () => checkOk "core-pe: sim binary matches the Float reference on override tilings (staged, tile below H, whole-row sources)" (do
    for rev in [false, true] do
      checkBinaryProgram .h16 .sub ⟨4, 8, 56⟩ ⟨4, 8, 56⟩ rev (some { k := 5, tileHeight := 8 })
      for tgt in Target.all do
        checkBinaryProgram tgt .sub ⟨1, 1, 100⟩ ⟨2, 6, 100⟩ rev (some { k := 5, tileHeight := 2 })
        checkBinaryProgram tgt .max ⟨2, 6, 100⟩ ⟨2, 1, 1⟩ rev (some { k := 4, tileHeight := 1 })
        checkBinaryProgram tgt .mul ⟨3, 4, 300⟩ ⟨1, 4, 300⟩ rev (some { k := 6, tileHeight := 3 })))

  tasks := tasks.push (fun () => checkOk "core-pe: S_pe conclusion holds on compiled programs (fp16 and exact instances, every op family)" (do
    let shapes : Array TensorDims := #[{ c := 1, h := 1, w := 1 }, { c := 3, h := 5, w := 33 }, { c := 2, h := 2, w := 600 }]
    for tgt in Target.all do
      for d in shapes do
        for op in [PeOp.abs, .square] ++ ((chainOps 5 ++ chainOps 13).filterMap fun (i, b, s) =>
            if i.isSome || b.isSome || s.isSome then some (PeOp.chain i b s) else none) do
          match op with
          | .binary .. => pure ()
          | .abs => checkS tgt .abs d none (f16Tensor d 1); checkS tgt .abs d none (ratTensor d 1)
          | .square => checkS tgt .square d none (f16Tensor d 1); checkS tgt .square d none (ratTensor d 1)
          | .chain i b s =>
            checkS tgt (.chain i b s) d none (f16Tensor d 1)
            checkS tgt (.chain i b s) d none (ratTensor d 1)
      for o in [({ c := 3, h := 4, w := 17 } : TensorDims), { c := 2, h := 2, w := 300 }] do
        for (xd, zd) in bcastPatterns o do
          for rev in [false, true] do
            for bop in allBinOps do
              checkS tgt (.binary bop xd zd rev) ⟨9, 9, 9⟩ none (f16Tensor xd 1, f16Tensor zd 2)
              checkS tgt (.binary bop xd zd rev) ⟨9, 9, 9⟩ none (ratTensor xd 1, ratTensor zd 2)
    checkS .h16 (.binary .sub ⟨1, 1, 100⟩ ⟨2, 6, 100⟩ true) ⟨1, 1, 1⟩ (some { k := 5, tileHeight := 2 })
      (ratTensor ⟨1, 1, 100⟩ 1, ratTensor ⟨2, 6, 100⟩ 2)
    checkS .h16 (.chain (some 0xbc00) (some 0x4000) none) ⟨4, 8, 56⟩ (some { k := 5, tileHeight := 8 })
      (ratTensor ⟨4, 8, 56⟩ 3)))

  tasks := tasks.push (fun () => checkOk "core-pe: bcastDims agrees with the compiler's broadcastDims wherever that succeeds" (do
    let ds : List Nat := [0, 1, 2, 3, 65535, 65536]
    for xc in ds do for xh in ds do for xw in ds do
      for zc in ds do for zh in ds do for zw in ds do
        match broadcastDims ⟨xc, xh, xw⟩ ⟨zc, zh, zw⟩ with
        | .ok o => if o != Vane.Spec.bcastDims ⟨xc, xh, xw⟩ ⟨zc, zh, zw⟩ then throw s!"differ on {xc},{xh},{xw} / {zc},{zh},{zw}"
        | .error _ => pure ()))

  tasks := tasks.push (fun () => checkErr "core-pe neg: a binary program run with one input is rejected" (do
    let d : TensorDims := { c := 4, h := 8, w := 16 }
    let c ← compilePe .h17 (.binary .add d d false) d
    Vane.Spec.Machine.runBytes c.hwx #[zeroBytes (4 * 8 * 64)]) "1 input surfaces given, the program has 2")

  tasks := tasks.push (fun () => checkErr "core-pe neg: a binary input surface of the wrong size is rejected" (do
    let c ← compilePe .h17 (.binary .add ⟨4, 8, 16⟩ ⟨4, 1, 16⟩ false) ⟨1, 1, 1⟩
    Vane.Spec.Machine.runBytes c.hwx #[zeroBytes (4 * 8 * 64), zeroBytes (4 * 8 * 64)]) "cell count")

  tasks := tasks.push (fun () => checkOk "core-pe: PeSupported agrees with compilePe for chain at the L2 and address-space boundaries" (do
    let widths : List Nat := [1, 8, 9, 32, 33, 56, 57, 64, 88, 120, 513, 4096, 65535]
    let op : PeOp := .chain (some 0x7c01) none (some 0x0001)
    for tgt in Target.all do
      for w in widths do
        let cMax := maxTrue (fun c => supported tgt op { c := c, h := 1, w := w }) 1 65535
        for c in [1, cMax, cMax + 1, 65535] do
          if c ≤ 65535 then agree tgt op { c := c, h := 1, w := w }
        let hMax := maxTrue (fun h => supported tgt op { c := 3, h := h, w := w }) 1 65535
        for h in [hMax, hMax + 1, 65535] do
          if h ≤ 65535 then agree tgt op { c := 3, h := h, w := w }
      for d in [({ c := 0, h := 1, w := 1 } : TensorDims), { c := 1, h := 0, w := 1 }, { c := 1, h := 1, w := 0 },
                { c := 65536, h := 1, w := 1 }, { c := 1, h := 65536, w := 1 }, { c := 1, h := 1, w := 65536 }] do
        agree tgt op d
      for d in [({ c := 1, h := 1, w := 1 } : TensorDims), { c := 4, h := 8, w := 56 }] do
        agree tgt (.chain none none none) d
        agree tgt (.chain none (some 0xffff) none) d
        agree tgt .abs d
        agree tgt .square d
    for c in [16384, 16385, 18706, 18707] do
      agree .h16 (.scalarAdd 0x3c00) { c := c, h := 1, w := 56 }
      agree .h17 (.scalarAdd 0x3c00) { c := c, h := 1, w := 56 }))

  -- Boundaries of the binary domain: per broadcast pattern, operand order and target, the largest
  -- supported C (L2 at each strip exponent, staged widths) and H (address space) and their
  -- neighbours.
  for tgt in Target.all do
    for rev in [false, true] do
      tasks := tasks.push (fun () => checkOk s!"core-pe ({tgt.name}, rev={rev}): PeSupported agrees with compilePe at the binary L2 and address-space boundaries (27 broadcast patterns)" (do
        for p in [:27] do
          let op := allBinOps[p % 5]!
          for w in [1, 8, 33, 56, 88, 120, 300, 4096] do
            agreeAtBoundary tgt op p rev (fun c => ⟨c, 1, w⟩)
            agreeAtBoundary tgt op p rev (fun c => ⟨c, 7, w⟩)
          for (c, w) in [(1, 1), (1, 32), (3, 57), (64, 600), (65535, 32), (2000, 4096), (1, 65535)] do
            agreeAtBoundary tgt op p rev (fun h => ⟨c, h, w⟩)
          for (c, h) in [(1, 1), (1, 9), (700, 1), (5000, 3), (65535, 2)] do
            agreeAtBoundary tgt op p rev (fun w => ⟨c, h, w⟩)))

  tasks := tasks.push (fun () => checkOk "core-pe: PeSupported agrees with compilePe on invalid binary shapes" (do
    let ds : List Nat := [0, 1, 2, 5, 65535, 65536]
    for tgt in Target.all do
      for a in ds do
        for b in ds do
          agree tgt (.binary .add ⟨a, 2, 3⟩ ⟨b, 2, 3⟩ false) ⟨1, 1, 1⟩
          agree tgt (.binary .mul ⟨2, a, 3⟩ ⟨2, b, 3⟩ true) ⟨1, 1, 1⟩
          agree tgt (.binary .max ⟨2, 3, a⟩ ⟨2, 3, b⟩ false) ⟨1, 1, 1⟩
      -- A 272 MiB output from two small inputs (the per-surface limit), and its neighbour.
      agree tgt (.binary .add ⟨65535, 1, 1⟩ ⟨1, 65, 32⟩ false) ⟨1, 1, 1⟩
      agree tgt (.binary .add ⟨65535, 1, 1⟩ ⟨1, 64, 32⟩ false) ⟨1, 1, 1⟩))

  -- The domain at exact boundary points. Unlike the `agree` scans above, these fix on which side of
  -- each bound a shape lies, so they fail when a bound of `PeSupported` moves by one step even if
  -- `compilePe` is unchanged.
  tasks := tasks.push (fun () => checkOk s!"core-pe: PeSupported and compilePe at the exact boundary of every conjunct of the one-source domain ({oneSrcBoundary.length} points)" (
    oneSrcBoundary.forM fun (what, tgts, d, want) =>
      tgts.forM fun tgt =>
        [PeOp.abs, .square, .chain none (some 0x3c00) none, .chain (some 0x7c01) (some 0xffff) (some 0x0001)].forM fun op =>
          expectDomain what tgt op d want))

  tasks := tasks.push (fun () => checkOk "core-pe: a chain needs at least one constant" (
    Target.all.forM fun tgt => do
      expectDomain "a chain with one constant" tgt (.chain none none (some 0x3c00)) ⟨4, 8, 56⟩ true
      expectDomain "a chain with one constant" tgt (.chain none (some 0x3c00) none) ⟨4, 8, 56⟩ true
      expectDomain "a chain with one constant" tgt (.chain (some 0x3c00) none none) ⟨4, 8, 56⟩ true
      expectDomain "a chain with no constant" tgt (.chain none none none) ⟨4, 8, 56⟩ false))

  tasks := tasks.push (fun () => checkOk s!"core-pe: PeSupported and compilePe at the exact boundary of every conjunct of the two-source domain ({twoSrcBoundary.length} points, both operand orders)" (do
    let mut i := 0
    for (what, tgts, xd, zd, want) in twoSrcBoundary do
      for tgt in tgts do
        for rev in [false, true] do
          -- the primary dims are not used by a binary op: an unsupported shape there changes nothing
          expectDomain what tgt (.binary allBinOps[i % 5]! xd zd rev) ⟨0, 65536, 3⟩ want
          i := i + 1))

  for part in [:4] do
    tasks := tasks.push (fun () => checkOk s!"core-pe: PeSupported agrees with compilePe on a spread of binary shapes (part {part + 1}/4: 1000 random shapes, both targets, every op, rev)" (do
      let mut s := 1000003 * (part + 1)
      for i in [:1000] do
        let mut v : Array Nat := #[]
        for _ in [:6] do
          s := lcg s
          v := v.push (pickDim s)
        s := lcg s
        let pat := s / 1024
        let ax (a alt m : Nat) : Nat × Nat := match m % 16 with
          | 0 | 1 | 2 | 3 | 4 | 5 => (a, a) | 6 | 7 | 8 | 9 => (1, a) | 10 | 11 | 12 | 13 => (a, 1)
          | 14 => (a, alt) | _ => (1, 1)
        let (xc, zc) := ax v[0]! v[3]! pat
        let (xh, zh) := ax v[1]! v[4]! (pat / 16)
        let (xw, zw) := ax v[2]! v[5]! (pat / 256)
        let rev := (pat / 4096) % 2 == 1
        let tgt := if i % 2 == 0 then Target.h16 else Target.h17
        agree tgt (.binary allBinOps[(pat / 8192) % 5]! ⟨xc, xh, xw⟩ ⟨zc, zh, zw⟩ rev) ⟨v[5]!, v[4]!, v[3]!⟩))

  runTasks parallel tasks

end CorePeTests
