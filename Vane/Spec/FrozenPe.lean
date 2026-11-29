import Vane.Pe
import Vane.Spec.Machine
import Vane.Spec.Semantics
import Vane.Spec.Frozen

/-!
# Core v0.1 frozen statements: every `PeOp` (spec-owned, frozen)

Statements about the real single-task PE compiler `Vane.Pe.compilePe`, for every op it takes:
`abs`, `square`, the one-source chain and the two-source binary ops. They are definitions
(`Prop`s), not theorems; the proofs live elsewhere and may not edit this file.

- `S_pe`: whenever `compilePe` succeeds, with any tiling override, running the program in the
  machine model computes the op on every element (for every scalar instance).
- `T_pe`: `compilePe` (default tiling) succeeds on every input in `PeSupported`.
-/

namespace Vane.Spec

open Vane.Binary
open Vane.TaskStream
open Vane.Pe
open Vane.Spec.Machine

/-- S: soundness of `compilePe` against the machine model, for every op and any tiling. -/
def S_pe : Prop :=
  ∀ (tgt : Target) (op : PeOp) (d : TensorDims) (ov : Option PeTiling) (c : CompiledPe),
    compilePe tgt op d ov = .ok c →
    ∀ {α : Type} [PeScalar α] (xs : PeInputs α op d),
      ∃ y, Machine.run c.hwx c.info (peInputSurfaces op d xs) = .ok #[y] ∧
        ∀ (ch : Fin (peOutDims op d).c) (r : Fin (peOutDims op d).h) (col : Fin (peOutDims op d).w),
          elem (peOutDims op d) y ch r col = peSem op d xs ch r col

/-! ## The domain -/

/-- `1..65535` on `C, H, W`: `validateTensorDims` (`Vane/Pe.lean:155-160`). -/
def DimsInRange (d : TensorDims) : Prop :=
  1 ≤ d.c ∧ d.c ≤ 65535 ∧ 1 ≤ d.h ∧ d.h ≤ 65535 ∧ 1 ≤ d.w ∧ d.w ≤ 65535

/-- Bytes `compilePe` allocates for an I/O surface of shape `d`: the span
    `C * H * alignUp (2 * W) 64` rounded up to 16 KiB (`Vane/Program.lean:75-79`). -/
def surfAlloc (d : TensorDims) : Nat := alignUp (d.c * d.h * alignUp (2 * d.w) 64) 0x4000

/-- The domain of the one-source ops (`abs`, `square`, chain) on shape `d`: the conjuncts of
    `PeCoreSupported` other than the op, with the justification given there. `resolvePeGeometry`
    checks the dims (`Vane/Pe.lean:406`, `409`); (A) is the 512 MiB address space
    (`Vane/Hwx.lean:534`); (B) is the 2 MiB L2 at the cheapest 1-source tiling
    (`Vane/Pe.lean:399`). -/
def PeOneSrcSupported (tgt : Target) (d : TensorDims) : Prop :=
  1 ≤ d.c ∧ d.c ≤ 65535 ∧ 1 ≤ d.h ∧ d.h ≤ 65535 ∧ 1 ≤ d.w ∧ d.w ≤ 65535 ∧
  -- (A) two surfaces plus `__TEXT` fit the 512 MiB non-guard address space
  2 * alignUp (d.c * d.h * alignUp (2 * d.w) 64) 0x4000 + 0x8000 ≤ 0x20000000 ∧
  -- (B) the cheapest 1-source tiling fits the 2 MiB L2
  (if tgt.profile.peForbidK5LastStrip24 = true ∧ alignUp d.w 8 > 32 ∧ alignUp d.w 8 % 32 = 24 then
     128 * d.c ≤ 0x200000 ∨ alignUp (d.c * (2 * min (alignUp d.w 8) 64)) 64 + 2048 ≤ 0x200000
   else
     alignUp (d.c * (2 * min (alignUp d.w 8) 32)) 64 + 2048 ≤ 0x200000)

/-- L2 bytes of one hardware source of a two-source task at strip exponent `k` and tile height
    `th` (`computePeL2Layout`, `Vane/Pe.lean:235-238`, `243-247`). A source of shape `1 × 1 × W`
    with `W > 1` is staged whole (row `2 * alignUp W 8`) when the output has more than one row
    and the tile is lower than the output; otherwise a row is `2 * min (alignUp W 8) (2^k)`.
    A source with one row is staged once, any other `th` rows at a time. -/
def peSrcL2 (o s : TensorDims) (k th : Nat) : Nat :=
  let row := 2 * (if s.c = 1 ∧ s.h = 1 ∧ s.w > 1 ∧ o.h > 1 ∧ th < o.h then alignUp s.w 8
                  else min (alignUp s.w 8) (2 ^ k))
  (if s.h > 1 then th else 1) * (s.c * row)

/-- L2 footprint of a two-source task with output `o` and hardware sources `s1`, `s2`
    (`computePeL2Layout`, `Vane/Pe.lean:232-270`): source 1, source 2 and the result region, each
    starting on a 64-byte line. The result is staged (`th * C * row`) only at `k = 5` on targets
    with `peForbidK5LastStrip24` when the last 32-pixel strip is 24 wide (`peIsDirect`,
    `Vane/Pe.lean:189-198`; the multi-strip rule of line 191 never applies for `k ≥ 5`), and is
    otherwise the direct ring `alignUp (max 2048 (min (C * row * th) (4 * row * th))) 64`
    (`Vane/Pe.lean:202-203`), with `row = 2 * min (alignUp W 8) (2^k)`. -/
def peTwoSrcL2 (tgt : Target) (o s1 s2 : TensorDims) (k th : Nat) : Nat :=
  let drow := 2 * min (alignUp o.w 8) (2 ^ k)
  let res :=
    if k = 5 ∧ tgt.profile.peForbidK5LastStrip24 = true ∧ alignUp o.w 8 > 32 ∧ alignUp o.w 8 % 32 = 24 then
      th * (o.c * drow)
    else alignUp (max 2048 (min (o.c * drow * th) (4 * drow * th))) 64
  alignUp (alignUp (peSrcL2 o s1 k th) 64 + peSrcL2 o s2 k th) 64 + res

/-- Strip exponent `k` has a tile height that fits the 2 MiB L2 (`Vane/Pe.lean:315-316`). The
    chooser tries the full height first (`Vane/Pe.lean:327-329`) and then searches `1..H-1`
    (`Vane/Pe.lean:333-347`), where the footprint grows with the tile height, so a lower tile
    fits iff tile height 1 does. Both are needed: at full height no source is staged whole. -/
def peTwoSrcFits (tgt : Target) (o s1 s2 : TensorDims) (k : Nat) : Prop :=
  peTwoSrcL2 tgt o s1 s2 k o.h ≤ 0x200000 ∨ (1 < o.h ∧ peTwoSrcL2 tgt o s1 s2 k 1 ≤ 0x200000)

/-- The domain of a binary op on `x : xd` (surface 0) and `z : zd` (surface 1). Each conjunct
    excludes one specific `compilePe` failure:

    - `DimsInRange xd`, `DimsInRange zd`: `broadcastDims` validates both shapes
      (`Vane/Pe.lean:171-172`, called from `resolvePeGeometry`, `Vane/Pe.lean:414`).
    - Per axis, the sizes are equal or one of them is 1: otherwise `validateBroadcastAxis` fails
      with "cannot broadcast" (`Vane/Pe.lean:165-166`, `178-183`).
    - (A1) The output surface is at most 256 MiB: `emitHwx` rejects a surface whose 16 KiB-rounded
      allocation exceeds it (`Vane/Hwx.lean:437-438`). The inputs are no larger than the output.
      This also keeps every DMA plane stride within `UInt32` (`Vane/Pe.lean:470`, `475`, `547`).
    - (A2) The three surfaces plus `__TEXT` (`0x8000` bytes, `Vane/Hwx.lean:494-496`) fit the
      512 MiB non-guard address space (`Vane/Hwx.lean:533-534`).
    - (B) Some strip exponent `k ∈ 5..8` (`Vane/Pe.lean:142-143`, `372`) fits the 2 MiB L2:
      otherwise `choosePeTiling` fails with "no legal ... PE tiling found" (`Vane/Pe.lean:399`).
      The footprint depends on which shape is hardware source 1: `xd`, or `zd` when `rev`
      (`Vane/Pe.lean:415-418`). -/
def PeTwoSrcSupported (tgt : Target) (xd zd : TensorDims) (rev : Bool) : Prop :=
  DimsInRange xd ∧ DimsInRange zd ∧
  (xd.c = zd.c ∨ xd.c = 1 ∨ zd.c = 1) ∧ (xd.h = zd.h ∨ xd.h = 1 ∨ zd.h = 1) ∧
  (xd.w = zd.w ∨ xd.w = 1 ∨ zd.w = 1) ∧
  -- (A1) the output surface fits a 256 MiB segment
  surfAlloc (bcastDims xd zd) ≤ 0x10000000 ∧
  -- (A2) three surfaces plus `__TEXT` fit the 512 MiB non-guard address space
  surfAlloc xd + surfAlloc zd + surfAlloc (bcastDims xd zd) + 0x8000 ≤ 0x20000000 ∧
  -- (B) some strip exponent fits the 2 MiB L2
  (let s1 := if rev = true then zd else xd
   let s2 := if rev = true then xd else zd
   peTwoSrcFits tgt (bcastDims xd zd) s1 s2 5 ∨ peTwoSrcFits tgt (bcastDims xd zd) s1 s2 6 ∨
   peTwoSrcFits tgt (bcastDims xd zd) s1 s2 7 ∨ peTwoSrcFits tgt (bcastDims xd zd) s1 s2 8)

/-- The explicit domain on which `compilePe` (default tiling) must succeed, for every op.
    A chain needs at least one constant ("PE chain requires at least one of inScale, bias, or
    scale", `Vane/Pe.lean:410-411`); the constants themselves are unconstrained. A binary op
    ignores the primary dims `d` (`Vane/Pe.lean:413-418`, `624-628`). -/
def PeSupported (tgt : Target) (op : PeOp) (d : TensorDims) : Prop :=
  match op with
  | .abs => PeOneSrcSupported tgt d
  | .square => PeOneSrcSupported tgt d
  | .chain inScale bias scale =>
    (inScale.isSome = true ∨ bias.isSome = true ∨ scale.isSome = true) ∧ PeOneSrcSupported tgt d
  | .binary _ xd zd rev => PeTwoSrcSupported tgt xd zd rev

instance (d : TensorDims) : Decidable (DimsInRange d) := by
  unfold DimsInRange; infer_instance

instance (tgt : Target) (d : TensorDims) : Decidable (PeOneSrcSupported tgt d) := by
  unfold PeOneSrcSupported; infer_instance

instance (tgt : Target) (o s1 s2 : TensorDims) (k : Nat) : Decidable (peTwoSrcFits tgt o s1 s2 k) := by
  unfold peTwoSrcFits; infer_instance

instance (tgt : Target) (xd zd : TensorDims) (rev : Bool) : Decidable (PeTwoSrcSupported tgt xd zd rev) := by
  unfold PeTwoSrcSupported; infer_instance

instance (tgt : Target) (op : PeOp) (d : TensorDims) : Decidable (PeSupported tgt op d) := by
  unfold PeSupported; split <;> infer_instance

/-- T: `compilePe` (default tiling) succeeds on every input in `PeSupported`. -/
def T_pe : Prop :=
  ∀ (tgt : Target) (op : PeOp) (d : TensorDims),
    PeSupported tgt op d → ∃ c, compilePe tgt op d = .ok c

/-! ### `PeSupported` agrees with `PeCoreSupported` on `abs` and `square` -/

theorem peSupported_abs_iff (tgt : Target) (d : TensorDims) :
    PeSupported tgt .abs d ↔ PeCoreSupported tgt .abs d := by
  simp [PeSupported, PeOneSrcSupported, PeCoreSupported]

theorem peSupported_square_iff (tgt : Target) (d : TensorDims) :
    PeSupported tgt .square d ↔ PeCoreSupported tgt .square d := by
  simp [PeSupported, PeOneSrcSupported, PeCoreSupported]

/-! ### Sanity examples for `PeSupported` -/

example : PeSupported .h17 .abs { c := 8, h := 8, w := 16 } := by decide
example : ¬ PeSupported .h17 .abs { c := 32737, h := 1, w := 32 } := by decide
-- Chain: any constants, including non-finite ones, but at least one.
example : PeSupported .h16 (.chain none (some 0x3c00) none) { c := 4, h := 8, w := 56 } := by decide
example : PeSupported .h17 (.chain (some 0x7c01) (some 0xffff) (some 0x0001)) { c := 1, h := 1, w := 1 } := by decide
example : ¬ PeSupported .h17 (.chain none none none) { c := 1, h := 1, w := 1 } := by decide
example : ¬ PeSupported .h17 (.chain none (some 0) none) { c := 32737, h := 1, w := 32 } := by decide
-- Binary: equal shapes, broadcast on each axis, `rev`; the primary dims are ignored.
example : PeSupported .h17 (.binary .add ⟨4, 8, 16⟩ ⟨4, 8, 16⟩ false) ⟨0, 0, 0⟩ := by decide
example : PeSupported .h16 (.binary .sub ⟨4, 1, 16⟩ ⟨1, 8, 1⟩ true) ⟨1, 1, 1⟩ := by decide
example : PeSupported .h16 (.binary .max ⟨1, 1, 2000⟩ ⟨3, 5, 2000⟩ false) ⟨1, 1, 1⟩ := by decide
example : ¬ PeSupported .h17 (.binary .mul ⟨4, 8, 16⟩ ⟨4, 8, 2⟩ false) ⟨4, 8, 16⟩ := by decide
example : ¬ PeSupported .h17 (.binary .min ⟨0, 8, 16⟩ ⟨1, 8, 16⟩ false) ⟨1, 8, 16⟩ := by decide
-- (A1): a 272 MiB output from two small inputs.
example : ¬ PeSupported .h17 (.binary .add ⟨65535, 1, 1⟩ ⟨1, 65, 32⟩ false) ⟨1, 1, 1⟩ := by decide
example : PeSupported .h17 (.binary .add ⟨65535, 1, 1⟩ ⟨1, 64, 32⟩ false) ⟨1, 1, 1⟩ := by decide

end Vane.Spec
