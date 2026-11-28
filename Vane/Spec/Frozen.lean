import Vane.Pe
import Vane.Verify
import Vane.Spec.Machine
import Vane.Spec.Semantics

/-!
# Core v0 frozen statements (spec-owned, frozen)

Statements about the real single-task PE compiler `Vane.Pe.compilePe`, for the unary ops
`abs` and `square`. They are definitions (`Prop`s), not theorems; the proofs live elsewhere
and may not edit this file.

- `S_v0`: whenever `compilePe` succeeds, running the program in the machine model computes
  the op on every element (for every scalar instance, fp16 and exact alike).
- `S_v0'`: the same for an arbitrary `tilingOverride`.
- `T_v0`: `compilePe` succeeds on every input in `PeCoreSupported`.
- `S0_v0`: every program `compilePe` returns is accepted by the verifier.
-/

namespace Vane.Spec

open Vane.Binary
open Vane.TaskStream
open Vane.Pe
open Vane.Verify
open Vane.Spec.Machine

/-- S: soundness of `compilePe` (default tiling) against the machine model. -/
def S_v0 : Prop :=
  ∀ (tgt : Target) (op : PeOp) (d : TensorDims) (c : CompiledPe),
    compilePe tgt op d = .ok c → (op = .abs ∨ op = .square) →
    ∀ {α : Type} [PeScalar α] (x : Tensor α d),
      ∃ y, Machine.run c.hwx c.info #[surfaceOf d x] = .ok #[y] ∧
        ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
          elem d y ch r col = peUnarySem op (x ch r col)

/-- S': `S_v0` for an arbitrary `tilingOverride`, so hand-picked tilings are covered too. -/
def S_v0' : Prop :=
  ∀ (tgt : Target) (op : PeOp) (d : TensorDims) (ov : Option PeTiling) (c : CompiledPe),
    compilePe tgt op d ov = .ok c → (op = .abs ∨ op = .square) →
    ∀ {α : Type} [PeScalar α] (x : Tensor α d),
      ∃ y, Machine.run c.hwx c.info #[surfaceOf d x] = .ok #[y] ∧
        ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
          elem d y ch r col = peUnarySem op (x ch r col)

/-- The explicit domain on which `compilePe` must succeed for `abs` and `square`.

    Beyond the op and the `1..65535` bounds on `C, H, W` (`Vane/Pe.lean:156-160`), two
    conjuncts, each excluding one specific `compilePe` failure:

    (A) Address space. `compilePe` builds an input and an output surface of
        `span = C * H * alignUp (2 * W) 64` bytes, each allocated `alignUp span 0x4000`
        (`Vane/Program.lean:75-79`). `emitHwx` rejects programs whose 16 KiB-rounded non-guard
        segments exceed 512 MiB ("total non-guard VM size ... exceeds 512 MiB",
        `Vane/Hwx.lean:534`); for a single PE task those are the two surfaces plus
        `__TEXT`, which is `0x8000` bytes (task stream padded to 64 bytes, then the 16 KiB
        `__TEXT,__const`, rounded to 16 KiB: `Vane/Hwx.lean:494-496`). This conjunct also
        implies the per-surface 256 MiB limit and that the DMA plane strides fit in `UInt32`
        (`Vane/Pe.lean:470`).

    (B) L2 capacity. `choosePeTiling` fails with "no legal ... PE tiling found"
        (`Vane/Pe.lean:399`) iff no `k ∈ 5..9` (`Vane/Pe.lean:372`) fits the 2 MiB L2 at tile
        height 1 (`Vane/Pe.lean:316`, `328`; the footprint grows with the tile height).
        With `aw = alignUp W 8`, the 1-source footprint at tile height 1 is
        `alignUp (C * row) 64 + res` with `row = 2 * min aw (max (2^k) 32)`
        (`Vane/Pe.lean:236-270`), where `res = alignUp (max 2048 (min C 4 * row)) 64 = 2048` in direct mode for `k ≤ 6`
        (`row ≤ 128`) and `res = C * row` in staged mode.
        `row` grows with `k`, so the smallest footprint is at `k = 5` (`row = 2 * min aw 32`),
        except where `k = 5` is staged: on targets with `peForbidK5LastStrip24`
        (`Vane/Pe.lean:193`), when `aw > 32` and the last 32-pixel strip is 24 wide
        (`aw % 32 = 24`). There `k = 5` costs `64C + 64C = 128C`, and `k = 6`
        (`row = 2 * min aw 64`, direct) is the only other candidate that can be smaller. -/
def PeCoreSupported (tgt : Target) (op : PeOp) (d : TensorDims) : Prop :=
  (op = .abs ∨ op = .square) ∧
  1 ≤ d.c ∧ d.c ≤ 65535 ∧ 1 ≤ d.h ∧ d.h ≤ 65535 ∧ 1 ≤ d.w ∧ d.w ≤ 65535 ∧
  -- (A) two surfaces plus `__TEXT` fit the 512 MiB non-guard address space
  2 * alignUp (d.c * d.h * alignUp (2 * d.w) 64) 0x4000 + 0x8000 ≤ 0x20000000 ∧
  -- (B) the cheapest 1-source tiling fits the 2 MiB L2
  (if tgt.profile.peForbidK5LastStrip24 = true ∧ alignUp d.w 8 > 32 ∧ alignUp d.w 8 % 32 = 24 then
     128 * d.c ≤ 0x200000 ∨ alignUp (d.c * (2 * min (alignUp d.w 8) 64)) 64 + 2048 ≤ 0x200000
   else
     alignUp (d.c * (2 * min (alignUp d.w 8) 32)) 64 + 2048 ≤ 0x200000)

instance (tgt : Target) (op : PeOp) (d : TensorDims) : Decidable (PeCoreSupported tgt op d) := by
  unfold PeCoreSupported
  infer_instance

/-- T: `compilePe` (default tiling) succeeds on every input in `PeCoreSupported`. -/
def T_v0 : Prop :=
  ∀ (tgt : Target) (op : PeOp) (d : TensorDims),
    PeCoreSupported tgt op d → ∃ c, compilePe tgt op d = .ok c

/-- S0: every program `compilePe` returns is accepted by the static verifier. -/
def S0_v0 : Prop :=
  ∀ (tgt : Target) (op : PeOp) (d : TensorDims) (c : CompiledPe),
    compilePe tgt op d = .ok c →
      ∃ fps, verifyHwxTasks c.hwx c.info (requireKnownTask := true) = .ok fps

/-! ### Sanity examples for `PeCoreSupported` -/

-- Shapes from the existing PE tests (`Test/Main.lean`).
example : PeCoreSupported .h17 .abs { c := 8, h := 8, w := 16 } := by decide
example : PeCoreSupported .h16 .square { c := 4, h := 8, w := 16 } := by decide
example : PeCoreSupported .h16 .abs { c := 4, h := 8, w := 56 } := by decide
example : PeCoreSupported .h17 .square { c := 4, h := 4, w := 4 } := by decide
-- Direct, single strip (`W ≤ 512`, full height) and direct, many strips (`W > 512`).
example : PeCoreSupported .h17 .abs { c := 1, h := 1, w := 1 } := by decide
example : PeCoreSupported .h17 .abs { c := 2, h := 3, w := 2000 } := by decide
-- Direct, many row tiles (`C * row` too large for full height).
example : PeCoreSupported .h16 .square { c := 512, h := 64, w := 64 } := by decide
-- Staged (H16, `aw % 32 = 24`) at `k = 5`, and the `k = 6` fallback beyond `128 C`.
example : PeCoreSupported .h16 .abs { c := 16384, h := 1, w := 56 } := by decide
example : PeCoreSupported .h16 .abs { c := 18000, h := 1, w := 56 } := by decide
example : ¬ PeCoreSupported .h16 .abs { c := 16385, h := 1, w := 88 } := by decide
-- Boundaries.
example : PeCoreSupported .h17 .abs { c := 32736, h := 1, w := 32 } := by decide
example : ¬ PeCoreSupported .h17 .abs { c := 32737, h := 1, w := 32 } := by decide
example : ¬ PeCoreSupported .h17 .abs { c := 1, h := 65535, w := 65535 } := by decide
example : ¬ PeCoreSupported .h17 (.chain none (some 0) none) { c := 1, h := 1, w := 1 } := by decide

end Vane.Spec
