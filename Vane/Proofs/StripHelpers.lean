module

public import Vane.Tiling

public section

/-!
# Shared Ceiling-Division & Strip-Band Arithmetic Helpers

Minimal-import (`Vane.Tiling` only) lemmas shared across `BackendPass`, `BackendWStripDag`,
and `BackendStripDag` without pulling heavy DAG/pass proof modules into each other's closures.
-/

namespace Vane.Proofs.StripHelpers

open Vane.Tiling

theorem ceilDiv_eq_of_pos (a b : Nat) (hb : b > 0) :
    ceilDiv a b = (a + b - 1) / b := by
  unfold ceilDiv; simp [Nat.ne_of_gt hb]

theorem ceilDiv_mul_ge {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  rw [ceilDiv_eq_of_pos a b hb]
  have h1 := Nat.div_add_mod' (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  omega

theorem stripOutBand_lt_full {hFull hOut s : Nat} (hb : 0 < hOut)
    (hs : s < ceilDiv hFull hOut) : s * hOut < hFull := by
  rw [ceilDiv_eq_of_pos hFull hOut hb] at hs
  have h1 := Nat.mul_le_mul_right hOut (Nat.succ_le_of_lt hs)
  have h2 := Nat.div_mul_le_self (hFull + hOut - 1) hOut
  rw [Nat.succ_mul] at h1
  omega

end Vane.Proofs.StripHelpers
