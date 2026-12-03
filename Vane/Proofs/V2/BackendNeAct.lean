import Vane.Spec.FrozenBackendNeAct
import Vane.Backend.ValidateNeAct
import Vane.Backend.SyncAndEmit
import Vane.Proofs.V2.BackendPe

/-!
# Verified Translation Validation soundness for C2 single-task standalone NE activation compilation

Proves `Vane.Proofs.V2.backend_neact_sound : Vane.Spec.S_c2_neAct` (and its unfolded form
`Vane.Proofs.V2.s_c2_neact_unfolded`) by composing:
1. `pwlLut_eval_eq_op`: for each of the 8 exact PWL LUT ops, `PwlLut.eval` on the validated
   128-byte hardware LUT table agrees bit-for-bit with the mathematical `NeActOpDesc.eval`
   for every `u : UInt16` (pure `UInt16`/`Int` proof, zero `Float` reasoning).
2. `validateSingleNeActHwx_sound`: any `(hwx, info)` accepted by
   `ValidateNeAct.validateSingleNeActHwx` for a `SingleNeActAneProgram` executes cleanly under
   `Vane.Spec.Machine.runNeAct` and computes `Vane.Spec.neActAneSem` at every output coordinate.
3. `compileAneProgram_neact_validated`: every single-task `.ok` return path of
   `SyncAndEmit.compileAneProgram` passes through `finalizeAneCompile`, hence satisfies
   `ValidateNeAct.validateSingleNeActHwx`.
-/

namespace Vane.Proofs.V2

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Lut
open Vane.Ane
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine

-- ============================================================================
-- 1. Pure `UInt16`/`Int` Lemmas for `neNorm`, `f16Ord`, and `PwlLut.eval`
-- ============================================================================

private theorem u16_and_7fff_toNat (u : UInt16) : (u &&& 0x7fff).toNat = u.toNat % 32768 := by
  rw [UInt16.toNat_and]
  have h : (0x7fff : UInt16).toNat = 2 ^ 15 - 1 := by decide
  rw [h, Nat.and_two_pow_sub_one_eq_mod]

private theorem testBit_32768 (k : Nat) : (32768 : Nat).testBit k = decide (k = 15) := by
  rcases Nat.lt_or_ge k 16 with hk | hk
  · have h : ∀ j : Fin 16, (32768 : Nat).testBit j.val = decide (j.val = 15) := by decide
    exact h ⟨k, hk⟩
  · have hlt : (32768 : Nat) < 2 ^ k :=
      Nat.lt_of_lt_of_le (by decide : 32768 < 2 ^ 16) (Nat.pow_le_pow_right (by omega) hk)
    rw [Nat.testBit_lt_two_pow hlt]; simp; omega

private theorem testBit_31744 (k : Nat) : (31744 : Nat).testBit k = decide (10 ≤ k ∧ k < 15) := by
  rcases Nat.lt_or_ge k 16 with hk | hk
  · have h : ∀ j : Fin 16, (31744 : Nat).testBit j.val = decide (10 ≤ j.val ∧ j.val < 15) := by decide
    exact h ⟨k, hk⟩
  · have hlt : (31744 : Nat) < 2 ^ k :=
      Nat.lt_of_lt_of_le (by decide : 31744 < 2 ^ 16) (Nat.pow_le_pow_right (by omega) hk)
    rw [Nat.testBit_lt_two_pow hlt]; simp; omega

private theorem testBit_64512 (k : Nat) : (64512 : Nat).testBit k = decide (10 ≤ k ∧ k < 16) := by
  rcases Nat.lt_or_ge k 16 with hk | hk
  · have h : ∀ j : Fin 16, (64512 : Nat).testBit j.val = decide (10 ≤ j.val ∧ j.val < 16) := by decide
    exact h ⟨k, hk⟩
  · have hlt : (64512 : Nat) < 2 ^ k :=
      Nat.lt_of_lt_of_le (by decide : 64512 < 2 ^ 16) (Nat.pow_le_pow_right (by omega) hk)
    rw [Nat.testBit_lt_two_pow hlt]; simp; omega

private theorem u16_and_8000_toNat (u : UInt16) :
    (u &&& 0x8000).toNat = if u.toNat < 32768 then 0 else 32768 := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  rw [UInt16.toNat_and]
  have hmask : (0x8000 : UInt16).toNat = 32768 := by decide
  rw [hmask]
  by_cases hs : u.toNat < 32768
  · simp only [hs, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, testBit_32768, Nat.zero_testBit]
    by_cases hk : k = 15
    · subst hk
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hd : u.toNat / 2 ^ 15 = 0 := by omega
      simp [hd]
    · simp [hk]
  · simp only [hs, ↓reduceIte]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, testBit_32768]
    by_cases hk : k = 15
    · subst hk
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hd : u.toNat / 2 ^ 15 = 1 := by omega
      simp [hd]
    · simp [hk]

private theorem u16_and_8000_ne_zero (u : UInt16) :
    ((u &&& 0x8000) != 0) = decide (32768 ≤ u.toNat) := by
  have h := u16_and_8000_toNat u
  by_cases hlt : u.toNat < 32768
  · have h0 : u &&& 0x8000 = 0 :=
      UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by simpa [hlt] using h))
    have hge : ¬(32768 ≤ u.toNat) := by omega
    simp [h0, hge]
  · have hge : 32768 ≤ u.toNat := by omega
    have hne : u &&& 0x8000 ≠ 0 := by
      intro heq
      have h0 : (u &&& 0x8000).toNat = 0 := by rw [heq]; rfl
      rw [h] at h0; simp [hlt] at h0
    simp [bne_iff_ne, hne, hge]

private theorem testBit_ge_31744 {n : Nat} :
    (∀ k, 10 ≤ k ∧ k < 15 → n.testBit k = true) ↔ 31744 ≤ n % 32768 := by
  have h1014 : ∀ k, 10 ≤ k ∧ k < 15 → (n.testBit k = true ↔ ((n % 32768) / 1024).testBit (k - 10) = true) := by
    intro k ⟨h1, h2⟩
    simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
    have hk : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  have hFin : ∀ q : Fin 32, (∀ j : Fin 5, q.val.testBit j.val = true) ↔ q.val = 31 := by decide
  have hqLt : (n % 32768) / 1024 < 32 := by omega
  constructor
  · intro hall
    have hq : (n % 32768) / 1024 = 31 := (hFin ⟨_, hqLt⟩).mp fun j =>
      (h1014 (j.val + 10) ⟨by omega, by omega⟩).mp (hall (j.val + 10) ⟨by omega, by omega⟩)
    omega
  · intro hge k hk
    have hq : (n % 32768) / 1024 = 31 := by omega
    exact (h1014 k hk).mpr ((hFin ⟨_, hqLt⟩).mpr hq ⟨k - 10, by omega⟩)

private theorem u16_and_7c00_eq_iff (u : UInt16) :
    ((u &&& 0x7c00) == 0x7c00) = decide (31744 ≤ u.toNat % 32768) := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  have hbits : ∀ k, (u.toNat &&& 31744).testBit k = (31744 : Nat).testBit k ↔
      (10 ≤ k ∧ k < 15 → u.toNat.testBit k = true) := by
    intro k
    rw [Nat.testBit_and, testBit_31744]
    by_cases hk : 10 ≤ k ∧ k < 15 <;> simp [hk]
  have heq : (u &&& 0x7c00 = 0x7c00) ↔ 31744 ≤ u.toNat % 32768 := by
    rw [← testBit_ge_31744]
    constructor
    · intro h k hk
      have hnat : u.toNat &&& 31744 = 31744 := by
        have := congrArg UInt16.toNat h
        simpa [UInt16.toNat_and] using this
      exact (hbits k).mp (by rw [hnat]) hk
    · intro hall
      apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      change (u &&& 0x7c00).toNat = (0x7c00 : UInt16).toNat
      rw [UInt16.toNat_and]
      apply Nat.eq_of_testBit_eq; intro k
      exact (hbits k).mpr (hall k)
  by_cases h : 31744 ≤ u.toNat % 32768
  · simp [heq.mpr h, h]
  · have hu : u &&& 0x7c00 ≠ 0x7c00 := fun h' => h (heq.mp h')
    simp [hu, h]

private theorem u16_and_fc00_of_ge (u : UInt16) (hge : 31744 ≤ u.toNat % 32768) :
    u &&& 0xfc00 = if u.toNat < 32768 then 0x7c00 else 0xfc00 := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  have hall := testBit_ge_31744.mpr hge
  apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
  by_cases hs : u.toNat < 32768
  · simp only [hs, ↓reduceIte]
    change (u &&& 0xfc00).toNat = (0x7c00 : UInt16).toNat
    rw [UInt16.toNat_and]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, show (0xfc00 : UInt16).toNat = 64512 by decide,
      show (0x7c00 : UInt16).toNat = 31744 by decide, testBit_64512, testBit_31744]
    by_cases h1 : 10 ≤ k ∧ k < 15
    · simp [h1, hall k h1, show 10 ≤ k ∧ k < 16 by omega]
    · by_cases h15 : k = 15
      · subst h15
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hd : u.toNat / 2 ^ 15 = 0 := by omega
        simp [hd]
      · have hnot : ¬(10 ≤ k ∧ k < 16) := by omega
        simp [h1, hnot]
  · simp only [hs, ↓reduceIte]
    change (u &&& 0xfc00).toNat = (0xfc00 : UInt16).toNat
    rw [UInt16.toNat_and]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, show (0xfc00 : UInt16).toNat = 64512 by decide, testBit_64512]
    by_cases h1 : 10 ≤ k ∧ k < 15
    · simp [hall k h1, show 10 ≤ k ∧ k < 16 by omega]
    · by_cases h15 : k = 15
      · subst h15
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hd : u.toNat / 2 ^ 15 = 1 := by omega
        simp [hd]
      · have hnot : ¬(10 ≤ k ∧ k < 16) := by omega
        simp [hnot]

private theorem f16Ord_eq (u : UInt16) :
    f16Ord u = if u.toNat < 32768 then (u.toNat : Int) else -((u.toNat - 32768 : Nat) : Int) := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  unfold f16Ord
  rw [u16_and_7fff_toNat, u16_and_8000_ne_zero]
  by_cases hs : u.toNat < 32768
  · have hge : ¬(32768 ≤ u.toNat) := by omega
    have hmod : u.toNat % 32768 = u.toNat := Nat.mod_eq_of_lt hs
    simp [hs, hge, hmod]
  · have hge : 32768 ≤ u.toNat := by omega
    have hmod : u.toNat % 32768 = u.toNat - 32768 := by omega
    simp [hs, hge, hmod]

private theorem neNorm_cases (u : UInt16) :
    let x := neNorm u
    x = 0x0000 ∨ x = 0x7c00 ∨ x = 0xfc00 ∨
    (1 ≤ x.toNat ∧ x.toNat ≤ 31743) ∨
    (32769 ≤ x.toNat ∧ x.toNat ≤ 64511) := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  dsimp only
  unfold neNorm
  by_cases hnz : u == 0x8000
  · simp [hnz]
  · simp only [hnz, Bool.false_eq_true, ↓reduceIte]
    have hne : u.toNat ≠ 32768 := by
      intro h; apply hnz
      have : u = 0x8000 := UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
      simp [this]
    rw [u16_and_7c00_eq_iff]
    by_cases hge : 31744 ≤ u.toNat % 32768
    · simp only [hge, decide_true, ↓reduceIte, u16_and_fc00_of_ge u hge]
      by_cases hs : u.toNat < 32768 <;> simp [hs]
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hz : u.toNat = 0
      · left; exact UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz)
      · by_cases hs : u.toNat < 32768
        · right; right; right; left; omega
        · right; right; right; right; omega

private theorem finiteNorm_ord_bounds {v : UInt16} (hv : isFiniteNormF16 v = true) :
    -31743 ≤ f16Ord v ∧ f16Ord v ≤ 31743 := by
  unfold isFiniteNormF16 f16IsFinite at hv
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hv
  rcases hv with ⟨hfin, _⟩
  have hlt : v.toNat < 65536 := v.toBitVec.isLt
  have h7c : ¬(31744 ≤ v.toNat % 32768) := by
    intro hge
    have hEq := u16_and_7c00_eq_iff v
    simp only [hge, decide_true] at hEq
    exact hfin (beq_iff_eq.mp hEq)
  rw [f16Ord_eq]
  split <;> omega

private theorem f16Ord_0 : f16Ord 0x0000 = 0 := by decide
private theorem f16Ord_posInf : f16Ord 0x7c00 = 31744 := by decide
private theorem f16Ord_negInf : f16Ord 0xfc00 = -31744 := by decide
private theorem f16Ord_negMinSub : f16Ord 0x8001 = -1 := by decide
private theorem f16Ord_posMinSub : f16Ord 0x0001 = 1 := by decide

private theorem pwl_unit_eval {lo hi outLo outHi f0 : UInt16} {u : UInt16} :
    ({ lo := lo, hi := hi, outLo := outLo, outHi := outHi, f0 := f0,
       ls := 0x3c00, rs := 0x3c00, mode := 0x0001 } : Machine.PwlLut).eval u =
    let x := neNorm u
    if f16Ord x ≤ f16Ord lo then outLo
    else if f16Ord hi ≤ f16Ord x then outHi
    else if x == 0x0000 then f0
    else x := by
  unfold Machine.PwlLut.eval
  simp only [show ((0x0001 : UInt16) == 0x0021) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    ge_iff_le]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> simp [show ((0x3c00 : UInt16) == 0x0000) = false from rfl]

private theorem pwl_upper_unbounded_eval {a outLo f0 : UInt16}
    (ha : isFiniteNormF16 a = true)
    (hf0 : ¬(f16Ord 0x0000 ≤ f16Ord a) → f0 = 0x0000) (u : UInt16) :
    ({ lo := a, hi := 0x7c00, outLo := outLo, outHi := 0x7c00, f0 := f0,
       ls := 0x3c00, rs := 0x3c00, mode := 0x0001 } : Machine.PwlLut).eval u =
    let x := neNorm u
    if f16Ord x ≤ f16Ord a then outLo else x := by
  have ⟨hALo, _⟩ := finiteNorm_ord_bounds ha
  rw [pwl_unit_eval]
  dsimp only
  by_cases hle : f16Ord (neNorm u) ≤ f16Ord a
  · simp [hle]
  · simp only [hle, ↓reduceIte, f16Ord_posInf]
    rcases neNorm_cases u with hx | hx | hx | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hx] at hle ⊢
      simp [f16Ord_0, hf0 hle]
    · simp [hx, f16Ord_posInf]
    · exfalso; rw [hx, f16Ord_negInf] at hle; omega
    · have hord : f16Ord (neNorm u) = ((neNorm u).toNat : Int) := by
        rw [f16Ord_eq]; split <;> omega
      have hne0 : (neNorm u == 0x0000) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at h1; exact absurd h1 (by decide)
      simp [hord, show ¬(31744 ≤ ((neNorm u).toNat : Int)) by omega, hne0]
    · have hord : f16Ord (neNorm u) = -(((neNorm u).toNat - 32768 : Nat) : Int) := by
        rw [f16Ord_eq]; split <;> omega
      have hne0 : (neNorm u == 0x0000) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at h1; exact absurd h1 (by decide)
      simp [hord, show ¬(31744 ≤ -(((neNorm u).toNat - 32768 : Nat) : Int)) by omega, hne0]

/-- Equivalence between the decoded 128-byte hardware PWL LUT evaluation and the high-level
    mathematical op semantics for all 8 LUT ops and all 65,536 fp16 bit patterns. -/
theorem pwlLut_eval_eq_op {op : NeActOpDesc} {pwl : Machine.PwlLut}
    (hValid : op.Valid) (hExp : expectedPwlLut? op = some pwl) (u : UInt16) :
    pwl.eval u = op.eval u := by
  cases op with
  | copy => simp [expectedPwlLut?] at hExp
  | relu => simp [expectedPwlLut?] at hExp
  | relu6 =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    rw [pwl_unit_eval]
    unfold NeActOpDesc.eval f16Clamp
    simp only [ge_iff_le]
    by_cases hle : f16Ord (neNorm u) ≤ f16Ord 0x0000
    · simp [hle]
    · by_cases hge : f16Ord 0x4600 ≤ f16Ord (neNorm u)
      · simp [hle, hge]
      · simp only [hle, hge, ↓reduceIte]
        split
        · next hz => exact (beq_iff_eq.mp hz).symm
        · rfl
  | clip lo hi =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    rw [pwl_unit_eval]
    unfold NeActOpDesc.eval f16Clamp
    simp only [ge_iff_le]
    by_cases hle : f16Ord (neNorm u) ≤ f16Ord lo
    · simp [hle]
    · by_cases hge : f16Ord hi ≤ f16Ord (neNorm u)
      · simp [hle, hge]
      · simp only [hle, hge, ↓reduceIte]
        split
        · next hz =>
          have hzEq : neNorm u = 0x0000 := beq_iff_eq.mp hz
          rw [hzEq] at hle hge ⊢
          simp [hle, hge]
        · rfl
  | abs =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    unfold Machine.PwlLut.eval NeActOpDesc.eval
    simp only [beq_self_eq_true, ↓reduceIte, ge_iff_le, f16Ord_negInf, f16Ord_posInf]
    rcases neNorm_cases u with hx | hx | hx | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [hx, show ((0x0000 : UInt16) &&& 0x7fff) = 0x0000 from rfl, f16Ord_0]
    · simp [hx, show ((0x7c00 : UInt16) &&& 0x7fff) = 0x7c00 from rfl, f16Ord_posInf]
    · simp [hx, show ((0xfc00 : UInt16) &&& 0x7fff) = 0x7c00 from rfl, f16Ord_posInf]
    · have haNat : (neNorm u &&& 0x7fff).toNat = (neNorm u).toNat := by
        rw [u16_and_7fff_toNat]; omega
      have hord : f16Ord (neNorm u &&& 0x7fff) = ((neNorm u).toNat : Int) := by
        rw [f16Ord_eq, haNat]; split <;> omega
      have hne0 : ((neNorm u &&& 0x7fff) == 0x0000) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq; have := congrArg UInt16.toNat heq; rw [haNat] at this
        have : (0x0000 : UInt16).toNat = 0 := rfl; omega
      have hs : (((neNorm u &&& 0x7fff) &&& 0x8000) != 0) = false := by
        rw [u16_and_8000_ne_zero, haNat]; simp; omega
      simp only [hord, show ¬(((neNorm u).toNat : Int) ≤ -31744) by omega,
        show ¬(31744 ≤ ((neNorm u).toNat : Int)) by omega, hne0, hs, Bool.false_eq_true,
        ↓reduceIte, show ((0x3c00 : UInt16) == 0x0000) = false from rfl, beq_self_eq_true]
    · have haNat : (neNorm u &&& 0x7fff).toNat = (neNorm u).toNat - 32768 := by
        rw [u16_and_7fff_toNat]; omega
      have hord : f16Ord (neNorm u &&& 0x7fff) = (((neNorm u).toNat - 32768 : Nat) : Int) := by
        rw [f16Ord_eq, haNat]; split <;> omega
      have hne0 : ((neNorm u &&& 0x7fff) == 0x0000) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq; have := congrArg UInt16.toNat heq; rw [haNat] at this
        have : (0x0000 : UInt16).toNat = 0 := rfl; omega
      have hs : (((neNorm u &&& 0x7fff) &&& 0x8000) != 0) = false := by
        rw [u16_and_8000_ne_zero, haNat]; simp; omega
      simp only [hord, show ¬((((neNorm u).toNat - 32768 : Nat) : Int) ≤ -31744) by omega,
        show ¬(31744 ≤ (((neNorm u).toNat - 32768 : Nat) : Int)) by omega, hne0, hs,
        Bool.false_eq_true, ↓reduceIte, show ((0x3c00 : UInt16) == 0x0000) = false from rfl,
        beq_self_eq_true]
  | sign =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    unfold Machine.PwlLut.eval NeActOpDesc.eval
    simp only [show ((0x0001 : UInt16) == 0x0021) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      ge_iff_le, f16Ord_negMinSub, f16Ord_posMinSub]
    rcases neNorm_cases u with hx | hx | hx | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [hx, f16Ord_0]
    · simp [hx, f16Ord_posInf]
    · simp [hx, f16Ord_negInf]
    · have hord : f16Ord (neNorm u) = ((neNorm u).toNat : Int) := by
        rw [f16Ord_eq]; split <;> omega
      simp only [hord, show ¬(((neNorm u).toNat : Int) ≤ -1) by omega,
        show (1 : Int) ≤ ((neNorm u).toNat : Int) by omega,
        show ¬(((neNorm u).toNat : Int) < 0) by omega,
        show ((neNorm u).toNat : Int) > 0 by omega, ↓reduceIte]
    · have hord : f16Ord (neNorm u) = -(((neNorm u).toNat - 32768 : Nat) : Int) := by
        rw [f16Ord_eq]; split <;> omega
      simp only [hord, show -(((neNorm u).toNat - 32768 : Nat) : Int) ≤ -1 by omega,
        show -(((neNorm u).toNat - 32768 : Nat) : Int) < 0 by omega, ↓reduceIte]
  | threshold a =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    exact pwl_upper_unbounded_eval hValid (fun h => by simp [h]) u
  | thresholdedRelu a =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    exact pwl_upper_unbounded_eval hValid (fun _ => rfl) u
  | clampMax v =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    exact pwl_upper_unbounded_eval hValid (fun h => by simp [h]) u
  | clampMin v =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    have ⟨hVLo, hVHi⟩ := finiteNorm_ord_bounds hValid
    rw [pwl_unit_eval]
    unfold NeActOpDesc.eval
    simp only [ge_iff_le, f16Ord_negInf]
    rcases neNorm_cases u with hx | hx | hx | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hx]
      simp only [f16Ord_0, show ¬((0 : Int) ≤ -31744) by omega, beq_self_eq_true, ↓reduceIte]
      by_cases hge : f16Ord v ≤ 0
      · simp [hge]
      · simp [hge]
    · rw [hx]
      have hge : f16Ord v ≤ 31744 := by omega
      simp [f16Ord_posInf, hge]
    · rw [hx]
      have hnge : ¬(f16Ord v ≤ -31744) := by omega
      simp [f16Ord_negInf, hnge]
    · have hord : f16Ord (neNorm u) = ((neNorm u).toNat : Int) := by
        rw [f16Ord_eq]; split <;> omega
      have hne0 : (neNorm u == 0x0000) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at h1; exact absurd h1 (by decide)
      by_cases hge : f16Ord v ≤ f16Ord (neNorm u)
      · rw [hord] at hge
        simp only [hord, show ¬(((neNorm u).toNat : Int) ≤ -31744) by omega, hge, ↓reduceIte]
      · rw [hord] at hge
        simp only [hord, show ¬(((neNorm u).toNat : Int) ≤ -31744) by omega, hge, hne0,
          Bool.false_eq_true, ↓reduceIte]
    · have hord : f16Ord (neNorm u) = -(((neNorm u).toNat - 32768 : Nat) : Int) := by
        rw [f16Ord_eq]; split <;> omega
      have hne0 : (neNorm u == 0x0000) = false := by
        simp only [beq_eq_false_iff_ne]; intro heq; rw [heq] at h1; exact absurd h1 (by decide)
      by_cases hge : f16Ord v ≤ f16Ord (neNorm u)
      · rw [hord] at hge
        simp only [hord, show ¬(-(((neNorm u).toNat - 32768 : Nat) : Int) ≤ -31744) by omega,
          hge, ↓reduceIte]
      · rw [hord] at hge
        simp only [hord, show ¬(-(((neNorm u).toNat - 32768 : Nat) : Int) ≤ -31744) by omega,
          hge, hne0, Bool.false_eq_true, ↓reduceIte]

-- ============================================================================
-- 2. Soundness of `validateSingleNeActHwx`
-- ============================================================================

private theorem except_bind_ok' {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem guardOk_ok' {c : Bool} {msg : String} (h : guardOk c msg = .ok ()) : c = true := by
  unfold guardOk at h; cases c <;> first | rfl | cases h

private theorem requireSome_ok' {α : Type} {o : Option α} {msg : String} {a : α}
    (h : requireSome o msg = .ok a) : o = some a := by
  unfold requireSome at h; cases o with | none => cases h | some _ => cases h; rfl

private theorem validateSingleNeActHwx_sound_desc
    (aneIn : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (desc : SingleNeActAneDesc) (hValid : desc.Valid)
    (hDesc : extractSingleNeActAne? aneIn = some desc)
    (hVal : validateSingleNeActHwx aneIn hwx info = .ok ())
    (x : Tensor UInt16 desc.dims) :
    ∃ y, Machine.runNeAct hwx info #[surfaceOf desc.dims x] = .ok #[y] ∧
      ∀ (ch : Fin desc.dims.c) (r : Fin desc.dims.h) (col : Fin desc.dims.w),
        elem desc.dims y ch r col = some (desc.op.eval (x ch r col)) := by
  unfold validateSingleNeActHwx at hVal
  rw [hDesc] at hVal
  obtain ⟨text, hSlice, hVal⟩ := except_bind_ok' hVal
  obtain ⟨tasks, hDecode, hVal⟩ := except_bind_ok' hVal
  obtain ⟨task, hT0, hVal⟩ := except_bind_ok' hVal; have hT0 := requireSome_ok' hT0
  obtain ⟨_, hTsz, hVal⟩ := except_bind_ok' hVal; have hTsz := beq_iff_eq.mp (guardOk_ok' hTsz)
  dsimp only at hVal
  obtain ⟨_, hNodupB, hVal⟩ := except_bind_ok' hVal; have hNodupB := guardOk_ok' hNodupB
  obtain ⟨_, hCls, hVal⟩ := except_bind_ok' hVal
  have hCls : (classifyTask task != .neAct) = false := by simp [bne, guardOk_ok' hCls]
  obtain ⟨dwW, hDwReg, hVal⟩ := except_bind_ok' hVal
  obtain ⟨pgi, hDwDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨_, hPgi, hVal⟩ := except_bind_ok' hVal; have hPgi := beq_iff_eq.mp (guardOk_ok' hPgi)
  obtain ⟨ncW, hNcReg, hVal⟩ := except_bind_ok' hVal
  obtain ⟨kind, hKindDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨wide, hWideDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨_, hNcOk, hVal⟩ := except_bind_ok' hVal
  have hNcOk := guardOk_ok' hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
  obtain ⟨ntW, hNtReg, hVal⟩ := except_bind_ok' hVal
  obtain ⟨ocg, hOcgDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨_, hOcg, hVal⟩ := except_bind_ok' hVal; have hOcg := beq_iff_eq.mp (guardOk_ok' hOcg)
  obtain ⟨opW, hOpReg, hVal⟩ := except_bind_ok' hVal
  obtain ⟨noSh, hNoShDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨relu, hReluDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨lut, hLutDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨_, hNoSh, hVal⟩ := except_bind_ok' hVal; have hNoSh := beq_iff_eq.mp (guardOk_ok' hNoSh)
  obtain ⟨scW, hScReg, hVal⟩ := except_bind_ok' hVal
  obtain ⟨scV, hScDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨_, hSc, hVal⟩ := except_bind_ok' hVal; have hSc := beq_iff_eq.mp (guardOk_ok' hSc)
  cases hExp : expectedPwlLut? desc.op with
  | none =>
    simp only [hExp] at hVal
    obtain ⟨_, hBits, hOne⟩ := except_bind_ok' hVal
    have hBits := guardOk_ok' hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
    rcases hBits with ⟨hLut0, hReluEq⟩
    cases hop : desc.op with
    | copy =>
      simp only [hop] at hReluEq
      obtain ⟨y, hyRun, hyElem⟩ := validateOneSrc_sound info task.writes Machine.neActRegs desc.dims
        hOne neNorm x
      refine ⟨y, ?_, fun ch r col => by simpa [hop, NeActOpDesc.eval] using hyElem ch r col⟩
      unfold Machine.runNeAct
      simp only [hSlice, hDecode, hT0, hTsz, hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec,
        hWideDec, hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
        hLutDec, hLut0, hReluEq, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
        Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
        show ((0 : UInt32) == 1) = false from rfl, ↓reduceIte, bind, Except.bind]
      exact hyRun
    | relu =>
      simp only [hop] at hReluEq
      obtain ⟨y, hyRun, hyElem⟩ := validateOneSrc_sound info task.writes Machine.neActRegs desc.dims
        hOne neRelu x
      refine ⟨y, ?_, fun ch r col => by simpa [hop, NeActOpDesc.eval] using hyElem ch r col⟩
      unfold Machine.runNeAct
      simp only [hSlice, hDecode, hT0, hTsz, hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec,
        hWideDec, hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
        hLutDec, hLut0, hReluEq, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
        Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
        show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
        Bool.and_false, ↓reduceIte, bind, Except.bind]
      exact hyRun
    | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _ =>
      simp [hop, expectedPwlLut?] at hExp
  | some expPwl =>
    simp only [hExp] at hVal
    obtain ⟨_, hBits, hVal⟩ := except_bind_ok' hVal
    have hBits := guardOk_ok' hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
    rcases hBits with ⟨hLut1, hRelu0⟩
    obtain ⟨pwl, hLutDecTbl, hVal⟩ := except_bind_ok' hVal
    obtain ⟨_, hPwlEq, hOne⟩ := except_bind_ok' hVal
    have hPwlEq := beq_iff_eq.mp (guardOk_ok' hPwlEq)
    subst hPwlEq
    obtain ⟨y, hyRun, hyElem⟩ := validateOneSrc_sound info task.writes Machine.neActLutRegs desc.dims
      hOne pwl.eval x
    refine ⟨y, ?_, fun ch r col => by
      rw [hyElem ch r col, pwlLut_eval_eq_op hValid.2.2.2 hExp]⟩
    unfold Machine.runNeAct
    simp only [hSlice, hDecode, hT0, hTsz, hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec,
      hWideDec, hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
      hLutDec, hLut1, hRelu0, hScReg, hScDec, hSc, hLutDecTbl, bne_self_eq_false, beq_self_eq_true,
      Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
      show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
      Bool.false_and, ↓reduceIte, bind, Except.bind]
    exact hyRun

/-- Reusable Translation Validator soundness theorem: whenever `validateSingleNeActHwx` accepts
    `(aneIn, hwx, info)` and `aneIn` is a `SingleNeActAneProgram`, `Machine.runNeAct` succeeds
    and computes `neActAneSem` at every coordinate. -/
theorem validateSingleNeActHwx_sound
    (aneIn : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (hVal : validateSingleNeActHwx aneIn hwx info = .ok ())
    (h : SingleNeActAneProgram aneIn)
    (x : Tensor UInt16 (neActAneDims aneIn h)) :
    ∃ y, Machine.runNeAct hwx info #[surfaceOf (neActAneDims aneIn h) x] = .ok #[y] ∧
      ∀ (ch : Fin (neActAneDims aneIn h).c) (r : Fin (neActAneDims aneIn h).h)
        (col : Fin (neActAneDims aneIn h).w),
        elem (neActAneDims aneIn h) y ch r col = some (neActAneSem aneIn h x ch r col) :=
  validateSingleNeActHwx_sound_desc aneIn hwx info
    (singleNeActAneDesc aneIn h) (singleNeActAneDesc_valid aneIn h)
    (Option.some_get h).symm hVal x

-- ============================================================================
-- 3. `compileAneProgram` Validation Gate & End-to-End `S_c2_neAct`
-- ============================================================================

private theorem finalizeAneCompile_neact_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = 1) :
    validateSingleNeActHwx aneIn cm.hwx cm.info = .ok () := by
  unfold finalizeAneCompile at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  by_cases h1 : (c.verifySummary.total == 1) = true
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := except_bind_ok' h
    obtain ⟨_, hVal, h⟩ := except_bind_ok' h
    split at h
    · split at h <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok' h; cases hPure; exact hVal)
    · split at h
      · split at h <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok' h; cases hPure; exact hVal)
      · cases h; exact hVal
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · split at h <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok' h; cases hPure; simp [htot] at h1)
    · split at h
      · split at h <;> (obtain ⟨_, _, hPure⟩ := except_bind_ok' h; cases hPure; simp [htot] at h1)
      · cases h; simp [htot] at h1

/-- Every single-task `.ok (aneOut, cm)` returned by `compileAneProgram aneIn` has passed
    `validateSingleNeActHwx` against the caller's input program `aneIn`. -/
theorem compileAneProgram_neact_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = 1) :
    validateSingleNeActHwx aneIn cm.hwx cm.info = .ok () := by
  unfold compileAneProgram at h
  obtain ⟨aneSplit, _, h⟩ := except_bind_ok' h
  cases stripMode with
  | off =>
    obtain ⟨_, _, h⟩ := except_bind_ok' h
    obtain ⟨_, _, h⟩ := except_bind_ok' h
    exact finalizeAneCompile_neact_sound h htot
  | fixed hOut =>
    obtain ⟨_, _, h⟩ := except_bind_ok' h
    obtain ⟨_, _, h⟩ := except_bind_ok' h
    obtain ⟨_, _, h⟩ := except_bind_ok' h
    exact finalizeAneCompile_neact_sound h htot
  | auto =>
    dsimp only at h
    repeat
      first
        | exact finalizeAneCompile_neact_sound h htot
        | (cases h; exact finalizeAneCompile_neact_sound ‹_› htot)
        | (obtain ⟨_, _, h⟩ := except_bind_ok' h)
        | split at h

/-- End-to-end soundness of C2's `compileAneProgram` for single-task standalone NE activations. -/
theorem backend_neact_sound : Vane.Spec.S_c2_neAct := by
  intro aneIn stripMode allowW aneOut cm hComp htot hSingle x
  exact validateSingleNeActHwx_sound aneIn cm.hwx cm.info
    (compileAneProgram_neact_validated aneIn stripMode allowW aneOut cm hComp htot) hSingle x

/-- Unfolded form of `backend_neact_sound` (registered in `Test/Audit.lean`). -/
theorem s_c2_neact_unfolded :
    ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
      (aneOut : AneProgram) (cm : CompiledMachineProgram),
      compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm) →
      cm.verifySummary.total = 1 →
      (h : SingleNeActAneProgram aneIn) →
      ∀ (x : Tensor UInt16 (neActAneDims aneIn h)),
        ∃ y, Machine.runNeAct cm.hwx cm.info #[surfaceOf (neActAneDims aneIn h) x] = .ok #[y] ∧
          ∀ (ch : Fin (neActAneDims aneIn h).c) (r : Fin (neActAneDims aneIn h).h)
            (col : Fin (neActAneDims aneIn h).w),
            elem (neActAneDims aneIn h) y ch r col = some (neActAneSem aneIn h x ch r col) :=
  backend_neact_sound

end Vane.Proofs.V2
