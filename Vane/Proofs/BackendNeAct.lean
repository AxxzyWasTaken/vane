module

public import Vane.Spec.FrozenBackendNeAct
import all Vane.Backend.SyncAndEmit
import Vane.Proofs.BackendPe
public import Vane.Backend.ValidateNeAct

public section

/-!
# Verified Translation Validation soundness for C2 single-task standalone NE activation compilation

Proves `Vane.Proofs.backend_neact_sound : Vane.Spec.S_c2_neAct` (and its unfolded form
`Vane.Proofs.s_c2_neact_unfolded`) by composing:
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

namespace Vane.Proofs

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

private theorem u16_eq_of_toNat {a b : UInt16} (h : a.toNat = b.toNat) : a = b :=
  UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u16_eq_zero_of_toNat {a : UInt16} (h : a.toNat = 0) : a = 0x0000 :=
  u16_eq_of_toNat h

private theorem nat_and_shiftLeft (n m k : Nat) :
    n &&& (m <<< k) = ((n >>> k) &&& m) <<< k := by
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : k ≤ i
  · simp [h, Nat.add_sub_of_le h]
  · simp [h]

private theorem u16_and_mask_shift (u m : UInt16) (k w : Nat)
    (hm : m.toNat = (2 ^ w - 1) <<< k) :
    (u &&& m).toNat = ((u.toNat / 2 ^ k) % 2 ^ w) * 2 ^ k := by
  rw [UInt16.toNat_and, hm, nat_and_shiftLeft, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod]

private theorem u16_and_7fff_toNat (u : UInt16) : (u &&& 0x7fff).toNat = u.toNat % 32768 := by
  simpa using u16_and_mask_shift u 0x7fff 0 15 (by decide)

private theorem u16_and_3ff_toNat (u : UInt16) : (u &&& 0x3ff).toNat = u.toNat % 1024 := by
  simpa using u16_and_mask_shift u 0x3ff 0 10 (by decide)

private theorem u16_expRaw_toNat (u : UInt16) :
    ((u >>> 10) &&& 0x1f).toNat = (u.toNat % 32768) / 1024 := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  rw [UInt16.toNat_and, UInt16.toNat_shiftRight,
    show (10 : UInt16).toNat % 16 = 10 by decide,
    Nat.shiftRight_eq_div_pow, show (2 ^ 10 : Nat) = 1024 by decide,
    show (0x1f : UInt16).toNat = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem u16_and_8000_toNat (u : UInt16) :
    (u &&& 0x8000).toNat = if u.toNat < 32768 then 0 else 32768 := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  rw [u16_and_mask_shift u 0x8000 15 1 (by decide)]; split <;> omega

private theorem u16_and_8000_ne_zero (u : UInt16) :
    ((u &&& 0x8000) != 0) = decide (32768 ≤ u.toNat) := by
  have h := u16_and_8000_toNat u
  by_cases hs : u.toNat < 32768
  · have h0 : u &&& 0x8000 = 0 := u16_eq_zero_of_toNat (by simp only [hs, ↓reduceIte] at h; exact h)
    simp [h0, show ¬(32768 ≤ u.toNat) by omega]
  · have hne : u &&& 0x8000 ≠ 0 := fun heq => by
      have h0 : (u &&& 0x8000).toNat = 0 := by rw [heq]; rfl
      rw [h] at h0; simp [hs] at h0
    simp [bne_iff_ne, hne, show 32768 ≤ u.toNat by omega]

private theorem u16_and_7c00_eq_iff (u : UInt16) :
    ((u &&& 0x7c00) == 0x7c00) = decide (31744 ≤ u.toNat % 32768) := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  have hnat := u16_and_mask_shift u 0x7c00 10 5 (by decide)
  have h7c : (0x7c00 : UInt16).toNat = 31744 := by decide
  have heq : (u &&& 0x7c00 = 0x7c00) ↔ 31744 ≤ u.toNat % 32768 := by
    constructor
    · intro h; have := congrArg UInt16.toNat h; rw [hnat, h7c] at this; omega
    · intro h; apply u16_eq_of_toNat; rw [hnat, h7c]; omega
  by_cases h : 31744 ≤ u.toNat % 32768
  · simp [heq.mpr h, h]
  · simp [show u &&& 0x7c00 ≠ 0x7c00 from fun h' => h (heq.mp h'), h]

private theorem u16_and_fc00_of_ge (u : UInt16) (hge : 31744 ≤ u.toNat % 32768) :
    u &&& 0xfc00 = if u.toNat < 32768 then 0x7c00 else 0xfc00 := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  have hnat := u16_and_mask_shift u 0xfc00 10 6 (by decide)
  apply u16_eq_of_toNat; rw [hnat]; split
  · have : (0x7c00 : UInt16).toNat = 31744 := by decide
    omega
  · have : (0xfc00 : UInt16).toNat = 64512 := by decide
    omega

private theorem f16Ord_eq_signed (u : UInt16) :
    f16Ord u = if 32768 ≤ u.toNat then -((u.toNat % 32768 : Nat) : Int) else ((u.toNat % 32768 : Nat) : Int) := by
  unfold f16Ord; rw [u16_and_7fff_toNat, u16_and_8000_ne_zero]
  by_cases hs : 32768 ≤ u.toNat <;> simp [hs]

private theorem neNorm_toNat_props (u : UInt16) :
    (neNorm u).toNat ≠ 32768 ∧ (neNorm u).toNat % 32768 ≤ 31744 := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  unfold neNorm
  by_cases hnz : u == 0x8000
  · simp only [hnz, ↓reduceIte]; decide
  · simp only [hnz, Bool.false_eq_true, ↓reduceIte, u16_and_7c00_eq_iff]
    have hne : u.toNat ≠ 32768 := fun h => hnz (by have : u = 0x8000 := u16_eq_of_toNat h; simp [this])
    by_cases hge : 31744 ≤ u.toNat % 32768
    · simp only [hge, decide_true, ↓reduceIte, u16_and_fc00_of_ge u hge]
      by_cases hs : u.toNat < 32768 <;> (simp only [hs, ↓reduceIte]; decide)
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]; omega

private theorem neNorm_iff_toNat (x : UInt16) :
    neNorm x = x ↔ x.toNat ≠ 32768 ∧ x.toNat % 32768 ≤ 31744 := by
  have hlt : x.toNat < 65536 := x.toBitVec.isLt
  constructor
  · intro h; rw [← h]; exact neNorm_toNat_props x
  · intro ⟨hne, hle⟩
    unfold neNorm
    have hnz : (x == 0x8000) = false := beq_eq_false_iff_ne.mpr fun h =>
      hne (by simpa using congrArg UInt16.toNat h)
    rw [hnz, u16_and_7c00_eq_iff]
    by_cases hge : 31744 ≤ x.toNat % 32768
    · simp only [Bool.false_eq_true, hge, decide_true, ↓reduceIte, u16_and_fc00_of_ge x hge]
      apply u16_eq_of_toNat; split
      · have : (0x7c00 : UInt16).toNat = 31744 := by decide
        omega
      · have : (0xfc00 : UInt16).toNat = 64512 := by decide
        omega
    · simp [hge]

private theorem neNorm_neNorm_neact (u : UInt16) : neNorm (neNorm u) = neNorm u :=
  (neNorm_iff_toNat _).mpr (neNorm_toNat_props u)

private theorem neNorm_and_7fff (u : UInt16) :
    neNorm (neNorm u &&& 0x7fff) = neNorm u &&& 0x7fff := by
  have ⟨_, hle⟩ := neNorm_toNat_props u
  rw [neNorm_iff_toNat, u16_and_7fff_toNat]; omega

private theorem neNorm_f16Ord_bounds {x : UInt16} (hx : neNorm x = x) :
    -31744 ≤ f16Ord x ∧ f16Ord x ≤ 31744 := by
  have ⟨_, hle⟩ := (neNorm_iff_toNat x).mp hx
  rw [f16Ord_eq_signed]; split <;> omega

private theorem neNorm_eq_zero_of_ord {x : UInt16} (hx : neNorm x = x) (h : f16Ord x = 0) :
    x = 0x0000 := by
  have ⟨hne, _⟩ := (neNorm_iff_toNat x).mp hx
  have hlt : x.toNat < 65536 := x.toBitVec.isLt
  rw [f16Ord_eq_signed] at h; apply u16_eq_zero_of_toNat; split at h <;> omega

private theorem neNorm_eq_posInf_of_ord {x : UInt16} (h : f16Ord x = 31744) :
    x = 0x7c00 := by
  have hlt : x.toNat < 65536 := x.toBitVec.isLt
  rw [f16Ord_eq_signed] at h; apply u16_eq_of_toNat
  have : (0x7c00 : UInt16).toNat = 31744 := by decide
  split at h <;> omega

private theorem neNorm_eq_negInf_of_ord {x : UInt16} (h : f16Ord x = -31744) :
    x = 0xfc00 := by
  have hlt : x.toNat < 65536 := x.toBitVec.isLt
  rw [f16Ord_eq_signed] at h; apply u16_eq_of_toNat
  have : (0xfc00 : UInt16).toNat = 64512 := by decide
  split at h <;> omega

private theorem finiteNorm_ord_bounds {v : UInt16} (hv : isFiniteNormF16 v = true) :
    -31743 ≤ f16Ord v ∧ f16Ord v ≤ 31743 := by
  unfold isFiniteNormF16 f16IsFinite at hv
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hv
  have h7c : ¬(31744 ≤ v.toNat % 32768) := fun hge => by
    have hEq := u16_and_7c00_eq_iff v
    simp only [hge, decide_true] at hEq
    exact hv.1 (beq_iff_eq.mp hEq)
  rw [f16Ord_eq_signed]; split <;> omega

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

private theorem pwl_clamp_eval {lo hi f0 : UInt16}
    (hf0 : ¬(f16Ord 0x0000 ≤ f16Ord lo) → ¬(f16Ord hi ≤ f16Ord 0x0000) → f0 = 0x0000) (u : UInt16) :
    ({ lo := lo, hi := hi, outLo := lo, outHi := hi, f0 := f0,
       ls := 0x3c00, rs := 0x3c00, mode := 0x0001 } : Machine.PwlLut).eval u =
    f16Clamp (neNorm u) lo hi := by
  rw [pwl_unit_eval]; unfold f16Clamp; simp only [ge_iff_le]
  by_cases hle : f16Ord (neNorm u) ≤ f16Ord lo
  · simp [hle]
  · by_cases hge : f16Ord hi ≤ f16Ord (neNorm u)
    · simp [hle, hge]
    · simp only [hle, hge, ↓reduceIte]; split
      · next hz =>
        have hzEq := beq_iff_eq.mp hz; rw [hzEq] at hle hge ⊢; exact hf0 hle hge
      · rfl

private theorem pwl_upper_unbounded_eval {a outLo f0 : UInt16}
    (hf0 : ¬(f16Ord 0x0000 ≤ f16Ord a) → f0 = 0x0000) (u : UInt16) :
    ({ lo := a, hi := 0x7c00, outLo := outLo, outHi := 0x7c00, f0 := f0,
       ls := 0x3c00, rs := 0x3c00, mode := 0x0001 } : Machine.PwlLut).eval u =
    let x := neNorm u
    if f16Ord x ≤ f16Ord a then outLo else x := by
  have ⟨_, hHi⟩ := neNorm_f16Ord_bounds (neNorm_neNorm_neact u)
  rw [pwl_unit_eval]; dsimp only
  by_cases hle : f16Ord (neNorm u) ≤ f16Ord a
  · simp [hle]
  · simp only [hle, ↓reduceIte, f16Ord_posInf]
    by_cases hinf : 31744 ≤ f16Ord (neNorm u)
    · simp only [hinf, ↓reduceIte]; exact (neNorm_eq_posInf_of_ord (by omega)).symm
    · simp only [hinf, ↓reduceIte]; split
      · next hz =>
        have hzEq := beq_iff_eq.mp hz; rw [hzEq] at hle ⊢; exact hf0 hle
      · rfl

/-- Equivalence between the decoded 128-byte hardware PWL LUT evaluation and the high-level
    mathematical op semantics for all 8 LUT ops and all 65,536 fp16 bit patterns. -/
theorem pwlLut_eval_eq_op {op : NeActOpDesc} {pwl : Machine.PwlLut}
    (hValid : op.Valid) (hExp : expectedPwlLut? op = some pwl) (u : UInt16) :
    pwl.eval u = op.eval u := by
  have hxN := neNorm_neNorm_neact u
  have ⟨hXLo, hXHi⟩ := neNorm_f16Ord_bounds hxN
  cases op with
  | copy | relu | generalLut _ _ _ => simp [expectedPwlLut?] at hExp
  | relu6 =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    exact pwl_clamp_eval (fun _ _ => rfl) u
  | clip lo hi =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    exact pwl_clamp_eval (fun h1 h2 => by unfold f16Clamp; simp [h1, h2]) u
  | abs =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    unfold Machine.PwlLut.eval NeActOpDesc.eval
    simp only [beq_self_eq_true, ↓reduceIte, ge_iff_le, f16Ord_negInf, f16Ord_posInf]
    have hlt32 : (neNorm u &&& 0x7fff).toNat < 32768 := by rw [u16_and_7fff_toNat]; omega
    have hyOrd : f16Ord (neNorm u &&& 0x7fff) = (((neNorm u &&& 0x7fff).toNat % 32768 : Nat) : Int) := by
      rw [f16Ord_eq_signed]; simp only [show ¬(32768 ≤ (neNorm u &&& 0x7fff).toNat) by omega, ↓reduceIte]
    have ⟨_, hyHi⟩ := neNorm_f16Ord_bounds (neNorm_and_7fff u)
    have hySign : (((neNorm u &&& 0x7fff) &&& 0x8000) != 0) = false := by
      rw [u16_and_8000_ne_zero]
      simp only [show ¬(32768 ≤ (neNorm u &&& 0x7fff).toNat) by omega, decide_false]
    simp only [show ¬(f16Ord (neNorm u &&& 0x7fff) ≤ -31744) by omega, ↓reduceIte]
    by_cases hinf : 31744 ≤ f16Ord (neNorm u &&& 0x7fff)
    · simp only [hinf, ↓reduceIte]; exact (neNorm_eq_posInf_of_ord (by omega)).symm
    · simp only [hinf, ↓reduceIte]; split
      · next hz => exact (beq_iff_eq.mp hz).symm
      · simp [hySign, show ((0x3c00 : UInt16) == 0x0000) = false from rfl]
  | sign =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    unfold Machine.PwlLut.eval NeActOpDesc.eval
    simp only [show ((0x0001 : UInt16) == 0x0021) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      ge_iff_le, f16Ord_negMinSub, f16Ord_posMinSub]
    by_cases hneg : f16Ord (neNorm u) ≤ -1
    · simp [hneg, show f16Ord (neNorm u) < 0 by omega]
    · by_cases hpos : 1 ≤ f16Ord (neNorm u)
      · simp [hneg, hpos, show ¬(f16Ord (neNorm u) < 0) by omega, show f16Ord (neNorm u) > 0 by omega]
      · simp [neNorm_eq_zero_of_ord hxN (by omega), f16Ord_0]
  | threshold a =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    exact pwl_upper_unbounded_eval (fun h => by simp [h]) u
  | thresholdedRelu a =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    exact pwl_upper_unbounded_eval (fun _ => rfl) u
  | clampMax v =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    exact pwl_upper_unbounded_eval (fun h => by simp [h]) u
  | clampMin v =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp
    have ⟨hVLo, _⟩ := finiteNorm_ord_bounds hValid
    rw [pwl_unit_eval]; unfold NeActOpDesc.eval; simp only [ge_iff_le, f16Ord_negInf]
    by_cases hneg : f16Ord (neNorm u) ≤ -31744
    · have hnot : ¬(f16Ord v ≤ f16Ord (neNorm u)) := by omega
      simp only [hneg, hnot, ↓reduceIte]; exact (neNorm_eq_negInf_of_ord (by omega)).symm
    · simp only [hneg, ↓reduceIte]
      by_cases hge : f16Ord v ≤ f16Ord (neNorm u)
      · simp [hge]
      · simp only [hge, ↓reduceIte]; split
        · next hz =>
          have hzEq := beq_iff_eq.mp hz; rw [hzEq] at hge ⊢; simp [hge]
        · rfl

-- ============================================================================
-- 1b. General 128-byte NE LUT (`ExtF16`, `LutTable.eval`, and PWL Reduction)
-- ============================================================================

private theorem nat_toUInt16_toNat_neact (n : Nat) : n.toUInt16.toNat = n % 65536 := rfl

private theorem nat_testBit_add_two_pow_mul_neact {a b k : Nat} (ha : a < 2 ^ k) (i : Nat) :
    (a + 2 ^ k * b).testBit i = if i < k then a.testBit i else b.testBit (i - k) := by
  by_cases hi : i < k
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hi)]
    have heven : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      rw [Nat.mul_comm, ← Nat.pow_succ, show (k - i - 1).succ = k - i by omega]
    have hdiv : (a + 2 ^ k * b) / 2 ^ i = a / 2 ^ i + 2 * (2 ^ (k - i - 1) * b) := by
      rw [hpow, heven, show 2 ^ i * (2 * 2 ^ (k - i - 1)) * b = 2 ^ i * (2 * (2 ^ (k - i - 1) * b)) by
        simp [Nat.mul_assoc], Nat.add_mul_div_left _ _ (Nat.two_pow_pos i)]
    rw [hdiv, Nat.add_mul_mod_self_left]
  · simp only [hi, ↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_not_lt hi)]
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k),
      Nat.div_eq_of_lt ha, Nat.zero_add]

private theorem u16_or_disjoint_toNat {a b k : Nat} (ha : a < 2 ^ k) (hTot : a + 2 ^ k * b < 65536) :
    ((2 ^ k * b).toUInt16 ||| a.toUInt16).toNat = 2 ^ k * b + a := by
  rw [UInt16.toNat_or, nat_toUInt16_toNat_neact, nat_toUInt16_toNat_neact,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.add_comm (2 ^ k * b) a, nat_testBit_add_two_pow_mul_neact ha]
  by_cases hi : i < k
  · have hb0 : (2 ^ k * b).testBit i = false := by
      rw [Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [show ¬(k ≤ i) by omega]
    simp [hi, hb0]
  · have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [ha0, Bool.or_false, Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    simp [hi, show k ≤ i by omega]

private theorem u16_shl10_or {e f : Nat} (he : e < 32) (hf : f < 1024) :
    (e.toUInt16 <<< 10) ||| f.toUInt16 = (2 ^ 10 * e + f).toUInt16 := by
  have hSh : e.toUInt16 <<< 10 = (2 ^ 10 * e).toUInt16 := by
    apply u16_eq_of_toNat
    rw [UInt16.toNat_shiftLeft, nat_toUInt16_toNat_neact, nat_toUInt16_toNat_neact,
      show (10 : UInt16).toNat % 16 = 10 by decide,
      Nat.mod_eq_of_lt (by omega : e < 65536), Nat.shiftLeft_eq,
      Nat.mul_comm e (2 ^ 10), Nat.mod_eq_of_lt (by omega : 2 ^ 10 * e < 65536)]
  rw [hSh]; apply u16_eq_of_toNat
  rw [u16_or_disjoint_toNat (show f < 2 ^ 10 by omega) (by omega),
    nat_toUInt16_toNat_neact, Nat.mod_eq_of_lt (by omega)]

private theorem u16_signBit_or_toNat (s : Bool) {body : Nat} (hb : body < 32768) :
    ((if s then (0x8000 : UInt16) else 0x0000) ||| body.toUInt16).toNat =
      (if s then 32768 else 0) + body := by
  cases s with
  | false => simp [Nat.mod_eq_of_lt (by omega : body < 65536)]
  | true =>
    simp only [↓reduceIte]
    rw [show (0x8000 : UInt16) = (2 ^ 15 * 1).toUInt16 by decide,
      u16_or_disjoint_toNat (show body < 2 ^ 15 by omega) (by omega)]

private theorem neNorm_signBit_or (s : Bool) {body : Nat} (h1 : 1 ≤ body) (h2 : body < 31744) :
    neNorm ((if s then (0x8000 : UInt16) else 0x0000) ||| body.toUInt16) =
      (if s then (0x8000 : UInt16) else 0x0000) ||| body.toUInt16 := by
  rw [neNorm_iff_toNat, u16_signBit_or_toNat s (by omega)]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [↓reduceIte]; omega

private theorem u16_xor_8000_toNat (u : UInt16) :
    (u ^^^ 0x8000).toNat = if u.toNat < 32768 then u.toNat + 32768 else u.toNat - 32768 := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  let r := u.toNat % 32768
  let s := u.toNat / 32768
  have hr : r < 2 ^ 15 := by dsimp [r]; omega
  have hu : u.toNat = r + 2 ^ 15 * s := by dsimp [r, s]; omega
  have htgt : (if u.toNat < 32768 then u.toNat + 32768 else u.toNat - 32768) = r + 2 ^ 15 * (1 - s) := by
    dsimp [r, s]; split <;> omega
  rw [UInt16.toNat_xor, show (0x8000 : UInt16).toNat = 0 + 2 ^ 15 * 1 by decide, htgt, hu]
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_xor, nat_testBit_add_two_pow_mul_neact hr,
    nat_testBit_add_two_pow_mul_neact (by decide : 0 < 2 ^ 15),
    nat_testBit_add_two_pow_mul_neact hr]
  by_cases hk : k < 15
  · simp [hk]
  · simp only [hk, ↓reduceIte]
    have hs : s = 0 ∨ s = 1 := by dsimp [s]; omega
    rcases hs with hs | hs <;> simp [hs]

private theorem neNorm_xor_8000 {w : UInt16} (hw : neNorm w = w) (hne : w ≠ 0x0000) :
    neNorm (w ^^^ 0x8000) = w ^^^ 0x8000 := by
  have ⟨hwNe, hwLe⟩ := (neNorm_iff_toNat w).mp hw
  have hwPos : w.toNat ≠ 0 := fun h => hne (u16_eq_of_toNat h)
  have hlt : w.toNat < 65536 := w.toBitVec.isLt
  rw [neNorm_iff_toNat, u16_xor_8000_toNat]; split <;> omega

private theorem log2_le_nine {m : Nat} (hNe : m ≠ 0) (hLt : m < 1024) : Nat.log2 m ≤ 9 := by
  have : Nat.log2 m < 10 := (Nat.log2_lt hNe).mpr (show m < 2 ^ 10 by omega)
  omega

private theorem shiftLeft_log2_bounds {m : Nat} (hmNe : m ≠ 0) (hle : Nat.log2 m ≤ 10) :
    1024 ≤ m <<< (10 - Nat.log2 m) ∧ m <<< (10 - Nat.log2 m) < 2048 := by
  have hlo : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hmNe
  have hhi : m < 2 ^ (Nat.log2 m + 1) := (Nat.log2_lt hmNe).mp (Nat.lt_succ_self _)
  rw [Nat.shiftLeft_eq]
  have h1 : 2 ^ Nat.log2 m * 2 ^ (10 - Nat.log2 m) = 1024 := by
    rw [← Nat.pow_add, show Nat.log2 m + (10 - Nat.log2 m) = 10 by omega]
  have h2 : 2 ^ (Nat.log2 m + 1) * 2 ^ (10 - Nat.log2 m) = 2048 := by
    rw [← Nat.pow_add, show Nat.log2 m + 1 + (10 - Nat.log2 m) = 11 by omega]
  have hL := Nat.mul_le_mul_right (2 ^ (10 - Nat.log2 m)) hlo
  have hR := Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos (10 - Nat.log2 m))
  omega

/-- Well-formedness invariant on `ExtF16`: any finite non-zero value has an exact 11-bit
    significand `mant ∈ [1024, 2047]`. -/
private def ExtF16.Wf (x : ExtF16) : Prop :=
  x.isInf = false → x.mant = 0 ∨ (1024 ≤ x.mant ∧ x.mant < 2048)

private theorem extZero_wf : ExtF16.Wf extZero := fun _ => Or.inl rfl

private theorem extInf_wf (s : Bool) : ExtF16.Wf (extInf s) := fun h => by cases h

private theorem normRtaz_wf (sign : Bool) (m : Nat) (e : Int) : ExtF16.Wf (normRtaz sign m e) := by
  unfold normRtaz
  by_cases hm0 : m == 0
  · simp only [hm0, ↓reduceIte]; exact extZero_wf
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
    have hmNe : m ≠ 0 := by simpa using hm0
    by_cases hmsb : Nat.log2 m ≤ 10
    · simp only [hmsb, ↓reduceIte]; exact fun _ => Or.inr (shiftLeft_log2_bounds hmNe hmsb)
    · simp only [hmsb, ↓reduceIte]
      have hlo : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hmNe
      have hhi : m < 2 ^ (Nat.log2 m + 1) := (Nat.log2_lt hmNe).mp (Nat.lt_succ_self _)
      have hsPos : 0 < 2 ^ (Nat.log2 m - 10) := Nat.two_pow_pos _
      have h1 : 1024 * 2 ^ (Nat.log2 m - 10) = 2 ^ Nat.log2 m := by
        rw [show (1024 : Nat) = 2 ^ 10 by decide, ← Nat.pow_add, show 10 + (Nat.log2 m - 10) = Nat.log2 m by omega]
      have h2 : 2048 * 2 ^ (Nat.log2 m - 10) = 2 ^ (Nat.log2 m + 1) := by
        rw [show (2048 : Nat) = 2 ^ 11 by decide, ← Nat.pow_add, show 11 + (Nat.log2 m - 10) = Nat.log2 m + 1 by omega]
      have hrEq : (m + 1 <<< (Nat.log2 m - 10 - 1)) >>> (Nat.log2 m - 10) =
          (m + 2 ^ (Nat.log2 m - 10 - 1)) / 2 ^ (Nat.log2 m - 10) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow]
      have h2pow : 2 ^ (Nat.log2 m - 10 - 1) < 2 ^ (Nat.log2 m - 10) :=
        Nat.pow_lt_pow_right (by omega) (by omega)
      have hrLo : 1024 ≤ (m + 1 <<< (Nat.log2 m - 10 - 1)) >>> (Nat.log2 m - 10) := by
        rw [hrEq, Nat.le_div_iff_mul_le hsPos, h1]; exact Nat.le_trans hlo (Nat.le_add_right m _)
      have hrHi : (m + 1 <<< (Nat.log2 m - 10 - 1)) >>> (Nat.log2 m - 10) ≤ 2048 := by
        have : (m + 2 ^ (Nat.log2 m - 10 - 1)) / 2 ^ (Nat.log2 m - 10) < 2049 := by
          rw [Nat.div_lt_iff_lt_mul hsPos,
            show 2049 * 2 ^ (Nat.log2 m - 10) = 2048 * 2 ^ (Nat.log2 m - 10) + 2 ^ (Nat.log2 m - 10) by omega, h2]
          omega
        rw [hrEq]; exact Nat.le_of_lt_succ this
      by_cases hq : (m + 1 <<< (Nat.log2 m - 10 - 1)) >>> (Nat.log2 m - 10) ≥ 2048
      · simp only [hq, ↓reduceIte]; intro _; right; dsimp only
        rw [show (m + 1 <<< (Nat.log2 m - 10 - 1)) >>> (Nat.log2 m - 10) = 2048 by omega]
        exact ⟨by decide, by decide⟩
      · simp only [hq, ↓reduceIte]; intro _; right; dsimp only; omega

private theorem f16ToExt_wf (u : UInt16) : ExtF16.Wf (f16ToExt u) := by
  unfold f16ToExt; dsimp only
  by_cases hz : neNorm u == 0
  · simp only [hz, ↓reduceIte]; exact extZero_wf
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hne0 : (neNorm u).toNat ≠ 0 := fun h => hz (by simp [u16_eq_zero_of_toNat h])
    have hlt : (neNorm u).toNat < 65536 := (neNorm u).toBitVec.isLt
    have ⟨hne32, _⟩ := (neNorm_iff_toNat _).mp (neNorm_neNorm_neact u)
    by_cases h31 : ((neNorm u >>> 10) &&& 0x1f).toNat == 31
    · simp only [h31, ↓reduceIte]; exact extInf_wf _
    · simp only [h31, Bool.false_eq_true, ↓reduceIte]
      have hfracLt : (neNorm u &&& 0x3ff).toNat < 1024 := by rw [u16_and_3ff_toNat]; omega
      by_cases h0 : ((neNorm u >>> 10) &&& 0x1f).toNat == 0
      · simp only [h0, ↓reduceIte]; intro _; right; dsimp only
        have hexp0 : (neNorm u).toNat % 32768 / 1024 = 0 := by
          rw [← u16_expRaw_toNat]; exact beq_iff_eq.mp h0
        have hfNe : (neNorm u &&& 0x3ff).toNat ≠ 0 := by rw [u16_and_3ff_toNat]; omega
        exact shiftLeft_log2_bounds hfNe (Nat.le_trans (log2_le_nine hfNe hfracLt) (by omega))
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]; intro _; right; dsimp only; omega

private theorem extMul_wf (a b : ExtF16) : ExtF16.Wf (extMul a b) := by
  unfold extMul
  repeat first | split | exact extZero_wf | exact extInf_wf _ | exact normRtaz_wf _ _ _

private theorem extAdd_wf {a b : ExtF16} (ha : ExtF16.Wf a) (hb : ExtF16.Wf b) :
    ExtF16.Wf (extAdd a b) := by
  unfold extAdd
  have hBody : ∀ {x y : ExtF16}, ExtF16.Wf x → ExtF16.Wf y →
      ExtF16.Wf (let diff := (x.exp - y.exp).toNat
        if diff > 40 then x
        else
          let ma := x.mant <<< diff; let mb := y.mant
          if x.sign == y.sign then normRtaz x.sign (ma + mb) y.exp
          else if ma == mb then extZero
          else if ma > mb then normRtaz x.sign (ma - mb) y.exp
          else normRtaz y.sign (mb - ma) y.exp) := by
    intro x y hx _; dsimp only
    repeat first | split | exact hx | exact extZero_wf | exact normRtaz_wf _ _ _
  split
  · split
    · exact extZero_wf
    · split <;> assumption
  · split
    · exact hb
    · split
      · exact ha
      · dsimp only
        by_cases h : a.exp ≥ b.exp
        · simp only [h, ↓reduceIte]; exact hBody ha hb
        · simp only [h, ↓reduceIte]; exact hBody hb ha

private theorem intToExt_wf (n : Int) : ExtF16.Wf (intToExt n) := by
  unfold intToExt; split <;> first | exact extZero_wf | exact normRtaz_wf _ _ _

private theorem neNorm_extToF16 {x : ExtF16} (hwf : ExtF16.Wf x) :
    neNorm (extToF16 x) = extToF16 x := by
  unfold extToF16
  cases hinf : x.isInf with
  | true => simp only [↓reduceIte]; cases x.sign <;> decide
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hm0 : x.mant == 0
    · simp only [hm0, ↓reduceIte]; rfl
    · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
      have hmBounds : 1024 ≤ x.mant ∧ x.mant < 2048 := by
        rcases hwf hinf with h0 | hb
        · simp [h0] at hm0
        · exact hb
      by_cases h31 : x.exp + 25 ≥ 31
      · simp only [h31, ↓reduceIte]; cases x.sign <;> decide
      · simp only [h31, ↓reduceIte]
        by_cases h1 : x.exp + 25 ≥ 1
        · simp only [h1, ↓reduceIte]
          rw [UInt16.or_assoc, u16_shl10_or (by omega) (by omega)]
          exact neNorm_signBit_or x.sign (by omega) (by omega)
        · simp only [h1, ↓reduceIte]
          by_cases hsh12 : (-24 - x.exp).toNat > 12
          · simp only [hsh12, ↓reduceIte]; rfl
          · simp only [hsh12, ↓reduceIte]
            generalize hqDef : (x.mant + 1 <<< ((-24 - x.exp).toNat - 1)) >>> (-24 - x.exp).toNat = q
            by_cases hq0 : q == 0
            · simp only [hq0, ↓reduceIte]; rfl
            · simp only [hq0, Bool.false_eq_true, ↓reduceIte]
              by_cases hq1024 : q ≥ 1024
              · simp only [hq1024, ↓reduceIte]; cases x.sign <;> decide
              · simp only [hq1024, ↓reduceIte]
                have hqPos : 1 ≤ q := Nat.pos_of_ne_zero (by simpa using hq0)
                exact neNorm_signBit_or x.sign hqPos (by omega)

/-- Every quantized NE conv post-MAC scaled output `extToF16 (extMul (q15QuantToExtF16 acc) (scaleToExt s pexp))`
    is already `neNorm`-normalized. -/
theorem neNorm_extToF16_extMul_quant (acc : MacAcc) (s : UInt16) (pexp : Nat) :
    neNorm (extToF16 (extMul (q15QuantToExtF16 acc) (scaleToExt s pexp))) =
      extToF16 (extMul (q15QuantToExtF16 acc) (scaleToExt s pexp)) :=
  neNorm_extToF16 (extMul_wf _ _)

private theorem ite_wf {c : Prop} [Decidable c] {a b : ExtF16}
    (ha : ExtF16.Wf a) (hb : ExtF16.Wf b) : ExtF16.Wf (if c then a else b) := by
  split <;> assumption

private theorem ite_snd_wf {α : Type} {c : Prop} [Decidable c] {a b : α × ExtF16}
    (ha : ExtF16.Wf a.2) (hb : ExtF16.Wf b.2) : ExtF16.Wf (if c then a else b).2 := by
  split <;> assumption

private theorem neNorm_lutPost (c0 negOut : Bool) (res : ExtF16) (hWf : ExtF16.Wf res) :
    neNorm (if c0 = true then 0x0000 else
      let out := extToF16 res
      if (negOut && out != 0x0000) = true then out ^^^ 0x8000 else out) =
    (if c0 = true then 0x0000 else
      let out := extToF16 res
      if (negOut && out != 0x0000) = true then out ^^^ 0x8000 else out) := by
  cases c0 with
  | true => simp; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hOut := neNorm_extToF16 hWf
    by_cases h : (negOut && extToF16 res != 0x0000) = true
    · simp only [h, ↓reduceIte]
      exact neNorm_xor_8000 hOut (bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp h).2)
    · simp only [h]; exact hOut

private theorem resSigned_wf (c1 c2 s : Bool) (r : ExtF16) (h : ExtF16.Wf r) :
    ExtF16.Wf (if c1 = true then if c2 = true then { r with sign := s } else r else r) :=
  ite_wf (ite_wf h h) h

/-- Every output of `LutTable.eval` is a fixed point of `neNorm`. -/
theorem neNorm_lutTable_eval (t : LutTable) (preScale : UInt16)
    (inputShift? : Option UInt16) (u : UInt16) (fromConv : Bool := false) :
    neNorm (t.eval preScale inputShift? u fromConv) = t.eval preScale inputShift? u fromConv := by
  unfold LutTable.eval; dsimp only
  apply neNorm_lutPost; apply resSigned_wf
  have hAff : ∀ (x y : ExtF16) (b : UInt16), ExtF16.Wf (extAdd (extMul x y) (f16ToExt b)) :=
    fun _ _ _ => extAdd_wf (extMul_wf _ _) (f16ToExt_wf _)
  have hLerp : ∀ (i1 i2 : Nat) (fr : ExtF16),
      ExtF16.Wf (if fr.mant == 0 then f16ToExt (t.ys.getD i1 0x0000)
        else extAdd (f16ToExt (t.ys.getD i1 0x0000))
          (extMul fr (extSub (f16ToExt (t.ys.getD i2 0x0000)) (f16ToExt (t.ys.getD i1 0x0000))))) :=
    fun _ _ _ => ite_wf (f16ToExt_wf _) (extAdd_wf (f16ToExt_wf _) (extMul_wf _ _))
  apply ite_wf (f16ToExt_wf _)
  apply ite_wf (f16ToExt_wf _)
  apply ite_wf
  · exact ite_wf (f16ToExt_wf _) (ite_wf (hAff _ _ _) (hAff _ _ _))
  apply ite_wf
  · exact ite_wf (hAff _ _ _) (ite_wf (hAff _ _ _) (ite_wf (hAff _ _ _) (hLerp _ _ _)))
  apply ite_wf
  · exact ite_wf (hAff _ _ _) (ite_wf (hAff _ _ _) (ite_wf (hAff _ _ _) (hLerp _ _ _)))
  apply ite_wf
  · exact ite_wf (ite_wf (hAff _ _ _) (hAff _ _ _))
      (ite_wf (ite_wf (hAff _ _ _) (hAff _ _ _))
        (ite_wf (f16ToExt_wf _) (ite_wf (hLerp _ _ _) (hLerp _ _ _))))
  apply ite_wf
  · exact ite_wf (f16ToExt_wf _) (ite_wf (ite_wf (extInf_wf false) extZero_wf) (ite_wf (hLerp _ _ _) (hLerp _ _ _)))
  apply ite_wf
  · exact ite_wf (extInf_wf false) (ite_wf extZero_wf (ite_wf (hLerp _ _ _) (hLerp _ _ _)))
  apply ite_wf
  · exact ite_wf (f16ToExt_wf _) (ite_wf (extInf_wf false) (extAdd_wf (intToExt_wf _) (hLerp _ _ _)))
  apply ite_wf
  · apply ite_wf (f16ToExt_wf _)
    apply ite_wf (ite_wf extZero_wf (extInf_wf false))
    have hValWf : ∀ (p : Int × ExtF16), ExtF16.Wf p.2 →
        ExtF16.Wf (if p.2.isInf || p.2.mant == 0 then p.2 else { p.2 with exp := p.2.exp + p.1 }) :=
      fun _ hp => ite_wf hp hp
    exact hValWf _ (ite_snd_wf (hLerp _ _ _) (ite_snd_wf (f16ToExt_wf _) (hLerp _ _ _)))
  exact extZero_wf

/-- `LutTable.eval` is invariant under `neNorm` on any non-NaN input
    (`neNorm u = if u == 0x8000 then 0x0000 else u`). -/
theorem lutTable_eval_neNorm (t : LutTable) (preScale : UInt16)
    (inputShift? : Option UInt16) {u : UInt16}
    (h : neNorm u = if u == 0x8000 then 0x0000 else u)
    (fromConv : Bool := false) :
    t.eval preScale inputShift? (neNorm u) fromConv = t.eval preScale inputShift? u fromConv := by
  rw [h]
  by_cases h0 : (u == 0x8000) = true
  · have hu := beq_iff_eq.mp h0; subst hu
    unfold LutTable.eval
    simp only [beq_self_eq_true, ↓reduceIte,
      show neNorm 0x0000 = 0x0000 from rfl, show neNorm 0x8000 = 0x0000 from rfl,
      show f16ToExt 0x0000 = extZero from rfl, show f16ToExt 0x8000 = extZero from rfl,
      show f16ToExtRaw 0x0000 = extZero from rfl, show f16ToExtRaw 0x8000 = extZero from rfl]
  · simp [h0]

private theorem extToF16_f16ToExt (u : UInt16) : extToF16 (f16ToExt u) = neNorm u := by
  unfold f16ToExt; dsimp only
  have hxN := neNorm_neNorm_neact u
  generalize neNorm u = x at hxN ⊢
  have ⟨hxNe32, hxLe⟩ := (neNorm_iff_toNat x).mp hxN
  have hlt : x.toNat < 65536 := x.toBitVec.isLt
  by_cases hz : (x == 0) = true
  · simp only [hz, ↓reduceIte]; exact (beq_iff_eq.mp hz).symm
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hne0 : x.toNat ≠ 0 := fun h => hz (by simp [u16_eq_zero_of_toNat h])
    have hExpEq := u16_expRaw_toNat x
    have hFracEq := u16_and_3ff_toNat x
    have hSignEq := u16_and_8000_ne_zero x
    by_cases h31 : ((x >>> 10) &&& 0x1f).toNat == 31
    · simp only [h31, ↓reduceIte, extToF16, extInf, hSignEq]
      have h31' : (x.toNat % 32768) / 1024 = 31 := by rw [← hExpEq]; exact beq_iff_eq.mp h31
      apply u16_eq_of_toNat
      by_cases hs : 32768 ≤ x.toNat
      · simp only [hs, decide_true, ↓reduceIte]
        have : (0xfc00 : UInt16).toNat = 64512 := by decide
        omega
      · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]
        have : (0x7c00 : UInt16).toNat = 31744 := by decide
        omega
    · simp only [h31, Bool.false_eq_true, ↓reduceIte]
      have heLt31 : (x.toNat % 32768) / 1024 < 31 := by
        have : ((x >>> 10) &&& 0x1f).toNat ≠ 31 := by simpa using h31
        rw [hExpEq] at this; omega
      have hbodyRebuild : ((if ((x &&& 0x8000) != 0) then (0x8000 : UInt16) else 0x0000) |||
          (x.toNat % 32768).toUInt16) = x := by
        apply u16_eq_of_toNat
        rw [u16_signBit_or_toNat _ (by omega), hSignEq]
        by_cases hs : 32768 ≤ x.toNat <;> simp [hs] <;> omega
      by_cases h0 : ((x >>> 10) &&& 0x1f).toNat == 0
      · simp only [h0, ↓reduceIte]
        have hexp0 : (x.toNat % 32768) / 1024 = 0 := by rw [← hExpEq]; exact beq_iff_eq.mp h0
        have hfEq : (x &&& 0x3ff).toNat = x.toNat % 32768 := by rw [hFracEq]; omega
        have hfLt : (x &&& 0x3ff).toNat < 1024 := by rw [hFracEq]; omega
        have hfNe : (x &&& 0x3ff).toNat ≠ 0 := by omega
        have hmsbLe := log2_le_nine hfNe hfLt
        generalize hfDef : (x &&& 0x3ff).toNat = f at hfEq hfLt hfNe hmsbLe ⊢
        generalize hshDef : 10 - Nat.log2 f = sh
        have hshPos : 1 ≤ sh := by omega
        have hmNe : f <<< sh ≠ 0 := by
          rw [Nat.shiftLeft_eq]; have := Nat.mul_pos (by omega : 0 < f) (Nat.two_pow_pos sh); omega
        have hqEq : ((f <<< sh) + 1 <<< (sh - 1)) >>> sh = f := by
          rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
            Nat.mul_comm f (2 ^ sh), Nat.mul_add_div (Nat.two_pow_pos sh),
            Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega) (by omega)), Nat.add_zero]
        unfold extToF16; dsimp only
        simp only [Bool.false_eq_true, beq_eq_false_iff_ne.mpr hmNe,
          show ¬(-24 - (sh : Int) + 25 ≥ 31) by omega,
          show ¬(-24 - (sh : Int) + 25 ≥ 1) by omega,
          show (-24 - (-24 - (sh : Int))).toNat = sh by omega,
          show ¬(sh > 12) by omega, hqEq,
          beq_eq_false_iff_ne.mpr hfNe, show ¬(f ≥ 1024) by omega, ↓reduceIte]
        rw [hfEq]; exact hbodyRebuild
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        have heGe1 : 1 ≤ ((x >>> 10) &&& 0x1f).toNat := by
          have : ((x >>> 10) &&& 0x1f).toNat ≠ 0 := by simpa using h0
          omega
        unfold extToF16; dsimp only
        simp only [Bool.false_eq_true, ↓reduceIte,
          show (1024 + (x &&& 0x3ff).toNat == 0) = false by simp,
          show ¬((((x >>> 10) &&& 0x1f).toNat : Int) - 25 + 25 ≥ 31) by rw [hExpEq]; omega,
          show (((x >>> 10) &&& 0x1f).toNat : Int) - 25 + 25 ≥ 1 by omega,
          show ((((x >>> 10) &&& 0x1f).toNat : Int) - 25 + 25).toNat = ((x >>> 10) &&& 0x1f).toNat by omega,
          show 1024 + (x &&& 0x3ff).toNat - 1024 = (x &&& 0x3ff).toNat by omega]
        rw [UInt16.or_assoc, u16_shl10_or (by rw [hExpEq]; omega) (by rw [hFracEq]; omega),
          show 2 ^ 10 * ((x >>> 10) &&& 0x1f).toNat + (x &&& 0x3ff).toNat = x.toNat % 32768 by
            rw [hExpEq, hFracEq]; omega]
        exact hbodyRebuild

private theorem f16ToExt_sign_eq {x y : UInt16}
    (hxN : neNorm x = x) (hyN : neNorm y = y)
    (hx0 : x ≠ 0x0000) (hy0 : y ≠ 0x0000)
    (hMag : x.toNat % 32768 = y.toNat % 32768) :
    f16ToExt y = { f16ToExt x with sign := decide (32768 ≤ y.toNat) } := by
  have hExp : ((y >>> 10) &&& 0x1f).toNat = ((x >>> 10) &&& 0x1f).toNat := by
    rw [u16_expRaw_toNat, u16_expRaw_toNat, hMag]
  have hFrac : (y &&& 0x3ff).toNat = (x &&& 0x3ff).toNat := by
    rw [u16_and_3ff_toNat, u16_and_3ff_toNat]; omega
  unfold f16ToExt
  rw [hxN, hyN]
  simp only [beq_eq_false_iff_ne.mpr hx0, beq_eq_false_iff_ne.mpr hy0, hExp, hFrac,
    u16_and_8000_ne_zero, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · split <;> rfl

private theorem extAbs_f16ToExt (u : UInt16) :
    extAbs (f16ToExt u) = f16ToExt (neNorm u &&& 0x7fff) := by
  have hxN := neNorm_neNorm_neact u
  have hyN := neNorm_and_7fff u
  have hlt : (neNorm u &&& 0x7fff).toNat < 32768 := by rw [u16_and_7fff_toNat]; omega
  by_cases hz : neNorm u = 0x0000
  · unfold f16ToExt; rw [hz]; decide
  · have hne0 : (neNorm u &&& 0x7fff) ≠ 0x0000 := fun heq => by
      have ⟨hne32, _⟩ := (neNorm_iff_toNat _).mp hxN
      have h0 : (neNorm u &&& 0x7fff).toNat = 0 := by rw [heq]; rfl
      rw [u16_and_7fff_toNat] at h0
      have hu : (neNorm u).toNat < 65536 := (neNorm u).toBitVec.isLt
      exact hz (u16_eq_zero_of_toNat (by omega))
    have ha : (neNorm u &&& 0x7fff).toNat = (neNorm u).toNat % 32768 := u16_and_7fff_toNat _
    have hMag : (neNorm u).toNat % 32768 = (neNorm u &&& 0x7fff).toNat % 32768 := by
      rw [ha, Nat.mod_mod]
    have hSign : decide (32768 ≤ (neNorm u &&& 0x7fff).toNat) = false := by
      simp only [show ¬(32768 ≤ (neNorm u &&& 0x7fff).toNat) by omega, decide_false]
    have hF : f16ToExt u = f16ToExt (neNorm u) := by simp only [f16ToExt, hxN]
    rw [hF, f16ToExt_sign_eq hxN hyN hz hne0 hMag, hSign]; rfl

private theorem f16ToExt_fields {x : UInt16} (hxN : neNorm x = x) :
    extIsZero (f16ToExt x) = decide (x.toNat % 32768 = 0) ∧
    (f16ToExt x).isInf = decide (x.toNat % 32768 = 31744) ∧
    (f16ToExt x).sign = decide (32768 ≤ x.toNat) := by
  have ⟨hne32, hle⟩ := (neNorm_iff_toNat x).mp hxN
  have hlt : x.toNat < 65536 := x.toBitVec.isLt
  unfold f16ToExt extIsZero
  rw [hxN]
  by_cases hz : x == 0
  · have hx0 := beq_iff_eq.mp hz; subst hx0; decide
  · simp only [hz, Bool.false_eq_true, ↓reduceIte, u16_expRaw_toNat, u16_and_8000_ne_zero]
    have hne0 : x.toNat ≠ 0 := fun h => hz (by simp [u16_eq_zero_of_toNat h])
    have hmPos : 1 ≤ x.toNat % 32768 := by omega
    by_cases h31 : x.toNat % 32768 / 1024 == 31
    · have h31' : x.toNat % 32768 / 1024 = 31 := beq_iff_eq.mp h31
      simp only [h31, ↓reduceIte, extInf]
      exact ⟨by simp [show x.toNat % 32768 ≠ 0 by omega],
        by simp [show x.toNat % 32768 = 31744 by omega], trivial⟩
    · simp only [h31, Bool.false_eq_true, ↓reduceIte]
      have hmLt : x.toNat % 32768 < 31744 := by
        have : x.toNat % 32768 / 1024 ≠ 31 := by simpa using h31
        omega
      by_cases h0 : x.toNat % 32768 / 1024 == 0
      · simp only [h0, ↓reduceIte]
        have hfPos : 0 < (x &&& 0x3ff).toNat := by
          have : x.toNat % 32768 / 1024 = 0 := beq_iff_eq.mp h0
          rw [u16_and_3ff_toNat]; omega
        have hmNe : (x &&& 0x3ff).toNat <<< (10 - Nat.log2 (x &&& 0x3ff).toNat) ≠ 0 := by
          rw [Nat.shiftLeft_eq]
          have := Nat.mul_pos hfPos (Nat.two_pow_pos (10 - Nat.log2 (x &&& 0x3ff).toNat))
          omega
        exact ⟨by simp only [Bool.not_false, Bool.true_and, beq_eq_false_iff_ne.mpr hmNe,
            show x.toNat % 32768 ≠ 0 by omega, decide_false],
          by simp [show x.toNat % 32768 ≠ 31744 by omega], trivial⟩
      · simp only [h0, Bool.false_eq_true, ↓reduceIte]
        exact ⟨by simp [show x.toNat % 32768 ≠ 0 by omega],
          by simp [show x.toNat % 32768 ≠ 31744 by omega], trivial⟩

private theorem nat_compare_def (a b : Nat) :
    compare a b = if a < b then .lt else if a = b then .eq else .gt := rfl

private theorem int_compare_def (a b : Int) :
    compare a b = if a < b then .lt else if a = b then .eq else .gt := rfl

private theorem int_compare_lt {a b : Int} (h : a < b) : compare a b = .lt := by
  rw [int_compare_def]; simp [h]

private theorem int_compare_eq {a b : Int} (h : a = b) : compare a b = .eq := by
  rw [int_compare_def]; simp [h]

private theorem int_compare_gt {a b : Int} (h : b < a) : compare a b = .gt := by
  rw [int_compare_def]; simp [show ¬(a < b) by omega, show ¬(a = b) by omega]

private theorem nat_compare_lt {a b : Nat} (h : a < b) : compare a b = .lt := by
  rw [nat_compare_def]; simp [h]

private theorem nat_compare_eq {a b : Nat} (h : a = b) : compare a b = .eq := by
  rw [nat_compare_def]; simp [h]

private theorem nat_compare_gt {a b : Nat} (h : b < a) : compare a b = .gt := by
  rw [nat_compare_def]; simp [show ¬(a < b) by omega, show ¬(a = b) by omega]

private theorem f16ToExt_mag_parts {x : UInt16} (hxN : neNorm x = x)
    (h1 : 1 ≤ x.toNat % 32768) (h2 : x.toNat % 32768 < 31744) :
    let m := x.toNat % 32768
    (m < 1024 ∧ (f16ToExt x).exp = (Nat.log2 m : Int) - 34 ∧
      (f16ToExt x).mant = m * 2 ^ (10 - Nat.log2 m)) ∨
    (1024 ≤ m ∧ (f16ToExt x).exp = ((m / 1024 : Nat) : Int) - 25 ∧
      (f16ToExt x).mant = 1024 + m % 1024) := by
  have hne : (x == 0) = false := beq_eq_false_iff_ne.mpr fun h => by rw [h] at h1; exact absurd h1 (by decide)
  have h31 : (x.toNat % 32768 / 1024 == 31) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  unfold f16ToExt; rw [hxN]
  simp only [hne, u16_expRaw_toNat, u16_and_3ff_toNat, h31, Bool.false_eq_true, ↓reduceIte]
  by_cases h0 : x.toNat % 32768 / 1024 == 0
  · simp only [h0, ↓reduceIte]
    have hdiv0 : x.toNat % 32768 / 1024 = 0 := beq_iff_eq.mp h0
    have hmodEq : x.toNat % 1024 = x.toNat % 32768 := by omega
    have hmsbLe := log2_le_nine (by omega : x.toNat % 32768 ≠ 0) (by omega)
    left; refine ⟨by omega, ?_, ?_⟩
    · simp only [hmodEq]; omega
    · simp only [hmodEq, Nat.shiftLeft_eq]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hdivNe : x.toNat % 32768 / 1024 ≠ 0 := by simpa using h0
    right; refine ⟨by omega, trivial, ?_⟩
    simp only [show x.toNat % 1024 = (x.toNat % 32768) % 1024 by omega]

/-- Compare magnitudes of two finite non-zero normalized fp16 words via `f16ToExt`. -/
private theorem extMag_cmp_eq {a b : UInt16}
    (haN : neNorm a = a) (hbN : neNorm b = b)
    (ha1 : 1 ≤ a.toNat % 32768) (ha2 : a.toNat % 32768 < 31744)
    (hb1 : 1 ≤ b.toNat % 32768) (hb2 : b.toNat % 32768 < 31744) :
    (match compare (f16ToExt a).exp (f16ToExt b).exp with
     | .eq => compare (f16ToExt a).mant (f16ToExt b).mant
     | o => o) = compare (a.toNat % 32768) (b.toNat % 32768) := by
  rcases f16ToExt_mag_parts haN ha1 ha2 with ⟨haLt, haE, haM⟩ | ⟨haGe, haE, haM⟩ <;>
  rcases f16ToExt_mag_parts hbN hb1 hb2 with ⟨hbLt, hbE, hbM⟩ | ⟨hbGe, hbE, hbM⟩
  · -- both subnormal
    rw [haE, hbE, haM, hbM]
    generalize a.toNat % 32768 = ma at ha1 haLt ⊢
    generalize b.toNat % 32768 = mb at hb1 hbLt ⊢
    have haLogLe := log2_le_nine (by omega : ma ≠ 0) haLt
    have hbLogLe := log2_le_nine (by omega : mb ≠ 0) hbLt
    have haLo := Nat.log2_self_le (by omega : ma ≠ 0)
    have haHi := (Nat.log2_lt (by omega : ma ≠ 0)).mp (Nat.lt_succ_self _)
    have hbLo := Nat.log2_self_le (by omega : mb ≠ 0)
    have hbHi := (Nat.log2_lt (by omega : mb ≠ 0)).mp (Nat.lt_succ_self _)
    by_cases hlt : Nat.log2 ma < Nat.log2 mb
    · have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : Nat.log2 ma + 1 ≤ Nat.log2 mb)
      rw [int_compare_lt (by omega)]; exact (nat_compare_lt (by omega)).symm
    · by_cases hgt : Nat.log2 mb < Nat.log2 ma
      · have := Nat.pow_le_pow_right (n := 2) (by omega) (by omega : Nat.log2 mb + 1 ≤ Nat.log2 ma)
        rw [int_compare_gt (by omega)]; exact (nat_compare_gt (by omega)).symm
      · have hEq : Nat.log2 ma = Nat.log2 mb := by omega
        have hp : 0 < 2 ^ (10 - Nat.log2 mb) := Nat.two_pow_pos _
        rw [hEq, int_compare_eq rfl]; dsimp only
        by_cases h1 : ma < mb
        · rw [nat_compare_lt (Nat.mul_lt_mul_of_pos_right h1 hp), nat_compare_lt h1]
        · by_cases h2 : ma = mb
          · rw [nat_compare_eq (by rw [h2]), nat_compare_eq h2]
          · rw [nat_compare_gt (Nat.mul_lt_mul_of_pos_right (by omega) hp), nat_compare_gt (by omega)]
  · -- subnormal < normal
    have := log2_le_nine (by omega : a.toNat % 32768 ≠ 0) haLt
    rw [haE, hbE, int_compare_lt (by omega)]; exact (nat_compare_lt (by omega)).symm
  · -- normal > subnormal
    have := log2_le_nine (by omega : b.toNat % 32768 ≠ 0) hbLt
    rw [haE, hbE, int_compare_gt (by omega)]; exact (nat_compare_gt (by omega)).symm
  · -- both normal
    rw [haE, hbE, haM, hbM]
    by_cases h1 : a.toNat % 32768 / 1024 < b.toNat % 32768 / 1024
    · rw [int_compare_lt (by omega)]; exact (nat_compare_lt (by omega)).symm
    · by_cases h2 : a.toNat % 32768 / 1024 = b.toNat % 32768 / 1024
      · rw [int_compare_eq (by omega)]; dsimp only
        by_cases h3 : a.toNat % 32768 % 1024 < b.toNat % 32768 % 1024
        · rw [nat_compare_lt (by omega), nat_compare_lt (by omega)]
        · by_cases h4 : a.toNat % 32768 % 1024 = b.toNat % 32768 % 1024
          · rw [nat_compare_eq (by omega), nat_compare_eq (by omega)]
          · rw [nat_compare_gt (by omega), nat_compare_gt (by omega)]
      · rw [int_compare_gt (by omega)]; exact (nat_compare_gt (by omega)).symm

private theorem signed_compare_eq (s : Bool) (p q : Nat) :
    (if s then (compare p q).swap else compare p q) =
      compare (if s then -(p : Int) else (p : Int)) (if s then -(q : Int) else (q : Int)) := by
  cases s <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> by_cases h1 : p < q
  · rw [nat_compare_lt h1]; exact (int_compare_lt (by omega)).symm
  · by_cases h2 : p = q
    · rw [nat_compare_eq h2]; exact (int_compare_eq (by omega)).symm
    · rw [nat_compare_gt (by omega)]; exact (int_compare_gt (by omega)).symm
  · rw [nat_compare_lt h1]; exact (int_compare_gt (by omega)).symm
  · by_cases h2 : p = q
    · rw [nat_compare_eq h2]; exact (int_compare_eq (by omega)).symm
    · rw [nat_compare_gt (by omega)]; exact (int_compare_lt (by omega)).symm

private theorem extCmp_f16ToExt (a b : UInt16) :
    extCmp (f16ToExt a) (f16ToExt b) = compare (f16Ord (neNorm a)) (f16Ord (neNorm b)) := by
  have hFa : f16ToExt a = f16ToExt (neNorm a) := by simp only [f16ToExt, neNorm_neNorm_neact]
  have hFb : f16ToExt b = f16ToExt (neNorm b) := by simp only [f16ToExt, neNorm_neNorm_neact]
  rw [hFa, hFb]
  have haN := neNorm_neNorm_neact a
  have hbN := neNorm_neNorm_neact b
  generalize neNorm a = x at haN ⊢
  generalize neNorm b = y at hbN ⊢
  have ⟨hxNe32, hxLe⟩ := (neNorm_iff_toNat x).mp haN
  have ⟨hyNe32, hyLe⟩ := (neNorm_iff_toNat y).mp hbN
  have ⟨hAz, hAi, hAs⟩ := f16ToExt_fields haN
  have ⟨hBz, hBi, hBs⟩ := f16ToExt_fields hbN
  rw [f16Ord_eq_signed, f16Ord_eq_signed]
  unfold extCmp
  simp only [hAz, hBz, hAi, hBi, hAs, hBs]
  have hltX : x.toNat < 65536 := x.toBitVec.isLt
  have hltY : y.toNat < 65536 := y.toBitVec.isLt
  by_cases hmx0 : x.toNat % 32768 = 0
  · have hsx : ¬(32768 ≤ x.toNat) := by omega
    by_cases hmy0 : y.toNat % 32768 = 0
    · simp only [hmx0, hmy0, hsx, decide_true, Bool.and_self, ↓reduceIte]
      exact (int_compare_eq (by split <;> omega)).symm
    · by_cases hsy : 32768 ≤ y.toNat
      · simp only [hmx0, hmy0, hsx, hsy, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact (int_compare_gt (by omega)).symm
      · simp only [hmx0, hmy0, hsx, hsy, decide_true, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact (int_compare_lt (by omega)).symm
  · by_cases hmy0 : y.toNat % 32768 = 0
    · have hsy : ¬(32768 ≤ y.toNat) := by omega
      by_cases hsx : 32768 ≤ x.toNat
      · simp only [hmx0, hmy0, hsx, hsy, decide_true, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact (int_compare_lt (by omega)).symm
      · simp only [hmx0, hmy0, hsx, hsy, decide_true, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact (int_compare_gt (by omega)).symm
    · by_cases hsd : decide (32768 ≤ x.toNat) != decide (32768 ≤ y.toNat)
      · by_cases hsx : 32768 ≤ x.toNat
        · have hsy : ¬(32768 ≤ y.toNat) := by simpa [hsx] using hsd
          simp only [hmx0, hmy0, hsx, hsy, decide_true, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact (int_compare_lt (by omega)).symm
        · have hsy : 32768 ≤ y.toNat := by simpa [hsx] using hsd
          simp only [hmx0, hmy0, hsx, hsy, decide_true, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          exact (int_compare_gt (by omega)).symm
      · have hsEq : decide (32768 ≤ x.toNat) = decide (32768 ≤ y.toNat) := by
          cases h1 : decide (32768 ≤ x.toNat) <;> cases h2 : decide (32768 ≤ y.toNat) <;> simp_all
        have hsIff : (32768 ≤ x.toNat) ↔ (32768 ≤ y.toNat) := by
          have := congrArg (· = true) hsEq; simpa using this
        simp only [hmx0, hmy0, hsd, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        have hOrd : compare (if 32768 ≤ x.toNat then -((x.toNat % 32768 : Nat) : Int) else ((x.toNat % 32768 : Nat) : Int))
              (if 32768 ≤ y.toNat then -((y.toNat % 32768 : Nat) : Int) else ((y.toNat % 32768 : Nat) : Int)) =
            (if decide (32768 ≤ x.toNat) then (compare (x.toNat % 32768) (y.toNat % 32768)).swap
             else compare (x.toNat % 32768) (y.toNat % 32768)) := by
          rw [signed_compare_eq]
          by_cases hs : 32768 ≤ x.toNat
          · simp only [hs, hsIff.mp hs, decide_true, ↓reduceIte]
          · simp only [hs, show ¬(32768 ≤ y.toNat) from fun h => hs (hsIff.mpr h), decide_false,
              Bool.false_eq_true, ↓reduceIte]
        rw [hOrd]
        by_cases hxi : x.toNat % 32768 = 31744
        · by_cases hyi : y.toNat % 32768 = 31744
          · simp only [hxi, hyi, decide_true, Bool.and_self, ↓reduceIte, nat_compare_eq rfl]
          · simp only [hxi, hyi, decide_true, decide_false, Bool.and_false, Bool.false_eq_true,
              ↓reduceIte, nat_compare_gt (by omega : y.toNat % 32768 < 31744)]
        · by_cases hyi : y.toNat % 32768 = 31744
          · simp only [hxi, hyi, decide_true, decide_false, Bool.false_and, Bool.false_eq_true,
              ↓reduceIte, nat_compare_lt (by omega : x.toNat % 32768 < 31744)]
          · simp only [hxi, hyi, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            have hMag := extMag_cmp_eq haN hbN (by omega) (by omega) (by omega) (by omega)
            cases hc : compare (f16ToExt x).exp (f16ToExt y).exp <;>
              (rw [hc] at hMag; dsimp only at hMag ⊢; rw [hMag])

private theorem extAdd_zero_right {a : ExtF16} (ha : a = extZero ∨ (a.isInf = false ∧ a.mant ≠ 0)) :
    extAdd a extZero = a := by
  rcases ha with rfl | ⟨hinf, hm⟩
  · rfl
  · unfold extAdd extZero
    simp only [hinf, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
      show (a.mant == 0) = false by simp [hm], beq_self_eq_true]

private theorem extMul_unit_left (s : Bool) {y : ExtF16} (hwf : ExtF16.Wf y)
    (hNotInf : y.isInf = false) (hmNe : y.mant ≠ 0) :
    extMul { sign := s, isInf := false, mant := 1024, exp := -10 } y =
      { y with sign := s != y.sign } := by
  cases y with | mk sy i m e =>
  simp only at hNotInf hmNe; subst hNotInf
  have hmB : 1024 ≤ m ∧ m < 2048 := by
    rcases hwf rfl with h0 | hb; exact absurd h0 hmNe; exact hb
  unfold extMul normRtaz
  have hmMulNe : 1024 * m ≠ 0 := by omega
  have hmsb : Nat.log2 (1024 * m) = 20 := by
    have hlo := (Nat.le_log2 hmMulNe).mpr (show 2 ^ 20 ≤ 1024 * m by omega)
    have hhi := (Nat.log2_lt hmMulNe).mpr (show 1024 * m < 2 ^ 21 by omega)
    omega
  have hq : (1024 * m + 1 <<< (20 - 10 - 1)) >>> (20 - 10) = m := by
    rw [show 20 - 10 - 1 = 9 by decide, show 20 - 10 = 10 by decide,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
      show (2 ^ 10 : Nat) = 1024 by decide, show (2 ^ 9 : Nat) = 512 by decide,
      Nat.mul_add_div (by omega), show 512 / 1024 = 0 by decide, Nat.add_zero]
  simp only [Bool.false_eq_true, ↓reduceIte,
    show (1024 == 0) = false from rfl, show (m == 0) = false by simp [hmNe], Bool.or_self,
    show (1024 * m == 0) = false by simp [hmMulNe], hmsb,
    show ¬(20 ≤ 10) by omega, hq, show ¬(m ≥ 2048) by omega, ExtF16.mk.injEq, true_and]
  omega

private theorem extToF16_neg_f16ToExt {x : UInt16}
    (hxN : neNorm x = x) (hx0 : x ≠ 0x0000) :
    extToF16 { f16ToExt x with sign := !(f16ToExt x).sign } = x ^^^ 0x8000 := by
  have hXorN := neNorm_xor_8000 hxN hx0
  have hlt : x.toNat < 65536 := x.toBitVec.isLt
  have ⟨hne32, _⟩ := (neNorm_iff_toNat x).mp hxN
  have hxPos : x.toNat ≠ 0 := fun h => hx0 (u16_eq_of_toNat h)
  have hXor0 : x ^^^ 0x8000 ≠ 0x0000 := fun heq => by
    have := congrArg UInt16.toNat heq; rw [u16_xor_8000_toNat] at this
    have h0 : (0x0000 : UInt16).toNat = 0 := rfl; rw [h0] at this
    split at this <;> omega
  have hMag : x.toNat % 32768 = (x ^^^ 0x8000).toNat % 32768 := by
    rw [u16_xor_8000_toNat]; split <;> omega
  have hSign : decide (32768 ≤ (x ^^^ 0x8000).toNat) = !(f16ToExt x).sign := by
    rw [(f16ToExt_fields hxN).2.2, u16_xor_8000_toNat]
    by_cases hs : x.toNat < 32768
    · simp [hs, show ¬(32768 ≤ x.toNat) by omega, show 32768 ≤ x.toNat + 32768 by omega]
    · simp [hs, show 32768 ≤ x.toNat by omega, show ¬(32768 ≤ x.toNat - 32768) by omega]
  rw [← hSign, ← f16ToExt_sign_eq hxN hXorN hx0 hXor0 hMag, extToF16_f16ToExt, hXorN]

private theorem f16ToExt_neNorm_eq (u : UInt16) : f16ToExt (neNorm u) = f16ToExt u := by
  unfold f16ToExt; rw [neNorm_neNorm_neact]

private theorem lutTable_eval_preScale_one_none (t : LutTable) (u : UInt16) (fromConv : Bool) :
    t.eval 0x3c00 none u fromConv = t.eval 0x3c00 none u true := by
  cases fromConv
  · unfold LutTable.eval
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, f16ToExt_neNorm_eq]
  · rfl

private theorem eval_pwl_slope {x slope : UInt16}
    (hxN : neNorm x = x) (h1 : 1 ≤ x.toNat % 32768) (h2 : x.toNat % 32768 < 31744)
    (hSlope : slope = 0x0000 ∨ slope = 0x3c00 ∨ slope = 0xbc00) :
    extToF16 (extAdd (extMul (f16ToExt slope) (f16ToExt x)) (f16ToExt 0)) =
      if slope == 0x0000 then 0x0000 else if slope == 0x3c00 then x else x ^^^ 0x8000 := by
  have ⟨hZ, hI, _⟩ := f16ToExt_fields hxN
  have hI' : (f16ToExt x).isInf = false := by rw [hI]; simp [show x.toNat % 32768 ≠ 31744 by omega]
  have hM : (f16ToExt x).mant ≠ 0 := by
    have : extIsZero (f16ToExt x) = false := by rw [hZ]; simp [show x.toNat % 32768 ≠ 0 by omega]
    unfold extIsZero at this; simp [hI'] at this; exact this
  have hx0 : x ≠ 0x0000 := fun h => by rw [h] at h1; exact absurd h1 (by decide)
  have h0Ext : f16ToExt 0 = extZero := rfl
  rw [h0Ext]
  rcases hSlope with rfl | rfl | rfl
  · simp [show f16ToExt 0x0000 = extZero from rfl, extMul, extAdd, extZero, extToF16]
  · have hmul : extMul (f16ToExt 0x3c00) (f16ToExt x) = f16ToExt x := by
      have := extMul_unit_left false (f16ToExt_wf x) hI' hM
      simpa [show f16ToExt 0x3c00 = { sign := false, isInf := false, mant := 1024, exp := -10 } from rfl] using this
    rw [hmul, extAdd_zero_right (Or.inr ⟨hI', hM⟩), extToF16_f16ToExt, hxN]
    simp [show ((0x3c00 : UInt16) == 0x0000) = false from rfl]
  · have hmul : extMul (f16ToExt 0xbc00) (f16ToExt x) = { f16ToExt x with sign := !(f16ToExt x).sign } := by
      have := extMul_unit_left true (f16ToExt_wf x) hI' hM
      simpa [show f16ToExt 0xbc00 = { sign := true, isInf := false, mant := 1024, exp := -10 } from rfl] using this
    rw [hmul, extAdd_zero_right (a := { f16ToExt x with sign := !(f16ToExt x).sign }) (Or.inr ⟨hI', hM⟩),
      extToF16_neg_f16ToExt hxN hx0]
    simp [show ((0xbc00 : UInt16) == 0x0000) = false from rfl,
      show ((0xbc00 : UInt16) == 0x3c00) = false from rfl]

private theorem int_compare_ne_gt (a b : Int) : (compare a b != .gt) = decide (a ≤ b) := by
  by_cases h1 : a < b
  · rw [int_compare_lt h1]; simp [show a ≤ b by omega]
  · by_cases h2 : a = b
    · rw [int_compare_eq h2]; simp [h2]
    · rw [int_compare_gt (by omega)]; simp [show ¬(a ≤ b) by omega]

private theorem int_compare_ne_lt (a b : Int) : (compare a b != .lt) = decide (b ≤ a) := by
  by_cases h1 : a < b
  · rw [int_compare_lt h1]; simp [show ¬(b ≤ a) by omega]
  · by_cases h2 : a = b
    · rw [int_compare_eq h2]; simp [h2]
    · rw [int_compare_gt (by omega)]; simp [show b ≤ a by omega]

private theorem lutTable_eval_pwl_core {p : PwlLut} {x : UInt16}
    (hxNorm : neNorm x = x)
    (hOutLo : neNorm p.outLo = p.outLo) (hOutHi : neNorm p.outHi = p.outHi)
    (hLo : neNorm p.lo = p.lo) (hHi : neNorm p.hi = p.hi) (hF0 : neNorm p.f0 = p.f0)
    (hLs : p.ls = 0x0000 ∨ p.ls = 0x3c00 ∨ p.ls = 0xbc00)
    (hRs : p.rs = 0x0000 ∨ p.rs = 0x3c00) :
    extToF16 (if (extCmp (f16ToExt x) (f16ToExt p.lo) != Ordering.gt) = true then f16ToExt p.outLo
        else if (extCmp (f16ToExt x) (f16ToExt p.hi) != Ordering.lt) = true then f16ToExt p.outHi
        else if (!((f16ToExt x).isInf) && (f16ToExt x).mant == 0) = true then
          f16ToExt ((Array.replicate 33 p.f0).getD 0 0)
        else if ((f16ToExt x).sign && ((f16ToExt x).isInf || (f16ToExt x).mant != 0)) = true then
          extAdd (extMul (f16ToExt p.ls) (f16ToExt x)) (f16ToExt 0)
        else extAdd (extMul (f16ToExt p.rs) (f16ToExt x)) (f16ToExt 0)) =
      if f16Ord x ≤ f16Ord p.lo then p.outLo
      else if f16Ord x ≥ f16Ord p.hi then p.outHi
      else if x == 0x0000 then p.f0
      else
        let slope := if (x &&& 0x8000) != 0 then p.ls else p.rs
        if slope == 0x0000 then 0x0000
        else if slope == 0x3c00 then x
        else x ^^^ 0x8000 := by
  rw [extCmp_f16ToExt, extCmp_f16ToExt, hxNorm, hLo, hHi, int_compare_ne_gt, int_compare_ne_lt]
  by_cases hle : f16Ord x ≤ f16Ord p.lo
  · simp only [hle, decide_true, ↓reduceIte, extToF16_f16ToExt, hOutLo]
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, ge_iff_le]
    by_cases hge : f16Ord p.hi ≤ f16Ord x
    · simp only [hge, decide_true, ↓reduceIte, extToF16_f16ToExt, hOutHi]
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      have ⟨hLoB, _⟩ := neNorm_f16Ord_bounds hLo
      have ⟨_, hHiB⟩ := neNorm_f16Ord_bounds hHi
      have ⟨hxNe32, hxLe⟩ := (neNorm_iff_toNat x).mp hxNorm
      have ⟨hZ, hI, hS⟩ := f16ToExt_fields hxNorm
      by_cases hx0 : x = 0x0000
      · rw [hx0]
        have hf0Get : (Array.replicate 33 p.f0).getD 0 0 = p.f0 := by
          rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; simp
        simp only [show f16ToExt 0x0000 = extZero from rfl, extZero, Bool.not_false,
          beq_self_eq_true, Bool.and_self, ↓reduceIte, hf0Get, extToF16_f16ToExt, hF0]
      · have hxPos : x.toNat % 32768 ≠ 0 := fun h => by
          have hlt : x.toNat < 65536 := x.toBitVec.isLt
          exact hx0 (u16_eq_zero_of_toNat (by omega))
        have hxNotInf : x.toNat % 32768 ≠ 31744 := fun h => by
          have hxOrd := f16Ord_eq_signed x; rw [h] at hxOrd; split at hxOrd <;> omega
        have hI' : (f16ToExt x).isInf = false := by rw [hI]; simp [hxNotInf]
        have hM : (f16ToExt x).mant ≠ 0 := by
          have : extIsZero (f16ToExt x) = false := by rw [hZ]; simp [hxPos]
          unfold extIsZero at this; simp [hI'] at this; exact this
        simp only [hI', hS, beq_eq_false_iff_ne.mpr hx0, u16_and_8000_ne_zero,
          show ((f16ToExt x).mant == 0) = false by simp [hM],
          show ((f16ToExt x).mant != 0) = true by simp [hM],
          Bool.and_false, Bool.false_or, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
        by_cases hneg : 32768 ≤ x.toNat
        · simp only [hneg, decide_true, ↓reduceIte]
          exact eval_pwl_slope hxNorm (by omega) (by omega) hLs
        · simp only [hneg, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact eval_pwl_slope hxNorm (by omega) (by omega) (by rcases hRs with h | h <;> simp [h])

/-- Reduction lemma: for every valid exact `PwlLut` (`mode ∈ {0x0001, 0x0021}`, normalized words,
    `ls ∈ {0, +1, -1}`, `rs ∈ {0, +1}`), general `LutTable.eval` on `pwlToLutTable p` with
    `preScale = 0x3c00` and `inputShift? = none` agrees bit-for-bit with `PwlLut.eval` for both
    `fromConv = false` and `fromConv = true`. -/
private theorem lutTable_eval_pwl_eq {p : PwlLut}
    (hMode : p.mode = 0x0001 ∨ p.mode = 0x0021)
    (hOutLo : neNorm p.outLo = p.outLo) (hOutHi : neNorm p.outHi = p.outHi)
    (hLo : neNorm p.lo = p.lo) (hHi : neNorm p.hi = p.hi) (hF0 : neNorm p.f0 = p.f0)
    (hLs : p.ls = 0x0000 ∨ p.ls = 0x3c00 ∨ p.ls = 0xbc00)
    (hRs : p.rs = 0x0000 ∨ p.rs = 0x3c00)
    (u : UInt16) (fromConv : Bool) :
    (pwlToLutTable p).eval 0x3c00 none u fromConv = p.eval u := by
  rw [lutTable_eval_preScale_one_none]
  unfold LutTable.eval PwlLut.eval pwlToLutTable
  rcases hMode with hm | hm
  · simp only [hm, show ((0x0001 : UInt16) &&& 0xe0) = 0x00 from rfl,
      show ((0x0001 : UInt16) &&& 0x1f) = 0x01 from rfl,
      show ((0x0001 : UInt16) == 0x0021) = false from rfl,
      show ((0x00 : UInt16) == 0xc0) = false from rfl, show ((0x00 : UInt16) == 0x80) = false from rfl,
      beq_self_eq_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact lutTable_eval_pwl_core (neNorm_neNorm_neact u) hOutLo hOutHi hLo hHi hF0 hLs hRs
  · simp only [hm, show ((0x0021 : UInt16) &&& 0xe0) = 0x20 from rfl,
      show ((0x0021 : UInt16) &&& 0x1f) = 0x01 from rfl,
      show ((0x20 : UInt16) == 0x00) = false from rfl,
      show ((0x20 : UInt16) == 0xc0) = false from rfl, show ((0x20 : UInt16) == 0x80) = false from rfl,
      beq_self_eq_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      extAbs_f16ToExt, neNorm_neNorm_neact]
    exact lutTable_eval_pwl_core (neNorm_and_7fff u) hOutLo hOutHi hLo hHi hF0 hLs hRs

private theorem neNorm_of_isFiniteNorm_neact {h : UInt16} (hf : isFiniteNormF16 h = true) :
    neNorm h = h := by
  unfold isFiniteNormF16 at hf; simp only [Bool.and_eq_true, beq_iff_eq] at hf; exact hf.2

private theorem expectedPwlLut_props {op : NeActOpDesc} {p : PwlLut}
    (hValid : op.Valid) (hExp : expectedPwlLut? op = some p) :
    (p.mode = 0x0001 ∨ p.mode = 0x0021) ∧
    neNorm p.outLo = p.outLo ∧ neNorm p.outHi = p.outHi ∧
    neNorm p.lo = p.lo ∧ neNorm p.hi = p.hi ∧ neNorm p.f0 = p.f0 ∧
    (p.ls = 0x0000 ∨ p.ls = 0x3c00 ∨ p.ls = 0xbc00) ∧
    (p.rs = 0x0000 ∨ p.rs = 0x3c00) := by
  cases op with
  | copy | relu | generalLut _ _ _ => simp [expectedPwlLut?] at hExp
  | relu6 =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp; dsimp only
    exact ⟨Or.inl rfl, rfl, by decide, rfl, by decide, rfl, Or.inr (Or.inl rfl), Or.inr rfl⟩
  | clip lo hi =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp; dsimp only
    have hlo := neNorm_of_isFiniteNorm_neact hValid.1
    have hhi := neNorm_of_isFiniteNorm_neact hValid.2.1
    exact ⟨Or.inl rfl, hlo, hhi, hlo, hhi,
      by unfold f16Clamp; split; exact hlo; split; exact hhi; rfl,
      Or.inr (Or.inl rfl), Or.inr rfl⟩
  | abs =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp; dsimp only
    exact ⟨Or.inr rfl, by decide, by decide, by decide, by decide, rfl, Or.inr (Or.inr rfl), Or.inr rfl⟩
  | sign =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp; dsimp only
    exact ⟨Or.inl rfl, by decide, by decide, by decide, by decide, rfl, Or.inl rfl, Or.inl rfl⟩
  | threshold a | clampMax a =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp; dsimp only
    have ha := neNorm_of_isFiniteNorm_neact hValid
    exact ⟨Or.inl rfl, ha, by decide, ha, by decide, by split <;> first | exact ha | rfl,
      Or.inr (Or.inl rfl), Or.inr rfl⟩
  | thresholdedRelu a =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp; dsimp only
    exact ⟨Or.inl rfl, rfl, by decide, neNorm_of_isFiniteNorm_neact hValid, by decide, rfl,
      Or.inr (Or.inl rfl), Or.inr rfl⟩
  | clampMin v =>
    simp only [expectedPwlLut?, Option.some.injEq] at hExp; subst hExp; dsimp only
    have hv := neNorm_of_isFiniteNorm_neact hValid
    exact ⟨Or.inl rfl, by decide, hv, by decide, hv, by split <;> first | exact hv | rfl,
      Or.inr (Or.inl rfl), Or.inr rfl⟩

private theorem lutTable_eval_eq_op_pwl {op : NeActOpDesc} {tbl : Machine.LutTable}
    {preScale : UInt16} {shift? : Option UInt16}
    (hValid : op.Valid)
    (hMap : (expectedPwlLut? op).map (fun pwl => (pwlToLutTable pwl, (0x3c00 : UInt16), (none : Option UInt16))) =
      some (tbl, preScale, shift?)) (u : UInt16) (fromConv : Bool) :
    tbl.eval preScale (if fromConv then none else shift?) u fromConv = op.eval u := by
  cases hp : expectedPwlLut? op with
  | none => simp [hp] at hMap
  | some pwl =>
    simp only [hp, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hMap
    rcases hMap with ⟨rfl, rfl, rfl⟩
    have ⟨hM, hOL, hOH, hL, hH, hF0, hLs, hRs⟩ := expectedPwlLut_props hValid hp
    cases fromConv <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      rw [lutTable_eval_pwl_eq hM hOL hOH hL hH hF0 hLs hRs u] <;>
      exact pwlLut_eval_eq_op hValid hp u

/-- General LUT evaluation soundness for standalone `neAct` (`fromConv := false`): for every
    LUT-backed `NeActOpDesc` (all 8 exact PWL ops + all 15 smooth/transcendental ops),
    `LutTable.eval` on the validated `(tbl, preScale, shift?)` agrees bit-for-bit with
    `NeActOpDesc.eval` for every `u : UInt16`. -/
theorem lutTable_eval_eq_op {op : NeActOpDesc} {tbl : Machine.LutTable}
    {preScale : UInt16} {shift? : Option UInt16}
    (hValid : op.Valid) (hExp : expectedLutConfig? op = some (tbl, preScale, shift?)) (u : UInt16) :
    tbl.eval preScale shift? u false = op.eval u := by
  cases op with
  | generalLut t ps sh =>
    simp only [expectedLutConfig?, Option.some.injEq, Prod.mk.injEq] at hExp
    rcases hExp with ⟨rfl, rfl, rfl⟩; rfl
  | copy | relu => simp [expectedLutConfig?, expectedPwlLut?] at hExp
  | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _ =>
    exact lutTable_eval_eq_op_pwl hValid hExp u false

/-- General LUT evaluation soundness for fused `neConv + LUT` (`inputShift? = none`,
    `fromConv := true`): agrees bit-for-bit with `NeActOpDesc.evalPostConv` for every `u : UInt16`. -/
theorem lutTable_eval_eq_opPostConv {op : NeActOpDesc} {tbl : Machine.LutTable}
    {preScale : UInt16} {shift? : Option UInt16}
    (hValid : op.Valid) (hExp : expectedLutConfig? op = some (tbl, preScale, shift?)) (u : UInt16) :
    tbl.eval preScale none u true = op.evalPostConv u := by
  cases op with
  | generalLut t ps sh =>
    simp only [expectedLutConfig?, Option.some.injEq, Prod.mk.injEq] at hExp
    rcases hExp with ⟨rfl, rfl, rfl⟩; rfl
  | copy | relu => simp [expectedLutConfig?, expectedPwlLut?] at hExp
  | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _ =>
    exact lutTable_eval_eq_op_pwl hValid hExp u true

instance : LawfulBEq Machine.LutTable where
  eq_of_beq {a b} h := by
    cases a with | mk lo1 hi1 outLo1 outHi1 ys1 ls1 li1 rs1 ri1 k1 mode1 =>
    cases b with | mk lo2 hi2 outLo2 outHi2 ys2 ls2 li2 rs2 ri2 k2 mode2 =>
    change (lo1 == lo2 && (hi1 == hi2 && (outLo1 == outLo2 && (outHi1 == outHi2 && (ys1 == ys2 &&
      (ls1 == ls2 && (li1 == li2 && (rs1 == rs2 && (ri1 == ri2 && (k1 == k2 && mode1 == mode2)))))))))) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl
  rfl {a} := by
    cases a with | mk lo1 hi1 outLo1 outHi1 ys1 ls1 li1 rs1 ri1 k1 mode1 =>
    change (lo1 == lo1 && (hi1 == hi1 && (outLo1 == outLo1 && (outHi1 == outHi1 && (ys1 == ys1 &&
      (ls1 == ls1 && (li1 == li1 && (rs1 == rs1 && (ri1 == ri1 && (k1 == k1 && mode1 == mode1)))))))))) = true
    simp only [beq_self_eq_true, Bool.and_self]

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

private theorem guard_bind_ok {β : Type} {c : Bool} {msg : String}
    {f : Unit → Except String β} {r : β}
    (h : (guardOk c msg >>= f) = .ok r) : c = true ∧ f () = .ok r := by
  obtain ⟨_, hg, hf⟩ := except_bind_ok' h; exact ⟨guardOk_ok' hg, hf⟩

private theorem guardEq_bind_ok {α β : Type} [BEq α] [LawfulBEq α] {a b : α} {msg : String}
    {f : Unit → Except String β} {r : β}
    (h : (guardOk (a == b) msg >>= f) = .ok r) : a = b ∧ f () = .ok r := by
  obtain ⟨hg, hf⟩ := guard_bind_ok h; exact ⟨beq_iff_eq.mp hg, hf⟩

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
  obtain ⟨hTsz, hVal⟩ := guardEq_bind_ok hVal
  dsimp only at hVal
  obtain ⟨hNodupB, hVal⟩ := guard_bind_ok hVal
  obtain ⟨hCls', hVal⟩ := guard_bind_ok hVal
  have hCls : (classifyTask task != .neAct) = false := by simp [bne, hCls']
  obtain ⟨dwW, hDwReg, hVal⟩ := except_bind_ok' hVal
  obtain ⟨pgi, hDwDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨hPgi, hVal⟩ := guardEq_bind_ok hVal
  obtain ⟨ncW, hNcReg, hVal⟩ := except_bind_ok' hVal
  obtain ⟨kind, hKindDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨wide, hWideDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨hNcOk, hVal⟩ := guard_bind_ok hVal
  simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
  obtain ⟨ntW, hNtReg, hVal⟩ := except_bind_ok' hVal
  obtain ⟨ocg, hOcgDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨hOcg, hVal⟩ := guardEq_bind_ok hVal
  obtain ⟨opW, hOpReg, hVal⟩ := except_bind_ok' hVal
  obtain ⟨noSh, hNoShDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨relu, hReluDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨lut, hLutDec, hVal⟩ := except_bind_ok' hVal
  obtain ⟨scW, hScReg, hVal⟩ := except_bind_ok' hVal
  obtain ⟨scV, hScDec, hVal⟩ := except_bind_ok' hVal
  unfold Machine.runNeAct
  simp only [hSlice, hDecode, hT0, hTsz, hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec,
    hWideDec, hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hReluDec, hLutDec,
    hScReg, hScDec, bne_self_eq_false, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, bind, Except.bind]
  cases hExp : expectedLutConfig? desc.op with
  | none =>
    simp only [hExp] at hVal
    obtain ⟨hBits, hVal⟩ := guard_bind_ok hVal
    simp only [Bool.and_eq_true, beq_iff_eq] at hBits
    rcases hBits with ⟨⟨hNoSh, hLut0⟩, hReluEq⟩
    obtain ⟨hSc, hOne⟩ := guardEq_bind_ok hVal
    cases hop : desc.op with
    | copy | relu =>
      simp only [hop] at hReluEq
      obtain ⟨y, hyRun, hyElem⟩ := validateOneSrc_sound info task.writes Machine.neActRegs desc.dims hOne _ x
      exact ⟨y, by simpa [hNoSh, hLut0, hReluEq, hSc] using hyRun,
        fun ch r col => by simpa [hop, NeActOpDesc.eval] using hyElem ch r col⟩
    | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _
    | generalLut _ _ _ =>
      simp [hop, expectedLutConfig?, expectedPwlLut?] at hExp
  | some cfg =>
    rcases cfg with ⟨expTbl, expPreScale, expShift?⟩
    simp only [hExp] at hVal
    obtain ⟨hBits, hVal⟩ := guard_bind_ok hVal
    simp only [Bool.and_eq_true, beq_iff_eq] at hBits
    rcases hBits with ⟨hLut1, hRelu0⟩
    obtain ⟨hSc, hVal⟩ := guard_bind_ok hVal
    simp only [Bool.and_eq_true, beq_iff_eq] at hSc
    rcases hSc with ⟨hScEq, hScFin⟩
    obtain ⟨tbl, hLutDecTbl, hVal⟩ := except_bind_ok' hVal
    obtain ⟨hTblEq, hValAfterTbl⟩ := guardEq_bind_ok hVal; subst hTblEq
    cases hSh : expShift? with
    | none =>
      simp only [hSh] at hValAfterTbl
      obtain ⟨hNoSh, hOne⟩ := guardEq_bind_ok hValAfterTbl
      obtain ⟨y, hyRun, hyElem⟩ := validateOneSrc_sound info task.writes Machine.neActLutRegs desc.dims
        hOne (fun u => tbl.eval expPreScale none u false) x
      exact ⟨y, by simpa [hLut1, hRelu0, hScEq, hScFin, hLutDecTbl, hNoSh] using hyRun,
        fun ch r col => by rw [hyElem ch r col, lutTable_eval_eq_op hValid.2.2.2 (hSh ▸ hExp)]⟩
    | some expShift =>
      simp only [hSh] at hValAfterTbl
      obtain ⟨hNoSh, hValAfterTbl⟩ := guardEq_bind_ok hValAfterTbl
      obtain ⟨seW, hSeReg, hValAfterTbl⟩ := except_bind_ok' hValAfterTbl
      obtain ⟨seV, hSeDec, hValAfterTbl⟩ := except_bind_ok' hValAfterTbl
      obtain ⟨hSe1, hValAfterTbl⟩ := guardEq_bind_ok hValAfterTbl
      obtain ⟨sbW, hSbReg, hValAfterTbl⟩ := except_bind_ok' hValAfterTbl
      obtain ⟨sbV, hSbDec, hValAfterTbl⟩ := except_bind_ok' hValAfterTbl
      obtain ⟨hSb, hOne⟩ := guard_bind_ok hValAfterTbl
      simp only [Bool.and_eq_true, beq_iff_eq] at hSb
      rcases hSb with ⟨hSbEq, hSbFin⟩
      obtain ⟨y, hyRun, hyElem⟩ := validateOneSrc_sound info task.writes Machine.neActLutShiftRegs desc.dims
        hOne (fun u => tbl.eval expPreScale (some expShift) u false) x
      exact ⟨y, by simpa [hLut1, hRelu0, hScEq, hScFin, hLutDecTbl, hNoSh, hSeReg, hSeDec, hSe1,
        hSbReg, hSbDec, hSbEq, hSbFin] using hyRun,
        fun ch r col => by rw [hyElem ch r col, lutTable_eval_eq_op hValid.2.2.2 (hSh ▸ hExp)]⟩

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
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := except_bind_ok' h
    obtain ⟨_, hVal, h⟩ := except_bind_ok' h
    repeat
      first
        | (cases h; exact hVal)
        | (obtain ⟨_, _, h⟩ := except_bind_ok' h)
        | split at h
        | (simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h)
  · next hne =>
    have hCm : cm = c := by
      repeat
        first
          | (cases h; rfl)
          | (obtain ⟨_, _, h⟩ := except_bind_ok' h)
          | split at h
          | (simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h)
    subst hCm; simp [htot] at hne

/-- Every single-task `.ok (aneOut, cm)` returned by `compileAneProgram aneIn` has passed
    `validateSingleNeActHwx` against the caller's input program `aneIn`. -/
theorem compileAneProgram_neact_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = 1) :
    validateSingleNeActHwx aneIn cm.hwx cm.info = .ok () := by
  unfold compileAneProgram at h
  obtain ⟨_, _, h⟩ := except_bind_ok' h
  cases stripMode <;>
    (dsimp only at h
     repeat
       first
         | exact finalizeAneCompile_neact_sound h htot
         | (cases h; exact finalizeAneCompile_neact_sound ‹_› htot)
         | (obtain ⟨_, _, h⟩ := except_bind_ok' h)
         | split at h)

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

end Vane.Proofs
