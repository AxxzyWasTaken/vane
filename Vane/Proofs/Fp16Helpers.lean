module

public import Vane.Spec.NeActAneDesc
import Vane.Proofs.ProofHelpers

public section

/-!
# Shared FP16, `neNorm`, `scaleRna`, `q15ToFp16`, and `ExtF16` Proof Helpers

Unifies bit-level `UInt16` FP16 extraction/packing lemmas, `neNorm` fixed-point and
case-decomposition lemmas, `isFiniteNormF16` bridges, `scaleRna` / shift-rounding
significand bounds, `neNorm_q15ToFp16`, and `ExtF16Wf` / `neNorm_extToF16` across
`BackendNeAct`, `BackendDag.Core`, `CoreToHwx.ConstBinary`, `CoreToHwx.MatmulView`,
and `Fusion`.
-/

namespace Vane.Proofs.Fp16Helpers

open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

private theorem nat_lt_of_ble {a b : Nat} (h : (a + 1).ble b = true) : a < b :=
  Nat.lt_of_succ_le (Nat.le_of_ble_eq_true h)

-- ============================================================================
-- 1. `UInt16` FP16 Bit-Field Lemmas
-- ============================================================================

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

theorem u16_and_7fff_toNat (u : UInt16) : (u &&& 0x7fff).toNat = u.toNat % 32768 := by
  simpa using u16_and_mask_shift u 0x7fff 0 15 rfl

theorem u16_and_3ff_toNat (u : UInt16) : (u &&& 0x3ff).toNat = u.toNat % 1024 := by
  simpa using u16_and_mask_shift u 0x3ff 0 10 rfl

theorem u16_expRaw_toNat (u : UInt16) :
    ((u >>> 10) &&& 0x1f).toNat = (u.toNat % 32768) / 1024 := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  rw [UInt16.toNat_and, UInt16.toNat_shiftRight,
    show (10 : UInt16).toNat % 16 = 10 from rfl,
    Nat.shiftRight_eq_div_pow, show (2 ^ 10 : Nat) = 1024 from rfl,
    show (0x1f : UInt16).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem u16_and_8000_toNat (u : UInt16) :
    (u &&& 0x8000).toNat = if u.toNat < 32768 then 0 else 32768 := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  rw [u16_and_mask_shift u 0x8000 15 1 rfl]; split <;> omega

theorem u16_and_7c00_eq_iff (u : UInt16) :
    ((u &&& 0x7c00) == 0x7c00) = decide (31744 ≤ u.toNat % 32768) := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  have hnat := u16_and_mask_shift u 0x7c00 10 5 rfl
  have h7c : (0x7c00 : UInt16).toNat = 31744 := rfl
  have heq : (u &&& 0x7c00 = 0x7c00) ↔ 31744 ≤ u.toNat % 32768 := by
    constructor
    · intro h; have := congrArg UInt16.toNat h; rw [hnat, h7c] at this; omega
    · intro h; apply u16_eq_of_toNat; rw [hnat, h7c]; omega
  by_cases h : 31744 ≤ u.toNat % 32768
  · simp [heq.mpr h, h]
  · simp [show u &&& 0x7c00 ≠ 0x7c00 from fun h' => h (heq.mp h'), h]

theorem u16_and_7fff_eq_zero {w : UInt16} (h : (w &&& 0x7fff) = 0) :
    w = 0 ∨ w = 0x8000 := by
  have hNat : w.toNat % 32768 = 0 := by
    have h1 := congrArg UInt16.toNat h
    rwa [u16_and_7fff_toNat] at h1
  have hwLt : w.toNat < 65536 := w.toBitVec.isLt
  rcases (show w.toNat = 0 ∨ w.toNat = 32768 by omega) with h0 | h1
  · exact Or.inl (u16_eq_of_toNat h0)
  · exact Or.inr (u16_eq_of_toNat h1)

private theorem u16_and_fc00_of_ge (u : UInt16) (hge : 31744 ≤ u.toNat % 32768) :
    u &&& 0xfc00 = if u.toNat < 32768 then 0x7c00 else 0xfc00 := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  have hnat := u16_and_mask_shift u 0xfc00 10 6 rfl
  apply u16_eq_of_toNat; rw [hnat]; split
  · have : (0x7c00 : UInt16).toNat = 31744 := rfl
    omega
  · have : (0xfc00 : UInt16).toNat = 64512 := rfl
    omega

private theorem u16_or_disjoint_toNat {a b k : Nat} (ha : a < 2 ^ k) (hTot : a + 2 ^ k * b < 65536) :
    ((2 ^ k * b).toUInt16 ||| a.toUInt16).toNat = 2 ^ k * b + a := by
  rw [UInt16.toNat_or, nat_toUInt16_toNat, nat_toUInt16_toNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hTot),
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hTot)]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.add_comm (2 ^ k * b) a, nat_testBit_add_two_pow_mul ha]
  by_cases hi : i < k
  · have hb0 : (2 ^ k * b).testBit i = false := by
      rw [Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp [Nat.not_le_of_lt hi]
    simp [hi, hb0]
  · have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_lt hi)))
    rw [ha0, Bool.or_false, Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    simp [hi, Nat.le_of_not_lt hi]

theorem u16_shl10_or {e f : Nat} (he : e < 32) (hf : f < 1024) :
    (e.toUInt16 <<< 10) ||| f.toUInt16 = (2 ^ 10 * e + f).toUInt16 := by
  have he65 : e < 65536 := Nat.lt_trans he (nat_lt_of_ble rfl)
  have h10e : 2 ^ 10 * e < 65536 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left he (Nat.two_pow_pos 10)) (Nat.le_of_ble_eq_true rfl)
  have hTot : f + 2 ^ 10 * e < 65536 :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add hf (Nat.mul_lt_mul_of_pos_left he (Nat.two_pow_pos 10)))
      (Nat.le_of_ble_eq_true rfl)
  have hSh : e.toUInt16 <<< 10 = (2 ^ 10 * e).toUInt16 := by
    apply u16_eq_of_toNat
    rw [UInt16.toNat_shiftLeft, nat_toUInt16_toNat, nat_toUInt16_toNat,
      show (10 : UInt16).toNat % 16 = 10 from rfl,
      Nat.mod_eq_of_lt he65, Nat.shiftLeft_eq, Nat.mul_comm e (2 ^ 10), Nat.mod_eq_of_lt h10e]
  rw [hSh]; apply u16_eq_of_toNat
  rw [u16_or_disjoint_toNat (show f < 2 ^ 10 from hf) hTot,
    nat_toUInt16_toNat, Nat.mod_eq_of_lt (Nat.add_comm _ _ ▸ hTot)]

theorem u16_signBit_or_toNat (s : Bool) {body : Nat} (hb : body < 32768) :
    ((if s then (0x8000 : UInt16) else 0x0000) ||| body.toUInt16).toNat =
      (if s then 32768 else 0) + body := by
  cases s with
  | false => simp [Nat.mod_eq_of_lt (Nat.lt_trans hb (nat_lt_of_ble rfl : 32768 < 65536))]
  | true =>
    simp only [↓reduceIte]
    rw [show (0x8000 : UInt16) = (2 ^ 15 * 1).toUInt16 from rfl,
      u16_or_disjoint_toNat (show body < 2 ^ 15 from hb) (Nat.add_lt_add_right hb (2 ^ 15 * 1))]

-- ============================================================================
-- 2. `neNorm` Fixed-Point, `isFiniteNormF16`, and Case Decomposition
-- ============================================================================

private theorem neNorm_toNat_props (u : UInt16) :
    (neNorm u).toNat ≠ 32768 ∧ (neNorm u).toNat % 32768 ≤ 31744 := by
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  unfold neNorm
  by_cases hnz : u == 0x8000
  · simp only [hnz, ↓reduceIte]; exact ⟨Nat.noConfusion, Nat.zero_le _⟩
  · simp only [hnz, Bool.false_eq_true, ↓reduceIte, u16_and_7c00_eq_iff]
    have hne : u.toNat ≠ 32768 := fun h => hnz (by have : u = 0x8000 := u16_eq_of_toNat h; simp [this])
    by_cases hge : 31744 ≤ u.toNat % 32768
    · simp only [hge, decide_true, ↓reduceIte, u16_and_fc00_of_ge u hge]
      by_cases hs : u.toNat < 32768
      · simp only [hs, ↓reduceIte]; exact ⟨Nat.ne_of_lt (nat_lt_of_ble rfl), Nat.le_refl _⟩
      · simp only [hs, ↓reduceIte]; exact ⟨Nat.ne_of_gt (nat_lt_of_ble rfl), Nat.le_refl _⟩
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hne, Nat.le_of_lt (Nat.lt_of_not_ge hge)⟩

theorem neNorm_iff_toNat (x : UInt16) :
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
      · have : (0x7c00 : UInt16).toNat = 31744 := rfl
        omega
      · have : (0xfc00 : UInt16).toNat = 64512 := rfl
        omega
    · simp [hge]

theorem neNorm_idem (u : UInt16) : neNorm (neNorm u) = neNorm u :=
  (neNorm_iff_toNat _).mpr (neNorm_toNat_props u)

theorem neNorm_and_7fff (u : UInt16) :
    neNorm (neNorm u &&& 0x7fff) = neNorm u &&& 0x7fff := by
  have ⟨_, hle⟩ := neNorm_toNat_props u
  rw [neNorm_iff_toNat, u16_and_7fff_toNat]; omega

theorem neNorm_of_isFiniteNormF16 {h : UInt16} (hf : isFiniteNormF16 h = true) :
    neNorm h = h := by
  unfold isFiniteNormF16 at hf; simp only [Bool.and_eq_true, beq_iff_eq] at hf; exact hf.2

theorem neNorm_of_fin_ne_negZero {u : UInt16}
    (hfin : (u &&& 0x7c00) ≠ 0x7c00) (hne : u ≠ 0x8000) : neNorm u = u := by
  unfold neNorm
  simp [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr hfin]

theorem neNorm_cases {u : UInt16} (hu : neNorm u = u) :
    u = 0x0000 ∨ u = 0x7c00 ∨ u = 0xfc00 ∨ ((u &&& 0x7c00) ≠ 0x7c00 ∧ u ≠ 0x8000) := by
  have ⟨hne32, hle⟩ := (neNorm_iff_toNat u).mp hu
  have hlt : u.toNat < 65536 := u.toBitVec.isLt
  by_cases h31 : u.toNat % 32768 = 31744
  · by_cases hs : u.toNat < 32768
    · exact Or.inr (Or.inl (u16_eq_of_toNat (by have : (0x7c00 : UInt16).toNat = 31744 := rfl; omega)))
    · exact Or.inr (Or.inr (Or.inl (u16_eq_of_toNat (by have : (0xfc00 : UInt16).toNat = 64512 := rfl; omega))))
  · refine Or.inr (Or.inr (Or.inr ⟨fun heq => ?_, fun heq => hne32 (by rw [heq]; rfl)⟩))
    have hiff := u16_and_7c00_eq_iff u
    rw [beq_iff_eq.mpr heq] at hiff
    exact h31 (Nat.le_antisymm hle (of_decide_eq_true hiff.symm))

private theorem neNorm_signBit_or (s : Bool) {body : Nat} (h1 : 1 ≤ body) (h2 : body < 31744) :
    neNorm ((if s then (0x8000 : UInt16) else 0x0000) ||| body.toUInt16) =
      (if s then (0x8000 : UInt16) else 0x0000) ||| body.toUInt16 := by
  have hlt32 : body < 32768 := Nat.lt_trans h2 (nat_lt_of_ble rfl)
  rw [neNorm_iff_toNat, u16_signBit_or_toNat s hlt32]
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mod_eq_of_lt hlt32]
    exact ⟨Nat.ne_of_lt hlt32, Nat.le_of_lt h2⟩
  · simp only [↓reduceIte, Nat.add_mod_left, Nat.mod_eq_of_lt hlt32]
    exact ⟨Nat.ne_of_gt (Nat.lt_add_of_pos_right h1), Nat.le_of_lt h2⟩

private theorem neNorm_pack_normal (s : Bool) {e f : Nat} (he1 : 1 ≤ e) (he2 : e < 31) (hf : f < 1024) :
    neNorm ((if s then (0x8000 : UInt16) else 0x0000) ||| (e.toUInt16 <<< 10) ||| f.toUInt16) =
      (if s then (0x8000 : UInt16) else 0x0000) ||| (e.toUInt16 <<< 10) ||| f.toUInt16 := by
  rw [UInt16.or_assoc, u16_shl10_or (Nat.lt_trans he2 (Nat.lt_succ_self 31)) hf]
  exact neNorm_signBit_or s
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl : 1 ≤ 2 ^ 10 * 1)
      (Nat.le_trans (Nat.mul_le_mul_left _ he1) (Nat.le_add_right _ _)))
    (by omega)

-- ============================================================================
-- 3. Significand Normalization Bounds (`shiftLeft_log2_bounds`, `round_shift_bounds`, `scaleRna`)
-- ============================================================================

theorem shiftLeft_log2_bounds {m : Nat} (hmNe : m ≠ 0) (hle : Nat.log2 m ≤ 10) :
    1024 ≤ m <<< (10 - Nat.log2 m) ∧ m <<< (10 - Nat.log2 m) < 2048 := by
  have hlo : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hmNe
  have hhi : m < 2 ^ (Nat.log2 m + 1) := (Nat.log2_lt hmNe).mp (Nat.lt_succ_self _)
  rw [Nat.shiftLeft_eq]
  have h1 : 2 ^ Nat.log2 m * 2 ^ (10 - Nat.log2 m) = 1024 := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hle]
  have h2 : 2 ^ (Nat.log2 m + 1) * 2 ^ (10 - Nat.log2 m) = 2048 := by
    rw [← Nat.pow_add, show Nat.log2 m + 1 + (10 - Nat.log2 m) = 11 by omega]
  exact ⟨h1 ▸ Nat.mul_le_mul_right _ hlo,
    h2 ▸ Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _)⟩

theorem round_shift_bounds {m k : Nat} (hk : 10 < k) (hmLo : 2 ^ k ≤ m) (hmHi : m < 2 ^ (k + 1)) :
    1024 ≤ (m + (1 <<< (k - 10 - 1))) >>> (k - 10) ∧
    (m + (1 <<< (k - 10 - 1))) >>> (k - 10) ≤ 2048 := by
  let s := k - 10
  have h2sPos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hpowLo : 1024 * 2 ^ s = 2 ^ k := by
    rw [show (1024 : Nat) = 2 ^ 10 from rfl, ← Nat.pow_add, Nat.add_sub_cancel' (Nat.le_of_lt hk)]
  have hpowHi : 2048 * 2 ^ s = 2 ^ (k + 1) := by
    rw [show (2048 : Nat) = 2 ^ 11 from rfl, ← Nat.pow_add, show 11 + s = k + 1 by omega]
  have hhalfLt : 1 <<< (s - 1) < 2 ^ s := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right Nat.one_lt_two (Nat.sub_lt (Nat.sub_pos_of_lt hk) Nat.zero_lt_one)
  rw [Nat.shiftRight_eq_div_pow]
  refine ⟨(Nat.le_div_iff_mul_le h2sPos).mpr (hpowLo ▸ Nat.le_trans hmLo (Nat.le_add_right m _)),
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h2sPos).mpr ?_)⟩
  have h2049 : 2049 * 2 ^ s = 2048 * 2 ^ s + 2 ^ s := by
    change (2048 + 1) * 2 ^ s = _; rw [Nat.add_mul, Nat.one_mul]
  rw [h2049, hpowHi]
  exact Nat.add_lt_add hmHi hhalfLt

theorem scaleRna_norm_bounds {m : Nat} (hm : m ≠ 0) :
    1024 ≤ scaleRna m (10 - (Nat.log2 m : Int)) ∧
    scaleRna m (10 - (Nat.log2 m : Int)) ≤ 2048 := by
  unfold scaleRna
  by_cases hge : (10 - (Nat.log2 m : Int)) ≥ 0
  · simp only [hge, ↓reduceIte, show (10 - (Nat.log2 m : Int)).toNat = 10 - Nat.log2 m by omega]
    have ⟨hlo, hhi⟩ := shiftLeft_log2_bounds hm (by omega)
    rw [Nat.shiftLeft_eq] at hlo hhi
    exact ⟨hlo, Nat.le_of_lt hhi⟩
  · simp only [hge, ↓reduceIte, show (-(10 - (Nat.log2 m : Int))).toNat = Nat.log2 m - 10 by omega]
    let s := Nat.log2 m - 10
    have hs1 : 1 ≤ s := by dsimp only [s]; omega
    have hhalf : 2 ^ s / 2 = 1 <<< (s - 1) := by
      rw [Nat.shiftLeft_eq, Nat.one_mul,
        show 2 ^ s = 2 ^ (s - 1) * 2 by rw [← Nat.pow_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hs1],
        Nat.mul_div_cancel _ Nat.zero_lt_two]
    have ⟨hlo, hhi⟩ := round_shift_bounds (m := m) (k := Nat.log2 m) (by omega)
      (Nat.log2_self_le hm) ((Nat.log2_lt hm).mp (Nat.lt_succ_self _))
    rw [Nat.shiftRight_eq_div_pow] at hlo hhi
    change 1024 ≤ (m + 2 ^ s / 2) / 2 ^ s ∧ (m + 2 ^ s / 2) / 2 ^ s ≤ 2048
    rw [hhalf]; exact ⟨hlo, hhi⟩

-- ============================================================================
-- 4. `neNorm_q15ToFp16` and `ExtF16` Normalization
-- ============================================================================

theorem neNorm_q15ToFp16 (a : MacAcc) : neNorm (q15ToFp16 a) = q15ToFp16 a := by
  unfold q15ToFp16
  split; · rfl
  split; · rfl
  split; · rfl
  split; · rfl
  rename_i _ _ _ hvalNe
  have hmNe : a.val.natAbs ≠ 0 := fun hc => hvalNe (by simp [Int.natAbs_eq_zero.mp hc])
  dsimp only
  by_cases hm4 : a.val.natAbs < 4
  · simp only [hm4, ↓reduceIte]
    have hmCases : a.val.natAbs = 1 ∨ a.val.natAbs = 2 ∨ a.val.natAbs = 3 := by omega
    by_cases hneg : a.val < 0 <;>
      (simp only [hneg, ↓reduceIte]; rcases hmCases with h | h | h <;> (rw [h]; rfl))
  · simp only [hm4, ↓reduceIte]
    let m := a.val.natAbs
    let k := Nat.log2 m
    have hkGe2 : 2 ≤ k := (Nat.le_log2 hmNe).mpr (show 2 ^ 2 ≤ m by dsimp only [m]; omega)
    have hlo : 2 ^ k ≤ m := Nat.log2_self_le hmNe
    have hhi : m < 2 ^ (k + 1) := (Nat.log2_lt hmNe).mp (Nat.lt_succ_self _)
    have hstep : ∀ (exp mant : Nat), 1 ≤ exp → 1024 ≤ mant → mant < 2048 →
        neNorm (if exp ≥ 31 then (if a.val < 0 then (0x8000 : UInt16) else 0x0000) ||| 0x7c00
          else (if a.val < 0 then (0x8000 : UInt16) else 0x0000) ||| (exp.toUInt16 <<< 10) ||| (mant - 1024).toUInt16) =
        (if exp ≥ 31 then (if a.val < 0 then (0x8000 : UInt16) else 0x0000) ||| 0x7c00
          else (if a.val < 0 then (0x8000 : UInt16) else 0x0000) ||| (exp.toUInt16 <<< 10) ||| (mant - 1024).toUInt16) := by
      intro exp mant hexpGe1 hmLo hmHi
      by_cases h31 : exp ≥ 31
      · simp only [h31, ↓reduceIte]; by_cases hneg : a.val < 0 <;> (simp only [hneg, ↓reduceIte]; rfl)
      · simp only [h31, ↓reduceIte]
        have heLt31 : exp < 31 := Nat.lt_of_not_ge h31
        have hfLt : mant - 1024 < 1024 := Nat.sub_lt_left_of_lt_add hmLo hmHi
        by_cases hneg : a.val < 0
        · simp only [hneg, ↓reduceIte]; exact neNorm_pack_normal true hexpGe1 heLt31 hfLt
        · simp only [hneg, ↓reduceIte]; exact neNorm_pack_normal false hexpGe1 heLt31 hfLt
    by_cases hk10 : k ≤ 10
    · have hk10' : k ≤ 10 := hk10
      simp only [k, m] at hk10 ⊢; simp only [hk10, ↓reduceIte]
      have ⟨hL, hR⟩ := shiftLeft_log2_bounds hmNe hk10'
      exact hstep (k - 1) (m <<< (10 - k)) (Nat.le_sub_of_add_le hkGe2) hL hR
    · have hk10' : 10 < k := Nat.lt_of_not_ge hk10
      simp only [k, m] at hk10 ⊢; simp only [hk10, ↓reduceIte]
      have ⟨hrLo, hrHi⟩ := round_shift_bounds hk10' hlo hhi
      by_cases hr2048 : ((m + 1 <<< (k - 10 - 1)) >>> (k - 10)) == 2048
      · simp only [k, m] at hr2048 ⊢; simp only [hr2048, ↓reduceIte]
        exact hstep (k - 1 + 1) 1024 (Nat.succ_pos _) (Nat.le_refl _) (nat_lt_of_ble rfl)
      · simp only [k, m] at hr2048 ⊢; simp only [hr2048, Bool.false_eq_true, ↓reduceIte]
        exact hstep (k - 1) ((m + 1 <<< (k - 10 - 1)) >>> (k - 10)) (Nat.le_sub_of_add_le hkGe2) hrLo
          (Nat.lt_of_le_of_ne hrHi (by simpa [k, m] using hr2048))

/-- Well-formedness invariant on `ExtF16`: any finite non-zero value has an exact 11-bit
    significand `mant ∈ [1024, 2047]`. -/
@[expose] def ExtF16Wf (x : ExtF16) : Prop :=
  x.isInf = false → x.mant = 0 ∨ (1024 ≤ x.mant ∧ x.mant < 2048)

theorem extZero_wf : ExtF16Wf extZero := fun _ => Or.inl rfl

theorem extInf_wf (s : Bool) : ExtF16Wf (extInf s) := fun h => by cases h

theorem normRtaz_wf (sign : Bool) (m : Nat) (e : Int) : ExtF16Wf (normRtaz sign m e) := by
  unfold normRtaz
  by_cases hm0 : m == 0
  · simp only [hm0, ↓reduceIte]; exact extZero_wf
  · simp only [hm0, Bool.false_eq_true, ↓reduceIte]
    have hmNe : m ≠ 0 := by simpa using hm0
    by_cases hmsb : Nat.log2 m ≤ 10
    · simp only [hmsb, ↓reduceIte]; exact fun _ => Or.inr (shiftLeft_log2_bounds hmNe hmsb)
    · simp only [hmsb, ↓reduceIte]
      have ⟨hrLo, hrHi⟩ := round_shift_bounds (m := m) (k := Nat.log2 m) (Nat.lt_of_not_ge hmsb)
        (Nat.log2_self_le hmNe) ((Nat.log2_lt hmNe).mp (Nat.lt_succ_self _))
      by_cases hq : (m + 1 <<< (Nat.log2 m - 10 - 1)) >>> (Nat.log2 m - 10) ≥ 2048
      · simp only [hq, ↓reduceIte]; intro _; right; dsimp only
        rw [Nat.le_antisymm hrHi hq]; exact ⟨Nat.le_refl _, nat_lt_of_ble rfl⟩
      · simp only [hq, ↓reduceIte]; intro _; right; dsimp only
        exact ⟨hrLo, Nat.lt_of_not_ge hq⟩

theorem extMul_wf (a b : ExtF16) : ExtF16Wf (extMul a b) := by
  unfold extMul
  split
  · split
    · exact extZero_wf
    · exact extInf_wf _
  · split
    · exact extZero_wf
    · exact normRtaz_wf _ _ _

theorem neNorm_extToF16 {x : ExtF16} (hwf : ExtF16Wf x) :
    neNorm (extToF16 x) = extToF16 x := by
  unfold extToF16
  cases hinf : x.isInf with
  | true => simp only [↓reduceIte]; cases x.sign <;> rfl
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
      · simp only [h31, ↓reduceIte]; cases x.sign <;> rfl
      · simp only [h31, ↓reduceIte]
        by_cases h1 : x.exp + 25 ≥ 1
        · simp only [h1, ↓reduceIte]
          exact neNorm_pack_normal x.sign (by omega) (by omega) (Nat.sub_lt_left_of_lt_add hmBounds.1 hmBounds.2)
        · simp only [h1, ↓reduceIte]
          by_cases hsh12 : (-24 - x.exp).toNat > 12
          · simp only [hsh12, ↓reduceIte]; rfl
          · simp only [hsh12, ↓reduceIte]
            generalize hqDef : (x.mant + 1 <<< ((-24 - x.exp).toNat - 1)) >>> (-24 - x.exp).toNat = q
            by_cases hq0 : q == 0
            · simp only [hq0, ↓reduceIte]; rfl
            · simp only [hq0, Bool.false_eq_true, ↓reduceIte]
              by_cases hq1024 : q ≥ 1024
              · simp only [hq1024, ↓reduceIte]; cases x.sign <;> rfl
              · simp only [hq1024, ↓reduceIte]
                have hqPos : 1 ≤ q := Nat.pos_of_ne_zero (by simpa using hq0)
                exact neNorm_signBit_or x.sign hqPos (Nat.lt_trans (Nat.lt_of_not_ge hq1024) (nat_lt_of_ble rfl))

end Vane.Proofs.Fp16Helpers
