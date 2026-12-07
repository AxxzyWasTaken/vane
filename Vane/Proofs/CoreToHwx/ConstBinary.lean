module

public import Vane.Proofs.CoreToHwx.Common

public section

/-!
# CoreIR Constant-Operand Binary Ops, `.div`, and Materialized 4D Constants Soundness

Proves:
1. Bit-exact PE scalar-chain vs `peF16Binary` algebraic identities over `F16Exact` (for all finite
   scalar fp16 constants `scBits` and all 65,536 `x : UInt16`):
   - `peF16Chain_scalarAdd_eq`, `peF16Chain_scalarAdd_comm`
   - `peF16Chain_scalarMul_eq`, `peF16Chain_scalarMul_comm`
   - `peF16Chain_scalarSub_eq`
   - `peF16Chain_scalarRSub_eq`
   plus signed-zero (`canonicalZeroF16`) invariance lemmas.
2. Zero-weight `1x1` NE conv constant generator soundness (`evalNeConvPixel_zeroWeights`) and
   full `buildMaterializeConstDagNodes_satisfies` proof (`W ≤ 128`, exact Q15.16 bias roundtrip).
3. `ConstAnchorSatisfied`, `matchesCoreConstAnchor_spec`, `CoreMatStateValid`, and
   `extractCoreConstBinary_step` for `Vane.Proofs.CoreToHwx.Extract`.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs

-- ============================================================================
-- 1. `F16Exact` Rounding & PE Scalar-Chain ↔ `peF16Binary` Bit-Exact Identities
-- ============================================================================

private theorem log2_mul_two_pow {m k : Nat} (hm : 0 < m) :
    Nat.log2 (m * 2 ^ k) = Nat.log2 m + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < m * 2 ^ k := Nat.mul_pos hm (Nat.two_pow_pos k)
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 2, Nat.log2_def]
    simp only [show 2 ≤ 2 * (m * 2 ^ k) by omega, ↓reduceIte,
      Nat.mul_div_right _ (by omega : 0 < 2), ih]
    omega

private theorem log2_eq_of_bounds {n k : Nat} (hlo : 2 ^ k ≤ n) (hhi : n < 2 ^ (k + 1)) :
    Nat.log2 n = k := by
  have h1 : k ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr hlo
  have h2 : Nat.log2 n < k + 1 := (Nat.log2_lt (by omega)).mpr hhi
  omega

private theorem scaleRna_norm_bounds_cb {m : Nat} (hm : m ≠ 0) :
    1024 ≤ scaleRna m (10 - (Nat.log2 m : Int)) ∧
    scaleRna m (10 - (Nat.log2 m : Int)) ≤ 2048 := by
  have hlo : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hm
  have hhi : m < 2 ^ (Nat.log2 m + 1) := Nat.lt_log2_self
  unfold scaleRna
  by_cases hge : (10 - (Nat.log2 m : Int)) ≥ 0
  · simp only [hge, ↓reduceIte, show (10 - (Nat.log2 m : Int)).toNat = 10 - Nat.log2 m by omega]
    have hpow1 : 2 ^ Nat.log2 m * 2 ^ (10 - Nat.log2 m) = 1024 := by
      rw [← Nat.pow_add, show Nat.log2 m + (10 - Nat.log2 m) = 10 by omega]
    have hpow2 : 2 ^ (Nat.log2 m + 1) * 2 ^ (10 - Nat.log2 m) = 2048 := by
      rw [← Nat.pow_add, show Nat.log2 m + 1 + (10 - Nat.log2 m) = 11 by omega]
    exact ⟨hpow1 ▸ Nat.mul_le_mul_right _ hlo,
      Nat.le_of_lt (hpow2 ▸ Nat.mul_lt_mul_of_pos_right hhi (Nat.two_pow_pos _))⟩
  · simp only [hge, ↓reduceIte, show (-(10 - (Nat.log2 m : Int))).toNat = Nat.log2 m - 10 by omega]
    let s := Nat.log2 m - 10
    change 1024 ≤ (m + 2 ^ s / 2) / 2 ^ s ∧ (m + 2 ^ s / 2) / 2 ^ s ≤ 2048
    have hdPos : 0 < 2 ^ s := Nat.two_pow_pos s
    have hpow1 : 1024 * 2 ^ s = 2 ^ Nat.log2 m := by
      rw [show (1024 : Nat) = 2 ^ 10 from rfl, ← Nat.pow_add, show 10 + s = Nat.log2 m by omega]
    have hpow2 : 2048 * 2 ^ s = 2 ^ (Nat.log2 m + 1) := by
      rw [show (2048 : Nat) = 2 ^ 11 from rfl, ← Nat.pow_add, show 11 + s = Nat.log2 m + 1 by omega]
    have hHalfLt : 2 ^ s / 2 < 2 ^ s := Nat.div_lt_self hdPos (by omega)
    constructor
    · rw [Nat.le_div_iff_mul_le hdPos, hpow1]; omega
    · have hNumLt : m + 2 ^ s / 2 < 2049 * 2 ^ s := by
        rw [show 2049 * 2 ^ s = 2048 * 2 ^ s + 2 ^ s by omega, hpow2]; omega
      exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hdPos).mpr hNumLt)

/-- `round16 (round11 v) = round16 v` for every `v : F16Exact`. -/
theorem round16_round11 (v : F16Exact) :
    F16Exact.round16 (F16Exact.round11 v) = F16Exact.round16 v := by
  unfold F16Exact.round11
  by_cases h0 : v.mag = 0
  · simp [h0]
  · have h0b : (v.mag == 0) = false := beq_false_of_ne h0
    simp only [h0b, Bool.false_eq_true, ↓reduceIte]
    let l := Nat.log2 v.mag
    let n1 := scaleRna v.mag (10 - (l : Int))
    have ⟨hn1Lo, hn1Hi⟩ := scaleRna_norm_bounds_cb h0
    have hn1Lo' : 1024 ≤ n1 := hn1Lo
    have hn1Hi' : n1 ≤ 2048 := hn1Hi
    let r : F16Exact := ⟨v.neg, n1, v.exp + ↑l - 10⟩
    change F16Exact.round16 (if F16Exact.top.le { r with neg := false } = true
      then { F16Exact.top with neg := v.neg } else r) = F16Exact.round16 v
    by_cases hClamp : F16Exact.top.le { r with neg := false } = true
    · simp only [hClamp, ↓reduceIte]
      have hTopVal : F16Exact.round16 { F16Exact.top with neg := v.neg } =
          ((if v.neg then 0x8000 else 0) + 0x7c00).toUInt16 := by cases v.neg <;> decide
      have hExpGe : (16 : Int) ≤ (l : Int) + v.exp := by
        by_cases hge : (16 : Int) ≤ (l : Int) + v.exp
        · exact hge
        · exfalso
          unfold F16Exact.le F16Exact.top F16Exact.sigAt at hClamp
          simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hClamp
          rw [Int.min_eq_right (by dsimp only [r]; omega)] at hClamp
          simp only [Int.sub_self, Int.toNat_zero] at hClamp
          have hPow : 4096 ≤ 2 ^ (128 - r.exp).toNat :=
            Nat.le_trans (show 4096 ≤ 2 ^ 12 by decide) (Nat.pow_le_pow_right (by omega) (by dsimp only [r]; omega))
          have hClampNat : 2 ^ (128 - r.exp).toNat ≤ n1 := Int.ofNat_le.mp (by simpa [r] using hClamp)
          omega
      rw [hTopVal]
      unfold F16Exact.round16
      simp only [h0b, Bool.false_eq_true, ↓reduceIte]
      by_cases h2048 : n1 = 2048
      · have h2048b : (scaleRna v.mag (10 - ↑(Nat.log2 v.mag)) == 2048) = true := beq_iff_eq.mpr h2048
        simp only [h2048b, ↓reduceIte, show (Nat.log2 v.mag : Int) + v.exp + 1 ≥ 16 by omega]
      · have h2048b : (scaleRna v.mag (10 - ↑(Nat.log2 v.mag)) == 2048) = false := beq_false_of_ne h2048
        simp only [h2048b, Bool.false_eq_true, ↓reduceIte, show (Nat.log2 v.mag : Int) + v.exp ≥ 16 by omega]
    · simp only [hClamp, Bool.false_eq_true, ↓reduceIte]
      unfold F16Exact.round16
      by_cases h2048 : n1 = 2048
      · have hLogR : Nat.log2 r.mag = 11 := by simp [r, h2048]
        have hScaleR : scaleRna r.mag (10 - ((11 : Nat) : Int)) = 1024 := by simp [r, h2048, scaleRna]
        have h2048b : (scaleRna v.mag (10 - ↑(Nat.log2 v.mag)) == 2048) = true := beq_iff_eq.mpr h2048
        simp only [show (r.mag == 0) = false by simp [r, h2048], h0b, Bool.false_eq_true, ↓reduceIte,
          hLogR, hScaleR, h2048b, show ((1024 : Nat) == 2048) = false from rfl,
          show ((11 : Nat) : Int) + r.exp = (Nat.log2 v.mag : Int) + v.exp + 1 by dsimp only [r, l]; omega]
        rfl
      · have hLogR : Nat.log2 r.mag = 10 :=
          log2_eq_of_bounds (by simpa [r] using hn1Lo') (by dsimp only [r]; omega)
        have hScaleR : scaleRna r.mag (10 - ((10 : Nat) : Int)) = n1 := by simp [r, scaleRna]
        have h2048b : (scaleRna v.mag (10 - ↑(Nat.log2 v.mag)) == 2048) = false := beq_false_of_ne h2048
        simp only [beq_false_of_ne (by dsimp only [r]; omega : r.mag ≠ 0), h0b, Bool.false_eq_true, ↓reduceIte,
          hLogR, hScaleR, h2048b, beq_false_of_ne h2048,
          show ((10 : Nat) : Int) + r.exp = (Nat.log2 v.mag : Int) + v.exp by dsimp only [r, l]; omega]
        rfl

private theorem scaleRna_mul_two_pow {m k : Nat} (_hm : 0 < m) :
    scaleRna (m * 2 ^ k) (10 - ((Nat.log2 m + k : Nat) : Int)) =
      scaleRna m (10 - (Nat.log2 m : Int)) := by
  let l := Nat.log2 m
  change scaleRna (m * 2 ^ k) (10 - ((l + k : Nat) : Int)) = scaleRna m (10 - (l : Int))
  unfold scaleRna
  by_cases h1 : (10 - ((l + k : Nat) : Int)) ≥ 0
  · simp only [h1, show (10 - (l : Int)) ≥ 0 by omega, ↓reduceIte,
      show (10 - ((l + k : Nat) : Int)).toNat = 10 - l - k by omega,
      show (10 - (l : Int)).toNat = 10 - l by omega]
    rw [Nat.mul_assoc, ← Nat.pow_add, show k + (10 - l - k) = 10 - l by omega]
  · by_cases h2 : (10 - (l : Int)) ≥ 0
    · simp only [h1, h2, ↓reduceIte,
        show (-(10 - ((l + k : Nat) : Int))).toNat = l + k - 10 by omega,
        show (10 - (l : Int)).toNat = 10 - l by omega]
      let s := l + k - 10
      have hMulSplit : m * 2 ^ k = m * 2 ^ (10 - l) * 2 ^ s := by
        rw [Nat.mul_assoc, ← Nat.pow_add, show 10 - l + s = k by omega]
      rw [hMulSplit, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos s),
        Nat.div_eq_of_lt (Nat.div_lt_self (Nat.two_pow_pos s) (by omega)), Nat.zero_add]
    · simp only [h1, h2, ↓reduceIte,
        show (-(10 - ((l + k : Nat) : Int))).toNat = l - 10 + k by omega,
        show (-(10 - (l : Int))).toNat = l - 10 by omega]
      let s := l - 10
      have h1s : 2 ^ s = 2 * 2 ^ (s - 1) := by
        calc 2 ^ s = 2 ^ (s - 1 + 1) := by rw [Nat.sub_add_cancel (by omega)]
          _ = 2 * 2 ^ (s - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      have hHalfEq : 2 ^ (s + k) / 2 = (2 ^ s / 2) * 2 ^ k := by
        rw [Nat.pow_add, h1s, Nat.mul_assoc, Nat.mul_div_right _ (by omega), Nat.mul_div_right _ (by omega)]
      rw [hHalfEq, ← Nat.add_mul, Nat.pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos k)]

/-- `F16Exact.round16` is invariant under exact power-of-2 scaling `(mag * 2^k, exp - k)`. -/
theorem round16_scale2 (neg : Bool) (mag : Nat) (exp : Int) (k : Nat) :
    F16Exact.round16 ⟨neg, mag * 2 ^ k, exp - (k : Int)⟩ = F16Exact.round16 ⟨neg, mag, exp⟩ := by
  by_cases hm : mag = 0
  · subst hm; simp [F16Exact.round16]
  · have hmPos : 0 < mag := Nat.pos_of_ne_zero hm
    have hmkPos : 0 < mag * 2 ^ k := Nat.mul_pos hmPos (Nat.two_pow_pos k)
    unfold F16Exact.round16
    simp only [beq_false_of_ne hm, beq_false_of_ne (Nat.ne_of_gt hmkPos),
      Bool.false_eq_true, ↓reduceIte, log2_mul_two_pow (k := k) hmPos,
      scaleRna_mul_two_pow (k := k) hmPos,
      show ((Nat.log2 mag + k : Nat) : Int) + (exp - (k : Int)) = (Nat.log2 mag : Int) + exp by omega]

private theorem sigAt_shift (v : F16Exact) {e1 e2 : Int} (hle : e2 ≤ e1) (h1 : e1 ≤ v.exp) :
    v.sigAt e2 = v.sigAt e1 * ((2 ^ (e1 - e2).toNat : Nat) : Int) := by
  unfold F16Exact.sigAt
  have hpow : 2 ^ (v.exp - e2).toNat = 2 ^ (v.exp - e1).toNat * 2 ^ (e1 - e2).toNat := by
    rw [← Nat.pow_add, show (v.exp - e1).toNat + (e1 - e2).toNat = (v.exp - e2).toNat by omega]
  have hInt : ((v.mag : Int) * ((2 ^ (v.exp - e2).toNat : Nat) : Int)) =
      ((v.mag : Int) * ((2 ^ (v.exp - e1).toNat : Nat) : Int)) * ((2 ^ (e1 - e2).toNat : Nat) : Int) := by
    rw [hpow, Int.natCast_mul, Int.mul_assoc]
  cases v.neg
  · simpa using hInt
  · simp only [↓reduceIte, Int.neg_mul]; exact congrArg Neg.neg hInt

private theorem round16_add_at (a b : F16Exact) {e : Int} (he : e ≤ min a.exp b.exp) :
    let s := a.sigAt e + b.sigAt e
    F16Exact.round16 (F16Exact.add a b) = F16Exact.round16 ⟨decide (s < 0), s.natAbs, e⟩ := by
  let e1 := min a.exp b.exp
  let s1 := a.sigAt e1 + b.sigAt e1
  let s := a.sigAt e + b.sigAt e
  let k := (e1 - e).toNat
  have hScale : s = s1 * ((2 ^ k : Nat) : Int) := by
    dsimp only [s, s1, k]
    rw [sigAt_shift a he (by omega), sigAt_shift b he (by omega), Int.add_mul]
  have hp : (0 : Int) < ((2 ^ k : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos k)
  have hNeg : decide (s < 0) = decide (s1 < 0) := by
    rw [hScale]
    by_cases h : s1 < 0
    · rw [decide_eq_true (Int.mul_neg_of_neg_of_pos h hp), decide_eq_true h]
    · rw [decide_eq_false (Int.not_lt.mpr (Int.mul_nonneg (Int.not_lt.mp h) (Int.le_of_lt hp))),
        decide_eq_false h]
  have hAbs : s.natAbs = s1.natAbs * 2 ^ k := by rw [hScale, Int.natAbs_mul, Int.natAbs_natCast]
  unfold F16Exact.add
  change F16Exact.round16 ⟨decide (s1 < 0), s1.natAbs, e1⟩ = F16Exact.round16 ⟨decide (s < 0), s.natAbs, e⟩
  rw [← round16_scale2 _ _ _ k, ← hNeg, ← hAbs, show e1 - (k : Int) = e by dsimp only [k]; omega]

/-- If `a1` and `a2` denote the same exact dyadic value (`sigAt` agreement at `min a1.exp a2.exp`),
    then `round16 (add a1 b) = round16 (add a2 b)` for every `b : F16Exact`. -/
theorem round16_add_congr {a1 a2 : F16Exact}
    (heq : a1.sigAt (min a1.exp a2.exp) = a2.sigAt (min a1.exp a2.exp)) (b : F16Exact) :
    F16Exact.round16 (F16Exact.add a1 b) = F16Exact.round16 (F16Exact.add a2 b) := by
  let e := min (min a1.exp a2.exp) b.exp
  have haEqE : a1.sigAt e = a2.sigAt e := by
    rw [sigAt_shift a1 (by omega : e ≤ min a1.exp a2.exp) (by omega),
      sigAt_shift a2 (by omega : e ≤ min a1.exp a2.exp) (by omega), heq]
  rw [round16_add_at a1 b (by omega : e ≤ min a1.exp b.exp),
    round16_add_at a2 b (by omega : e ≤ min a2.exp b.exp), haEqE]

private theorem round16_ofBits_add_congr {a1 a2 : F16Exact}
    (heq : a1.sigAt (min a1.exp a2.exp) = a2.sigAt (min a1.exp a2.exp)) (b : F16Exact) :
    F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.add a1 b))) =
      F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.add a2 b))) :=
  congrArg (fun u => F16Exact.round16 (F16Exact.ofBits u)) (round16_add_congr heq b)

theorem f16Exact_add_comm (a b : F16Exact) : F16Exact.add a b = F16Exact.add b a := by
  unfold F16Exact.add; dsimp only
  rw [Int.min_comm a.exp b.exp, Int.add_comm (a.sigAt _)]

theorem peF16Binary_add_comm (a b : UInt16) :
    peF16Binary .add a b = peF16Binary .add b a := by
  unfold peF16Binary BinaryOp.apply
  exact congrArg (fun v => F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 v))) (f16Exact_add_comm _ _)

theorem peF16Binary_mul_comm (a b : UInt16) :
    peF16Binary .mul a b = peF16Binary .mul b a := by
  unfold peF16Binary BinaryOp.apply
  apply congrArg (fun v => F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 v)))
  change F16Exact.mk ((F16Exact.ofBits a).neg != (F16Exact.ofBits b).neg)
    ((F16Exact.ofBits a).mag * (F16Exact.ofBits b).mag) ((F16Exact.ofBits a).exp + (F16Exact.ofBits b).exp) = _
  rw [show ((F16Exact.ofBits a).neg != (F16Exact.ofBits b).neg) =
      ((F16Exact.ofBits b).neg != (F16Exact.ofBits a).neg) by
      cases (F16Exact.ofBits a).neg <;> cases (F16Exact.ofBits b).neg <;> rfl,
    Nat.mul_comm, Int.add_comm]
  rfl

private theorem ofReg_f16ToF32Bits_eq {h : UInt16}
    (hFin : f16IsFinite h = true) (hRt : f32ToF16 (f16ToF32Bits h) = h) :
    PeScalar.const (α := F16Exact) (f16ToF32Bits h) = F16Exact.ofBits h := by
  change F16Exact.ofReg (f16ToF32Bits h) = F16Exact.ofBits h
  unfold F16Exact.ofReg
  rw [hRt]
  unfold f16IsFinite at hFin
  have hNe : ((h &&& 0x7c00) == 0x7c00) = false := by
    cases hb : ((h &&& 0x7c00) == 0x7c00) <;> simp_all [bne]
  simp [hNe]

theorem peF16Chain_scalarAdd_eq {scBits : UInt16}
    (hFin : f16IsFinite scBits = true) (hRt : f32ToF16 (f16ToF32Bits scBits) = scBits) (x : UInt16) :
    evalDagUnaryOp (.peChain none (some scBits) none) x = peF16Binary .add x scBits := by
  unfold evalDagUnaryOp peF16Chain peF16Binary chainApply BinaryOp.apply
  simp only [Option.map_none, Option.map_some, ofReg_f16ToF32Bits_eq hFin hRt]
  exact congrArg (fun u => F16Exact.round16 (F16Exact.ofBits u)) (round16_round11 _)

theorem peF16Chain_scalarMul_eq {scBits : UInt16}
    (hFin : f16IsFinite scBits = true) (hRt : f32ToF16 (f16ToF32Bits scBits) = scBits) (x : UInt16) :
    evalDagUnaryOp (.peChain none none (some scBits)) x = peF16Binary .mul x scBits := by
  unfold evalDagUnaryOp peF16Chain peF16Binary chainApply BinaryOp.apply
  simp only [Option.map_none, Option.map_some, ofReg_f16ToF32Bits_eq hFin hRt]
  exact congrArg (fun u => F16Exact.round16 (F16Exact.ofBits u)) (round16_round11 _)

private theorem uint16_and_7fff_zero {w : UInt16} (h : (w &&& 0x7fff) = 0) :
    w = 0 ∨ w = 0x8000 := by
  have hNat : w.toNat % 32768 = 0 := by
    have h1 : (w &&& 0x7fff).toNat = 0 := congrArg UInt16.toNat h
    rw [UInt16.toNat_and] at h1
    change w.toNat &&& (2 ^ 15 - 1) = 0 at h1
    rwa [Nat.and_two_pow_sub_one_eq_mod] at h1
  have hwLt : w.toNat < 65536 := w.toBitVec.isLt
  rcases (show w.toNat = 0 ∨ w.toNat = 32768 by omega) with h0 | h1
  · exact Or.inl (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0))
  · exact Or.inr (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1))

private theorem uint16_eq_of_testBit {a b : UInt16}
    (h : ∀ k, a.toNat.testBit k = b.toNat.testBit k) : a = b :=
  UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (Nat.eq_of_testBit_eq h))

private theorem testBit_32768 {j : Nat} (hj : j ≠ 15) : Nat.testBit 32768 j = false := by
  rw [show (32768 : Nat) = 2 ^ 15 from rfl, Nat.testBit_two_pow]; simp [Ne.symm hj]

private theorem testBit_lt_pow {n p k : Nat} (h : n < 2 ^ p) (hk : p ≤ k) :
    Nat.testBit n k = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) hk))

private theorem ofBits_negF16CanonicalZero_sigAt (b : UInt16) :
    (F16Exact.ofBits (negF16CanonicalZero b)).sigAt
      (min (F16Exact.ofBits (negF16CanonicalZero b)).exp (F16Exact.ofBits b).exp) =
    ({ F16Exact.ofBits b with neg := !(F16Exact.ofBits b).neg }).sigAt
      (min (F16Exact.ofBits (negF16CanonicalZero b)).exp (F16Exact.ofBits b).exp) := by
  unfold negF16CanonicalZero
  by_cases hz : ((b &&& 0x7fff) == 0) = true
  · simp only [hz, ↓reduceIte]
    rcases uint16_and_7fff_zero (beq_iff_eq.mp hz) with rfl | rfl <;> rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    have hXorF : ((b ^^^ 0x8000) &&& 0x3ff) = (b &&& 0x3ff) := uint16_eq_of_testBit fun k => by
      simp only [UInt16.toNat_and, UInt16.toNat_xor, Nat.testBit_and, Nat.testBit_xor]
      by_cases hk : k < 10
      · simp [show (0x8000 : UInt16).toNat = 32768 from rfl, testBit_32768 (by omega : k ≠ 15)]
      · simp [show (0x3ff : UInt16).toNat = 1023 from rfl,
          testBit_lt_pow (show (1023 : Nat) < 2 ^ 10 by decide) (by omega : 10 ≤ k)]
    have hXorE : (((b ^^^ 0x8000) >>> (10 : UInt16)) &&& (0x1f : UInt16)) =
        ((b >>> (10 : UInt16)) &&& (0x1f : UInt16)) := uint16_eq_of_testBit fun k => by
      simp only [UInt16.toNat_and, UInt16.toNat_shiftRight, UInt16.toNat_xor,
        Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_xor]
      by_cases hk : k < 5
      · simp [show (0x8000 : UInt16).toNat = 32768 from rfl, show (10 : UInt16).toNat = 10 from rfl,
          testBit_32768 (by omega : 10 + k ≠ 15)]
      · simp [show (0x1f : UInt16).toNat = 31 from rfl,
          testBit_lt_pow (show (31 : Nat) < 2 ^ 5 by decide) (by omega : 5 ≤ k)]
    have hXorSBit : ((b ^^^ 0x8000) >>> 15) = (b >>> 15) ^^^ 1 := uint16_eq_of_testBit fun k => by
      simp only [UInt16.toNat_shiftRight, UInt16.toNat_xor, Nat.testBit_shiftRight, Nat.testBit_xor]
      cases k with
      | zero => rfl
      | succ k' =>
        simp [show (0x8000 : UInt16).toNat = 32768 from rfl, show (15 : UInt16).toNat = 15 from rfl,
          show (1 : UInt16).toNat = 1 from rfl, testBit_32768 (by omega : 15 + (k' + 1) ≠ 15),
          testBit_lt_pow (show (1 : Nat) < 2 ^ 1 by decide) (by omega : 1 ≤ k' + 1)]
    have hXorS : (((b ^^^ 0x8000) >>> 15) == 1) = !((b >>> 15) == 1) := by
      rw [hXorSBit]
      have hShiftB : (b >>> 15).toNat = b.toNat / 32768 := by
        rw [UInt16.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]
      have hbLt : b.toNat < 65536 := b.toBitVec.isLt
      rcases (show (b >>> 15).toNat = 0 ∨ (b >>> 15).toNat = 1 by omega) with h0 | h1
      · rw [show b >>> 15 = 0 from UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h0)]; rfl
      · rw [show b >>> 15 = 1 from UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h1)]; rfl
    have hOfEq : F16Exact.ofBits (b ^^^ 0x8000) = { F16Exact.ofBits b with neg := !(F16Exact.ofBits b).neg } := by
      unfold F16Exact.ofBits; rw [hXorE, hXorF, hXorS]; dsimp only; split <;> rfl
    rw [hOfEq]

theorem peF16Chain_scalarSub_eq {scBits : UInt16}
    (hFin : f16IsFinite (negF16CanonicalZero scBits) = true)
    (hRt : f32ToF16 (f16ToF32Bits (negF16CanonicalZero scBits)) = negF16CanonicalZero scBits) (x : UInt16) :
    evalDagUnaryOp (.peChain none (some (negF16CanonicalZero scBits)) none) x =
      peF16Binary .sub x scBits := by
  unfold evalDagUnaryOp peF16Chain peF16Binary chainApply BinaryOp.apply
  simp only [Option.map_none, Option.map_some, ofReg_f16ToF32Bits_eq hFin hRt]
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.round11
      (F16Exact.add (F16Exact.ofBits x) (F16Exact.ofBits (negF16CanonicalZero scBits)))))) = _
  rw [round16_round11, f16Exact_add_comm (F16Exact.ofBits x)]
  change _ = F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
      (F16Exact.add (F16Exact.ofBits x) { F16Exact.ofBits scBits with neg := !(F16Exact.ofBits scBits).neg })))
  rw [f16Exact_add_comm (F16Exact.ofBits x)]
  exact round16_ofBits_add_congr (ofBits_negF16CanonicalZero_sigAt scBits) (F16Exact.ofBits x)

private theorem f16NegOne_const_eq :
    PeScalar.const (α := F16Exact) (f16ToF32Bits f16NegOne) = ⟨true, 1024, -10⟩ := by
  decide

private theorem ofBits_bounds (x : UInt16) :
    (F16Exact.ofBits x).mag < 2048 ∧ (F16Exact.ofBits x).exp ≤ 6 := by
  unfold F16Exact.ofBits; dsimp only
  have hf : (x &&& 0x3ff).toNat < 1024 := by
    rw [UInt16.toNat_and]; change (x.toNat &&& (2 ^ 10 - 1)) < 1024
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by omega)
  have he : ((x >>> 10) &&& 0x1f).toNat < 32 := by
    rw [UInt16.toNat_and]; change ((x >>> 10).toNat &&& (2 ^ 5 - 1)) < 32
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (by omega)
  split <;> dsimp only <;> omega

private theorem round11_mul_negOne_sigAt (x : UInt16) :
    let a1 := F16Exact.round11 (PeScalar.mul (F16Exact.ofBits x) ⟨true, 1024, -10⟩)
    let a2 := { F16Exact.ofBits x with neg := !(F16Exact.ofBits x).neg }
    a1.sigAt (min a1.exp a2.exp) = a2.sigAt (min a1.exp a2.exp) := by
  let vx := F16Exact.ofBits x
  have ⟨hMagLt, hExpLe⟩ := ofBits_bounds x
  change (F16Exact.round11 ⟨vx.neg != true, vx.mag * 1024, vx.exp + -10⟩).sigAt
      (min (F16Exact.round11 ⟨vx.neg != true, vx.mag * 1024, vx.exp + -10⟩).exp vx.exp) =
    ({ vx with neg := !vx.neg }).sigAt
      (min (F16Exact.round11 ⟨vx.neg != true, vx.mag * 1024, vx.exp + -10⟩).exp vx.exp)
  rw [show (vx.neg != true) = !vx.neg by cases vx.neg <;> rfl]
  by_cases hm0 : vx.mag = 0
  · simp [F16Exact.round11, F16Exact.sigAt, hm0]
  have hmPos : 0 < vx.mag := Nat.pos_of_ne_zero hm0
  have hLogLe : Nat.log2 vx.mag ≤ 10 := Nat.le_of_lt_succ ((Nat.log2_lt hm0).mpr hMagLt)
  let k := 10 - Nat.log2 vx.mag
  have hScale : scaleRna (vx.mag * 1024) (10 - ((Nat.log2 vx.mag + 10 : Nat) : Int)) = vx.mag * 2 ^ k := by
    rw [show (1024 : Nat) = 2 ^ 10 from rfl, scaleRna_mul_two_pow (m := vx.mag) (k := 10) hmPos]
    unfold scaleRna
    simp only [show (10 - (Nat.log2 vx.mag : Int)) ≥ 0 by omega, ↓reduceIte,
      show (10 - (Nat.log2 vx.mag : Int)).toNat = k by omega]
  have hNotTop : F16Exact.top.le ⟨false, vx.mag * 2 ^ k, vx.exp - (k : Int)⟩ = false := by
    have hExpLe' : vx.exp ≤ 6 := hExpLe
    unfold F16Exact.le F16Exact.top F16Exact.sigAt
    simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, Int.not_le]
    rw [Int.min_eq_right (by omega : vx.exp - (k : Int) ≤ 128)]
    simp only [Int.sub_self, Int.toNat_zero, Int.pow_zero, Int.mul_one]
    have hProdLt : vx.mag * 2 ^ k < 2 ^ 21 :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hMagLt (Nat.two_pow_pos k))
        (Nat.le_trans (Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_right (by omega) (by omega : k ≤ 10))) (by decide))
    simpa using Int.ofNat_lt.mpr (Nat.lt_of_lt_of_le hProdLt (Nat.pow_le_pow_right (by omega) (by omega)))
  have hR11 : F16Exact.round11 ⟨!vx.neg, vx.mag * 1024, vx.exp + -10⟩ =
      ⟨!vx.neg, vx.mag * 2 ^ k, vx.exp - (k : Int)⟩ := by
    unfold F16Exact.round11
    simp only [beq_false_of_ne (by omega : vx.mag * 1024 ≠ 0), Bool.false_eq_true, ↓reduceIte,
      log2_mul_two_pow (k := 10) hmPos, hScale,
      show vx.exp + -10 + ((Nat.log2 vx.mag + 10 : Nat) : Int) - 10 = vx.exp - (k : Int) by omega]
    change (if F16Exact.top.le ⟨false, vx.mag * 2 ^ k, vx.exp - (k : Int)⟩ = true then
        { F16Exact.top with neg := !vx.neg }
      else ⟨!vx.neg, vx.mag * 2 ^ k, vx.exp - (k : Int)⟩) = _
    rw [hNotTop]; rfl
  rw [hR11, Int.min_eq_left (by omega : vx.exp - (k : Int) ≤ vx.exp)]
  unfold F16Exact.sigAt
  simp only [Int.sub_self, Int.toNat_zero, show (vx.exp - (vx.exp - (k : Int))).toNat = k by omega]
  cases !vx.neg <;> simp [Int.natCast_mul]

theorem peF16Chain_scalarRSub_eq {scBits : UInt16}
    (hFin : f16IsFinite scBits = true) (hRt : f32ToF16 (f16ToF32Bits scBits) = scBits) (x : UInt16) :
    evalDagUnaryOp (.peChain (some f16NegOne) (some scBits) none) x =
      peF16Binary .sub scBits x := by
  unfold evalDagUnaryOp peF16Chain peF16Binary chainApply BinaryOp.apply
  simp only [Option.map_none, Option.map_some, f16NegOne_const_eq, ofReg_f16ToF32Bits_eq hFin hRt]
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.round11
      (F16Exact.add (F16Exact.round11 (PeScalar.mul (F16Exact.ofBits x) ⟨true, 1024, -10⟩))
        (F16Exact.ofBits scBits))))) =
         F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
      (F16Exact.add (F16Exact.ofBits scBits) { F16Exact.ofBits x with neg := !(F16Exact.ofBits x).neg })))
  rw [round16_round11, f16Exact_add_comm (F16Exact.ofBits scBits)]
  exact round16_ofBits_add_congr (round11_mul_negOne_sigAt x) (F16Exact.ofBits scBits)

private theorem canonicalZeroF16_sigAt (w : UInt16) :
    (F16Exact.ofBits (canonicalZeroF16 w)).sigAt
      (min (F16Exact.ofBits (canonicalZeroF16 w)).exp (F16Exact.ofBits w).exp) =
    (F16Exact.ofBits w).sigAt
      (min (F16Exact.ofBits (canonicalZeroF16 w)).exp (F16Exact.ofBits w).exp) := by
  unfold canonicalZeroF16
  by_cases hz : ((w &&& 0x7fff) == 0) = true
  · simp only [hz, ↓reduceIte]
    rcases uint16_and_7fff_zero (beq_iff_eq.mp hz) with rfl | rfl <;> rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]

theorem peF16Binary_add_canonicalZero_right (x w : UInt16) :
    peF16Binary .add x (canonicalZeroF16 w) = peF16Binary .add x w := by
  unfold peF16Binary BinaryOp.apply
  change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.add (F16Exact.ofBits x) _))) =
         F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.add (F16Exact.ofBits x) _)))
  rw [f16Exact_add_comm (F16Exact.ofBits x), f16Exact_add_comm (F16Exact.ofBits x)]
  exact round16_ofBits_add_congr (canonicalZeroF16_sigAt w) (F16Exact.ofBits x)

theorem peF16Binary_sub_canonicalZero_right (x w : UInt16) :
    peF16Binary .sub x (canonicalZeroF16 w) = peF16Binary .sub x w := by
  unfold canonicalZeroF16
  by_cases hz : ((w &&& 0x7fff) == 0) = true
  · simp only [hz, ↓reduceIte]
    rcases uint16_and_7fff_zero (beq_iff_eq.mp hz) with rfl | rfl
    · rfl
    · unfold peF16Binary BinaryOp.apply
      change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.add (F16Exact.ofBits x) _))) =
             F16Exact.round16 (F16Exact.ofBits (F16Exact.round16 (F16Exact.add (F16Exact.ofBits x) _)))
      rw [f16Exact_add_comm (F16Exact.ofBits x), f16Exact_add_comm (F16Exact.ofBits x)]
      exact round16_ofBits_add_congr (by decide) (F16Exact.ofBits x)
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]

theorem peF16Binary_sub_canonicalZero_left (w x : UInt16) :
    peF16Binary .sub (canonicalZeroF16 w) x = peF16Binary .sub w x := by
  unfold peF16Binary BinaryOp.apply
  exact round16_ofBits_add_congr (canonicalZeroF16_sigAt w) { F16Exact.ofBits x with neg := !(F16Exact.ofBits x).neg }

theorem peF16Binary_mul_canonicalZero_right (x w : UInt16) :
    peF16Binary .mul x (canonicalZeroF16 w) = peF16Binary .mul x w := by
  unfold canonicalZeroF16
  by_cases hz : ((w &&& 0x7fff) == 0) = true
  · simp only [hz, ↓reduceIte]
    rcases uint16_and_7fff_zero (beq_iff_eq.mp hz) with rfl | rfl
    · rfl
    · unfold peF16Binary BinaryOp.apply
      change F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
          ⟨(F16Exact.ofBits x).neg != false, (F16Exact.ofBits x).mag * 0, (F16Exact.ofBits x).exp + -24⟩)) =
             F16Exact.round16 (F16Exact.ofBits (F16Exact.round16
          ⟨(F16Exact.ofBits x).neg != true, (F16Exact.ofBits x).mag * 0, (F16Exact.ofBits x).exp + -24⟩))
      simp [F16Exact.round16]
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]

-- ============================================================================
-- 2. Zero-Weight `neConv 1x1` Constant Generator & `buildMaterializeConstDagNodes`
-- ============================================================================

private theorem macAdd_q15_zero (q : Nat) (neg : Bool) :
    macAdd (if q ≥ q15OverflowLimit then
        if neg then { val := 0, posInf := false, negInf := true }
        else { val := 0, posInf := true, negInf := false }
      else { val := if neg then -(q : Int) else (q : Int), posInf := false, negInf := false })
      { val := 0, posInf := false, negInf := false } =
    (if q ≥ q15OverflowLimit then
        if neg then { val := 0, posInf := false, negInf := true }
        else { val := 0, posInf := true, negInf := false }
      else { val := if neg then -(q : Int) else (q : Int), posInf := false, negInf := false }) := by
  by_cases hq : q ≥ q15OverflowLimit
  · simp only [hq, ↓reduceIte]; unfold macAdd; cases neg <;> simp
  · simp only [hq, ↓reduceIte]
    unfold q15OverflowLimit at hq
    unfold macAdd q15MaxVal q15MinVal
    cases neg <;> simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Int.add_zero] <;>
      split <;> first | omega | (split <;> first | omega | rfl)

private theorem macAdd_zero_right (b : UInt16) :
    macAdd (biasToQ15 b) { val := 0, posInf := false, negInf := false } = biasToQ15 b := by
  unfold biasToQ15
  by_cases hz : ((b &&& 0x7fff) == 0) = true
  · simp only [hz, ↓reduceIte]; rfl
  · simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact macAdd_q15_zero _ _

/-- A `1x1` stride-1 pad-0 dense NE convolution with `0x0000` weight outputs `q15ToFp16 (biasToQ15 (biasAt oc))`
    completely independently of the input anchor value. -/
theorem evalNeConvPixel_zeroWeights (readIn : Nat → Nat → Nat → UInt16)
    (weightAt : Nat → Nat → Nat → UInt16) (biasAt : Nat → UInt16) (oc : Nat)
    (hw0 : weightAt oc 0 0 = 0x0000) :
    evalNeConvPixel 1 1 1 1 1 1 1 0 0 false readIn weightAt biasAt oc 0 0 =
      q15ToFp16 (biasToQ15 (biasAt oc)) := by
  unfold evalNeConvPixel
  rw [show convPhaseTapSlots 1 1 1 1 = #[some 0] by decide]
  change q15ToFp16 (macAdd (biasToQ15 (biasAt oc))
    (macProd (if 0 ≤ (0 : Int) ∧ (0 : Int) < 1 ∧ 0 ≤ (0 : Int) ∧ (0 : Int) < 1 then readIn 0 0 0 else 0x0000)
      (weightAt oc 0 0))) = _
  rw [hw0, show ∀ x : UInt16, macProd x 0x0000 = { val := 0, posInf := false, negInf := false } from
    fun x => by unfold macProd; simp, macAdd_zero_right]

-- ============================================================================
-- 3. `CoreMatStateValid`
-- ============================================================================

/-- Invariant on `CoreMatState` threaded through `extractCoreDagNodes`. -/
@[expose] def CoreMatStateValid (synthBase nextSynthId : ValueId)
    (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv)
    (cEnvExt : Env UInt16) (mat : CoreMatState) : Prop :=
  (∃ in0Log, lookupLogicalShape sEnv mat.in0Id = some (in0Log, mat.in0Dims)) ∧
  (∀ av, mat.anchor? = some av →
    synthBase ≤ av ∧ av < nextSynthId ∧
    ∃ tAnc, cEnvExt av = some tAnc ∧ tAnc.shape = [1, 1, 1, 1]) ∧
  (∀ cId cDims matVid, lookupMatConst mat.matCache cId cDims = some matVid →
    synthBase ≤ matVid ∧ matVid < nextSynthId ∧
    ∃ sh ws, lookupCoreConst constEnv cId = some (sh, ws) ∧
      ws.size = cDims.c * (cDims.h * cDims.w) ∧
      ∃ (tMat : TensorVal UInt16) (hsh : logicalToDims? tMat.shape = some cDims),
        cEnvExt matVid = some tMat ∧
        ∀ (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cDims.w),
          tensorValToTensorLogical cDims tMat hsh ch r col =
            ws.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000)

theorem coreMatStateValid_mono {synthBase nextSynthId nextSynthId' : ValueId}
    {sEnv sEnv' : CoreShapeEnv} {constEnv constEnv' : CoreConstEnv}
    {cEnvExt cEnvExt' : Env UInt16} {mat : CoreMatState}
    (hNextLe : nextSynthId ≤ nextSynthId')
    (hPresShape : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → lookupLogicalShape sEnv' v = some (logSh, d))
    (hPresConst : ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) → lookupCoreConst constEnv' v = some (sh, ws))
    (hPresSynth : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v)
    (hValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat) :
    CoreMatStateValid synthBase nextSynthId' sEnv' constEnv' cEnvExt' mat := by
  rcases hValid with ⟨⟨in0Log, hIn0⟩, hAnc, hCache⟩
  refine ⟨⟨in0Log, hPresShape _ _ _ hIn0⟩, ?_, ?_⟩
  · intro av hav
    obtain ⟨hLo, hHi, tAnc, hEnv, hSh⟩ := hAnc av hav
    exact ⟨hLo, Nat.lt_of_lt_of_le hHi hNextLe, tAnc, by rw [hPresSynth av hLo hHi]; exact hEnv, hSh⟩
  · intro cId cDims matVid hlu
    obtain ⟨hLo, hHi, sh, ws, hCLu, hWSz, tMat, hsh, hEnv, hData⟩ := hCache cId cDims matVid hlu
    exact ⟨hLo, Nat.lt_of_lt_of_le hHi hNextLe, sh, ws, hPresConst _ _ _ hCLu, hWSz,
      tMat, hsh, by rw [hPresSynth matVid hLo hHi]; exact hEnv, hData⟩

-- ============================================================================
-- 4. Soundness of `buildMaterializeConstDagNodes`
-- ============================================================================

private theorem envSet_self (env : Env UInt16) (k : Nat) (v : TensorVal UInt16) :
    Env.set env k v k = some v := by
  simp [Env.set]

private theorem envSet_ne (env : Env UInt16) {k k' : Nat} (h : k' ≠ k) (v : TensorVal UInt16) :
    Env.set env k v k' = env k' := by
  simp [Env.set, beq_false_of_ne h]

private theorem synthNodes_lift {synthBase nid nid' : ValueId} {env env' : Env UInt16}
    {ns : List DagAneNode} (hle : nid ≤ nid')
    (hAgree : ∀ v < nid, env' v = env v)
    (hNodes : ∀ cn ∈ ns, CoreNodeSatisfied env cn ∧ synthBase ≤ cn.outId ∧ cn.outId < nid ∧
      ∀ v ∈ cn.inIds, synthBase ≤ v ∧ v < nid) :
    ∀ cn ∈ ns, CoreNodeSatisfied env' cn ∧ synthBase ≤ cn.outId ∧ cn.outId < nid' ∧
      ∀ v ∈ cn.inIds, synthBase ≤ v ∧ v < nid' := fun cn hcn => by
  obtain ⟨hSat, hOutLo, hOutLt, hIn⟩ := hNodes cn hcn
  exact ⟨coreNodeSatisfied_of_agree hSat (hAgree cn.outId hOutLt)
      (fun v hv => hAgree v (hIn v hv).2),
    hOutLo, Nat.lt_of_lt_of_le hOutLt hle,
    fun v hv => ⟨(hIn v hv).1, Nat.lt_of_lt_of_le (hIn v hv).2 hle⟩⟩

private theorem q15BiasRoundtripOk_getD {words : Array UInt16}
    (hOk : q15BiasRoundtripOk words = true) {i : Nat} (hi : i < words.size) :
    q15ToFp16 (biasToQ15 (words.getD i 0x0000)) = words.getD i 0x0000 := by
  have hAll := Array.all_eq_true.mp hOk i hi
  simp only [beq_iff_eq] at hAll
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
  exact hAll

private theorem replicate_getD_zero (n i : Nat) :
    (Array.replicate n (0x0000 : UInt16)).getD i 0x0000 = 0x0000 := by
  rw [Array.getD_eq_getD_getElem?]
  by_cases hi : i < n
  · rw [Array.getElem?_eq_getElem (by simp [hi])]; simp
  · rw [Array.getElem?_eq_none (by simp; omega)]; rfl

private theorem mul_add_lt {a b c d : Nat} (ha : a < b) (hc : c < d) : a * d + c < b * d := by
  have h1 : (a + 1) * d ≤ b * d := Nat.mul_le_mul_right d ha
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

private theorem mul_add_div_eq {a c d : Nat} (hc : c < d) : (a * d + c) / d = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hc),
    Nat.div_eq_of_lt hc, Nat.zero_add]

private theorem mul_add_mod_eq {a c d : Nat} (hc : c < d) : (a * d + c) % d = c := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

private theorem packMatConstWords_getD {ch wc : Nat} {words : Array UInt16}
    {wIdx chIdx : Nat} (hw : wIdx < wc) (hch : chIdx < ch) :
    (packMatConstWords ch wc words).getD (wIdx * ch + chIdx) 0x0000 =
      words.getD (chIdx * wc + wIdx) 0x0000 := by
  have hlt : wIdx * ch + chIdx < ch * wc := Nat.mul_comm wc ch ▸ mul_add_lt hw hch
  rw [Array.getD_eq_getD_getElem?]
  unfold packMatConstWords
  rw [Array.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hlt), Option.getD_some,
    mul_add_div_eq hch, mul_add_mod_eq hch]

private theorem coreNodeSatisfied_zeroWeightConstConv
    {env : Env UInt16} {ancVid outVid : ValueId} {n : Nat} {bias : Array UInt16}
    {tAnc : TensorVal UInt16}
    (hnPos : 0 < n)
    (hAncLog : logicalToDims? tAnc.shape = some { c := 1, h := 1, w := 1 })
    (hAncEnv : env ancVid = some tAnc)
    (hOutEnv : env outVid = some (tensorToTensorVal { c := n, h := 1, w := 1 }
      (fun i _ _ => bias.getD i.val 0x0000)))
    (hQ15 : ∀ i < n, q15ToFp16 (biasToQ15 (bias.getD i 0x0000)) = bias.getD i 0x0000) :
    CoreNodeSatisfied env
      (.neConv ancVid outVid { c := 1, h := 1, w := 1 } { c := n, h := 1, w := 1 }
        1 1 1 1 0 0 false (Array.replicate n 0x0000) (some bias) .none) := by
  refine ⟨some bias, rfl, tAnc, _, hAncLog,
    logicalToDims_of_4D (d := { c := n, h := 1, w := 1 }) ⟨hnPos, Nat.zero_lt_one, Nat.zero_lt_one⟩,
    hAncEnv, hOutEnv, fun c0 r0 col0 => ?_⟩
  change (tensorToTensorVal { c := n, h := 1, w := 1 } _).data _ = _
  rw [tensorToTensorVal_data_flatIdx4D { c := n, h := 1, w := 1 } _ c0 r0 col0]
  simp only [Bool.false_eq_true, ↓reduceIte, ConvActDesc.eval,
    Nat.lt_one_iff.mp r0.isLt, Nat.lt_one_iff.mp col0.isLt]
  rw [evalNeConvPixel_zeroWeights _ _ _ c0.val (replicate_getD_zero n _)]
  exact (hQ15 c0.val c0.isLt).symm

private theorem coreNodeSatisfied_reshape_flat11
    {env : Env UInt16} {src dst : ValueId} {n cOut hOut : Nat}
    {fIn : Fin n → UInt16} {fOut : Tensor UInt16 { c := cOut, h := hOut, w := 1 }}
    (hnPos : 0 < n) (hcPos : 0 < cOut) (hhPos : 0 < hOut) (hProd : n = cOut * hOut)
    (hInEnv : env src = some (tensorToTensorVal { c := n, h := 1, w := 1 } (fun i _ _ => fIn i)))
    (hOutEnv : env dst = some (tensorToTensorVal { c := cOut, h := hOut, w := 1 } fOut))
    (hPix : ∀ (c0 : Fin cOut) (r0 : Fin hOut) (u : Fin 1) (hlt : c0.val * hOut + r0.val < n),
      fOut c0 r0 u = fIn ⟨c0.val * hOut + r0.val, hlt⟩) :
    CoreNodeSatisfied env (.reshape src dst { c := n, h := 1, w := 1 } { c := cOut, h := hOut, w := 1 } false) := by
  refine ⟨⟨hnPos, Nat.zero_lt_one, Nat.zero_lt_one⟩, by simp [hProd],
    _, _,
    logicalToDims_of_4D (d := { c := n, h := 1, w := 1 }) ⟨hnPos, Nat.zero_lt_one, Nat.zero_lt_one⟩,
    logicalToDims_of_4D (d := { c := cOut, h := hOut, w := 1 }) ⟨hcPos, hhPos, Nat.zero_lt_one⟩,
    hInEnv, hOutEnv, fun c0 r0 col0 => ?_⟩
  have hcol0 : col0.val = 0 := Nat.lt_one_iff.mp col0.isLt
  change (tensorToTensorVal { c := cOut, h := hOut, w := 1 } fOut).data _ = _
  rw [tensorToTensorVal_data_flatIdx4D { c := cOut, h := hOut, w := 1 } _ c0 r0 col0]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one, Nat.div_one, hcol0, Nat.add_zero]
  have hlt : c0.val * hOut + r0.val < n := hProd ▸ mul_add_lt c0.isLt r0.isLt
  rw [hPix c0 r0 col0 hlt]
  have hGet := tensorToTensorVal_data_flatIdx4D { c := n, h := 1, w := 1 } (fun i _ _ => fIn i)
    ⟨c0.val * hOut + r0.val, hlt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
  calc fIn ⟨c0.val * hOut + r0.val, hlt⟩
      = (tensorToTensorVal { c := n, h := 1, w := 1 } _).data
          ⟨flatIdx4D { c := n, h := 1, w := 1 } (c0.val * hOut + r0.val) 0 0, _⟩ := hGet.symm
    _ = _ := by congr 1; apply Fin.ext; simp [flatIdx4D, Nat.mod_one]

private theorem tensorValToTensor_cast {d1 d2 : TensorDims} (hd : d1 = d2)
    (f : Tensor UInt16 d1) (ch : Fin d2.c) (r : Fin d2.h) (col : Fin d2.w) :
    tensorValToTensor d2 (tensorToTensorVal d1 f) (by subst hd; rfl) ch r col =
      f ⟨ch.val, hd ▸ ch.isLt⟩ ⟨r.val, hd ▸ r.isLt⟩ ⟨col.val, hd ▸ col.isLt⟩ := by
  subst hd; exact tensorToTensorVal_data_flatIdx4D d1 f ch r col

private theorem envSetOpt2_lt {cond : Prop} [Decidable cond] (e : Env UInt16) (k : Nat)
    (t0 t1 : TensorVal UInt16) {v : Nat} (hv : v < k) :
    (if cond then Env.set (Env.set e k t0) (k + 1) t1 else Env.set e k t0) v = e v := by
  split
  · rw [envSet_ne _ (Nat.ne_of_lt (Nat.lt_succ_of_lt hv)), envSet_ne _ (Nat.ne_of_lt hv)]
  · rw [envSet_ne _ (Nat.ne_of_lt hv)]

private theorem envSetOpt2_at {cond : Prop} [Decidable cond] (e : Env UInt16) (k : Nat)
    (t0 t1 : TensorVal UInt16) :
    (if cond then Env.set (Env.set e k t0) (k + 1) t1 else Env.set e k t0) k = some t0 := by
  split
  · rw [envSet_ne _ (Nat.ne_of_lt (Nat.lt_succ_self _)), envSet_self]
  · rw [envSet_self]

private theorem optStep_bnds {α : Type} {cond : Prop} [Decidable cond] (a b : α) (k : ValueId) :
    let p := if cond then (a, k + 1, k + 2) else (b, k, k + 1)
    k ≤ p.2.1 ∧ p.2.1 < p.2.2 ∧ k < p.2.2 := by
  split <;> dsimp only
  · exact ⟨Nat.le_succ _, Nat.lt_succ_self _, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩
  · exact ⟨Nat.le_refl _, Nat.lt_succ_self _, Nat.lt_succ_self _⟩

/-- Pure soundness of `buildMaterializeConstDagNodes`: extends `cEnvExt` strictly on
    `[nid0, nid1)` with synthetic intermediate tensors so every emitted `DagAneNode` satisfies
    `CoreNodeSatisfied` and the returned `matVid` holds the exact `[1, cDims.c, cDims.h, cDims.w]`
    constant tensor `words`. -/
theorem buildMaterializeConstDagNodes_satisfies
    {synthBase nid0 : ValueId} {ancVid : ValueId}
    {cDims : TensorDims} {words : Array UInt16} {cEnvExt : Env UInt16}
    (hBaseLe : synthBase ≤ nid0)
    (hAncLo : synthBase ≤ ancVid) (hAncLt : ancVid < nid0)
    (hAncEnv : ∃ tAnc, cEnvExt ancVid = some tAnc ∧ tAnc.shape = [1, 1, 1, 1])
    (hPos : 0 < cDims.c ∧ 0 < cDims.h ∧ 0 < cDims.w)
    (hSz : words.size = cDims.c * (cDims.h * cDims.w))
    (hQ15 : q15BiasRoundtripOk words = true) :
    let (nodes, matVid, nid1) := buildMaterializeConstDagNodes ancVid cDims words nid0
    ∃ cEnvExt' : Env UInt16,
      nid0 ≤ nid1 ∧
      synthBase ≤ matVid ∧ matVid < nid1 ∧
      (∀ v < nid0, cEnvExt' v = cEnvExt v) ∧
      (∃ (tMat : TensorVal UInt16) (hsh : tMat.shape = [1, cDims.c, cDims.h, cDims.w]),
        cEnvExt' matVid = some tMat ∧
        ∀ (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cDims.w),
          tensorValToTensor cDims tMat hsh ch r col =
            words.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000) ∧
      (∀ cn ∈ nodes,
        CoreNodeSatisfied cEnvExt' cn ∧
        synthBase ≤ cn.outId ∧ cn.outId < nid1 ∧
        ∀ v ∈ cn.inIds, synthBase ≤ v ∧ v < nid1) := by
  rcases hAncEnv with ⟨tAnc, hAncLookup, hAncSh⟩
  have hAncLog : logicalToDims? tAnc.shape = some { c := 1, h := 1, w := 1 } :=
    hAncSh.symm ▸ logicalToDims_of_4D (d := { c := 1, h := 1, w := 1 }) ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one⟩
  rcases cDims with ⟨cc, hc, wc⟩
  rcases hPos with ⟨hcPos, hhPos, hwPos⟩
  dsimp only at hcPos hhPos hwPos hSz ⊢
  unfold buildMaterializeConstDagNodes
  dsimp only
  let ch := cc * hc
  let total := ch * wc
  have hChPos : 0 < ch := Nat.mul_pos hcPos hhPos
  have hTotPos : 0 < total := Nat.mul_pos hChPos hwPos
  have hWordsSz : words.size = total := by dsimp only [total, ch]; rw [hSz, Nat.mul_assoc]
  by_cases h11 : (hc == 1 && wc == 1) = true
  · simp only [h11, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at h11
    rcases h11 with ⟨rfl, rfl⟩
    let t0 : TensorVal UInt16 := tensorToTensorVal { c := cc, h := 1, w := 1 }
      (fun c0 _ _ => words.getD c0.val 0x0000)
    let env1 := Env.set cEnvExt nid0 t0
    refine ⟨env1, Nat.le_succ _, hBaseLe, Nat.lt_succ_self _,
      fun v hv => envSet_ne _ (Nat.ne_of_lt hv) _, ?_, ?_⟩
    · refine ⟨t0, rfl, envSet_self .., fun c0 r0 col0 => ?_⟩
      dsimp only [t0, tensorValToTensor]
      rw [tensorToTensorVal_data_flatIdx4D { c := cc, h := 1, w := 1 } _ c0 r0 col0]; simp [flatIdx4D]
    · intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn
      refine ⟨coreNodeSatisfied_zeroWeightConstConv hcPos hAncLog
          (by dsimp only [env1]; rw [envSet_ne _ (Nat.ne_of_lt hAncLt), hAncLookup]) (envSet_self ..)
          (fun i hi => q15BiasRoundtripOk_getD hQ15 (by omega)),
        hBaseLe, Nat.lt_succ_self _, fun v hv => by
          simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]; exact ⟨hAncLo, Nat.lt_succ_of_lt hAncLt⟩⟩
  simp only [h11, Bool.false_eq_true, ↓reduceIte]
  by_cases hw1 : (wc == 1) = true
  · simp only [hw1, ↓reduceIte]
    have hwEq1 : wc = 1 := beq_iff_eq.mp hw1; subst hwEq1
    let flatD : TensorDims := { c := ch, h := 1, w := 1 }
    let t0 : TensorVal UInt16 := tensorToTensorVal flatD (fun c0 _ _ => words.getD c0.val 0x0000)
    let t1 : TensorVal UInt16 := tensorToTensorVal { c := cc, h := hc, w := 1 }
      (fun c0 r0 _ => words.getD (c0.val * hc + r0.val) 0x0000)
    let env1 := Env.set (Env.set cEnvExt nid0 t0) (nid0 + 1) t1
    refine ⟨env1, Nat.le_add_right _ 2, Nat.le_trans hBaseLe (Nat.le_succ _), Nat.lt_succ_self _,
      fun v hv => by dsimp only [env1]; rw [envSet_ne _ (Nat.ne_of_lt (Nat.lt_succ_of_lt hv)), envSet_ne _ (Nat.ne_of_lt hv)],
      ?_, ?_⟩
    · refine ⟨t1, rfl, envSet_self .., fun c0 r0 col0 => ?_⟩
      dsimp only [t1, tensorValToTensor]
      rw [tensorToTensorVal_data_flatIdx4D { c := cc, h := hc, w := 1 } _ c0 r0 col0]; simp [flatIdx4D]
    · intro cn hcn
      rcases List.mem_cons.mp hcn with rfl | hcn2
      · refine ⟨coreNodeSatisfied_zeroWeightConstConv hChPos hAncLog
            (by dsimp only [env1]; rw [envSet_ne _ (Nat.ne_of_lt (Nat.lt_succ_of_lt hAncLt)), envSet_ne _ (Nat.ne_of_lt hAncLt), hAncLookup])
            (by dsimp only [env1]; rw [envSet_ne _ (Nat.ne_of_lt (Nat.lt_succ_self _)), envSet_self])
            (fun i hi => q15BiasRoundtripOk_getD hQ15 (by omega)),
          hBaseLe, Nat.lt_succ_of_lt (Nat.lt_succ_self _), fun v hv => by
            simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
            exact ⟨hAncLo, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt hAncLt)⟩⟩
      · simp only [List.mem_singleton] at hcn2; subst hcn2
        refine ⟨coreNodeSatisfied_reshape_flat11 (fIn := fun i => words.getD i.val 0x0000)
            hChPos hcPos hhPos rfl
            (by dsimp only [env1]; rw [envSet_ne _ (Nat.ne_of_lt (Nat.lt_succ_self _)), envSet_self]) (envSet_self ..)
            (fun _ _ _ _ => rfl),
          Nat.le_trans hBaseLe (Nat.le_succ _), Nat.lt_succ_self _, fun v hv => by
            simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
            exact ⟨hBaseLe, Nat.lt_succ_of_lt (Nat.lt_succ_self _)⟩⟩
  -- General case: wc > 1
  simp only [hw1, Bool.false_eq_true, ↓reduceIte]
  let packed := packMatConstWords ch wc words
  let flatD : TensorDims := { c := total, h := 1, w := 1 }
  let preTrD : TensorDims := { c := wc, h := ch, w := 1 }
  let postTrD : TensorDims := { c := 1, h := ch, w := wc }
  have hPackedQ15 : ∀ i < total, q15ToFp16 (biasToQ15 (packed.getD i 0x0000)) = packed.getD i 0x0000 := by
    intro i hi
    have hwi : i / ch < wc := Nat.div_lt_of_lt_mul hi
    have hci : i % ch < ch := Nat.mod_lt _ hChPos
    rw [← (show (i / ch) * ch + i % ch = i by rw [Nat.mul_comm]; exact Nat.div_add_mod i ch),
      packMatConstWords_getD hwi hci]
    exact q15BiasRoundtripOk_getD hQ15 (hWordsSz ▸ mul_add_lt hci hwi)
  let t0 : TensorVal UInt16 := tensorToTensorVal flatD (fun i _ _ => packed.getD i.val 0x0000)
  let tPre : TensorVal UInt16 := tensorToTensorVal preTrD
    (fun wIdx chIdx _ => words.getD (chIdx.val * wc + wIdx.val) 0x0000)
  let tPost : TensorVal UInt16 := tensorToTensorVal postTrD
    (fun _ chIdx wIdx => words.getD (chIdx.val * wc + wIdx.val) 0x0000)
  let tFinal : TensorVal UInt16 := tensorToTensorVal { c := cc, h := hc, w := wc }
    (fun c0 r0 col0 => words.getD (flatIdx4D { c := cc, h := hc, w := wc } c0.val r0.val col0.val) 0x0000)
  let p1 : List DagAneNode × ValueId × ValueId :=
    if ch > 1 then ([DagAneNode.reshape nid0 (nid0 + 1) flatD preTrD false], nid0 + 1, nid0 + 2)
    else ([], nid0, nid0 + 1)
  let curV1 := p1.2.1; let v2 := p1.2.2
  let p2 : List DagAneNode × ValueId × ValueId :=
    if cc > 1 then ([DagAneNode.reshape v2 (v2 + 1) postTrD { c := cc, h := hc, w := wc } false], v2 + 1, v2 + 2)
    else ([], v2, v2 + 1)
  let finalV := p2.2.1; let nid2 := p2.2.2
  let envA := if ch > 1 then Env.set (Env.set cEnvExt nid0 t0) (nid0 + 1) tPre else Env.set cEnvExt nid0 t0
  let envC := if cc > 1 then Env.set (Env.set envA v2 tPost) (v2 + 1) tFinal else Env.set envA v2 tPost
  have ⟨hCurV1Ge, hCurV1Lt, hNid0LtV2⟩ := optStep_bnds (cond := ch > 1)
    [DagAneNode.reshape nid0 (nid0 + 1) flatD preTrD false] [] nid0
  have ⟨hFinalVGe, hFinalVLt, hV2LtNid2⟩ := optStep_bnds (cond := cc > 1)
    [DagAneNode.reshape v2 (v2 + 1) postTrD { c := cc, h := hc, w := wc } false] [] v2
  have hNid0LtNid2 : nid0 < nid2 := Nat.lt_trans hNid0LtV2 hV2LtNid2
  have hEnvC_of_lt_v2 : ∀ v < v2, envC v = envA v := fun _ hv => envSetOpt2_lt envA v2 tPost tFinal hv
  have hAgreeLt : ∀ v < nid0, envC v = cEnvExt v := fun v hv =>
    (hEnvC_of_lt_v2 v (Nat.lt_trans hv hNid0LtV2)).trans (envSetOpt2_lt cEnvExt nid0 t0 tPre hv)
  have hEnvC_v0 : envC nid0 = some t0 :=
    (hEnvC_of_lt_v2 nid0 hNid0LtV2).trans (envSetOpt2_at cEnvExt nid0 t0 tPre)
  have hEnvC_v2 : envC v2 = some tPost := envSetOpt2_at envA v2 tPost tFinal
  have hEnvC_curV1 : ∃ (tCur : TensorVal UInt16) (hCurSh : tCur.shape = [1, wc, ch, 1]),
      envC curV1 = some tCur ∧
      ∀ (wIdx : Fin wc) (chIdx : Fin ch) (u : Fin 1),
        tensorValToTensor preTrD tCur hCurSh wIdx chIdx u =
          words.getD (chIdx.val * wc + wIdx.val) 0x0000 := by
    by_cases hChGt : ch > 1
    · have hCurEq : curV1 = nid0 + 1 := by dsimp only [curV1, p1]; simp only [hChGt, ↓reduceIte]
      refine ⟨tPre, rfl, ?_, fun wIdx chIdx u => tensorToTensorVal_data_flatIdx4D preTrD _ wIdx chIdx u⟩
      rw [hEnvC_of_lt_v2 curV1 hCurV1Lt, hCurEq]; dsimp only [envA]; simp only [hChGt, ↓reduceIte, envSet_self]
    · have hChEq1 : ch = 1 := by omega
      have hFlatEqPre : flatD = preTrD := by dsimp only [flatD, preTrD, total]; rw [hChEq1, Nat.one_mul]
      refine ⟨t0, by rw [show t0.shape = [1, flatD.c, flatD.h, flatD.w] from rfl, hFlatEqPre],
        (show curV1 = nid0 by dsimp only [curV1, p1]; simp only [hChGt, ↓reduceIte]) ▸ hEnvC_v0, fun wIdx chIdx u => ?_⟩
      rw [tensorValToTensor_cast hFlatEqPre]
      have hci0 : chIdx.val = 0 := Nat.lt_one_iff.mp (hChEq1 ▸ chIdx.isLt)
      have hpk := packMatConstWords_getD (words := words) wIdx.isLt chIdx.isLt
      rw [show wIdx.val * ch + chIdx.val = wIdx.val by rw [hci0, hChEq1]; omega] at hpk; exact hpk
  have hEnvC_finalV : ∃ (tMat : TensorVal UInt16) (hsh : tMat.shape = [1, cc, hc, wc]),
      envC finalV = some tMat ∧
      ∀ (c0 : Fin cc) (r0 : Fin hc) (col0 : Fin wc),
        tensorValToTensor { c := cc, h := hc, w := wc } tMat hsh c0 r0 col0 =
          words.getD (flatIdx4D { c := cc, h := hc, w := wc } c0.val r0.val col0.val) 0x0000 := by
    by_cases hCcGt : cc > 1
    · have hFv : finalV = v2 + 1 := by dsimp only [finalV, p2]; simp only [hCcGt, ↓reduceIte]
      exact ⟨tFinal, rfl, by rw [hFv]; dsimp only [envC]; simp only [hCcGt, ↓reduceIte, envSet_self],
        fun c0 r0 col0 => tensorToTensorVal_data_flatIdx4D { c := cc, h := hc, w := wc } _ c0 r0 col0⟩
    · have hCcEq1 : cc = 1 := by omega
      have hPostEq : postTrD = { c := cc, h := hc, w := wc } := by dsimp only [postTrD, ch]; rw [hCcEq1, Nat.one_mul]
      refine ⟨tPost, by rw [show tPost.shape = [1, postTrD.c, postTrD.h, postTrD.w] from rfl, hPostEq],
        (show finalV = v2 by dsimp only [finalV, p2]; simp only [hCcGt, ↓reduceIte]) ▸ hEnvC_v2, fun c0 r0 col0 => ?_⟩
      rw [tensorValToTensor_cast hPostEq]
      have hc0 : c0.val = 0 := Nat.lt_one_iff.mp (hCcEq1 ▸ c0.isLt)
      simp [flatIdx4D, hc0]
  refine ⟨envC, Nat.le_of_lt hNid0LtNid2,
    Nat.le_trans hBaseLe (Nat.le_trans (Nat.le_of_lt hNid0LtV2) hFinalVGe),
    hFinalVLt, hAgreeLt, hEnvC_finalV, ?_⟩
  intro cn hcn
  simp only [List.mem_append, List.mem_singleton] at hcn
  rcases hcn with ((rfl | hRs1) | rfl) | hRs2
  · refine ⟨coreNodeSatisfied_zeroWeightConstConv hTotPos hAncLog
        (by rw [hAgreeLt ancVid hAncLt, hAncLookup]) hEnvC_v0 hPackedQ15,
      hBaseLe, hNid0LtNid2, fun v hv => by
        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
        exact ⟨hAncLo, Nat.lt_trans hAncLt hNid0LtNid2⟩⟩
  · split at hRs1
    · rename_i hChGt
      simp only [List.mem_singleton] at hRs1; subst hRs1
      have hChGt' : ch > 1 := hChGt
      have hV2Eq : v2 = nid0 + 2 := by dsimp only [v2, p1]; simp only [hChGt', ↓reduceIte]
      have h1LtV2 : nid0 + 1 < v2 := hV2Eq ▸ Nat.lt_succ_self (nid0 + 1)
      have hEnvC_pre : envC (nid0 + 1) = some tPre := by
        rw [hEnvC_of_lt_v2 (nid0 + 1) h1LtV2]; dsimp only [envA]; simp only [hChGt', ↓reduceIte, envSet_self]
      refine ⟨coreNodeSatisfied_reshape_flat11 (fIn := fun i => packed.getD i.val 0x0000)
          hTotPos hwPos hChPos (Nat.mul_comm ch wc)
          hEnvC_v0 hEnvC_pre (fun wIdx chIdx _ _ => (packMatConstWords_getD wIdx.isLt chIdx.isLt).symm),
        Nat.le_trans hBaseLe (Nat.le_succ _), Nat.lt_trans h1LtV2 hV2LtNid2, fun v hv => by
          simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]; exact ⟨hBaseLe, hNid0LtNid2⟩⟩
    · cases hRs1
  · obtain ⟨tCur, hCurSh, hEnvCur, hCurVal⟩ := hEnvC_curV1
    refine ⟨⟨tCur, tPost,
        hCurSh.symm ▸ logicalToDims_of_4D (d := preTrD) ⟨hwPos, hChPos, Nat.zero_lt_one⟩,
        logicalToDims_of_4D (d := postTrD) ⟨Nat.zero_lt_one, hChPos, hwPos⟩,
        hEnvCur, hEnvC_v2, fun c0 chIdx wIdx => ?_⟩,
      Nat.le_trans hBaseLe (Nat.le_of_lt hNid0LtV2), hV2LtNid2, fun v hv => by
        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
        exact ⟨Nat.le_trans hBaseLe hCurV1Ge, Nat.lt_trans hCurV1Lt hV2LtNid2⟩⟩
    change tPost.data _ = _
    rw [tensorToTensorVal_data_flatIdx4D postTrD _ c0 chIdx wIdx]
    have hBnd : wIdx.val < wc ∧ chIdx.val < cc * hc ∧ c0.val < 1 := ⟨wIdx.isLt, chIdx.isLt, c0.isLt⟩
    change _ = if h : wIdx.val < wc ∧ chIdx.val < cc * hc ∧ c0.val < 1 then _ else _
    rw [dite_eq_left_of_eq_true (eq_true hBnd)]
    exact (hCurVal wIdx chIdx c0).symm
  · split at hRs2
    · rename_i hCcGt
      simp only [List.mem_singleton] at hRs2; subst hRs2
      have hEnvC_fin : envC (v2 + 1) = some tFinal := by dsimp only [envC]; simp only [hCcGt, ↓reduceIte, envSet_self]
      have hNid2Eq : nid2 = v2 + 2 := by dsimp only [nid2, p2]; simp only [hCcGt, ↓reduceIte]
      refine ⟨⟨⟨Nat.zero_lt_one, hChPos, hwPos⟩, by dsimp only [postTrD, ch]; rw [Nat.one_mul],
          tPost, tFinal,
          logicalToDims_of_4D (d := postTrD) ⟨Nat.zero_lt_one, hChPos, hwPos⟩,
          logicalToDims_of_4D (d := { c := cc, h := hc, w := wc }) ⟨hcPos, hhPos, hwPos⟩,
          hEnvC_v2, hEnvC_fin, fun c0 r0 col0 => ?_⟩,
        Nat.le_trans hBaseLe (Nat.le_trans (Nat.le_of_lt hNid0LtV2) (Nat.le_succ _)),
        by change v2 + 1 < nid2; rw [hNid2Eq]; exact Nat.lt_succ_self _,
        fun v hv => by
          simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
          exact ⟨Nat.le_trans hBaseLe (Nat.le_of_lt hNid0LtV2), hV2LtNid2⟩⟩
      change tFinal.data _ = _
      rw [tensorToTensorVal_data_flatIdx4D { c := cc, h := hc, w := wc } _ c0 r0 col0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      let flat := (c0.val * hc + r0.val) * wc + col0.val
      have hFlatEq : flatIdx4D { c := cc, h := hc, w := wc } c0.val r0.val col0.val = flat := by
        unfold flatIdx4D; dsimp only [flat]; rw [Nat.add_mul, Nat.mul_assoc]
      have hFlatLt : flat < ch * wc := by
        have := flatIdx4D_lt { c := cc, h := hc, w := wc } c0 r0 col0
        rw [shapeProd_dimsToShape4D, hFlatEq, ← Nat.mul_assoc] at this; exact this
      have hIdxP : flatIdx4D postTrD (flat / (ch * wc)) (flat % (ch * wc) / wc) (flat % (ch * wc) % wc) =
          flatIdx4D postTrD 0 (c0.val * hc + r0.val) col0.val := by
        rw [Nat.div_eq_of_lt hFlatLt, Nat.mod_eq_of_lt hFlatLt,
          mul_add_div_eq col0.isLt, mul_add_mod_eq col0.isLt]
      rw [hFlatEq]
      calc words.getD flat 0x0000
          = tPost.data ⟨flatIdx4D postTrD 0 (c0.val * hc + r0.val) col0.val, _⟩ :=
            (tensorToTensorVal_data_flatIdx4D postTrD
              (fun _ chIdx wIdx => words.getD (chIdx.val * wc + wIdx.val) 0x0000)
              ⟨0, Nat.zero_lt_one⟩ ⟨c0.val * hc + r0.val, mul_add_lt c0.isLt r0.isLt⟩ col0).symm
        _ = tPost.data _ := by congr 1; exact Fin.ext hIdxP.symm
    · cases hRs2

private theorem extractConstWChunk_size (cDims : TensorDims) (words : Array UInt16) (w0 cw : Nat) :
    (extractConstWChunk cDims words w0 cw).size = cDims.c * (cDims.h * cw) := by
  unfold extractConstWChunk; simp [Nat.mul_assoc]

private theorem extractConstWChunk_getD {cDims : TensorDims} {words : Array UInt16}
    {w0 cw : Nat} (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cw) :
    (extractConstWChunk cDims words w0 cw).getD
        (flatIdx4D { cDims with w := cw } ch.val r.val col.val) 0x0000 =
      words.getD (flatIdx4D cDims ch.val r.val (w0 + col.val)) 0x0000 := by
  have hFlatEq : flatIdx4D { cDims with w := cw } ch.val r.val col.val =
      (ch.val * cDims.h + r.val) * cw + col.val := by
    unfold flatIdx4D; dsimp only; rw [Nat.add_mul, Nat.mul_assoc]
  have hlt : flatIdx4D { cDims with w := cw } ch.val r.val col.val < cDims.c * cDims.h * cw := by
    have h1 := flatIdx4D_lt { cDims with w := cw } ch r col
    rw [shapeProd_dimsToShape4D] at h1; dsimp only at h1; rwa [Nat.mul_assoc]
  rw [Array.getD_eq_getD_getElem?]
  unfold extractConstWChunk
  rw [Array.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hlt), Option.getD_some]
  dsimp only
  rw [hFlatEq, mul_add_div_eq col.isLt, mul_add_mod_eq col.isLt,
    show (ch.val * cDims.h + r.val) * cDims.w + w0 + col.val =
      flatIdx4D cDims ch.val r.val (w0 + col.val) by unfold flatIdx4D; rw [Nat.add_mul, Nat.mul_assoc]; omega]

private theorem q15BiasRoundtripOk_extractConstWChunk {cDims : TensorDims} {words : Array UInt16}
    {w0 cw : Nat} (hcwPos : 0 < cw) (hBound : w0 + cw ≤ cDims.w)
    (hSz : words.size = cDims.c * (cDims.h * cDims.w))
    (hQ15 : q15BiasRoundtripOk words = true) :
    q15BiasRoundtripOk (extractConstWChunk cDims words w0 cw) = true := by
  unfold q15BiasRoundtripOk
  rw [Array.all_eq_true]
  intro i hi
  have hi' : i < cDims.c * cDims.h * cw := by simpa [extractConstWChunk] using hi
  have hChLt : i / cw < cDims.c * cDims.h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hWiLt : i % cw < cw := Nat.mod_lt _ hcwPos
  have hSrcLt : (i / cw) * cDims.w + w0 + i % cw < words.size := by
    rw [hSz, ← Nat.mul_assoc, Nat.add_assoc]
    exact mul_add_lt hChLt (by omega)
  simp only [extractConstWChunk, Array.getElem_ofFn, beq_iff_eq]
  exact q15BiasRoundtripOk_getD hQ15 hSrcLt

private theorem ceilDiv128_lt {w ci : Nat} (h : ci < ceilDiv w 128) : ci * 128 < w := by
  unfold ceilDiv at h
  simp only [show ((128 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at h
  have h1 : (ci + 1) * 128 ≤ (w + 128 - 1) / 128 * 128 := Nat.mul_le_mul_right 128 h
  have hdm := Nat.div_add_mod (w + 128 - 1) 128
  rw [Nat.mul_comm 128] at hdm; rw [Nat.add_mul, Nat.one_mul] at h1; omega

private theorem ceilDiv128_ge (w : Nat) : w ≤ ceilDiv w 128 * 128 := by
  unfold ceilDiv
  simp only [show ((128 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have hdm := Nat.div_add_mod (w + 128 - 1) 128
  have hmod : (w + 128 - 1) % 128 < 128 := Nat.mod_lt _ (by omega)
  rw [Nat.mul_comm 128] at hdm; omega

private theorem buildWideConstChunks_satisfies
    {synthBase : ValueId} {ancVid : ValueId}
    {cDims : TensorDims} {words : Array UInt16}
    (hAncLo : synthBase ≤ ancVid)
    (hPos : 0 < cDims.c ∧ 0 < cDims.h ∧ 0 < cDims.w)
    (hSz : words.size = cDims.c * (cDims.h * cDims.w))
    (hQ15 : q15BiasRoundtripOk words = true) :
    ∀ (rem ci : Nat) (nid0 : ValueId) (cEnvExt : Env UInt16),
      synthBase ≤ nid0 →
      ancVid < nid0 →
      (∃ tAnc, cEnvExt ancVid = some tAnc ∧ tAnc.shape = [1, 1, 1, 1]) →
      ci + rem = ceilDiv cDims.w 128 →
      let (nodes, ids, dims, nid1) := buildWideConstChunks ancVid cDims words ci rem nid0
      ∃ (cEnvExt' : Env UInt16) (ts : List ((d : TensorDims) × Tensor UInt16 d)),
        nid0 ≤ nid1 ∧
        (∀ v < nid0, cEnvExt' v = cEnvExt v) ∧
        CoreConcatInputs cEnvExt' ids dims ts ∧
        (∀ v ∈ ids, synthBase ≤ v ∧ v < nid1) ∧
        (∀ (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cDims.w),
          ci * 128 ≤ col.val →
          evalHwConcatPixel 3 cDims ts ch r col (col.val - ci * 128) =
            words.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000) ∧
        (∀ cn ∈ nodes,
          CoreNodeSatisfied cEnvExt' cn ∧
          synthBase ≤ cn.outId ∧ cn.outId < nid1 ∧
          ∀ v ∈ cn.inIds, synthBase ≤ v ∧ v < nid1)
  | 0, ci, nid0, cEnvExt, _, _, _, hSum => by
    have hGe : cDims.w ≤ ci * 128 := by
      rw [show ci = ceilDiv cDims.w 128 by omega]; exact ceilDiv128_ge cDims.w
    exact ⟨cEnvExt, [], Nat.le_refl _, fun _ _ => rfl, trivial, (fun _ hm => by cases hm),
      (fun _ _ col hcol => by omega), (fun _ hm => by cases hm)⟩
  | rem + 1, ci, nid0, cEnvExt, hBaseLe, hAncLt, hAncEnv, hSum => by
    unfold buildWideConstChunks; dsimp only
    let w0 := ci * 128
    let cw := min 128 (cDims.w - w0)
    let chunkD : TensorDims := { cDims with w := cw }
    let subWords := extractConstWChunk cDims words w0 cw
    have hw0Lt : w0 < cDims.w := ceilDiv128_lt (by omega)
    have hcwPos : 0 < cw := by dsimp only [cw]; omega
    have hCh := buildMaterializeConstDagNodes_satisfies (synthBase := synthBase) (nid0 := nid0)
      (ancVid := ancVid) (cDims := chunkD) (words := subWords) (cEnvExt := cEnvExt)
      hBaseLe hAncLo hAncLt hAncEnv ⟨hPos.1, hPos.2.1, hcwPos⟩
      (extractConstWChunk_size cDims words w0 cw)
      (q15BiasRoundtripOk_extractConstWChunk hcwPos (by dsimp only [cw]; omega) hSz hQ15)
    rcases hCh with ⟨cEnv1, hNid1Ge, hCvLo, hCvLt, hAgree1, ⟨tCh, hChSh, hChEnv, hChData⟩, hChNodes⟩
    let chRes := buildMaterializeConstDagNodes ancVid chunkD subWords nid0
    have hAncEnv1 : ∃ tAnc, cEnv1 ancVid = some tAnc ∧ tAnc.shape = [1, 1, 1, 1] := by
      rcases hAncEnv with ⟨tAnc, h1, h2⟩; exact ⟨tAnc, (hAgree1 ancVid hAncLt).trans h1, h2⟩
    have hRest := buildWideConstChunks_satisfies hAncLo hPos hSz hQ15 rem (ci + 1) chRes.2.2 cEnv1
      (Nat.le_trans hBaseLe hNid1Ge) (Nat.lt_of_lt_of_le hAncLt hNid1Ge) hAncEnv1 (by omega)
    rcases hRest with ⟨cEnv2, tsRest, hNid2Ge, hAgree2, hCciRest, hIdsRest, hPixRest, hRestNodes⟩
    have hChLog : logicalToDims? tCh.shape = some chunkD :=
      hChSh.symm ▸ logicalToDims_of_4D (d := chunkD) ⟨hPos.1, hPos.2.1, hcwPos⟩
    refine ⟨cEnv2, ⟨chunkD, tensorValToTensorLogical chunkD tCh hChLog⟩ :: tsRest,
      Nat.le_trans hNid1Ge hNid2Ge,
      fun v hv => (hAgree2 v (Nat.lt_of_lt_of_le hv hNid1Ge)).trans (hAgree1 v hv),
      ⟨rfl, ⟨tCh, hChLog, (hAgree2 chRes.2.1 hCvLt).trans hChEnv, fun _ _ _ => rfl⟩, hCciRest⟩,
      fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact ⟨hCvLo, Nat.lt_of_lt_of_le hCvLt hNid2Ge⟩
        · exact hIdsRest v hv',
      fun ch r col hColGe => ?_,
      fun cn hcn => by
        rcases List.mem_append.mp hcn with h1 | h2
        · exact synthNodes_lift hNid2Ge hAgree2 hChNodes cn h1
        · exact hRestNodes cn h2⟩
    unfold evalHwConcatPixel
    simp only [show ((3 : Nat) = 2) = False by decide, ↓reduceIte]
    by_cases hlt : col.val - ci * 128 < cw
    · rw [dite_eq_left_of_eq_true (eq_true ⟨hlt, rfl, rfl⟩)]
      change tensorValToTensor chunkD tCh hChSh ch r ⟨col.val - ci * 128, hlt⟩ = _
      rw [hChData ch r ⟨col.val - ci * 128, hlt⟩, extractConstWChunk_getD,
        show w0 + (col.val - ci * 128) = col.val by dsimp only [w0]; omega]
    · rw [dite_eq_right_of_eq_false (eq_false fun h => hlt h.1)]
      have hCw128 : cw = 128 := by dsimp only [cw, w0] at hlt ⊢; omega
      rw [show col.val - ci * 128 - chunkD.w = col.val - (ci + 1) * 128 by
        change col.val - ci * 128 - cw = _; rw [hCw128, Nat.add_mul, Nat.one_mul]; omega]
      exact hPixRest ch r col (by rw [Nat.add_mul, Nat.one_mul]; omega)

/-- Pure soundness of `buildMaterializeConst4DDagNodes` for ANY positive width `cDims.w ≥ 1`
    (single chunk for `W ≤ 128`, or `ceilDiv W 128` chunks + W-axis `.hwConcat` for `W > 128`). -/
theorem buildMaterializeConst4DDagNodes_satisfies
    {synthBase nid0 : ValueId} {ancVid : ValueId}
    {cDims : TensorDims} {words : Array UInt16} {cEnvExt : Env UInt16}
    (hBaseLe : synthBase ≤ nid0)
    (hAncLo : synthBase ≤ ancVid) (hAncLt : ancVid < nid0)
    (hAncEnv : ∃ tAnc, cEnvExt ancVid = some tAnc ∧ tAnc.shape = [1, 1, 1, 1])
    (hPos : 0 < cDims.c ∧ 0 < cDims.h ∧ 0 < cDims.w)
    (hSz : words.size = cDims.c * (cDims.h * cDims.w))
    (hQ15 : q15BiasRoundtripOk words = true) :
    let (nodes, matVid, nid1) := buildMaterializeConst4DDagNodes ancVid cDims words nid0
    ∃ cEnvExt' : Env UInt16,
      nid0 ≤ nid1 ∧
      synthBase ≤ matVid ∧ matVid < nid1 ∧
      (∀ v < nid0, cEnvExt' v = cEnvExt v) ∧
      (∃ (tMat : TensorVal UInt16) (hsh : tMat.shape = [1, cDims.c, cDims.h, cDims.w]),
        cEnvExt' matVid = some tMat ∧
        ∀ (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cDims.w),
          tensorValToTensor cDims tMat hsh ch r col =
            words.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000) ∧
      (∀ cn ∈ nodes,
        CoreNodeSatisfied cEnvExt' cn ∧
        synthBase ≤ cn.outId ∧ cn.outId < nid1 ∧
        ∀ v ∈ cn.inIds, synthBase ≤ v ∧ v < nid1) := by
  unfold buildMaterializeConst4DDagNodes
  by_cases hLe : cDims.w ≤ 128
  · simp only [hLe, ↓reduceIte]
    exact buildMaterializeConstDagNodes_satisfies hBaseLe hAncLo hAncLt hAncEnv hPos hSz hQ15
  · simp only [hLe, ↓reduceIte]
    have hChunks := buildWideConstChunks_satisfies hAncLo hPos hSz hQ15
      (ceilDiv cDims.w 128) 0 nid0 cEnvExt hBaseLe hAncLt hAncEnv (by omega)
    rcases hChunks with ⟨cEnv1, ts, hNid1Ge, hAgree1, hCci, hIds, hPix, hChNodes⟩
    let res := buildWideConstChunks ancVid cDims words 0 (ceilDiv cDims.w 128) nid0
    let nid1 := res.2.2.2
    let tMat : TensorVal UInt16 := tensorToTensorVal cDims
      (fun ch r col => words.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000)
    have hTMatLog : logicalToDims? tMat.shape = some cDims := logicalToDims_of_4D hPos
    let cEnv2 := Env.set cEnv1 nid1 tMat
    have hAgree2 : ∀ v < nid1, cEnv2 v = cEnv1 v := fun v hv => envSet_ne _ (Nat.ne_of_lt hv) _
    refine ⟨cEnv2, Nat.le_trans hNid1Ge (Nat.le_succ _), Nat.le_trans hBaseLe hNid1Ge, Nat.lt_succ_self _,
      fun v hv => (hAgree2 v (Nat.lt_of_lt_of_le hv hNid1Ge)).trans (hAgree1 v hv),
      ⟨tMat, rfl, envSet_self .., fun ch r col => tensorToTensorVal_data_flatIdx4D cDims _ ch r col⟩,
      fun cn hcn => ?_⟩
    rcases List.mem_append.mp hcn with h1 | h2
    · exact synthNodes_lift (Nat.le_succ _) hAgree2 hChNodes cn h1
    · simp only [List.mem_singleton] at h2; subst h2
      refine ⟨⟨tMat, hTMatLog, ts, envSet_self ..,
          coreConcatInputs_of_agree hCci (fun v hv => hAgree2 v (hIds v hv).2),
          fun ch r col => ?_⟩,
        Nat.le_trans hBaseLe hNid1Ge, Nat.lt_succ_self _,
        fun v hv => ⟨(hIds v hv).1, Nat.lt_succ_of_lt (hIds v hv).2⟩⟩
      simp only [show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      rw [show tensorValToTensorLogical cDims tMat hTMatLog ch r col =
        words.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000 from
        tensorToTensorVal_data_flatIdx4D cDims _ ch r col]
      simpa using (hPix ch r col (by omega)).symm

-- ============================================================================
-- 5. Step Soundness for Constant-Operand `CoreOp.elemBinary` (`extractCoreConstBinary_step`)
-- ============================================================================

private theorem uniformFiniteF16_spec {words : Array UInt16} {scBits : UInt16}
    (h : uniformFiniteF16? words = some scBits) :
    f16IsFinite scBits = true ∧
    ∀ i < words.size, canonicalZeroF16 (words.getD i 0x0000) = scBits := by
  unfold uniformFiniteF16? at h
  split at h
  · dsimp only at h
    split at h
    · rename_i hcond
      cases h
      simp only [Bool.and_eq_true] at hcond
      refine ⟨hcond.1, fun i hi => ?_⟩
      have ha := Array.all_eq_true.mp hcond.2 i hi
      simp only [beq_iff_eq] at ha
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
      exact ha
    · cases h
  · cases h

private theorem bget_same_dims {d : TensorDims} (t : Tensor UInt16 d) (hb : BcastValid d d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    t.bget hb ch r col = t ch r col := by
  unfold Tensor.bget Machine.bcastIdx
  have h1 : ∀ (n : Nat) (i : Fin n), (if n == 1 then 0 else i.val) = i.val := fun n i => by
    split
    · rename_i h; have := beq_iff_eq.mp h; have := i.isLt; omega
    · rfl
  congr 1 <;> (apply Fin.ext; dsimp only; exact h1 _ _)

private theorem evalCoreBinaryVal_unpack
    {bop : ElemBinaryOp} {lhsVal rhsVal tyVal : TensorVal UInt16} {outTy : TensorType}
    {lhsDims rhsDims outDims : TensorDims}
    (hFp16 : outTy.dtype = .fp16)
    (hMaxLen : max lhsVal.shape.length rhsVal.shape.length = outTy.shape.toList.length)
    (hOutLog : logicalToDims? outTy.shape.toList = some outDims)
    (hAlignL : alignToLogical? lhsVal.shape outTy.shape.toList = some lhsDims)
    (hAlignR : alignToLogical? rhsVal.shape outTy.shape.toList = some rhsDims)
    (hLProd : shapeProd lhsVal.shape = lhsDims.c * (lhsDims.h * lhsDims.w))
    (hRProd : shapeProd rhsVal.shape = rhsDims.c * (rhsDims.h * rhsDims.w))
    (hOutBcast : outDims = bcastDims lhsDims rhsDims)
    (hBxL : BcastValid lhsDims outDims) (hBxR : BcastValid rhsDims outDims)
    (hTyLog : logicalToDims? tyVal.shape = some outDims)
    (hEval : evalCoreBinaryVal bop lhsVal rhsVal outTy = some [tyVal]) :
    (∀ peBin, coreBinaryToPeBinOp? bop = some peBin →
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensorLogical outDims tyVal hTyLog ch r col =
          peF16Binary (peBinOpToMachine peBin)
            ((tensorValToTensorAligned lhsDims lhsVal hLProd).bget hBxL ch r col)
            ((tensorValToTensorAligned rhsDims rhsVal hRProd).bget hBxR ch r col)) ∧
    (coreBinaryToPeBinOp? bop = none →
      ∃ invAct, extractNeActOp? (.lut .inverse) = some invAct ∧
        ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
          tensorValToTensorLogical outDims tyVal hTyLog ch r col =
            peF16Binary .mul
              ((tensorValToTensorAligned lhsDims lhsVal hLProd).bget hBxL ch r col)
              (invAct.eval ((tensorValToTensorAligned rhsDims rhsVal hRProd).bget hBxR ch r col))) := by
  unfold evalCoreBinaryVal at hEval
  simp only [show (outTy.dtype != .fp16) = false by rw [hFp16]; rfl,
    show (max lhsVal.shape.length rhsVal.shape.length != outTy.shape.toList.length) = false by rw [hMaxLen]; simp,
    Bool.false_eq_true, ↓reduceIte] at hEval
  split at hEval
  · cases hEval
  · rename_i outD' hOut'
    cases Option.some.inj (hOut'.symm.trans hOutLog)
    simp only [hAlignL, hAlignR] at hEval
    rw [dite_eq_left_of_eq_true (h := eq_true ⟨hLProd, hRProd, hOutBcast⟩),
      dite_eq_left_of_eq_true (h := eq_true ⟨hBxL, hBxR⟩)] at hEval
    constructor
    · intro peBin hbin ch r col
      simp only [hbin, Option.some.injEq, List.cons.injEq, and_true] at hEval
      subst hEval
      rw [tensorValToTensorLogical_tensorToTensorValLogical]
    · intro hnone
      simp only [hnone] at hEval
      cases hInv : extractNeActOp? (.lut .inverse) with
      | none => simp [hInv] at hEval
      | some invAct =>
        simp only [hInv, Option.some.injEq, List.cons.injEq, and_true] at hEval
        subst hEval
        exact ⟨invAct, rfl, fun ch r col => by rw [tensorValToTensorLogical_tensorToTensorValLogical]⟩

private def ancStepTuple (mat : CoreMatState) (nextSynthId : ValueId) :
    List DagAneNode × ValueId × Option ValueId × ValueId :=
  match mat.anchor? with
  | some av => ([], av, some av, nextSynthId)
  | none => ([DagAneNode.constAnchor mat.in0Id nextSynthId mat.in0Dims],
             nextSynthId, some nextSynthId, nextSynthId + 1)

private def matStepTuple (mat : CoreMatState) (cId : ValueId) (cDims : TensorDims)
    (cWords : Array UInt16) (nextSynthId : ValueId) :
    List DagAneNode × ValueId × CoreMatState × ValueId :=
  match lookupMatConst mat.matCache cId cDims with
  | some existingVid => ([], existingVid, mat, nextSynthId)
  | none =>
    let (ancNodes, ancVid, ancOpt, nid0) := ancStepTuple mat nextSynthId
    let (chunkNodes, mv, nidC) := buildMaterializeConst4DDagNodes ancVid cDims cWords nid0
    (ancNodes ++ chunkNodes, mv,
     { mat with anchor? := ancOpt, matCache := (cId, cDims, mv) :: mat.matCache }, nidC)

private theorem ensureAnchor_step
    {synthBase nextSynthId : ValueId} {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv}
    {cEnv cEnvExt : Env UInt16} {mat : CoreMatState}
    (hBaseLe : synthBase ≤ nextSynthId)
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    (htyped : CoreEnvTyped sEnv cEnv)
    (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v)
    (hMatValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat) :
    let (ancNodes, ancVid, ancOpt, nid0) := ancStepTuple mat nextSynthId
    ∃ cEnvAnc : Env UInt16,
      nextSynthId ≤ nid0 ∧
      synthBase ≤ ancVid ∧ ancVid < nid0 ∧
      (∀ v < nextSynthId, cEnvAnc v = cEnvExt v) ∧
      (∃ tAnc, cEnvAnc ancVid = some tAnc ∧ tAnc.shape = [1, 1, 1, 1]) ∧
      (∀ av, ancOpt = some av →
        synthBase ≤ av ∧ av < nid0 ∧
        ∃ tAnc, cEnvAnc av = some tAnc ∧ tAnc.shape = [1, 1, 1, 1]) ∧
      (∀ cn ∈ ancNodes,
        CoreNodeSatisfied cEnvAnc cn ∧
        synthBase ≤ cn.outId ∧ cn.outId < nid0 ∧
        ∀ v ∈ cn.inIds, v < nid0 ∧ (v < synthBase → (lookupLogicalShape sEnv v).isSome = true)) := by
  unfold ancStepTuple
  cases hAnc : mat.anchor? with
  | some av =>
    obtain ⟨hLo, hHi, tAnc, hEnv, hSh⟩ := hMatValid.2.1 av hAnc
    exact ⟨cEnvExt, Nat.le_refl _, hLo, hHi, fun _ _ => rfl,
      ⟨tAnc, hEnv, hSh⟩, fun _ h => by cases h; exact ⟨hLo, hHi, tAnc, hEnv, hSh⟩,
      fun _ hm => by cases hm⟩
  | none =>
    obtain ⟨in0Log, hIn0Sh⟩ := hMatValid.1
    obtain ⟨tIn0, hIn0Env, _, hIn0Log⟩ := htyped mat.in0Id in0Log mat.in0Dims hIn0Sh
    have hIn0Pos := logicalToDims_pos hIn0Log
    have hIn0Lt : mat.in0Id < synthBase := by
      obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hIn0Sh; rw [← hpid]; exact hShapeLt p hp
    let tAnc : TensorVal UInt16 := tensorToTensorVal { c := 1, h := 1, w := 1 }
      (fun _ _ _ => neNorm (tensorValToTensorLogical mat.in0Dims tIn0 hIn0Log
        ⟨0, hIn0Pos.1⟩ ⟨0, hIn0Pos.2.1⟩ ⟨0, hIn0Pos.2.2⟩))
    let envAnc := Env.set cEnvExt nextSynthId tAnc
    have hAgreeAnc : ∀ v < nextSynthId, envAnc v = cEnvExt v := fun v hv => envSet_ne _ (Nat.ne_of_lt hv) _
    refine ⟨envAnc, Nat.le_succ _, hBaseLe, Nat.lt_succ_self _, hAgreeAnc,
      ⟨tAnc, envSet_self .., rfl⟩,
      fun _ h => by cases h; exact ⟨hBaseLe, Nat.lt_succ_self _, tAnc, envSet_self .., rfl⟩,
      fun cn hcn => ?_⟩
    simp only [List.mem_singleton] at hcn; subst hcn
    refine ⟨⟨hIn0Pos.1, hIn0Pos.2.1, hIn0Pos.2.2, tIn0, tAnc, hIn0Log,
        logicalToDims_of_4D (d := { c := 1, h := 1, w := 1 }) ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one⟩,
        by rw [hAgreeAnc mat.in0Id (Nat.lt_of_lt_of_le hIn0Lt hBaseLe), hExtAgree mat.in0Id hIn0Lt]; exact hIn0Env,
        envSet_self .., fun ch r col => tensorToTensorVal_data_flatIdx4D { c := 1, h := 1, w := 1 } _ ch r col⟩,
      hBaseLe, Nat.lt_succ_self _, fun v hv => by
        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
        exact ⟨Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hIn0Lt hBaseLe), fun _ => by simp [hIn0Sh]⟩⟩

private theorem materializeConst_step
    {synthBase nextSynthId : ValueId} {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv}
    {cEnv cEnvExt : Env UInt16} {mat : CoreMatState}
    {cId : ValueId} {cDims : TensorDims} {cSh : List Nat} {cWords : Array UInt16}
    (hBaseLe : synthBase ≤ nextSynthId)
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    (htyped : CoreEnvTyped sEnv cEnv)
    (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v)
    (hCLu : lookupCoreConst constEnv cId = some (cSh, cWords))
    (hCPos : 0 < cDims.c ∧ 0 < cDims.h ∧ 0 < cDims.w)
    (hCWordsSz : cWords.size = cDims.c * (cDims.h * cDims.w))
    (hQ15 : q15BiasRoundtripOk cWords = true)
    (hMatValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat) :
    let (matNodes, matVid, mat1, nid1) := matStepTuple mat cId cDims cWords nextSynthId
    ∃ cEnvMat : Env UInt16,
      nextSynthId ≤ nid1 ∧
      synthBase ≤ matVid ∧ matVid < nid1 ∧
      (∀ v < nextSynthId, cEnvMat v = cEnvExt v) ∧
      CoreMatStateValid synthBase nid1 sEnv constEnv cEnvMat mat1 ∧
      (∃ (tMat : TensorVal UInt16) (hsh : logicalToDims? tMat.shape = some cDims),
        cEnvMat matVid = some tMat ∧
        ∀ (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cDims.w),
          tensorValToTensorLogical cDims tMat hsh ch r col =
            cWords.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000) ∧
      (∀ cn ∈ matNodes,
        CoreNodeSatisfied cEnvMat cn ∧
        synthBase ≤ cn.outId ∧ cn.outId < nid1 ∧
        ∀ v ∈ cn.inIds, v < nid1 ∧ (v < synthBase → (lookupLogicalShape sEnv v).isSome = true)) := by
  unfold matStepTuple
  cases hCacheLu : lookupMatConst mat.matCache cId cDims with
  | some existingVid =>
    obtain ⟨hLo, hHi, sh', ws', hCLu', _, tMat, hsh, hEnv, hData⟩ :=
      hMatValid.2.2 cId cDims existingVid hCacheLu
    rw [hCLu] at hCLu'; cases hCLu'
    exact ⟨cEnvExt, Nat.le_refl _, hLo, hHi, fun _ _ => rfl, hMatValid,
      ⟨tMat, hsh, hEnv, hData⟩, fun _ hm => by cases hm⟩
  | none =>
    obtain ⟨cEnvAnc, hNid0Ge, hAncLo, hAncLt, hAncAgree, hAncEnv, hAncOptV, hAncNodes⟩ :=
      ensureAnchor_step hBaseLe hShapeLt htyped hExtAgree hMatValid
    let ancTuple := ancStepTuple mat nextSynthId
    obtain ⟨cEnvMat, hNidCGe, hMvLo, hMvLt, hChunkAgree, ⟨tMv, hMvSh, hMvEnv, hMvData⟩, hChunkNodes⟩ :=
      buildMaterializeConst4DDagNodes_satisfies (synthBase := synthBase) (nid0 := ancTuple.2.2.2)
        (ancVid := ancTuple.2.1) (cDims := cDims) (words := cWords) (cEnvExt := cEnvAnc)
        (Nat.le_trans hBaseLe hNid0Ge) hAncLo hAncLt hAncEnv hCPos hCWordsSz hQ15
    have hMvLog : logicalToDims? tMv.shape = some cDims := hMvSh.symm ▸ logicalToDims_of_4D hCPos
    have hMatAgree : ∀ v < nextSynthId, cEnvMat v = cEnvExt v := fun v hv =>
      (hChunkAgree v (Nat.lt_of_lt_of_le hv hNid0Ge)).trans (hAncAgree v hv)
    let chunkRes := buildMaterializeConst4DDagNodes ancTuple.2.1 cDims cWords ancTuple.2.2.2
    have hMatValid1 : CoreMatStateValid synthBase chunkRes.2.2 sEnv constEnv cEnvMat
        { mat with anchor? := ancTuple.2.2.1, matCache := (cId, cDims, chunkRes.2.1) :: mat.matCache } := by
      refine ⟨hMatValid.1, fun av hav => ?_, fun cId' cDims' matVid' hlu => ?_⟩
      · obtain ⟨hLo, hHi, tA, hE, hS⟩ := hAncOptV av hav
        exact ⟨hLo, Nat.lt_of_lt_of_le hHi hNidCGe, tA, (hChunkAgree av hHi).trans hE, hS⟩
      · unfold lookupMatConst at hlu
        by_cases hHit : (cId == cId' && cDims == cDims') = true
        · simp only [hHit, ↓reduceIte, Option.some.injEq] at hlu
          simp only [Bool.and_eq_true] at hHit
          cases beq_iff_eq.mp hHit.1; cases tensorDims_eq_of_beq hHit.2; subst hlu
          exact ⟨hMvLo, hMvLt, cSh, cWords, hCLu, hCWordsSz, tMv, hMvLog, hMvEnv, hMvData⟩
        · simp only [hHit, Bool.false_eq_true, ↓reduceIte] at hlu
          obtain ⟨hLo, hHi, sh', ws', hCLu', hSz', tM', hsh', hEM', hDM'⟩ :=
            hMatValid.2.2 cId' cDims' matVid' hlu
          exact ⟨hLo, Nat.lt_of_lt_of_le hHi (Nat.le_trans hNid0Ge hNidCGe), sh', ws',
            hCLu', hSz', tM', hsh', (hMatAgree matVid' hHi).trans hEM', hDM'⟩
    refine ⟨cEnvMat, Nat.le_trans hNid0Ge hNidCGe, hMvLo, hMvLt, hMatAgree, hMatValid1,
      ⟨tMv, hMvLog, hMvEnv, hMvData⟩, fun cn hcn => ?_⟩
    rcases List.mem_append.mp hcn with hA | hC
    · obtain ⟨hSatA, hOutLoA, hOutLtA, hInA⟩ := hAncNodes cn hA
      exact ⟨coreNodeSatisfied_of_agree hSatA (hChunkAgree cn.outId hOutLtA)
          (fun v hv => hChunkAgree v (hInA v hv).1),
        hOutLoA, Nat.lt_of_lt_of_le hOutLtA hNidCGe,
        fun v hv => ⟨Nat.lt_of_lt_of_le (hInA v hv).1 hNidCGe, (hInA v hv).2⟩⟩
    · obtain ⟨hSatC, hOutLoC, hOutLtC, hInC⟩ := hChunkNodes cn hC
      exact ⟨hSatC, hOutLoC, hOutLtC, fun v hv =>
        ⟨(hInC v hv).2, fun hlt => absurd hlt (Nat.not_lt_of_ge (hInC v hv).1)⟩⟩

private theorem envSet_agree_base {synthBase outId : ValueId} {cEnv baseEnv : Env UInt16}
    {tyVal : TensorVal UInt16}
    (hAgree : ∀ v < synthBase, baseEnv v = cEnv v) :
    ∀ v < synthBase, Env.set baseEnv outId tyVal v = Env.set cEnv outId tyVal v := fun v hv => by
  unfold Env.set; by_cases heq : v == outId <;> simp [heq, hAgree v hv]

private theorem envSet_synth_agree_base {synthBase nid outId : ValueId} {cEnv baseEnv : Env UInt16}
    {tSynth tyVal : TensorVal UInt16}
    (hNidGe : synthBase ≤ nid) (hAgree : ∀ v < synthBase, baseEnv v = cEnv v) :
    ∀ v < synthBase, Env.set (Env.set baseEnv nid tSynth) outId tyVal v = Env.set cEnv outId tyVal v :=
  fun v hv => by
    unfold Env.set
    by_cases heq : v == outId
    · simp [heq]
    · simp [heq, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hNidGe)), hAgree v hv]

private theorem envSet_synth_pres {synthBase nid outId : ValueId} {baseEnv : Env UInt16}
    {tSynth tyVal : TensorVal UInt16} (hOutLt : outId < synthBase) :
    (∀ v, synthBase ≤ v → v < nid → Env.set (Env.set baseEnv nid tSynth) outId tyVal v = baseEnv v) ∧
    (synthBase ≤ nid → Env.set (Env.set baseEnv nid tSynth) outId tyVal nid = some tSynth) :=
  ⟨fun v hlo hhi => by rw [envSet_ne _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo)), envSet_ne _ (Nat.ne_of_lt hhi)],
   fun hge => by rw [envSet_ne _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hge)), envSet_self]⟩

private theorem ite_none_eq_some {α : Type} {c : Bool} {e : Option α} {x : α}
    (h : (if c = true then none else e) = some x) : c = false ∧ e = some x := by
  cases c
  · exact ⟨rfl, h⟩
  · cases h

private theorem ite_some_eq_some {α : Type} {c : Bool} {e : Option α} {x : α}
    (h : (if c = true then e else none) = some x) : c = true ∧ e = some x := by
  cases c
  · cases h
  · exact ⟨rfl, h⟩

private theorem matNodes_lift_final
    {synthBase nid1 nidF : ValueId} {sEnv sEnv' : CoreShapeEnv}
    {cEnvMat envF : Env UInt16} {matNodes : List DagAneNode}
    (hNidLe : nid1 ≤ nidF)
    (hPresShape : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
      lookupLogicalShape sEnv' v = some (logSh, d))
    (hPresSyn : ∀ v, synthBase ≤ v → v < nid1 → envF v = cEnvMat v)
    (hPresIn : ∀ v, v < synthBase → (lookupLogicalShape sEnv v).isSome = true → envF v = cEnvMat v)
    (hMatNodes : ∀ cn ∈ matNodes,
      CoreNodeSatisfied cEnvMat cn ∧ synthBase ≤ cn.outId ∧ cn.outId < nid1 ∧
      ∀ v ∈ cn.inIds, v < nid1 ∧ (v < synthBase → (lookupLogicalShape sEnv v).isSome = true)) :
    ∀ cn ∈ matNodes,
      CoreNodeSatisfied envF cn ∧ cn.outId < nidF ∧
      (cn.outId < synthBase → (lookupLogicalShape sEnv' cn.outId).isSome = true) ∧
      ∀ v ∈ cn.inIds, v < nidF ∧ (v < synthBase → (lookupLogicalShape sEnv' v).isSome = true) :=
  fun cn hcn => by
    obtain ⟨hSatM, hOutLoM, hOutLtM, hInM⟩ := hMatNodes cn hcn
    have hInAgree : ∀ v ∈ cn.inIds, envF v = cEnvMat v := fun v hv => by
      by_cases hlt : v < synthBase
      · exact hPresIn v hlt ((hInM v hv).2 hlt)
      · exact hPresSyn v (Nat.le_of_not_lt hlt) (hInM v hv).1
    exact ⟨coreNodeSatisfied_of_agree hSatM (hPresSyn cn.outId hOutLoM hOutLtM) hInAgree,
      Nat.lt_of_lt_of_le hOutLtM hNidLe,
      fun hlt => absurd hlt (Nat.not_lt_of_ge hOutLoM),
      fun v hv => ⟨Nat.lt_of_lt_of_le (hInM v hv).1 hNidLe, fun hlt => by
        have hs := (hInM v hv).2 hlt
        cases hlv : lookupLogicalShape sEnv v with
        | none => simp [hlv] at hs
        | some entry => rw [hPresShape v entry.1 entry.2 hlv]; rfl⟩⟩

theorem extractCoreConstBinary_step
    {synthBase nextSynthId nextSynthId' : ValueId}
    {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv}
    {mat mat' : CoreMatState}
    {bop : ElemBinaryOp} {outId xId cId : ValueId}
    {outLog xLog rxLog : List Nat} {outDims xDims : TensorDims}
    {cSh : List Nat} {cWords : Array UInt16}
    {constOnLeft : Bool} {outTy : TensorType}
    {cNodes1 : List DagAneNode}
    {cEnv cEnvExt : Env UInt16}
    {rxVal txVal tcVal tyVal : TensorVal UInt16}
    (hBaseLe : synthBase ≤ nextSynthId)
    (hOutLt : outId < synthBase)
    (hFreshS : lookupLogicalShape sEnv outId = none)
    (hXSh : lookupLogicalShape sEnv xId = some (rxLog, xDims))
    (hCLu : lookupCoreConst constEnv cId = some (cSh, cWords))
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    (_hall : ∀ p ∈ sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w)
    (htyped : CoreEnvTyped sEnv cEnv)
    (_hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hOutEq : outTy.shape.toList = outLog)
    (hOutLog : logicalToDims? outTy.shape.toList = some outDims)
    (hFp16 : outTy.dtype = .fp16)
    (hRxEnv : cEnv xId = some rxVal)
    (hRxLog : logicalToDims? rxVal.shape = some xDims)
    (hTxSh : txVal.shape = xLog)
    (hTxLog : logicalToDims? txVal.shape = some xDims)
    (hXPix : ∀ ch r col, tensorValToTensorLogical xDims rxVal hRxLog ch r col =
      tensorValToTensorLogical xDims txVal hTxLog ch r col)
    (_hTcEnv : cEnv cId = some tcVal) (hTcSh : tcVal.shape = cSh)
    (hTcData : ∀ idx : Fin (shapeProd tcVal.shape), tcVal.data idx = cWords.getD idx.val 0x0000)
    (hTyLog : logicalToDims? tyVal.shape = some outDims)
    (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v)
    (hPresS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v)
    (hPresShape : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
      lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d))
    (hMatValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat)
    (hExt : extractCoreConstBinary? bop outId outLog outDims xId xLog xDims cId cSh cWords constOnLeft mat nextSynthId =
      some (cNodes1, mat', nextSynthId'))
    (hEval : evalCoreBinaryVal bop (if constOnLeft then tcVal else txVal)
      (if constOnLeft then txVal else tcVal) outTy = some [tyVal]) :
    ∃ cEnvExt' : Env UInt16,
      nextSynthId ≤ nextSynthId' ∧
      (∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v) ∧
      (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
      CoreMatStateValid synthBase nextSynthId' ((outId, outLog, outDims) :: sEnv) constEnv cEnvExt' mat' ∧
      (∀ cn ∈ cNodes1,
        CoreNodeSatisfied cEnvExt' cn ∧
        cn.outId < nextSynthId' ∧
        (cn.outId < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) cn.outId).isSome = true) ∧
        (∀ v ∈ cn.inIds, v < nextSynthId' ∧
          (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true))) := by
  have hXLt : xId < synthBase := by
    obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hXSh; rw [← hpid]; exact hShapeLt p hp
  have hXPos := logicalToDims_pos hTxLog
  unfold extractCoreConstBinary? at hExt
  obtain ⟨hMaxBad, hExt1⟩ := ite_none_eq_some hExt
  have hMaxLen : max xLog.length cSh.length = outLog.length :=
    Classical.byContradiction fun hne => by simp [bne_iff_ne.mpr hne] at hMaxBad
  obtain ⟨_, hExt2⟩ := ite_none_eq_some hExt1
  cases hAlignX : alignToLogical? xLog outLog with
  | none => simp only [hAlignX] at hExt2; cases hExt2
  | some xAlDims =>
  cases hAlignC : alignToLogical? cSh outLog with
  | none => simp only [hAlignX, hAlignC] at hExt2; cases hExt2
  | some cDims =>
  simp only [hAlignX, hAlignC] at hExt2
  obtain ⟨hAlNe, hExt3⟩ := ite_none_eq_some hExt2
  have hAlEq : xAlDims = xDims := tensorDims_eq_of_not_bne_c2a (by simp [hAlNe])
  subst xAlDims
  have hCPos := alignToLogical_pos hAlignC
  have hCProd : shapeProd tcVal.shape = cDims.c * (cDims.h * cDims.w) :=
    hTcSh ▸ shapeProd_of_alignToLogical hAlignC
  have hXProd : shapeProd txVal.shape = xDims.c * (xDims.h * xDims.w) :=
    shapeProd_of_logicalToDims hTxLog
  let lhsVal := if constOnLeft then tcVal else txVal
  let rhsVal := if constOnLeft then txVal else tcVal
  let lhsDims := if constOnLeft then cDims else xDims
  let rhsDims := if constOnLeft then xDims else cDims
  obtain ⟨hBad, hExt⟩ := ite_none_eq_some hExt3
  clear hExt1 hExt2 hExt3
  have hBad' := Bool.or_eq_false_iff.mp hBad
  have hCWordsSz : cWords.size = cDims.c * (cDims.h * cDims.w) :=
    Classical.byContradiction fun hne => by simp [bne_iff_ne.mpr hne] at hBad'
  have hBc : bcastCompatible lhsDims rhsDims outDims = true := by
    have h2 : (!bcastCompatible lhsDims rhsDims outDims) = false := hBad'.2
    cases hb : bcastCompatible lhsDims rhsDims outDims
    · rw [hb] at h2; cases h2
    · rfl
  have hLhsPos : 0 < lhsDims.c ∧ 0 < lhsDims.h ∧ 0 < lhsDims.w := by cases constOnLeft <;> assumption
  have hRhsPos : 0 < rhsDims.c ∧ 0 < rhsDims.h ∧ 0 < rhsDims.w := by cases constOnLeft <;> assumption
  have ⟨hOutBcast, hBxL, hBxR⟩ := bcastCompatible_props hLhsPos hRhsPos hBc
  have hMaxLR : max lhsVal.shape.length rhsVal.shape.length = outTy.shape.toList.length := by
    cases constOnLeft
    · rw [show lhsVal = txVal from rfl, show rhsVal = tcVal from rfl, hTxSh, hTcSh, hOutEq, hMaxLen]
    · rw [show lhsVal = tcVal from rfl, show rhsVal = txVal from rfl, hTxSh, hTcSh, hOutEq, Nat.max_comm, hMaxLen]
  have hAlignL : alignToLogical? lhsVal.shape outTy.shape.toList = some lhsDims := by
    cases constOnLeft
    · rw [show lhsVal = txVal from rfl, hTxSh, hOutEq]; exact hAlignX
    · rw [show lhsVal = tcVal from rfl, hTcSh, hOutEq]; exact hAlignC
  have hAlignR : alignToLogical? rhsVal.shape outTy.shape.toList = some rhsDims := by
    cases constOnLeft
    · rw [show rhsVal = tcVal from rfl, hTcSh, hOutEq]; exact hAlignC
    · rw [show rhsVal = txVal from rfl, hTxSh, hOutEq]; exact hAlignX
  have hLProd : shapeProd lhsVal.shape = lhsDims.c * (lhsDims.h * lhsDims.w) := by cases constOnLeft <;> assumption
  have hRProd : shapeProd rhsVal.shape = rhsDims.c * (rhsDims.h * rhsDims.w) := by cases constOnLeft <;> assumption
  have hEvalUnpack := evalCoreBinaryVal_unpack hFp16 hMaxLR hOutLog hAlignL hAlignR
    hLProd hRProd hOutBcast hBxL hBxR hTyLog hEval
  have hAlignedXEq : tensorValToTensorAligned xDims txVal hXProd =
      tensorValToTensorLogical xDims rxVal hRxLog := by
    funext ch r col; exact (hXPix ch r col).symm
  have hAlignedCEq : ∀ (ch : Fin cDims.c) (r : Fin cDims.h) (col : Fin cDims.w),
      tensorValToTensorAligned cDims tcVal hCProd ch r col =
        cWords.getD (flatIdx4D cDims ch.val r.val col.val) 0x0000 := fun _ _ _ => hTcData _
  have hOutLookup : (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) outId).isSome = true := by
    simp only [lookupLogicalShape, beq_self_eq_true, ↓reduceIte, Option.isSome_some]
  cases hUnif : (if outDims == xDims && (bop == .add || bop == .sub || bop == .mul || bop == .div) then
      uniformFiniteF16? cWords else none) with
  | some scBits =>
    simp only [hUnif] at hExt
    have hCondUnif : (outDims == xDims && (bop == .add || bop == .sub || bop == .mul || bop == .div)) = true ∧
        uniformFiniteF16? cWords = some scBits := by
      split at hUnif
      · exact ⟨‹_›, hUnif⟩
      · cases hUnif
    have hDimEq : outDims = xDims := tensorDims_eq_of_beq (Bool.and_eq_true _ _ |>.mp hCondUnif.1).1
    have ⟨hScFin, hAllSc⟩ := uniformFiniteF16_spec hCondUnif.2
    have hCValCanon : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w)
        (hbc : BcastValid cDims outDims),
        canonicalZeroF16 ((tensorValToTensorAligned cDims tcVal hCProd).bget hbc ch r col) = scBits := by
      intro ch r col hbc
      unfold Tensor.bget; rw [hAlignedCEq]
      exact hAllSc _ (Nat.lt_of_lt_of_eq (flatIdx4D_lt cDims _ _ _) (by rw [shapeProd_dimsToShape4D]; omega))
    have hLRVals : ∀ ch r col,
        (constOnLeft = false →
          (tensorValToTensorAligned lhsDims lhsVal hLProd).bget hBxL ch r col =
            tensorValToTensorLogical outDims rxVal (hDimEq ▸ hRxLog) ch r col ∧
          canonicalZeroF16 ((tensorValToTensorAligned rhsDims rhsVal hRProd).bget hBxR ch r col) = scBits) ∧
        (constOnLeft = true →
          canonicalZeroF16 ((tensorValToTensorAligned lhsDims lhsVal hLProd).bget hBxL ch r col) = scBits ∧
          (tensorValToTensorAligned rhsDims rhsVal hRProd).bget hBxR ch r col =
            tensorValToTensorLogical outDims rxVal (hDimEq ▸ hRxLog) ch r col) := by
      intro ch r col
      cases constOnLeft
      · refine ⟨fun _ => ⟨?_, ?_⟩, fun h => by cases h⟩
        · subst hDimEq
          change (tensorValToTensorAligned outDims txVal hXProd).bget hBxL ch r col = _
          rw [hAlignedXEq, bget_same_dims]
        · exact hCValCanon ch r col hBxR
      · refine ⟨(fun h => by cases h), fun _ => ⟨?_, ?_⟩⟩
        · exact hCValCanon ch r col hBxL
        · subst hDimEq
          change (tensorValToTensorAligned outDims txVal hXProd).bget hBxR ch r col = _
          rw [hAlignedXEq, bget_same_dims]
    have finishChain1 : ∀ (dagOp : DagNodeOp),
        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
          tensorValToTensorLogical outDims tyVal hTyLog ch r col =
            evalDagUnaryOp dagOp (tensorValToTensorLogical outDims rxVal (hDimEq ▸ hRxLog) ch r col)) →
        ∃ cEnvExt' : Env UInt16,
          nextSynthId ≤ nextSynthId ∧
          (∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v) ∧
          (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
          CoreMatStateValid synthBase nextSynthId ((outId, outLog, outDims) :: sEnv) constEnv cEnvExt' mat ∧
          (∀ cn ∈ [DagAneNode.unary xId outId outDims dagOp],
            CoreNodeSatisfied cEnvExt' cn ∧ cn.outId < nextSynthId ∧
            (cn.outId < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) cn.outId).isSome = true) ∧
            (∀ v ∈ cn.inIds, v < nextSynthId ∧
              (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true))) := by
      intro dagOp hEq
      let env1 := Env.set cEnvExt outId tyVal
      have hAgree1 := envSet_agree_base (outId := outId) (tyVal := tyVal) hExtAgree
      have hPresSyn1 : ∀ v, synthBase ≤ v → v < nextSynthId → env1 v = cEnvExt v :=
        fun v hlo _ => envSet_ne _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo)) _
      refine ⟨env1, Nat.le_refl _, hAgree1, hPresSyn1,
        coreMatStateValid_mono (Nat.le_refl _) hPresShape (fun _ _ _ h => h) hPresSyn1 hMatValid,
        fun cn hcn => ?_⟩
      simp only [List.mem_singleton] at hcn; subst hcn
      refine ⟨⟨rxVal, tyVal, hDimEq ▸ hRxLog, hTyLog,
          (hAgree1 xId hXLt).trans ((hPresS xId rxLog xDims hXSh).trans hRxEnv),
          envSet_self .., hEq⟩,
        Nat.lt_of_lt_of_le hOutLt hBaseLe, fun _ => hOutLookup,
        fun v hv => by
          simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
          exact ⟨Nat.lt_of_lt_of_le hXLt hBaseLe, fun _ => by rw [hPresShape xId rxLog xDims hXSh]; rfl⟩⟩
    cases bop with
    | add =>
      dsimp only at hExt
      obtain ⟨hRtB, hExt⟩ := ite_some_eq_some hExt
      simp only [Option.some.injEq, Prod.mk.injEq] at hExt; rcases hExt with ⟨rfl, rfl, rfl⟩
      refine finishChain1 (.peChain none (some scBits) none) fun ch r col => ?_
      rw [hEvalUnpack.1 .add rfl ch r col, peF16Chain_scalarAdd_eq hScFin (beq_iff_eq.mp hRtB)]
      dsimp only [peBinOpToMachine]
      cases hcol : constOnLeft
      · obtain ⟨hx, hc⟩ := (hLRVals ch r col).1 hcol; rw [hx, ← hc, peF16Binary_add_canonicalZero_right]
      · obtain ⟨hc, hx⟩ := (hLRVals ch r col).2 hcol; rw [hx, ← hc, peF16Binary_add_canonicalZero_right, peF16Binary_add_comm]
    | mul =>
      dsimp only at hExt
      obtain ⟨hRtB, hExt⟩ := ite_some_eq_some hExt
      simp only [Option.some.injEq, Prod.mk.injEq] at hExt; rcases hExt with ⟨rfl, rfl, rfl⟩
      refine finishChain1 (.peChain none none (some scBits)) fun ch r col => ?_
      rw [hEvalUnpack.1 .mul rfl ch r col, peF16Chain_scalarMul_eq hScFin (beq_iff_eq.mp hRtB)]
      dsimp only [peBinOpToMachine]
      cases hcol : constOnLeft
      · obtain ⟨hx, hc⟩ := (hLRVals ch r col).1 hcol; rw [hx, ← hc, peF16Binary_mul_canonicalZero_right]
      · obtain ⟨hc, hx⟩ := (hLRVals ch r col).2 hcol; rw [hx, ← hc, peF16Binary_mul_canonicalZero_right, peF16Binary_mul_comm]
    | sub =>
      dsimp only at hExt
      cases hcol : constOnLeft with
      | true =>
        simp only [hcol, ↓reduceIte] at hExt
        obtain ⟨hRtB, hExt⟩ := ite_some_eq_some hExt
        simp only [Option.some.injEq, Prod.mk.injEq] at hExt; rcases hExt with ⟨rfl, rfl, rfl⟩
        refine finishChain1 (.peChain (some f16NegOne) (some scBits) none) fun ch r col => ?_
        rw [hEvalUnpack.1 .sub rfl ch r col, peF16Chain_scalarRSub_eq hScFin (beq_iff_eq.mp hRtB)]
        dsimp only [peBinOpToMachine]
        obtain ⟨hc, hx⟩ := (hLRVals ch r col).2 hcol; rw [hx, ← hc, peF16Binary_sub_canonicalZero_left]
      | false =>
        simp only [hcol, Bool.false_eq_true, ↓reduceIte] at hExt
        obtain ⟨hCondN, hExt⟩ := ite_some_eq_some hExt
        simp only [Option.some.injEq, Prod.mk.injEq] at hExt; rcases hExt with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hCondN
        refine finishChain1 (.peChain none (some (negF16CanonicalZero scBits)) none) fun ch r col => ?_
        rw [hEvalUnpack.1 .sub rfl ch r col, peF16Chain_scalarSub_eq hCondN.1 hCondN.2]
        dsimp only [peBinOpToMachine]
        obtain ⟨hx, hc⟩ := (hLRVals ch r col).1 hcol; rw [hx, ← hc, peF16Binary_sub_canonicalZero_right]
    | div =>
      dsimp only at hExt
      cases hInv : extractNeActOp? (.lut .inverse) with
      | none => simp only [hInv] at hExt; cases hExt
      | some invAct =>
      simp only [hInv] at hExt
      obtain ⟨invAct', hInv', hEvDiv⟩ := hEvalUnpack.2 rfl
      rw [hInv] at hInv'; cases hInv'
      cases hcol : constOnLeft with
      | false =>
        simp only [hcol, Bool.not_false, ↓reduceIte] at hExt
        obtain ⟨hDivCond, hExt⟩ := ite_some_eq_some hExt
        simp only [Option.some.injEq, Prod.mk.injEq] at hExt; rcases hExt with ⟨rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hDivCond
        rcases hDivCond with ⟨⟨hScNZ, hInvFin⟩, hInvRt⟩
        refine finishChain1 (.peChain none none (some (invAct.eval scBits))) fun ch r col => ?_
        rw [hEvDiv ch r col, peF16Chain_scalarMul_eq hInvFin hInvRt]
        obtain ⟨hx, hc⟩ := (hLRVals ch r col).1 hcol
        have hCEq : (tensorValToTensorAligned rhsDims rhsVal hRProd).bget hBxR ch r col = scBits := by
          unfold canonicalZeroF16 at hc
          split at hc
          · subst hc; exact absurd rfl hScNZ
          · exact hc
        rw [hx, hCEq]
      | true =>
        simp only [hcol, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hExt
        obtain ⟨hRtB, hExt⟩ := ite_some_eq_some hExt
        simp only [Option.some.injEq, Prod.mk.injEq] at hExt; rcases hExt with ⟨rfl, rfl, rfl⟩
        have hRt : f32ToF16 (f16ToF32Bits scBits) = scBits := beq_iff_eq.mp hRtB
        let tInv : TensorVal UInt16 := tensorToTensorVal outDims
          (fun ch r col => invAct.eval (tensorValToTensorLogical outDims rxVal (hDimEq ▸ hRxLog) ch r col))
        have hTInvLog : logicalToDims? tInv.shape = some outDims := logicalToDims_of_4D _hOutPos
        let env1 := Env.set (Env.set cEnvExt nextSynthId tInv) outId tyVal
        have hAgree1 := envSet_synth_agree_base (outId := outId) (tSynth := tInv) (tyVal := tyVal) hBaseLe hExtAgree
        have ⟨hPresSyn1, hInvEnv1'⟩ := envSet_synth_pres (nid := nextSynthId) (baseEnv := cEnvExt) (tSynth := tInv) (tyVal := tyVal) hOutLt
        have hInvEnv1 : env1 nextSynthId = some tInv := hInvEnv1' hBaseLe
        refine ⟨env1, Nat.le_succ _, hAgree1, hPresSyn1,
          coreMatStateValid_mono (Nat.le_succ _) hPresShape (fun _ _ _ h => h) hPresSyn1 hMatValid,
          fun cn hcn => ?_⟩
        rcases List.mem_cons.mp hcn with rfl | hcn2
        · refine ⟨⟨rxVal, tInv, hDimEq ▸ hRxLog, hTInvLog,
              (hAgree1 xId hXLt).trans ((hPresS xId rxLog xDims hXSh).trans hRxEnv),
              hInvEnv1, fun ch r col => tensorToTensorVal_data_flatIdx4D outDims _ ch r col⟩,
            Nat.lt_succ_self _, fun hlt => absurd hlt (Nat.not_lt_of_ge hBaseLe),
            fun v hv => by
              simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
              exact ⟨Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hXLt hBaseLe),
                fun _ => by rw [hPresShape xId rxLog xDims hXSh]; rfl⟩⟩
        · simp only [List.mem_singleton] at hcn2; subst hcn2
          refine ⟨⟨tInv, tyVal, hTInvLog, hTyLog, hInvEnv1, envSet_self .., fun ch r col => ?_⟩,
            Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hOutLt hBaseLe), fun _ => hOutLookup,
            fun v hv => by
              simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
              exact ⟨Nat.lt_succ_self _, fun hlt => absurd hlt (Nat.not_lt_of_ge hBaseLe)⟩⟩
          rw [hEvDiv ch r col, peF16Chain_scalarMul_eq hScFin hRt,
            show tensorValToTensorLogical outDims tInv hTInvLog ch r col =
              invAct.eval (tensorValToTensorLogical outDims rxVal (hDimEq ▸ hRxLog) ch r col) from
              tensorToTensorVal_data_flatIdx4D outDims _ ch r col]
          obtain ⟨hc, hx⟩ := (hLRVals ch r col).2 hcol
          rw [hx, ← hc, peF16Binary_mul_canonicalZero_right, peF16Binary_mul_comm]
    | max | min => cases hExt
  | none =>
    simp only [hUnif] at hExt
    obtain ⟨hMatBad, hExt⟩ := ite_none_eq_some hExt
    have hQ15 : q15BiasRoundtripOk cWords = true := by
      cases hq : q15BiasRoundtripOk cWords
      · rw [hq] at hMatBad; cases hMatBad
      · rfl
    obtain ⟨cEnvMat, hNid1Ge, hMvLo, hMvLt, hMatAgree, hMatValid1,
      ⟨tMat, hMatLog, hMatEnv, hMatData⟩, hMatNodes⟩ :=
      materializeConst_step hBaseLe hShapeLt htyped hExtAgree hCLu hCPos hCWordsSz hQ15 hMatValid
    let matTuple := matStepTuple mat cId cDims cWords nextSynthId
    let matVid := matTuple.2.1
    let nid1 := matTuple.2.2.2
    let lr := if constOnLeft then (matVid, xId) else (xId, matVid)
    let lhsId := lr.1
    let rhsId := lr.2
    let lhsTv := if constOnLeft then tMat else rxVal
    let rhsTv := if constOnLeft then rxVal else tMat
    have hNid1GeBase : synthBase ≤ nid1 := Nat.le_trans hBaseLe hNid1Ge
    have hMatAgreeBase : ∀ v < synthBase, cEnvMat v = cEnv v := fun v hv =>
      (hMatAgree v (Nat.lt_of_lt_of_le hv hBaseLe)).trans (hExtAgree v hv)
    have hMatTensorEq : tensorValToTensorLogical cDims tMat hMatLog =
        tensorValToTensorAligned cDims tcVal hCProd := by
      funext ch r col; rw [hMatData, hAlignedCEq]
    have hNotOutId : ∀ v, (lookupLogicalShape sEnv v).isSome = true → v ≠ outId := by
      intro v hSome hEq; subst hEq; simp only [hFreshS, Option.isSome_none, Bool.false_eq_true] at hSome
    have hLhsLog : logicalToDims? lhsTv.shape = some lhsDims := by cases constOnLeft <;> assumption
    have hRhsLog : logicalToDims? rhsTv.shape = some rhsDims := by cases constOnLeft <;> assumption
    have hLhsEq : tensorValToTensorLogical lhsDims lhsTv hLhsLog =
        tensorValToTensorAligned lhsDims lhsVal hLProd := by
      cases constOnLeft; · exact hAlignedXEq.symm
      exact hMatTensorEq
    have hRhsEq : tensorValToTensorLogical rhsDims rhsTv hRhsLog =
        tensorValToTensorAligned rhsDims rhsVal hRProd := by
      cases constOnLeft; · exact hMatTensorEq
      exact hAlignedXEq.symm
    let inBnd (v : ValueId) : Prop :=
      v < nid1 ∧ (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true)
    have hXBnd : inBnd xId := ⟨Nat.lt_of_lt_of_le hXLt hNid1GeBase, fun _ => by rw [hPresShape xId rxLog xDims hXSh]; rfl⟩
    have hMvBnd : inBnd matVid := ⟨hMvLt, fun hlt => absurd hlt (Nat.not_lt_of_ge hMvLo)⟩
    have hLhsBnd : inBnd lhsId := by
      cases constOnLeft
      · exact hXBnd
      · exact hMvBnd
    have hRhsBnd : inBnd rhsId := by
      cases constOnLeft
      · exact hMvBnd
      · exact hXBnd
    cases hBin : coreBinaryToPeBinOp? bop with
    | some peBin =>
      simp only [hBin, Option.some.injEq, Prod.mk.injEq] at hExt; rcases hExt with ⟨rfl, rfl, rfl⟩
      let envF := Env.set cEnvMat outId tyVal
      have hAgreeF := envSet_agree_base (outId := outId) (tyVal := tyVal) hMatAgreeBase
      have hPresSynF : ∀ v, synthBase ≤ v → v < nid1 → envF v = cEnvMat v :=
        fun v hlo _ => envSet_ne _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo)) _
      have hXEnvF : envF xId = some rxVal :=
        (hAgreeF xId hXLt).trans ((hPresS xId rxLog xDims hXSh).trans hRxEnv)
      have hMatEnvF : envF matVid = some tMat := (hPresSynF matVid hMvLo hMvLt).trans hMatEnv
      refine ⟨envF, hNid1Ge, hAgreeF,
        fun v hlo hhi => (hPresSynF v hlo (Nat.lt_of_lt_of_le hhi hNid1Ge)).trans (hMatAgree v hhi),
        coreMatStateValid_mono (Nat.le_refl _) hPresShape (fun _ _ _ h => h) hPresSynF hMatValid1,
        fun cn hcn => ?_⟩
      rcases List.mem_append.mp hcn with hM | hB
      · exact matNodes_lift_final (Nat.le_refl _) hPresShape hPresSynF
          (fun v _ hs => envSet_ne _ (hNotOutId v hs) _) hMatNodes cn hM
      · simp only [List.mem_singleton] at hB; subst hB
        refine ⟨⟨rfl, lhsTv, rhsTv, tyVal, hLhsLog, hRhsLog, hTyLog, hBxL, hBxR,
            by cases constOnLeft <;> assumption, by cases constOnLeft <;> assumption, envSet_self ..,
            fun ch r col => by rw [hEvalUnpack.1 peBin hBin ch r col, hLhsEq, hRhsEq]⟩,
          Nat.lt_of_lt_of_le hOutLt hNid1GeBase, fun _ => hOutLookup,
          fun v hv => by
            simp only [DagAneNode.inIds, List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl
            · exact hLhsBnd
            · exact hRhsBnd⟩
    | none =>
      simp only [hBin] at hExt
      cases hInv : extractNeActOp? (.lut .inverse) with
      | none => simp only [hInv] at hExt; cases hExt
      | some invAct =>
      simp only [hInv, Option.some.injEq, Prod.mk.injEq] at hExt; rcases hExt with ⟨rfl, rfl, rfl⟩
      obtain ⟨invAct', hInv', hEvDiv⟩ := hEvalUnpack.2 hBin
      rw [hInv] at hInv'; cases hInv'
      let tInv : TensorVal UInt16 := tensorToTensorVal rhsDims
        (fun ch r col => invAct.eval (tensorValToTensorLogical rhsDims rhsTv hRhsLog ch r col))
      have hTInvLog : logicalToDims? tInv.shape = some rhsDims := logicalToDims_of_4D hRhsPos
      let envF := Env.set (Env.set cEnvMat nid1 tInv) outId tyVal
      have hAgreeF := envSet_synth_agree_base (outId := outId) (tSynth := tInv) (tyVal := tyVal)
        hNid1GeBase hMatAgreeBase
      have ⟨hPresSynF, hInvEnvF'⟩ := envSet_synth_pres (nid := nid1) (baseEnv := cEnvMat) (tSynth := tInv) (tyVal := tyVal) hOutLt
      have hXEnvF : envF xId = some rxVal :=
        (hAgreeF xId hXLt).trans ((hPresS xId rxLog xDims hXSh).trans hRxEnv)
      have hMatEnvF : envF matVid = some tMat := (hPresSynF matVid hMvLo hMvLt).trans hMatEnv
      have hInvEnvF : envF nid1 = some tInv := hInvEnvF' hNid1GeBase
      refine ⟨envF, Nat.le_trans hNid1Ge (Nat.le_succ _), hAgreeF,
        fun v hlo hhi => (hPresSynF v hlo (Nat.lt_of_lt_of_le hhi hNid1Ge)).trans (hMatAgree v hhi),
        coreMatStateValid_mono (Nat.le_succ _) hPresShape (fun _ _ _ h => h) hPresSynF hMatValid1,
        fun cn hcn => ?_⟩
      rcases List.mem_append.mp hcn with hM | hTail
      · exact matNodes_lift_final (Nat.le_succ _) hPresShape hPresSynF
          (fun v hv hs => by
            rw [envSet_ne _ (hNotOutId v hs), envSet_ne _ (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hNid1GeBase))])
          hMatNodes cn hM
      · rcases List.mem_cons.mp hTail with rfl | hTail2
        · refine ⟨⟨rhsTv, tInv, hRhsLog, hTInvLog,
              by cases constOnLeft <;> assumption, hInvEnvF,
              fun ch r col => tensorToTensorVal_data_flatIdx4D rhsDims _ ch r col⟩,
            Nat.lt_succ_self _, fun hlt => absurd hlt (Nat.not_lt_of_ge hNid1GeBase),
            fun v hv => by
              simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
              exact ⟨Nat.lt_succ_of_lt hRhsBnd.1, hRhsBnd.2⟩⟩
        · simp only [List.mem_singleton] at hTail2; subst hTail2
          refine ⟨⟨rfl, lhsTv, tInv, tyVal, hLhsLog, hTInvLog, hTyLog, hBxL, hBxR,
              by cases constOnLeft <;> assumption, hInvEnvF, envSet_self .., fun ch r col => ?_⟩,
            Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hOutLt hNid1GeBase), fun _ => hOutLookup,
            fun v hv => by
              simp only [DagAneNode.inIds, List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl
              · exact ⟨Nat.lt_succ_of_lt hLhsBnd.1, hLhsBnd.2⟩
              · exact ⟨Nat.lt_succ_self _, fun hlt => absurd hlt (Nat.not_lt_of_ge hNid1GeBase)⟩⟩
          rw [hEvDiv ch r col, hLhsEq]
          dsimp only [peBinOpToMachine]
          have hBgetInv : (tensorValToTensorLogical rhsDims tInv hTInvLog).bget hBxR ch r col =
              invAct.eval ((tensorValToTensorAligned rhsDims rhsVal hRProd).bget hBxR ch r col) := by
            unfold Tensor.bget
            change (tensorToTensorVal rhsDims _).data ⟨flatIdx4D rhsDims _ _ _, _⟩ = _
            rw [tensorToTensorVal_data_flatIdx4D, hRhsEq]
          rw [hBgetInv]

end Vane.Proofs
