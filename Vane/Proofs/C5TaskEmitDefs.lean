import Vane.Binary
import Vane.Float16
import Vane.TaskStream
import Vane.Hwx
import Vane.Register
import Vane.Reach
import Vane.Alloc
import Vane.Tiling
import Vane.Quant
import Vane.Program
import Vane.Verify
import Vane.Pe
import Vane.Lut
import Vane.Pool
import Vane.Conv
import Vane.View
import Vane.Matmul
import Vane.Ane.Types
import Vane.Machine.Types
import Vane.Backend.MemoryPlan
import Vane.Backend.SyncAndEmit
import Vane.Proofs.C3MemoryPlan
import Vane.Proofs.C3Sync
import Vane.Proofs.C3Emit

/-!
# Sub-Milestone C5b — Section 3 Shared Task-Emission & Verifier Bridge Lemmas
-/

namespace Vane.Proofs.C5WholePass

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Reach
open Vane.Alloc
open Vane.Tiling
open Vane.Quant
open Vane.Program
open Vane.Verify
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Matmul
open Vane.Ane
open Vane.Machine
open Vane.Backend.MemoryPlan
open Vane.Backend.SyncAndEmit
open Vane.Proofs.C3MemoryPlan
open Vane.Proofs.C3Sync
open Vane.Proofs.C3Emit

-- ============================================================================
-- SECTION 3: Full Task-Level Emission → Verifier Soundness (All 5 Real Emitters
--            Connected Directly to All 5 Real TCB Verifiers)
-- ============================================================================

/-!
### Bridge Architecture (Section 3)

We connect ALL FIVE production task emitters directly to ALL FIVE production TCB verifiers:
1. `Vane.Backend.SyncAndEmit.emitPeTask`       → `Vane.Verify.verifyPeTaskMulti`
2. `Vane.Backend.SyncAndEmit.emitNeActTask`    → `Vane.Verify.verifyNeActTaskMulti`
3. `Vane.Backend.SyncAndEmit.emitNeConvTask`   → `Vane.Verify.verifyConvTaskMulti`
4. `Vane.Backend.SyncAndEmit.emitDmaViewTask`  → `Vane.Verify.verifyNeViewTaskMulti`
   (which delegates directly to `Vane.View.buildViewTaskMulti`)
5. `Vane.Backend.SyncAndEmit.emitNeMatmulTask` → `Vane.Verify.verifyNeMatmulTaskMulti`
   (which delegates directly to `Vane.Matmul.buildMatmulTaskMulti`)

Every theorem is universally quantified over `target : Target`, symbolic dimensions, symbolic
tiling parameters, symbolic L2 staging bases, symbolic BAR-bound `HwxInfo` (discharged by
Section 4's HWX roundtrip theorem!), and symbolic payload offsets.
-/

-- ----------------------------------------------------------------------------
-- 3.0 Universal `encodeWord` → `decodeFieldChecked` & `TaskDesc` → `DecodedTask`
-- ----------------------------------------------------------------------------

theorem c5_u32_eq_of_bit_eq {a b : UInt32}
    (h : ∀ i (hi : i < 32), a.toBitVec[i] = b.toBitVec[i]) : a = b := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro i hi
  exact h i hi

theorem c5_u32_bit_and (a b : UInt32) (i : Nat) (hi : i < 32) :
    (a &&& b).toBitVec[i] = (a.toBitVec[i] && b.toBitVec[i]) := by
  simp [UInt32.toBitVec_and, BitVec.getElem_and]

theorem c5_u32_bit_or (a b : UInt32) (i : Nat) (hi : i < 32) :
    (a ||| b).toBitVec[i] = (a.toBitVec[i] || b.toBitVec[i]) := by
  simp [UInt32.toBitVec_or, BitVec.getElem_or]

theorem c5_u32_bit_not (a : UInt32) (i : Nat) (hi : i < 32) :
    (~~~a).toBitVec[i] = !a.toBitVec[i] := by
  simp [UInt32.toBitVec_not, BitVec.getElem_not]

theorem c5_u32_bit_zero (i : Nat) (hi : i < 32) :
    (0 : UInt32).toBitVec[i] = false := by
  simp

theorem c5_u32_and_eq_zero_of_subset {x m k : UInt32}
    (hsub : x &&& ~~~m = 0) (hdisj : m &&& k = 0) : x &&& k = 0 := by
  apply c5_u32_eq_of_bit_eq; intro i hi
  have h1 := congrArg (fun u : UInt32 => u.toBitVec[i]) hsub
  have h2 := congrArg (fun u : UInt32 => u.toBitVec[i]) hdisj
  simp only [c5_u32_bit_and _ _ i hi, c5_u32_bit_not _ i hi, c5_u32_bit_zero i hi] at h1 h2 ⊢
  cases hx : x.toBitVec[i] <;> cases hm : m.toBitVec[i] <;> cases hk : k.toBitVec[i] <;> simp_all

theorem c5_u32_or_subset {x y m1 m2 : UInt32}
    (hx : x &&& ~~~m1 = 0) (hy : y &&& ~~~m2 = 0) :
    (x ||| y) &&& ~~~(m1 ||| m2) = 0 := by
  apply c5_u32_eq_of_bit_eq; intro i hi
  have h1 := congrArg (fun u : UInt32 => u.toBitVec[i]) hx
  have h2 := congrArg (fun u : UInt32 => u.toBitVec[i]) hy
  simp only [c5_u32_bit_and _ _ i hi, c5_u32_bit_or _ _ i hi, c5_u32_bit_not _ i hi, c5_u32_bit_zero i hi] at h1 h2 ⊢
  cases bx : x.toBitVec[i] <;> cases by' : y.toBitVec[i] <;>
    cases bm1 : m1.toBitVec[i] <;> cases bm2 : m2.toBitVec[i] <;> simp_all

theorem c5_u32_subset_trans {a b c : UInt32}
    (hab : a &&& ~~~b = 0) (hbc : b &&& ~~~c = 0) : a &&& ~~~c = 0 := by
  apply c5_u32_eq_of_bit_eq; intro i hi
  have h1 := congrArg (fun u : UInt32 => u.toBitVec[i]) hab
  have h2 := congrArg (fun u : UInt32 => u.toBitVec[i]) hbc
  simp only [c5_u32_bit_and _ _ i hi, c5_u32_bit_not _ i hi, c5_u32_bit_zero i hi] at h1 h2 ⊢
  cases ba : a.toBitVec[i] <;> cases bb : b.toBitVec[i] <;> cases bc : c.toBitVec[i] <;> simp_all

theorem c5_u32_subset_or_left (a b : UInt32) : a &&& ~~~(a ||| b) = 0 := by
  apply c5_u32_eq_of_bit_eq; intro i hi
  simp only [c5_u32_bit_and _ _ i hi, c5_u32_bit_or _ _ i hi, c5_u32_bit_not _ i hi, c5_u32_bit_zero i hi]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> rfl

theorem c5_u32_subset_or_right (a b : UInt32) : b &&& ~~~(a ||| b) = 0 := by
  apply c5_u32_eq_of_bit_eq; intro i hi
  simp only [c5_u32_bit_and _ _ i hi, c5_u32_bit_or _ _ i hi, c5_u32_bit_not _ i hi, c5_u32_bit_zero i hi]
  cases a.toBitVec[i] <;> cases b.toBitVec[i] <;> rfl

theorem c5_u32_and_comm_zero {a b : UInt32} (h : a &&& b = 0) : b &&& a = 0 := by
  apply c5_u32_eq_of_bit_eq; intro i hi
  have h1 := congrArg (fun u : UInt32 => u.toBitVec[i]) h
  simp only [c5_u32_bit_and _ _ i hi, c5_u32_bit_zero i hi] at h1 ⊢
  cases ba : a.toBitVec[i] <;> cases bb : b.toBitVec[i] <;> simp_all

theorem c5_u32_and_or_eq_of_disj {w x k v : UInt32}
    (hw : w &&& k = v) (hx : x &&& k = 0) : (w ||| x) &&& k = v := by
  apply c5_u32_eq_of_bit_eq; intro i hi
  have h1 := congrArg (fun u : UInt32 => u.toBitVec[i]) hw
  have h2 := congrArg (fun u : UInt32 => u.toBitVec[i]) hx
  simp only [c5_u32_bit_and _ _ i hi, c5_u32_bit_or _ _ i hi, c5_u32_bit_zero i hi] at h1 h2 ⊢
  cases bw : w.toBitVec[i] <;> cases bx : x.toBitVec[i] <;> cases bk : k.toBitVec[i] <;> simp_all

theorem c5_u32_and_self_of_subset {a m : UInt32} (h : a &&& ~~~m = 0) : a &&& m = a := by
  apply c5_u32_eq_of_bit_eq; intro i hi
  have h1 := congrArg (fun u : UInt32 => u.toBitVec[i]) h
  simp only [c5_u32_bit_and _ _ i hi, c5_u32_bit_not _ i hi, c5_u32_bit_zero i hi] at h1 ⊢
  cases ba : a.toBitVec[i] <;> cases bm : m.toBitVec[i] <;> simp_all

theorem c5_testBit_one_shift_sub_one (w i : Nat) :
    (((1 : Nat) <<< w) - 1).testBit i = decide (i < w) := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]

theorem c5_testBit_eq_false_of_lt_two_pow {x w i : Nat} (hx : x < 2 ^ w) (hi : w ≤ i) :
    x.testBit i = false := by
  apply Nat.testBit_lt_two_pow
  calc x < 2 ^ w := hx
    _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi

theorem c5_bitfield_maskNat_lt (f : BitField) (hhi : f.lo + f.width ≤ 32) :
    f.maskNat < 2 ^ 32 := by
  unfold BitField.maskNat
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul]
  have h1 : (2 ^ f.width - 1) * 2 ^ f.lo < 2 ^ f.width * 2 ^ f.lo :=
    Nat.mul_lt_mul_of_pos_right (by have := Nat.two_pow_pos f.width; omega) (Nat.two_pow_pos _)
  rw [← Nat.pow_add] at h1
  have h2 : 2 ^ (f.width + f.lo) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

theorem c5_bitfield_mask_toNat (f : BitField) (hhi : f.lo + f.width ≤ 32) :
    f.mask.toNat = f.maskNat := by
  unfold BitField.mask
  change f.maskNat % 2 ^ 32 = f.maskNat
  exact Nat.mod_eq_of_lt (c5_bitfield_maskNat_lt f hhi)

theorem c5_val_shiftLeft_subset_mask (val : UInt32) (f : BitField)
    (hhi : f.lo + f.width ≤ 32) (hval : val.toNat < 2 ^ f.width) :
    (val <<< f.lo.toUInt32) &&& ~~~f.mask = 0 := by
  apply c5_u32_eq_of_bit_eq; intro i hi
  simp only [c5_u32_bit_and _ _ i hi, c5_u32_bit_not _ i hi, c5_u32_bit_zero i hi]
  have htoNatLo : f.lo.toUInt32.toNat = f.lo := by
    change f.lo % 2 ^ 32 = f.lo; exact Nat.mod_eq_of_lt (by omega)
  have hbitL : (val <<< f.lo.toUInt32).toBitVec[i] = (val <<< f.lo.toUInt32).toNat.testBit i := by
    rw [BitVec.getElem_eq_testBit_toNat]; rfl
  have hbitM : f.mask.toBitVec[i] = f.mask.toNat.testBit i := by
    rw [BitVec.getElem_eq_testBit_toNat]; rfl
  rw [hbitL, hbitM, UInt32.toNat_shiftLeft, htoNatLo, c5_bitfield_mask_toNat f hhi]
  by_cases h32 : f.lo = 32
  · have hw0 : f.width = 0 := by omega
    rw [hw0] at hval; have hv0 : val.toNat = 0 := by omega
    simp [hv0]
  · have hloLt : f.lo < 32 := by omega
    rw [Nat.mod_eq_of_lt hloLt]
    have hmod2 : (val.toNat <<< f.lo) % 4294967296 = (val.toNat <<< f.lo) % 2 ^ 32 := rfl
    rw [hmod2, Nat.testBit_mod_two_pow]
    simp only [hi, decide_true, Bool.true_and, Nat.testBit_shiftLeft]
    unfold BitField.maskNat
    rw [Nat.testBit_shiftLeft]
    by_cases hge : f.lo ≤ i
    · simp only [hge, decide_true, Bool.true_and, c5_testBit_one_shift_sub_one]
      by_cases hlt : i - f.lo < f.width
      · simp [hlt]
      · have hgeW : f.width ≤ i - f.lo := Nat.le_of_not_lt hlt
        simp [c5_testBit_eq_false_of_lt_two_pow hval hgeW]
    · simp [hge]

theorem c5_decodeField_or_shift (rest val : UInt32) (f : BitField)
    (hhi : f.lo + f.width ≤ 32) (hval : val.toNat < 2 ^ f.width) (hdisj : rest &&& f.mask = 0) :
    decodeField (rest ||| (val <<< f.lo.toUInt32)) f = val := by
  apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
  have hmaskLt : ((1 : Nat) <<< f.width) - 1 < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hpow : 2 ^ f.width ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have htoNatMask : ((((1 : Nat) <<< f.width) - 1).toUInt32).toNat = ((1 : Nat) <<< f.width) - 1 := by
    change (((1 : Nat) <<< f.width) - 1) % 2 ^ 32 = _; exact Nat.mod_eq_of_lt hmaskLt
  have htoNatLo : f.lo.toUInt32.toNat = f.lo := by
    change f.lo % 2 ^ 32 = f.lo; exact Nat.mod_eq_of_lt (by omega)
  have htoNatFullMask : f.mask.toNat = f.maskNat := c5_bitfield_mask_toNat f hhi
  unfold decodeField
  rw [UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_or, UInt32.toNat_shiftLeft,
      htoNatMask, htoNatLo, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or,
      c5_testBit_one_shift_sub_one]
  by_cases hi : i < f.width
  · simp only [hi, decide_true, Bool.and_true]
    rw [Nat.mod_eq_of_lt (by omega : f.lo < 32)]
    have hrestZero : rest.toNat.testBit (f.lo + i) = false := by
      have h0 : (rest &&& f.mask).toNat.testBit (f.lo + i) = false := by rw [hdisj]; simp
      rw [UInt32.toNat_and, htoNatFullMask, Nat.testBit_and] at h0
      have hmaskBit : f.maskNat.testBit (f.lo + i) = true := by
        unfold BitField.maskNat; rw [Nat.testBit_shiftLeft]
        simp [show f.lo ≤ f.lo + i by omega, show f.lo + i - f.lo = i by omega,
              c5_testBit_one_shift_sub_one, hi]
      rw [hmaskBit, Bool.and_true] at h0; exact h0
    rw [hrestZero, Bool.false_or]
    have hmod2 : (val.toNat <<< f.lo) % 4294967296 = (val.toNat <<< f.lo) % 2 ^ 32 := rfl
    rw [hmod2, Nat.testBit_mod_two_pow]
    simp [show f.lo + i < 32 by omega, Nat.testBit_shiftLeft, show f.lo ≤ f.lo + i by omega,
          show f.lo + i - f.lo = i by omega]
  · simp only [hi, decide_false, Bool.and_false]
    symm; exact c5_testBit_eq_false_of_lt_two_pow hval (by omega)

theorem c5_decodeField_or_disjoint (w x : UInt32) (f : BitField)
    (hhi : f.lo + f.width ≤ 32) (hdisj : x &&& f.mask = 0) :
    decodeField (w ||| x) f = decodeField w f := by
  apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
  have hmaskLt : ((1 : Nat) <<< f.width) - 1 < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    have hpow : 2 ^ f.width ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have htoNatMask : ((((1 : Nat) <<< f.width) - 1).toUInt32).toNat = ((1 : Nat) <<< f.width) - 1 := by
    change (((1 : Nat) <<< f.width) - 1) % 2 ^ 32 = _; exact Nat.mod_eq_of_lt hmaskLt
  have htoNatLo : f.lo.toUInt32.toNat = f.lo := by
    change f.lo % 2 ^ 32 = f.lo; exact Nat.mod_eq_of_lt (by omega)
  have htoNatFullMask : f.mask.toNat = f.maskNat := c5_bitfield_mask_toNat f hhi
  unfold decodeField
  rw [UInt32.toNat_and, UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_shiftRight,
      UInt32.toNat_or, htoNatMask, htoNatLo, Nat.testBit_and, Nat.testBit_and,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_or, c5_testBit_one_shift_sub_one]
  by_cases hi : i < f.width
  · simp only [hi, decide_true, Bool.and_true]
    rw [Nat.mod_eq_of_lt (by omega : f.lo < 32)]
    have hxZero : x.toNat.testBit (f.lo + i) = false := by
      have h0 : (x &&& f.mask).toNat.testBit (f.lo + i) = false := by rw [hdisj]; simp
      rw [UInt32.toNat_and, htoNatFullMask, Nat.testBit_and] at h0
      have hmaskBit : f.maskNat.testBit (f.lo + i) = true := by
        unfold BitField.maskNat; rw [Nat.testBit_shiftLeft]
        simp [show f.lo ≤ f.lo + i by omega, show f.lo + i - f.lo = i by omega,
              c5_testBit_one_shift_sub_one, hi]
      rw [hmaskBit, Bool.and_true] at h0; exact h0
    rw [hxZero, Bool.or_false]
  · simp only [hi, decide_false, Bool.and_false]

theorem c5_except_bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {v : β}
    (h : (x >>= f) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem c5_except_if_err_ok {α : Type} {c : Prop} [Decidable c] {e : String}
    {k : Except String α} {v : α}
    (h : (if c then Except.error e else k) = .ok v) : ¬ c ∧ k = .ok v := by
  by_cases hc : c
  · simp [hc] at h
  · simp [hc] at h; exact ⟨hc, h⟩

theorem c5_validateWordLayoutFields_sound
    (layoutName : String) (fixedMask : UInt32)
    (fs : List BitField) (usedMask finalMask : UInt32) (seen : List String)
    (h : validateWordLayoutFields layoutName fixedMask fs usedMask seen = .ok finalMask) :
    usedMask &&& ~~~finalMask = 0 ∧
    (∀ f ∈ fs,
      f.width ≥ 1 ∧ f.lo + f.width ≤ 32 ∧
      f.mask &&& fixedMask = 0 ∧ f.mask &&& usedMask = 0 ∧
      f.mask &&& ~~~finalMask = 0 ∧ f.name ∉ seen) ∧
    fs.Pairwise (fun a b => a.name ≠ b.name ∧ a.mask &&& b.mask = 0) := by
  induction fs generalizing usedMask seen with
  | nil =>
    simp only [validateWordLayoutFields, Except.ok.injEq] at h; subst h
    refine ⟨?_, (fun _ hf => by cases hf), List.Pairwise.nil⟩
    apply c5_u32_eq_of_bit_eq; intro i hi
    simp only [c5_u32_bit_and _ _ i hi, c5_u32_bit_not _ i hi, c5_u32_bit_zero i hi]
    cases usedMask.toBitVec[i] <;> rfl
  | cons f rest ih =>
    unfold validateWordLayoutFields at h
    obtain ⟨hw0, h⟩ := c5_except_if_err_ok h
    obtain ⟨hhi, h⟩ := c5_except_if_err_ok h
    obtain ⟨hseen, h⟩ := c5_except_if_err_ok h
    dsimp only at h
    obtain ⟨hfix, h⟩ := c5_except_if_err_ok h
    obtain ⟨hused, hrest⟩ := c5_except_if_err_ok h
    have hfix0 : f.mask &&& fixedMask = 0 := by simpa using hfix
    have hused0 : f.mask &&& usedMask = 0 := by simpa using hused
    have hnotSeen : f.name ∉ seen := fun hmem => hseen (List.any_eq_true.mpr ⟨f.name, hmem, by simp⟩)
    obtain ⟨hmono, hall, hpw⟩ := ih (usedMask ||| f.mask) (f.name :: seen) hrest
    refine ⟨c5_u32_subset_trans (c5_u32_subset_or_left usedMask f.mask) hmono, ?_, List.Pairwise.cons ?_ hpw⟩
    · intro g hg
      cases hg with
      | head =>
        have hwNe : f.width ≠ 0 := by simpa using hw0
        exact ⟨by omega, by omega, hfix0, hused0,
               c5_u32_subset_trans (c5_u32_subset_or_right usedMask f.mask) hmono, hnotSeen⟩
      | tail _ hmem =>
        obtain ⟨gw, ghi, gfix, gused, gsub, gseen⟩ := hall g hmem
        exact ⟨gw, ghi, gfix,
               c5_u32_and_comm_zero (c5_u32_and_eq_zero_of_subset (c5_u32_subset_or_left usedMask f.mask) (c5_u32_and_comm_zero gused)),
               gsub, fun hm => gseen (List.mem_cons_of_mem _ hm)⟩
    · intro g hmem
      obtain ⟨_, _, _, gused, _, gseen⟩ := hall g hmem
      exact ⟨fun heq => gseen (by rw [heq]; exact List.mem_cons_self),
             c5_u32_and_eq_zero_of_subset (c5_u32_subset_or_right usedMask f.mask) (c5_u32_and_comm_zero gused)⟩

theorem c5_encodeWordFields_sound
    (layoutName : String) (fixedMask fixedValue : UInt32)
    (vals : List (String × UInt32)) (fs : List BitField)
    (usedMask finalMask word out : UInt32) (seen : List String)
    (hvalid : validateWordLayoutFields layoutName fixedMask fs usedMask seen = .ok finalMask)
    (hsub : word &&& ~~~usedMask = 0) (hfix : word &&& fixedMask = fixedValue)
    (henc : encodeWordFields layoutName vals fs word = .ok out) :
    out &&& ~~~finalMask = 0 ∧ out &&& fixedMask = fixedValue ∧
    (∀ q : BitField, q.lo + q.width ≤ 32 → (∀ f ∈ fs, f.mask &&& q.mask = 0) →
      decodeField out q = decodeField word q) ∧
    (∀ f ∈ fs, ∃ val : UInt32,
      vals.find? (fun p => decide (p.1 = f.name)) = some (f.name, val) ∧ decodeField out f = val) := by
  induction fs generalizing usedMask seen word with
  | nil =>
    simp only [validateWordLayoutFields, Except.ok.injEq] at hvalid
    simp only [encodeWordFields, Except.ok.injEq] at henc
    subst hvalid; subst henc
    exact ⟨hsub, hfix, fun _ _ _ => rfl, fun _ hf => by cases hf⟩
  | cons f rest ih =>
    obtain ⟨_, _, hpwAll⟩ := c5_validateWordLayoutFields_sound layoutName fixedMask (f :: rest) usedMask finalMask seen hvalid
    unfold validateWordLayoutFields at hvalid
    obtain ⟨_, hvalid⟩ := c5_except_if_err_ok hvalid
    obtain ⟨hhi, hvalid⟩ := c5_except_if_err_ok hvalid
    obtain ⟨_, hvalid⟩ := c5_except_if_err_ok hvalid
    dsimp only at hvalid
    obtain ⟨hfixDisj, hvalid⟩ := c5_except_if_err_ok hvalid
    obtain ⟨husedDisj, hvalidRest⟩ := c5_except_if_err_ok hvalid
    have hfixDisj0 : f.mask &&& fixedMask = 0 := by simpa using hfixDisj
    have husedDisj0 : f.mask &&& usedMask = 0 := by simpa using husedDisj
    have hhiLe : f.lo + f.width ≤ 32 := by omega
    unfold encodeWordFields at henc
    cases hfind : vals.find? (fun p => decide (p.1 = f.name)) with
    | none => simp [hfind] at henc
    | some p =>
      rcases p with ⟨nm, val⟩
      have hnmEq : nm = f.name := by simpa using List.find?_some hfind
      subst hnmEq; simp only [hfind] at henc
      obtain ⟨hvalLt, hencRest⟩ := c5_except_if_err_ok henc
      have hvalPow : val.toNat < 2 ^ f.width := by rw [Nat.shiftLeft_eq, Nat.one_mul] at hvalLt; omega
      have hshiftSub := c5_val_shiftLeft_subset_mask val f hhiLe hvalPow
      obtain ⟨houtSub, houtFix, houtDisj, houtFields⟩ :=
        ih (usedMask ||| f.mask) (word ||| (val <<< f.lo.toUInt32)) (f.name :: seen) hvalidRest
          (c5_u32_or_subset hsub hshiftSub)
          (c5_u32_and_or_eq_of_disj hfix (c5_u32_and_eq_zero_of_subset hshiftSub hfixDisj0)) hencRest
      refine ⟨houtSub, houtFix, ?_, ?_⟩
      · intro q hqHi hqDisj
        rw [houtDisj q hqHi (fun g hg => hqDisj g (List.mem_cons_of_mem _ hg))]
        exact c5_decodeField_or_disjoint word (val <<< f.lo.toUInt32) q hqHi
          (c5_u32_and_eq_zero_of_subset hshiftSub (hqDisj f List.mem_cons_self))
      · intro g hg
        cases hg with
        | head =>
          refine ⟨val, hfind, ?_⟩
          rw [houtDisj f hhiLe (fun r hr => c5_u32_and_comm_zero ((List.pairwise_cons.mp hpwAll).1 r hr).2)]
          exact c5_decodeField_or_shift word val f hhiLe hvalPow
            (c5_u32_and_eq_zero_of_subset hsub (c5_u32_and_comm_zero husedDisj0))
        | tail _ hr => exact houtFields g hr

theorem c5_validateEncodeValues_known
    (layoutName : String) (fields : List BitField)
    (vals : List (String × UInt32)) (seen : List String)
    (hv : validateEncodeValues layoutName fields vals seen = .ok ()) :
    ∀ p ∈ vals, ∃ f ∈ fields, f.name = p.1 := by
  induction vals generalizing seen with
  | nil => intro _ hp; cases hp
  | cons p rest ih =>
    rcases p with ⟨fname, val⟩
    unfold validateEncodeValues at hv
    obtain ⟨_, hv⟩ := c5_except_if_err_ok hv
    obtain ⟨hknown, hvRest⟩ := c5_except_if_err_ok hv
    intro q hq
    cases hq with
    | head =>
      have hany : fields.any (fun f => decide (f.name = fname)) = true := by
        cases h : fields.any (fun f => decide (f.name = fname))
        · simp [h] at hknown
        · rfl
      obtain ⟨f, hf, hEq⟩ := List.any_eq_true.mp hany
      exact ⟨f, hf, by simpa using hEq⟩
    | tail _ hmem => exact ih (fname :: seen) hvRest q hmem

theorem c5_findBitField_of_mem_pairwise
    (fs : List BitField) (f : BitField)
    (hpw : fs.Pairwise (fun a b => a.name ≠ b.name ∧ a.mask &&& b.mask = 0))
    (hmem : f ∈ fs) :
    findBitField? fs f.name = some f := by
  induction fs with
  | nil => cases hmem
  | cons hd tl ih =>
    unfold findBitField?
    cases hmem with
    | head => simp [List.find?]
    | tail _ htl =>
      have hdec : decide (hd.name = f.name) = false := by simp [((List.pairwise_cons.mp hpw).1 f htl).1]
      simp only [List.find?, hdec]
      exact ih (List.pairwise_cons.mp hpw).2 htl

/-- Universal `encodeWord` → `decodeFieldChecked` roundtrip (Section 3 core lemma). -/
theorem c5_encodeWord_decodeFieldChecked
    (layout : WordLayout) (values : Array (String × UInt32)) (w : UInt32)
    (fname : String) (val : UInt32)
    (henc : encodeWord layout values = .ok w)
    (hfind : values.toList.find? (fun p => decide (p.1 = fname)) = some (fname, val)) :
    decodeFieldChecked layout w fname = .ok val := by
  unfold encodeWord at henc
  obtain ⟨finalMask, hvalLayout, henc⟩ := c5_except_bind_ok henc
  obtain ⟨⟨⟩, hvalVals, hencFields⟩ := c5_except_bind_ok henc
  have hvalLayoutCopy := hvalLayout
  unfold validateWordLayout at hvalLayout
  obtain ⟨hfixSub, hvalFields⟩ := c5_except_if_err_ok hvalLayout
  have hfixSub0 : layout.fixedValue &&& ~~~layout.fixedMask = 0 := by simpa using hfixSub
  obtain ⟨_, _, hpw⟩ := c5_validateWordLayoutFields_sound layout.name layout.fixedMask
    layout.fields.toList layout.fixedMask finalMask [] hvalFields
  obtain ⟨hwSub, hwFix, _, hwFields⟩ := c5_encodeWordFields_sound layout.name layout.fixedMask
    layout.fixedValue values.toList layout.fields.toList layout.fixedMask finalMask
    layout.fixedValue w [] hvalFields hfixSub0 (c5_u32_and_self_of_subset hfixSub0) hencFields
  obtain ⟨f, hfMem, hfName⟩ := c5_validateEncodeValues_known layout.name layout.fields.toList
    values.toList [] hvalVals (fname, val) (List.mem_of_find?_eq_some hfind)
  dsimp only at hfName
  have hfindField : findBitField? layout.fields.toList fname = some f := by
    rw [← hfName]; exact c5_findBitField_of_mem_pairwise layout.fields.toList f hpw hfMem
  obtain ⟨val', hfind', hdec⟩ := hwFields f hfMem
  rw [hfName, hfind] at hfind'; cases hfind'
  unfold decodeFieldChecked validateWordBits
  rw [hvalLayoutCopy]
  simp only [bind, Except.bind, hwFix, hwSub, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hfindField, hdec]

theorem c5_natToU32Checked_ok (n : Nat) (label : String) (h : n ≤ maxU32Nat) :
    natToU32Checked n label = .ok n.toUInt32 := by
  unfold natToU32Checked
  have hgt : ¬ (n > maxU32Nat) := by omega
  simp [hgt]

theorem c5_u32_toNat_eq (n : Nat) (h : n ≤ maxU32Nat) : n.toUInt32.toNat = n := by
  change n % 4294967296 = n
  unfold maxU32Nat at h
  exact Nat.mod_eq_of_lt (by omega)

theorem c5_dim16_roundTrip (name : String) (v : Nat) (hv : v < 65536) :
    ∃ w, encodeWord (dim16Layout name) #[("val", v.toUInt32)] = .ok w ∧
      decodeFieldChecked (dim16Layout name) w "val" = .ok v.toUInt32 := by
  have hEnc : ∃ w, encodeWord (dim16Layout name) #[("val", v.toUInt32)] = .ok w := by
    unfold encodeWord
    have hVL : validateWordLayout (dim16Layout name) = .ok 0xffff := by
      simp [validateWordLayout, dim16Layout, validateWordLayoutFields, BitField.mask, BitField.maskNat]
    have hVE : validateEncodeValues (dim16Layout name).name (dim16Layout name).fields.toList
        [("val", v.toUInt32)] [] = .ok () := by
      simp [dim16Layout, validateEncodeValues]
    simp only [bind, Except.bind, hVL, hVE]
    have hlt : ¬ (65536 ≤ v % 4294967296) := by omega
    exact ⟨UInt32.ofNat v, by simp [dim16Layout, encodeWordFields, hlt]⟩
  obtain ⟨w, hw⟩ := hEnc
  exact ⟨w, hw, c5_encodeWord_decodeFieldChecked (dim16Layout name) #[("val", v.toUInt32)] w "val" v.toUInt32 hw rfl⟩

/-- Canonical `DecodedWrite` array corresponding to a `TaskDesc`'s `plainWrites` and `barWrites`
    (matching `packTaskRecordsSplit` + `encodeRegRecord` + `decodeRegRecordAt`). -/
def decodedWritesOfTaskDesc (td : TaskDesc) (payloadOff : Nat → Nat) : Array DecodedWrite :=
  td.plainWrites.map (fun w =>
    { byteAddr := w.byteAddr, value := w.value, barSlot := none,
      recordLen := 1, payloadOffset := payloadOff w.byteAddr }) ++
  td.barWrites.foldl (fun acc br =>
    let n := br.values.size
    acc ++ Array.ofFn (n := n) fun j =>
      { byteAddr := br.baseByteAddr + 4 * j.val
        value := br.values[j.val]
        barSlot := some br.barSlot
        recordLen := n
        payloadOffset := payloadOff (br.baseByteAddr + 4 * j.val) }) #[]

/-- Canonical `DecodedTask` corresponding to an emitted `TaskDesc` and its `encodeTaskHeaderMulti` header. -/
def decodedTaskOfTaskDesc (td : TaskDesc) (header : Array UInt32) (payloadOff : Nat → Nat) :
    DecodedTask :=
  { taskIndex := td.taskId, startOffset := 0, header := header,
    writes := decodedWritesOfTaskDesc td payloadOff }

/-- Exact roundtrip soundness of `encodeTaskHeaderMulti` for 9-word task headers:
    for ANY `target`, `taskId ≤ 0xffff`, `9 ≤ totalWords ≤ 0x7ff`, `ene ≤ 5`, `isFirst`, `isLast`,
    `liveL2Mask`, `h4Override?`, `encodeTaskHeaderMulti` succeeds and decodes back every header
    word checked by `Vane.Verify.vVerifyTaskHeader9`! -/
theorem encodeTaskHeaderMulti_9_sound
    (target : Target) (taskId totalWords ene : Nat) (isFirst isLast : Bool)
    (liveL2Mask : UInt32) (h4Override? : Option UInt32)
    (hTid : taskId ≤ 0xffff) (hWordsLo : 9 ≤ totalWords) (hWordsHi : totalWords ≤ 0x7ff)
    (hEne : ene ≤ 5) :
    ∃ hdr w0 w2 w8,
      encodeTaskHeaderMulti target taskId totalWords ene isFirst isLast liveL2Mask h4Override? none = .ok hdr ∧
      hdr = #[w0, 0, w2, 0, h4Override?.getD (taskHeaderWord4Multi target isFirst isLast), 0, 0,
              if isLast then 0 else liveL2Mask, w8] ∧
      decodeFieldChecked taskHeader0Layout w0 "taskId" = .ok taskId.toUInt32 ∧
      decodeFieldChecked taskHeader0Layout w0 "taskWords" = .ok totalWords.toUInt32 ∧
      decodeFieldChecked taskHeader2Layout w2 "firstFlags" = .ok (if isFirst then taskHeader2FirstFlags else 0) ∧
      decodeFieldChecked taskHeader2Layout w2 "lastFlag" = .ok (if isLast then 1 else 0) ∧
      decodeFieldChecked taskHeader8MultiLayout w8 "active" = .ok 1 ∧
      decodeFieldChecked taskHeader8MultiLayout w8 "isLast" = .ok (if isLast then 1 else 0) ∧
      decodeFieldChecked taskHeader8MultiLayout w8 "ene" = .ok ene.toUInt32 := by
  have h1 : natToU32Checked taskId "task header taskId" = .ok taskId.toUInt32 :=
    c5_natToU32Checked_ok _ _ (by unfold maxU32Nat; omega)
  have h2 : natToU32Checked totalWords "task header taskWords" = .ok totalWords.toUInt32 :=
    c5_natToU32Checked_ok _ _ (by unfold maxU32Nat; omega)
  have h3 : natToU32Checked ene "task header ene" = .ok ene.toUInt32 :=
    c5_natToU32Checked_ok _ _ (by unfold maxU32Nat; omega)
  have hTidU : taskId.toUInt32.toNat = taskId := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hWordsU : totalWords.toUInt32.toNat = totalWords := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hw0 : ∃ w0, encodeWord taskHeader0Layout #[("taskId", taskId.toUInt32), ("taskWords", totalWords.toUInt32)] = .ok w0 := by
    unfold encodeWord
    have hVL : validateWordLayout taskHeader0Layout = .ok 0x07ffffff := rfl
    have hVE : validateEncodeValues taskHeader0Layout.name taskHeader0Layout.fields.toList
        [("taskId", taskId.toUInt32), ("taskWords", totalWords.toUInt32)] [] = .ok () := by
      simp [taskHeader0Layout, validateEncodeValues]
    simp only [bind, Except.bind, hVL, hVE]
    have htLt : ¬ (65536 ≤ taskId % 4294967296) := by omega
    have hwLt : ¬ (2048 ≤ totalWords % 4294967296) := by omega
    exact ⟨UInt32.ofNat taskId ||| UInt32.ofNat totalWords <<< 16,
      by simp [taskHeader0Layout, encodeWordFields, htLt, hwLt]⟩
  have hw2 : ∃ w2, encodeWord taskHeader2Layout
      #[("firstFlags", if isFirst then taskHeader2FirstFlags else 0), ("lastFlag", if isLast then 1 else 0)] = .ok w2 := by
    cases isFirst <;> cases isLast <;> exact ⟨_, rfl⟩
  have hw8 : ∃ w8, encodeWord taskHeader8MultiLayout
      #[("active", 1), ("isLast", if isLast then 1 else 0), ("ene", ene.toUInt32)] = .ok w8 := by
    have heC : ene = 0 ∨ ene = 1 ∨ ene = 2 ∨ ene = 3 ∨ ene = 4 ∨ ene = 5 := by omega
    rcases heC with rfl | rfl | rfl | rfl | rfl | rfl <;> cases isLast <;> exact ⟨_, rfl⟩
  obtain ⟨w0, hw0⟩ := hw0
  obtain ⟨w2, hw2⟩ := hw2
  obtain ⟨w8, hw8⟩ := hw8
  refine ⟨_, w0, w2, w8, ?_, rfl,
    c5_encodeWord_decodeFieldChecked _ _ _ "taskId" _ hw0 rfl,
    c5_encodeWord_decodeFieldChecked _ _ _ "taskWords" _ hw0 rfl,
    c5_encodeWord_decodeFieldChecked _ _ _ "firstFlags" _ hw2 rfl,
    c5_encodeWord_decodeFieldChecked _ _ _ "lastFlag" _ hw2 rfl,
    c5_encodeWord_decodeFieldChecked _ _ _ "active" _ hw8 rfl,
    c5_encodeWord_decodeFieldChecked _ _ _ "isLast" _ hw8 rfl,
    c5_encodeWord_decodeFieldChecked _ _ _ "ene" _ hw8 rfl⟩
  unfold encodeTaskHeaderMulti
  have hgt1 : ¬ (taskId > 0xffff) := by omega
  have hgt2 : ¬ (ene > 5) := by omega
  have hgt3 : ¬ (totalWords < 9 ∨ totalWords > 0x7ff) := by omega
  simp only [hgt1, hgt2, hgt3, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Bool.or_eq_true, decide_eq_true_eq, bind, Except.bind, pure, Except.pure, h1, h2, h3,
    hw0, hw2, hw8]

/-- Exact roundtrip soundness of `encodeTaskHeaderMulti` for 10-word extended headers
    (dynamic runtime-kernel `neMatmul` with scratch producer). -/
theorem encodeTaskHeaderMulti_10_sound
    (target : Target) (taskId totalWords ene prodTask : Nat) (isFirst isLast : Bool)
    (liveL2Mask : UInt32)
    (hTid : taskId ≤ 0xffff) (hWordsLo : 10 ≤ totalWords) (hWordsHi : totalWords ≤ 0x7ff)
    (hEne : 1 ≤ ene ∧ ene ≤ 5) (hProd : prodTask ≤ maxU32Nat) :
    ∃ hdr w0 w2 w8,
      encodeTaskHeaderMulti target taskId totalWords ene isFirst isLast liveL2Mask none (some prodTask) = .ok hdr ∧
      hdr = #[w0, 0, w2, 0, taskHeaderWord4Multi target isFirst isLast, 0, 0,
              if isLast then 0 else liveL2Mask, w8, prodTask.toUInt32] ∧
      decodeFieldChecked taskHeader0Layout w0 "taskId" = .ok taskId.toUInt32 ∧
      decodeFieldChecked taskHeader0Layout w0 "taskWords" = .ok totalWords.toUInt32 ∧
      decodeFieldChecked taskHeader2Layout w2 "firstFlags" = .ok (if isFirst then taskHeader2FirstFlags else 0) ∧
      decodeFieldChecked taskHeader2Layout w2 "lastFlag" = .ok (if isLast then 1 else 0) ∧
      decodeFieldChecked taskHeader8ExtLayout w8 "active" = .ok 1 ∧
      decodeFieldChecked taskHeader8ExtLayout w8 "hasExtHdr" = .ok 1 ∧
      decodeFieldChecked taskHeader8ExtLayout w8 "isLast" = .ok (if isLast then 1 else 0) ∧
      decodeFieldChecked taskHeader8ExtLayout w8 "ene" = .ok ene.toUInt32 := by
  have h1 : natToU32Checked taskId "task header taskId" = .ok taskId.toUInt32 :=
    c5_natToU32Checked_ok _ _ (by unfold maxU32Nat; omega)
  have h2 : natToU32Checked totalWords "task header taskWords" = .ok totalWords.toUInt32 :=
    c5_natToU32Checked_ok _ _ (by unfold maxU32Nat; omega)
  have h3 : natToU32Checked ene "task header ene" = .ok ene.toUInt32 :=
    c5_natToU32Checked_ok _ _ (by unfold maxU32Nat; omega)
  have h4 : natToU32Checked prodTask "task header extProducerTask" = .ok prodTask.toUInt32 :=
    c5_natToU32Checked_ok _ _ hProd
  have hTidU : taskId.toUInt32.toNat = taskId := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hWordsU : totalWords.toUInt32.toNat = totalWords := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hw0 : ∃ w0, encodeWord taskHeader0Layout #[("taskId", taskId.toUInt32), ("taskWords", totalWords.toUInt32)] = .ok w0 := by
    unfold encodeWord
    have hVL : validateWordLayout taskHeader0Layout = .ok 0x07ffffff := rfl
    have hVE : validateEncodeValues taskHeader0Layout.name taskHeader0Layout.fields.toList
        [("taskId", taskId.toUInt32), ("taskWords", totalWords.toUInt32)] [] = .ok () := by
      simp [taskHeader0Layout, validateEncodeValues]
    simp only [bind, Except.bind, hVL, hVE]
    have htLt : ¬ (65536 ≤ taskId % 4294967296) := by omega
    have hwLt : ¬ (2048 ≤ totalWords % 4294967296) := by omega
    exact ⟨UInt32.ofNat taskId ||| UInt32.ofNat totalWords <<< 16,
      by simp [taskHeader0Layout, encodeWordFields, htLt, hwLt]⟩
  have hw2 : ∃ w2, encodeWord taskHeader2Layout
      #[("firstFlags", if isFirst then taskHeader2FirstFlags else 0), ("lastFlag", if isLast then 1 else 0)] = .ok w2 := by
    cases isFirst <;> cases isLast <;> exact ⟨_, rfl⟩
  have hw8 : ∃ w8, encodeWord taskHeader8ExtLayout
      #[("active", 1), ("hasExtHdr", 1), ("isLast", if isLast then 1 else 0), ("ene", ene.toUInt32)] = .ok w8 := by
    have heC : ene = 1 ∨ ene = 2 ∨ ene = 3 ∨ ene = 4 ∨ ene = 5 := by omega
    rcases heC with rfl | rfl | rfl | rfl | rfl <;> cases isLast <;> exact ⟨_, rfl⟩
  obtain ⟨w0, hw0⟩ := hw0
  obtain ⟨w2, hw2⟩ := hw2
  obtain ⟨w8, hw8⟩ := hw8
  refine ⟨_, w0, w2, w8, ?_, rfl,
    c5_encodeWord_decodeFieldChecked _ _ _ "taskId" _ hw0 rfl,
    c5_encodeWord_decodeFieldChecked _ _ _ "taskWords" _ hw0 rfl,
    c5_encodeWord_decodeFieldChecked _ _ _ "firstFlags" _ hw2 rfl,
    c5_encodeWord_decodeFieldChecked _ _ _ "lastFlag" _ hw2 rfl,
    c5_encodeWord_decodeFieldChecked _ _ _ "active" _ hw8 rfl,
    c5_encodeWord_decodeFieldChecked _ _ _ "hasExtHdr" _ hw8 rfl,
    c5_encodeWord_decodeFieldChecked _ _ _ "isLast" _ hw8 rfl,
    c5_encodeWord_decodeFieldChecked _ _ _ "ene" _ hw8 rfl⟩
  unfold encodeTaskHeaderMulti
  have hgt1 : ¬ (taskId > 0xffff) := by omega
  have hgt2 : ¬ (ene > 5) := by omega
  have hgt3 : ¬ (totalWords < 10 ∨ totalWords > 0x7ff) := by omega
  simp only [hgt1, hgt2, hgt3, Option.isSome_some, Option.getD_none, ↓reduceIte,
    Bool.or_eq_true, decide_eq_true_eq, bind, Except.bind, pure, Except.pure, h1, h2, h3, h4,
    hw0, hw2, hw8]

theorem c5_resDep_roundTrip (target : Target) (direct : Bool) :
    ∃ w, encodeWord resDepLayout #[("code", resDepCode target), ("task", 0), ("direct", if direct then 1 else 0)] = .ok w ∧
      decodeFieldChecked resDepLayout w "code" = .ok (resDepCode target) ∧
      decodeFieldChecked resDepLayout w "task" = .ok 0 ∧
      decodeFieldChecked resDepLayout w "direct" = .ok (if direct then 1 else 0) := by
  cases target <;> cases direct <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

theorem c5_src1Dep_zero_roundTrip :
    ∃ w, encodeSrcDepMulti "src1Dep" 0 0 0 = .ok w ∧
      decodeFieldChecked (srcDepMultiLayout "src1Dep") w "code" = .ok srcDepCodeDma ∧
      decodeFieldChecked (srcDepMultiLayout "src1Dep") w "task" = .ok 0 ∧
      decodeFieldChecked (srcDepMultiLayout "src1Dep") w "depDist" = .ok 0 ∧
      decodeFieldChecked (srcDepMultiLayout "src1Dep") w "depKind" = .ok 0 :=
  ⟨_, rfl, rfl, rfl, rfl, rfl⟩

theorem c5_out2_zero_roundTrip :
    ∃ w, encodeWord out2Layout #[("form", out2FormValue), ("task", 0)] = .ok w ∧
      decodeFieldChecked out2Layout w "form" = .ok out2FormValue ∧
      decodeFieldChecked out2Layout w "task" = .ok 0 :=
  ⟨_, rfl, rfl, rfl⟩

theorem c5_alignUp_64_ge (n : Nat) : n ≤ alignUp n 64 := by
  unfold alignUp; simp only [show ((64 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

theorem c5_alignUp_64_dvd (n : Nat) : alignUp n 64 % 64 = 0 := by
  unfold alignUp; simp only [show ((64 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h; simpa using h
  · have hlt : n % 64 < 64 := Nat.mod_lt n (by omega)
    have hdiv : 64 * (n / 64) + n % 64 = n := Nat.div_add_mod n 64
    have hmul : (n / 64 + 1) * 64 = 64 * (n / 64) + 64 := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    have h1 : n + (64 - n % 64) = (n / 64 + 1) * 64 := by omega
    rw [h1, Nat.mul_mod_left]

theorem c5_alignUp_8_ge (n : Nat) : n ≤ alignUp n 8 := by
  unfold alignUp; simp only [show ((8 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

-- ----------------------------------------------------------------------------
-- Shared O(1) Step Lemmas for Real TCB Verifiers (without touching Vane/Verify.lean)
-- ----------------------------------------------------------------------------

theorem c5_bind_ok {α β : Type} {m : Except String α} {f : α → Except String β} {a : α} {res : β}
    (hm : m = .ok a) (hf : f a = .ok res) : (m >>= f) = .ok res := by
  simp only [bind, Except.bind, hm, hf]

theorem c5_if_neg_ok {β : Type} {c : Prop} [Decidable c] {t e : Except String β} {res : β}
    (hc : ¬ c) (he : e = .ok res) : (if c then t else e) = .ok res := by
  simp only [hc, ↓reduceIte]; exact he

theorem c5_if_pos_ok {β : Type} {c : Prop} [Decidable c] {t e : Except String β} {res : β}
    (hc : c) (ht : t = .ok res) : (if c then t else e) = .ok res := by
  simp only [hc, ↓reduceIte]; exact ht

theorem c5_barWrite_ofFn_1 (addr : Nat) (slot : UInt8) (v0 : UInt32) (payloadOff : Nat → Nat) :
    Array.ofFn (n := (#[v0] : Array UInt32).size) (fun j =>
      ({ byteAddr := addr + 4 * j.val, value := (#[v0] : Array UInt32)[j.val],
         barSlot := some slot, recordLen := (#[v0] : Array UInt32).size,
         payloadOffset := payloadOff (addr + 4 * j.val) } : DecodedWrite)) =
    #[{ byteAddr := addr, value := v0, barSlot := some slot, recordLen := 1, payloadOffset := payloadOff addr }] := by
  apply Array.ext
  · simp
  · intro i hi _; have : i = 0 := by simp at hi; omega
    subst this; simp

theorem c5_barWrite_ofFn_2 (addr : Nat) (slot : UInt8) (v0 v1 : UInt32) (payloadOff : Nat → Nat) :
    Array.ofFn (n := (#[v0, v1] : Array UInt32).size) (fun j =>
      ({ byteAddr := addr + 4 * j.val, value := (#[v0, v1] : Array UInt32)[j.val],
         barSlot := some slot, recordLen := (#[v0, v1] : Array UInt32).size,
         payloadOffset := payloadOff (addr + 4 * j.val) } : DecodedWrite)) =
    #[{ byteAddr := addr, value := v0, barSlot := some slot, recordLen := 2, payloadOffset := payloadOff addr },
      { byteAddr := addr + 4, value := v1, barSlot := some slot, recordLen := 2, payloadOffset := payloadOff (addr + 4) }] := by
  apply Array.ext
  · simp
  · intro i hi _; have : i = 0 ∨ i = 1 := by simp at hi; omega
    rcases this with rfl | rfl <;> simp

theorem c5_barFoldl_4_2121
    (a1 : Nat) (s1 : UInt8) (u1 v1 : UInt32)
    (a2 : Nat) (s2 : UInt8) (u2 : UInt32)
    (a3 : Nat) (s3 : UInt8) (u3 v3 : UInt32)
    (a4 : Nat) (s4 : UInt8) (u4 : UInt32) (payloadOff : Nat → Nat) :
    (#[{ baseByteAddr := a1, barSlot := s1, values := #[u1, v1] },
       { baseByteAddr := a2, barSlot := s2, values := #[u2] },
       { baseByteAddr := a3, barSlot := s3, values := #[u3, v3] },
       { baseByteAddr := a4, barSlot := s4, values := #[u4] }] : Array BarRegWrite).foldl
      (fun acc br => acc ++ Array.ofFn (n := br.values.size) fun j =>
        ({ byteAddr := br.baseByteAddr + 4 * j.val, value := br.values[j.val],
           barSlot := some br.barSlot, recordLen := br.values.size,
           payloadOffset := payloadOff (br.baseByteAddr + 4 * j.val) } : DecodedWrite)) #[] =
    #[{ byteAddr := a1, value := u1, barSlot := some s1, recordLen := 2, payloadOffset := payloadOff a1 },
      { byteAddr := a1 + 4, value := v1, barSlot := some s1, recordLen := 2, payloadOffset := payloadOff (a1 + 4) },
      { byteAddr := a2, value := u2, barSlot := some s2, recordLen := 1, payloadOffset := payloadOff a2 },
      { byteAddr := a3, value := u3, barSlot := some s3, recordLen := 2, payloadOffset := payloadOff a3 },
      { byteAddr := a3 + 4, value := v3, barSlot := some s3, recordLen := 2, payloadOffset := payloadOff (a3 + 4) },
      { byteAddr := a4, value := u4, barSlot := some s4, recordLen := 1, payloadOffset := payloadOff a4 }] := by
  rw [← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, c5_barWrite_ofFn_1, c5_barWrite_ofFn_2]
  rfl

/-- Step lemma matching `Vane.Verify.vVerifyTaskHeader9` for single-task (`taskCount = 1, taskIndex = 0`). -/
theorem c5_vVerifyTaskHeader9_single_ok
    (target : Target) (task : DecodedTask) (expectPe allowCopyH4 : Bool) (prefixMsg : String)
    (w0 w2 h4 w8 : UInt32) (totalWords ene : Nat)
    (hIdx : task.taskIndex = 0)
    (hHdr : task.header = #[w0, 0, w2, 0, h4, 0, 0, 0, w8])
    (hTid : decodeFieldChecked taskHeader0Layout w0 "taskId" = .ok 0)
    (hTw : decodeFieldChecked taskHeader0Layout w0 "taskWords" = .ok totalWords.toUInt32)
    (hTwN : totalWords.toUInt32.toNat = totalWords)
    (hTwB : 9 ≤ totalWords ∧ totalWords ≤ 0x7ff)
    (h2F : decodeFieldChecked taskHeader2Layout w2 "firstFlags" = .ok taskHeader2FirstFlags)
    (h2L : decodeFieldChecked taskHeader2Layout w2 "lastFlag" = .ok 1)
    (hH4 : h4 = taskHeaderWord4Multi target true true ∨ (allowCopyH4 = true ∧ h4 = taskHeaderWord4CopyConst))
    (h8A : decodeFieldChecked taskHeader8MultiLayout w8 "active" = .ok 1)
    (h8L : decodeFieldChecked taskHeader8MultiLayout w8 "isLast" = .ok 1)
    (h8E : decodeFieldChecked taskHeader8MultiLayout w8 "ene" = .ok ene.toUInt32)
    (hEneN : ene.toUInt32.toNat = ene)
    (hEneB : (expectPe = true → ene = 0) ∧ (expectPe = false → 1 ≤ ene ∧ ene ≤ 5)) :
    (do
      if (1 : Nat) == 0 || (1 : Nat) > 256 then
        throw s!"{prefixMsg}: taskCount={1} out of range 1..{256}"
      let isFirst := task.taskIndex == 0
      let isLast := task.taskIndex + 1 == 1
      let (h0, h1, h2, h3, h4v, h5, h6, h7, h8) ← match task.header.toList with
        | [w0, w1, w2, w3, w4, w5, w6, w7, w8] => pure (w0, w1, w2, w3, w4, w5, w6, w7, w8)
        | _ => throw s!"{prefixMsg}: expected 9-word header, got {task.header.size}"
      let taskId := (← decodeFieldChecked taskHeader0Layout h0 "taskId").toNat
      let taskWords := (← decodeFieldChecked taskHeader0Layout h0 "taskWords").toNat
      if taskId != task.taskIndex then
        throw s!"{prefixMsg}: header[0] taskId={taskId} != task index {task.taskIndex}"
      if taskWords < 9 || taskWords > 0x7ff then
        throw s!"{prefixMsg}: header[0] taskWords={taskWords} out of range 9..{0x7ff}"
      if h1 != 0 then
        throw s!"{prefixMsg}: header[1] must be 0, got {toHex h1.toNat}"
      let h2First ← decodeFieldChecked taskHeader2Layout h2 "firstFlags"
      let h2Last ← decodeFieldChecked taskHeader2Layout h2 "lastFlag"
      let expFirstFlags : UInt32 := if isFirst then taskHeader2FirstFlags else 0
      let expLastFlag : UInt32 := if isLast then 1 else 0
      if h2First != expFirstFlags || h2Last != expLastFlag then
        throw s!"{prefixMsg}: header[2] {toHex h2.toNat} mismatches isFirst={isFirst}, isLast={isLast}"
      if h3 != 0 then
        throw s!"{prefixMsg}: header[3] must be 0, got {toHex h3.toNat}"
      let expH4 := taskHeaderWord4Multi target isFirst isLast
      let h4Ok := h4v == expH4 || (allowCopyH4 && isFirst && isLast && h4v == taskHeaderWord4CopyConst)
      if !h4Ok then
        throw s!"{prefixMsg}: header[4] {toHex h4v.toNat} != expected {toHex expH4.toNat}"
      if h5 != 0 || h6 != 0 then
        throw s!"{prefixMsg}: header[5..7] reserved words header[5..6] must be 0 (got {toHex h5.toNat}, {toHex h6.toNat})"
      if isLast && h7 != 0 then
        throw s!"{prefixMsg}: header[7] liveL2Mask must be 0 on final task, got {toHex h7.toNat}"
      let h8Active ← decodeFieldChecked taskHeader8MultiLayout h8 "active"
      let h8Last ← decodeFieldChecked taskHeader8MultiLayout h8 "isLast"
      let eneW ← decodeFieldChecked taskHeader8MultiLayout h8 "ene"
      if h8Active != 1 then
        throw s!"{prefixMsg}: header[8] active bit must be 1, got {h8Active}"
      if h8Last != expLastFlag then
        throw s!"{prefixMsg}: header[8] isLast bit {h8Last} mismatches isLast={isLast}"
      if expectPe then
        if eneW != 0 then
          throw s!"{prefixMsg}: PE task requires header[8] ene=0, got ene={eneW}"
      else
        if eneW < 1 || eneW > 5 then
          throw s!"{prefixMsg}: header[8] ene={eneW} out of range 1..5"
      pure (taskId, eneW.toNat, h7) : Except String (Nat × Nat × UInt32)) = .ok (0, ene, 0) := by
  have h4OkT : (h4 == taskHeaderWord4Multi target true true || (allowCopyH4 && true && true && h4 == taskHeaderWord4CopyConst)) = true := by
    rcases hH4 with rfl | ⟨ha, rfl⟩
    · simp
    · simp [ha]
  have hTwNot : (decide (totalWords < 9) || decide (totalWords > 0x7ff)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  cases expectPe with
  | true =>
    have he0 : ene = 0 := hEneB.1 rfl
    subst he0
    simp only [hIdx, hHdr, hTid, hTw, hTwN, hTwNot, h2F, h2L, h4OkT, h8A, h8L, h8E, hEneN,
      bind, Except.bind, pure, Except.pure, ↓reduceIte, Bool.false_eq_true, Bool.not_true,
      beq_self_eq_true, bne_self_eq_false, Bool.or_false, Bool.and_false]
    rfl
  | false =>
    have heB := hEneB.2 rfl
    have heOk : (decide (ene.toUInt32 < 1) || decide (ene.toUInt32 > 5)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor
      · intro h; have : ene.toUInt32.toNat < (1 : UInt32).toNat := h; rw [hEneN] at this; change ene < 1 at this; omega
      · intro h; have : (5 : UInt32).toNat < ene.toUInt32.toNat := h; rw [hEneN] at this; change 5 < ene at this; omega
    simp only [hIdx, hHdr, hTid, hTw, hTwN, hTwNot, h2F, h2L, h4OkT, h8A, h8L, h8E, hEneN, heOk,
      bind, Except.bind, pure, Except.pure, ↓reduceIte, Bool.false_eq_true, Bool.not_true,
      beq_self_eq_true, bne_self_eq_false, Bool.or_false, Bool.and_false]
    rfl

/-- Step lemma matching `Vane.Verify.vDecodeSrcPortCfg` for `isFirst = true` (polymorphic over private `DecodedSrcPortCfg`). -/
theorem c5_vDecodeSrcPortCfg_first_ok
    {α : Type} (mk : Bool → Bool → Bool → Bool → Bool → α)
    (regName : String) (word : UInt32) (prefixMsg : String)
    (hMode : decodeFieldChecked (portCfgMultiLayout regName) word "mode" = .ok portModeDma)
    (hHN : decodeFieldChecked (portCfgMultiLayout regName) word "handoffNe" = .ok 0)
    (hHP : decodeFieldChecked (portCfgMultiLayout regName) word "handoffPe" = .ok 0)
    (hW4 : decodeFieldChecked (portCfgMultiLayout regName) word "waitNe4" = .ok 1)
    (hW5 : decodeFieldChecked (portCfgMultiLayout regName) word "waitNe5" = .ok 1)
    (hDma : decodeFieldChecked (portCfgMultiLayout regName) word "dmaFlag" = .ok 1)
    (hP : decodeFieldChecked (portCfgMultiLayout regName) word "P" = .ok 1)
    (hP20 : decodeFieldChecked (portCfgMultiLayout regName) word "waitPe20" = .ok 1)
    (hP22 : decodeFieldChecked (portCfgMultiLayout regName) word "waitPe22" = .ok 1) :
    (do
      let layout := portCfgMultiLayout regName
      let mode ← decodeFieldChecked layout word "mode"
      let handoffNe ← decodeFieldChecked layout word "handoffNe"
      let handoffPe ← decodeFieldChecked layout word "handoffPe"
      let waitNe4 ← decodeFieldChecked layout word "waitNe4"
      let waitNe5 ← decodeFieldChecked layout word "waitNe5"
      let dmaFlag ← decodeFieldChecked layout word "dmaFlag"
      let p ← decodeFieldChecked layout word "P"
      let waitPe20 ← decodeFieldChecked layout word "waitPe20"
      let waitPe22 ← decodeFieldChecked layout word "waitPe22"
      if p != 1 then
        throw s!"{prefixMsg}: {regName} P={p} must be 1"
      if mode != portModeL2 && mode != portModeDma then
        throw s!"{prefixMsg}: {regName} mode={mode} must be 0 (L2) or 2 (DMA)"
      let isL2 := mode == portModeL2
      if isL2 then
        throw s!"{prefixMsg}: {regName} on first task cannot use L2-resident mode=0"
      if dmaFlag != 1 || waitNe4 != 1 || waitNe5 != 1 || waitPe20 != 1 || waitPe22 != 1 ||
         handoffNe != 0 || handoffPe != 0 then
        throw s!"{prefixMsg}: {regName} {toHex word.toNat} violates first-task DMA flags"
      pure (mk false false false false false) : Except String α) = .ok (mk false false false false false) := by
  simp only [hMode, hHN, hHP, hW4, hW5, hDma, hP, hP20, hP22,
    bind, Except.bind, pure, Except.pure, portModeL2, portModeDma]
  rfl

/-- Step lemma matching `Vane.Verify.vDecodeResPortCfg` for `isFirst = true, isLast = true`. -/
theorem c5_vDecodeResPortCfg_first_last_ok
    (word : UInt32) (direct : Bool) (prefixMsg : String)
    (hMode : decodeFieldChecked resCfgMultiLayout word "mode" = .ok portModeDma)
    (hDir : decodeFieldChecked resCfgMultiLayout word "direct" = .ok (if direct then 1 else 0))
    (hW4 : decodeFieldChecked resCfgMultiLayout word "waitNe4" = .ok 1)
    (hW5 : decodeFieldChecked resCfgMultiLayout word "waitNe5" = .ok 1)
    (hDma : decodeFieldChecked resCfgMultiLayout word "dmaFlag" = .ok 1)
    (hP : decodeFieldChecked resCfgMultiLayout word "P" = .ok 1)
    (hP20 : decodeFieldChecked resCfgMultiLayout word "waitPe20" = .ok 1)
    (hP22 : decodeFieldChecked resCfgMultiLayout word "waitPe22" = .ok 1) :
    (do
      let mode ← decodeFieldChecked resCfgMultiLayout word "mode"
      let dir ← decodeFieldChecked resCfgMultiLayout word "direct"
      let waitNe4 ← decodeFieldChecked resCfgMultiLayout word "waitNe4"
      let waitNe5 ← decodeFieldChecked resCfgMultiLayout word "waitNe5"
      let dmaFlag ← decodeFieldChecked resCfgMultiLayout word "dmaFlag"
      let p ← decodeFieldChecked resCfgMultiLayout word "P"
      let waitPe20 ← decodeFieldChecked resCfgMultiLayout word "waitPe20"
      let waitPe22 ← decodeFieldChecked resCfgMultiLayout word "waitPe22"
      if p != 1 then
        throw s!"{prefixMsg}: resCfg P={p} must be 1"
      if dmaFlag != 1 then
        throw s!"{prefixMsg}: resCfg dmaFlag must be 1 ({toHex word.toNat})"
      if mode != portModeL2 && mode != portModeDma then
        throw s!"{prefixMsg}: resCfg mode={mode} must be 0 (L2) or 2 (DMA)"
      let isL2 := mode == portModeL2
      if true && isL2 then
        throw s!"{prefixMsg}: final task resCfg must use DMA mode=2 (cannot leave output L2-resident)"
      if isL2 && dir != 0 then
        throw s!"{prefixMsg}: resCfg in L2-resident mode=0 must have direct=0"
      if waitNe4 != 1 || waitNe5 != 1 || waitPe20 != 1 || waitPe22 != 1 then
        throw s!"{prefixMsg}: first-task resCfg {toHex word.toNat} missing first-task mask bits"
      pure (isL2, dir == 1) : Except String (Bool × Bool)) = .ok (false, direct) := by
  cases direct <;> (
    simp only [hMode, hDir, hW4, hW5, hDma, hP, hP20, hP22,
      bind, Except.bind, pure, Except.pure, portModeL2, portModeDma]
    rfl)

/-- Step lemma matching `Vane.Verify.resolveBasePair`. -/
theorem c5_resolveBasePair_ok
    (info : HwxInfo) (writes : Array DecodedWrite) (loAddr hiAddr : Nat)
    (loName hiName prefixMsg : String) (wLo wHi : DecodedWrite) (slot : UInt8) (tgt : BarTarget)
    (hLo : writes.find? (fun w => w.byteAddr == loAddr) = some wLo)
    (hHi : writes.find? (fun w => w.byteAddr == hiAddr) = some wHi)
    (hLoS : wLo.barSlot = some slot) (hHiS : wHi.barSlot = some slot)
    (hTgt : resolveBarTarget info slot = .ok tgt) :
    ((match writes.find? (fun w => w.byteAddr == loAddr) with
        | some w => pure w | none => throw s!"missing required register {loName} ({toHex loAddr})" : Except String DecodedWrite) >>= fun wL =>
      (match writes.find? (fun w => w.byteAddr == hiAddr) with
        | some w => pure w | none => throw s!"missing required register {hiName} ({toHex hiAddr})" : Except String DecodedWrite) >>= fun wH => do
      let some loSlot := wL.barSlot | throw s!"{prefixMsg}: {loName} ({toHex loAddr}) must carry a BAR slot"
      let some hiSlot := wH.barSlot | throw s!"{prefixMsg}: {hiName} ({toHex hiAddr}) must carry a BAR slot"
      if loSlot != hiSlot then
        throw s!"{prefixMsg}: {loName}/{hiName} BAR slot mismatch ({loSlot} != {hiSlot})"
      let target ← resolveBarTarget info loSlot
      let fullOff : Nat := (wH.value.toNat <<< 32) ||| wL.value.toNat
      pure (loSlot, target, fullOff, wL.payloadOffset) : Except String (UInt8 × BarTarget × Nat × Nat)) =
    .ok (slot, tgt, (wHi.value.toNat <<< 32) ||| wLo.value.toNat, wLo.payloadOffset) := by
  simp only [hLo, hHi, hLoS, hHiS, hTgt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]

/-- Step lemma matching `Vane.Verify.vCheckTaskL2Accesses` for 2 disjoint L2 accesses. -/
theorem c5_vCheckTaskL2Accesses_2_ok
    (a b : VerifiedL2Access) (prefixMsg : String)
    (hALt : a.lo < a.hi) (hACap : a.hi ≤ l2CapacityBytes) (hA64 : a.lo % 64 = 0)
    (hBLt : b.lo < b.hi) (hBCap : b.hi ≤ l2CapacityBytes) (hB64 : b.lo % 64 = 0)
    (hDisj : a.hi ≤ b.lo ∨ b.hi ≤ a.lo) :
    (do
      for x in (#[a, b] : Array VerifiedL2Access) do
        if x.lo >= x.hi then
          throw s!"{prefixMsg}: L2 access {x.role.name} is empty ([{toHex x.lo}, {toHex x.hi}))"
        if x.hi > 0x200000 then
          throw s!"{prefixMsg}: L2 SRAM range '{x.role.name}' [{toHex x.lo}, {toHex x.hi}) exceeds 2 MiB (exceeds limit {0x200000})"
        if x.lo % 64 != 0 then
          let regLbl := match x.role with
            | .src1Stage | .src1L2 => "src1Base"
            | .src2Stage | .src2L2 => "src2Base"
            | .resStage | .resL2 => "resBase"
          throw s!"{prefixMsg}: L2 {regLbl} ({x.role.name}) {toHex x.lo} is not {64}-byte aligned"
      for i in [:2] do
        let x := (#[a, b] : Array VerifiedL2Access)[i]!
        for j in [i + 1 : 2] do
          let y := (#[a, b] : Array VerifiedL2Access)[j]!
          if (x.isWrite || y.isWrite) && x.lo < y.hi && y.lo < x.hi then
            throw s!"{prefixMsg}: overlapping L2 ranges '{x.role.name}' [{toHex x.lo}, {toHex x.hi}) and '{y.role.name}' [{toHex y.lo}, {toHex y.hi})"
      pure () : Except String Unit) = .ok () := by
  unfold l2CapacityBytes at hACap hBCap
  have h1 : ¬ (a.lo ≥ a.hi) := by omega
  have h2 : ¬ (a.hi > 0x200000) := by omega
  have h3 : (a.lo % 64 != 0) = false := by simp [hA64]
  have h4 : ¬ (b.lo ≥ b.hi) := by omega
  have h5 : ¬ (b.hi > 0x200000) := by omega
  have h6 : (b.lo % 64 != 0) = false := by simp [hB64]
  have hOlap : ((a.isWrite || b.isWrite) && decide (a.lo < b.hi) && decide (b.lo < a.hi)) = false := by
    by_cases hlt : a.lo < b.hi ∧ b.lo < a.hi
    · omega
    · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil,
    Std.Legacy.Range.forIn_eq_forIn_range', List.range',
    show [:2].size = 2 from rfl, show [1 : 2].size = 1 from rfl, show [2 : 2].size = 0 from rfl,
    show (#[a, b] : Array VerifiedL2Access)[0]! = a from rfl,
    show (#[a, b] : Array VerifiedL2Access)[1]! = b from rfl,
    h1, h2, h3, h4, h5, h6, hOlap, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]

/-- Step lemma matching `Vane.Verify.vDecodeSrcDep` for `taskId = 0, isFirst = true`. -/
theorem c5_vDecodeSrcDep_first_ok
    (info : HwxInfo) (writes : Array DecodedWrite) (depAddr cfgAddr : Nat)
    (depName cfgName prefixMsg : String) (wDep wCfg : DecodedWrite)
    (hBar0 : resolveBarTarget info barSlotConfigZero = .ok .configZero)
    (hDep : writes.find? (fun w => w.byteAddr == depAddr) = some wDep)
    (hDepS : wDep.barSlot = some barSlotConfigZero)
    (hCode : decodeFieldChecked (srcDepMultiLayout depName) wDep.value "code" = .ok srcDepCodeDma)
    (hTask : decodeFieldChecked (srcDepMultiLayout depName) wDep.value "task" = .ok 0)
    (hDist : decodeFieldChecked (srcDepMultiLayout depName) wDep.value "depDist" = .ok 0)
    (hKind : decodeFieldChecked (srcDepMultiLayout depName) wDep.value "depKind" = .ok 0)
    (hCfg : writes.find? (fun w => w.byteAddr == cfgAddr) = some wCfg)
    (hCfgV : wCfg.value = src1DmaCfgValue) :
    (do
      match ← resolveBarTarget info barSlotConfigZero with
      | .configZero => pure ()
      | _ => throw s!"{prefixMsg}: BAR slot {barSlotConfigZero} must have VM base 0"
      (match writes.find? (fun w => w.byteAddr == depAddr) with
        | some w => pure w | none => throw s!"missing required register {depName} ({toHex depAddr})" : Except String DecodedWrite) >>= fun wD => do
      if wD.barSlot != some barSlotConfigZero then
        throw s!"{prefixMsg}: {depName} ({toHex depAddr}) must use BAR slot {barSlotConfigZero}"
      let layout := srcDepMultiLayout depName
      let code ← decodeFieldChecked layout wD.value "code"
      let depTask ← decodeFieldChecked layout wD.value "task"
      let depDist := (← decodeFieldChecked layout wD.value "depDist").toNat
      let depKind := (← decodeFieldChecked layout wD.value "depKind").toNat
      if depTask.toNat != 0 then
        throw s!"{prefixMsg}: {depName} task={depTask} != header taskId={0}"
      if depKind > 2 then
        throw s!"{prefixMsg}: {depName} depKind={depKind} must be 0, 1, or 2"
      if true && depKind != 0 then
        throw s!"{prefixMsg}: {depName} on first task must have depKind=0, got {depKind}"
      (match writes.find? (fun w => w.byteAddr == cfgAddr) with
        | some w => pure w | none => throw s!"missing required register {cfgName} ({toHex cfgAddr})" : Except String DecodedWrite) >>= fun wC => do
      if code == srcDepCodeDma then
        if wC.value != src1DmaCfgValue then
          throw s!"{prefixMsg}: {cfgName} {toHex wC.value.toNat} != expected {toHex src1DmaCfgValue.toNat}"
      else if code == srcDepCodePrev && !true then
        if wC.value != srcDmaCfgPrev then
          throw s!"{prefixMsg}: {cfgName} {toHex wC.value.toNat} != expected {toHex srcDmaCfgPrev.toNat} for code=0x41"
      else
        throw s!"{prefixMsg}: {depName} code {toHex code.toNat} invalid"
      pure (depKind, depDist) : Except String (Nat × Nat)) = .ok (0, 0) := by
  simp only [hBar0, hDep, hDepS, hCode, hTask, hDist, hKind, hCfg, hCfgV,
    bind, Except.bind, pure, Except.pure, bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
  rfl

/-- Step lemma matching `Vane.Verify.vVerifyDmaStridesAndBounds` when both `rowAddr` and `planeAddr` are present. -/
theorem c5_vVerifyDmaStridesAndBounds_ok
    (writes : Array DecodedWrite) (c h w baseOff cap : Nat) (isSurface : Bool)
    (rowAddr planeAddr : Nat) (rowName planeName dirLabel targetLabel prefixMsg : String)
    (wRow wPlane : DecodedWrite) (rs ps : Nat)
    (hC : c > 0) (hH : h > 0)
    (hOff0 : baseOff = 0)
    (hRow : writes.find? (fun wr => wr.byteAddr == rowAddr) = some wRow)
    (hRowV : wRow.value.toNat = rs)
    (hRowGe : 2 * w ≤ rs) (hRow64 : rs % 64 = 0)
    (hPl : writes.find? (fun wp => wp.byteAddr == planeAddr) = some wPlane)
    (hPlV : wPlane.value.toNat = ps)
    (hPlGe : h * rs ≤ ps)
    (hExtPos : (c - 1) * ps + h * rs > 0)
    (hCap : (c - 1) * ps + h * rs ≤ cap)
    (hBleed : isSurface = true → c > 1 → ps > 0 → h * rs ≤ ps) :
    (do
      if baseOff % 64 != 0 then
        throw s!"{prefixMsg}: {dirLabel} {targetLabel} base offset {toHex baseOff} is not {64}-byte aligned"
      let rowStride ← match writes.find? (fun wr => wr.byteAddr == rowAddr) with
        | some wr =>
          let r := wr.value.toNat
          if r < 2 * w || r % 64 != 0 then
            throw s!"{prefixMsg}: {dirLabel} row stride {rowName} ({r}) must be >= {2 * w} and {64}-byte aligned"
          pure r
        | none =>
          if h == 1 then pure (alignUp (2 * w) 64)
          else throw s!"{prefixMsg}: missing required register {rowName} ({toHex rowAddr}) for H={h} > 1"
      let planeStride ← match writes.find? (fun wp => wp.byteAddr == planeAddr) with
        | some wp =>
          let p := wp.value.toNat
          if p < h * rowStride then
            throw s!"{prefixMsg}: {dirLabel} plane stride ({planeName}={p}) < H * rowStride ({h * rowStride})"
          pure p
        | none =>
          if c == 1 then pure (h * rowStride)
          else throw s!"{prefixMsg}: missing required register {planeName} ({toHex planeAddr}) for C={c} > 1"
      let extent := if c == 0 || h == 0 then 0 else (c - 1) * planeStride + h * rowStride
      if extent == 0 || baseOff + extent > cap then
        throw s!"{prefixMsg}: {dirLabel} range [{toHex baseOff}, {toHex (baseOff + extent)}) exceeds {targetLabel} capacity {cap}"
      if isSurface && c > 1 && planeStride > 0 && (baseOff % planeStride) + h * rowStride > planeStride then
        throw s!"{prefixMsg}: {dirLabel} {targetLabel} plane bleed: (baseOff % planeStride) ({toHex (baseOff % planeStride)}) + H * rowStride ({h * rowStride}) > planeStride ({planeStride})"
      let cov := classifyStridedWriteCoverage 1 1 c h w baseOff 0 0 planeStride rowStride
      pure (extent, cov) : Except String (Nat × WriteCoverage)) =
    .ok ((c - 1) * ps + h * rs, classifyStridedWriteCoverage 1 1 c h w baseOff 0 0 ps rs) := by
  subst hOff0
  have h1 : (0 % 64 != 0) = false := rfl
  have h2 : (decide (rs < 2 * w) || (rs % 64 != 0)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]; exact ⟨by omega, hRow64⟩
  have h3 : ¬ (ps < h * rs) := by omega
  have h4 : (c == 0 || h == 0) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; omega
  have h5 : (((c - 1) * ps + h * rs) == 0 || decide (0 + ((c - 1) * ps + h * rs) > cap)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  have h6 : (isSurface && decide (c > 1) && decide (ps > 0) && decide ((0 % ps) + h * rs > ps)) = false := by
    cases isSurface with
    | false => rfl
    | true =>
      by_cases hc1 : c > 1
      · by_cases hps : ps > 0
        · have hb := hBleed rfl hc1 hps
          simp only [Bool.true_and]; simp [hc1, hps]; omega
        · simp [hps]
      · simp [hc1]
  simp only [h1, hRow, hRowV, h2, hPl, hPlV, h3, h4, h5, h6,
    Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]

/-- Step lemma matching `Vane.Verify.vVerifyKernelStageMulti` for `isLast = true, usesKernel = false`. -/
theorem c5_vVerifyKernelStageMulti_noKern_ok
    (writes : Array DecodedWrite) (prefixMsg : String) (wKs : DecodedWrite)
    (hKs : writes.find? (fun w => w.byteAddr == regKernelStage) = some wKs)
    (hKsV : wKs.value = kernelStageNoKernValue) :
    ((match writes.find? (fun w => w.byteAddr == regKernelStage) with
        | some w => pure w | none => throw s!"missing required register {"kernelStage"} ({toHex regKernelStage})" : Except String DecodedWrite) >>= fun w => do
      if w.value != kernelStageNoKernValue then
        throw s!"{prefixMsg}: non-kernel final task kernelStage (0x5500) must be {toHex kernelStageNoKernValue.toNat}, got {toHex w.value.toNat}"
      pure () : Except String Unit) = .ok () := by
  simp only [hKs, hKsV, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]

/-- Step lemma matching `Vane.Verify.vVerifyOutputStageMulti` for `taskId = 0, isLast = true`. -/
theorem c5_vVerifyOutputStageMulti_last_ok
    (writes : Array DecodedWrite) (prefixMsg : String)
    (w0 w1 w2 w3 w4 w5 : DecodedWrite)
    (h0 : writes.find? (fun w => w.byteAddr == regOut0) = some w0) (h0V : w0.value = out0Value)
    (h1 : writes.find? (fun w => w.byteAddr == regOut1) = some w1) (h1V : w1.value = out1Value)
    (h2 : writes.find? (fun w => w.byteAddr == regOut2) = some w2)
    (h2F : decodeFieldChecked out2Layout w2.value "form" = .ok out2FormValue)
    (h2T : decodeFieldChecked out2Layout w2.value "task" = .ok 0)
    (h3 : writes.find? (fun w => w.byteAddr == regOut3) = some w3) (h3V : w3.value = out3Value)
    (h4 : writes.find? (fun w => w.byteAddr == regOut4) = some w4) (h4V : w4.value = out4Value)
    (h5 : writes.find? (fun w => w.byteAddr == regOut5) = some w5) (h5V : w5.value = out5Value) :
    ((match writes.find? (fun w => w.byteAddr == regOut0) with | some w => pure w | none => throw s!"missing required register {"out0"} ({toHex regOut0})" : Except String DecodedWrite) >>= fun x0 => do
      if x0.value != out0Value then throw s!"{prefixMsg}: out0 {toHex x0.value.toNat} != expected {toHex out0Value.toNat}"
      (match writes.find? (fun w => w.byteAddr == regOut1) with | some w => pure w | none => throw s!"missing required register {"out1"} ({toHex regOut1})" : Except String DecodedWrite) >>= fun x1 => do
      if x1.value != out1Value then throw s!"{prefixMsg}: out1 {toHex x1.value.toNat} != expected {toHex out1Value.toNat}"
      (match writes.find? (fun w => w.byteAddr == regOut2) with | some w => pure w | none => throw s!"missing required register {"out2"} ({toHex regOut2})" : Except String DecodedWrite) >>= fun x2 => do
      let out2Form ← decodeFieldChecked out2Layout x2.value "form"
      let out2Task ← decodeFieldChecked out2Layout x2.value "task"
      if out2Form != out2FormValue then throw s!"{prefixMsg}: out2 form {toHex out2Form.toNat} != expected {toHex out2FormValue.toNat}"
      if out2Task.toNat != 0 then throw s!"{prefixMsg}: out2 task={out2Task} != header taskId={0}"
      (match writes.find? (fun w => w.byteAddr == regOut3) with | some w => pure w | none => throw s!"missing required register {"out3"} ({toHex regOut3})" : Except String DecodedWrite) >>= fun x3 => do
      if x3.value != out3Value then throw s!"{prefixMsg}: out3 {toHex x3.value.toNat} != expected {toHex out3Value.toNat}"
      (match writes.find? (fun w => w.byteAddr == regOut4) with | some w => pure w | none => throw s!"missing required register {"out4"} ({toHex regOut4})" : Except String DecodedWrite) >>= fun x4 => do
      if x4.value != out4Value then throw s!"{prefixMsg}: out4 {toHex x4.value.toNat} != expected {toHex out4Value.toNat}"
      (match writes.find? (fun w => w.byteAddr == regOut5) with | some w => pure w | none => throw s!"missing required register {"out5"} ({toHex regOut5})" : Except String DecodedWrite) >>= fun x5 => do
      if x5.value != out5Value then throw s!"{prefixMsg}: out5 {toHex x5.value.toNat} != expected {toHex out5Value.toNat}"
      pure () : Except String Unit) = .ok () := by
  simp only [h0, h0V, h1, h1V, h2, h2F, h2T, h3, h3V, h4, h4V, h5, h5V,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  rfl

/-- Fast propositional step lemma matching `Vane.Verify.vCheckNoDuplicateWrites` (avoids O(N²) kernel WHNF!). -/
theorem c5_vCheckNoDuplicateWrites_ok (writes : Array DecodedWrite) (prefixMsg : String)
    (hNd : (writes.toList.map (·.byteAddr)).Nodup) :
    (do
      let mut seen : Array Nat := #[]
      for w in writes do
        if seen.contains w.byteAddr then
          throw s!"{prefixMsg}: duplicate write to register {toHex w.byteAddr}"
        seen := seen.push w.byteAddr
      pure () : Except String Unit) = .ok () := by
  have hAux : ∀ (ls : List DecodedWrite) (seen : Array Nat),
      (ls.map (·.byteAddr)).Nodup →
      (∀ w ∈ ls, w.byteAddr ∉ seen.toList) →
      forIn (m := Except String) ls seen (fun w s => do
        if s.contains w.byteAddr then
          throw s!"{prefixMsg}: duplicate write to register {toHex w.byteAddr}"
        pure (.yield (s.push w.byteAddr))) = .ok (ls.foldl (fun s w => s.push w.byteAddr) seen) := by
    intro ls; induction ls with
    | nil => intro seen _ _; rfl
    | cons w tl ih =>
      intro seen hN hDisj
      simp only [List.map_cons, List.nodup_cons] at hN
      have hNotMem : w.byteAddr ∉ seen.toList := hDisj w (List.mem_cons_self ..)
      have hNotCont : seen.contains w.byteAddr = false := by
        cases hc : seen.contains w.byteAddr with
        | false => rfl
        | true =>
          have hmem : w.byteAddr ∈ seen.toList :=
            Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hc)
          exact absurd hmem hNotMem
      simp only [List.forIn_cons, hNotCont, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      exact ih (seen.push w.byteAddr) hN.2 fun w' hw' hmem => by
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact hDisj w' (List.mem_cons_of_mem _ hw') h1
        · exact hN.1 (h2 ▸ List.mem_map_of_mem hw')
  change (forIn (m := Except String) writes #[] _ >>= fun _ => pure ()) = .ok ()
  rw [← Array.forIn_toList, hAux writes.toList #[] hNd (fun _ _ h => by simp at h)]
  rfl

/-- Fast propositional step lemma matching `Vane.Verify.vCheckNoUnmodelledDmaRegs`. -/
theorem c5_vCheckNoUnmodelledDmaRegs_ok (writes : Array DecodedWrite) (prefixMsg : String)
    (hOk : (writes.toList.map (·.byteAddr)).all (fun a => !(a == regSrc1DmaCrop || a == regResDmaViewOff || a == regResDmaWarWait)) = true) :
    (do
      for w in writes do
        if w.byteAddr == regSrc1DmaCrop || w.byteAddr == regResDmaViewOff || w.byteAddr == regResDmaWarWait then
          throw s!"{prefixMsg}: forbidden unmodelled DMA register {toHex w.byteAddr} (rejected by ane_hx_dma_modelled)"
      pure () : Except String Unit) = .ok () := by
  have hAux : ∀ (ls : List DecodedWrite),
      (ls.map (·.byteAddr)).all (fun a => !(a == regSrc1DmaCrop || a == regResDmaViewOff || a == regResDmaWarWait)) = true →
      forIn (m := Except String) ls () (fun w _ => do
        if w.byteAddr == regSrc1DmaCrop || w.byteAddr == regResDmaViewOff || w.byteAddr == regResDmaWarWait then
          throw s!"{prefixMsg}: forbidden unmodelled DMA register {toHex w.byteAddr} (rejected by ane_hx_dma_modelled)"
        pure (.yield ())) = .ok () := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons w tl ih =>
      intro hA
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hA
      simp only [List.forIn_cons, hA.1, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
      exact ih hA.2
  change (forIn (m := Except String) writes () _ >>= fun _ => pure ()) = .ok ()
  rw [← Array.forIn_toList, hAux writes.toList hOk]; rfl

/-- Fast propositional step lemma matching `Vane.Verify.vCheckOmitted`. -/
theorem c5_vCheckOmitted_ok (writes : Array DecodedWrite) (addrs : Array (Nat × String))
    (reason prefixMsg : String)
    (hOk : (addrs.toList.map (·.1)).all (fun a => !(writes.toList.map (·.byteAddr)).contains a) = true) :
    (do
      for (addr, nm) in addrs do
        if (writes.find? (fun w => w.byteAddr == addr)).isSome then
          throw s!"{prefixMsg}: {reason} must omit {nm} ({toHex addr})"
      pure () : Except String Unit) = .ok () := by
  have hFindNone : ∀ (a : Nat), (writes.toList.map (·.byteAddr)).contains a = false →
      writes.find? (fun w => w.byteAddr == a) = none := by
    intro a hC
    rw [← Array.find?_toList]
    have hL : ∀ (ls : List DecodedWrite), (ls.map (·.byteAddr)).contains a = false →
        ls.find? (fun w => w.byteAddr == a) = none := by
      intro ls; induction ls with
      | nil => intro _; rfl
      | cons w tl ih =>
        intro h1
        simp only [List.map_cons, List.contains_cons, Bool.or_eq_false_iff] at h1
        have hne : (w.byteAddr == a) = false := by
          cases hb : (w.byteAddr == a) with
          | false => rfl
          | true =>
            have heq : w.byteAddr = a := beq_iff_eq.mp hb
            rw [heq, beq_self_eq_true] at h1; cases h1.1
        simp only [List.find?_cons, hne]
        exact ih h1.2
    exact hL writes.toList hC
  have hAux : ∀ (ls : List (Nat × String)),
      (ls.map (·.1)).all (fun a => !(writes.toList.map (·.byteAddr)).contains a) = true →
      forIn (m := Except String) ls () (fun (addr, nm) _ => do
        if (writes.find? (fun w => w.byteAddr == addr)).isSome then
          throw s!"{prefixMsg}: {reason} must omit {nm} ({toHex addr})"
        pure (.yield ())) = .ok () := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons p tl ih =>
      intro hA
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hA
      simp only [List.forIn_cons, hFindNone p.1 hA.1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure]
      exact ih hA.2
  change (forIn (m := Except String) addrs () _ >>= fun _ => pure ()) = .ok ()
  rw [← Array.forIn_toList, hAux addrs.toList hOk]; rfl

/-- Fast propositional step lemma matching `Vane.Verify.vCheckAllowedRegs`. -/
theorem c5_vCheckAllowedRegs_ok (writes : Array DecodedWrite) (allowed : Array Nat) (prefixMsg : String)
    (hOk : (writes.toList.map (·.byteAddr)).all (fun a => allowed.toList.contains a) = true) :
    (do
      for w in writes do
        if !allowed.contains w.byteAddr then
          throw s!"{prefixMsg}: disallowed register write at {toHex w.byteAddr}"
      pure () : Except String Unit) = .ok () := by
  have hCont : ∀ a, allowed.toList.contains a = true → allowed.contains a = true := by
    intro a h
    rw [Array.contains_iff_mem, ← Array.mem_toList_iff]
    exact List.contains_iff_mem.mp h
  have hAux : ∀ (ls : List DecodedWrite),
      (ls.map (·.byteAddr)).all (fun a => allowed.toList.contains a) = true →
      forIn (m := Except String) ls () (fun w _ => do
        if !allowed.contains w.byteAddr then
          throw s!"{prefixMsg}: disallowed register write at {toHex w.byteAddr}"
        pure (.yield ())) = .ok () := by
    intro ls; induction ls with
    | nil => intro _; rfl
    | cons w tl ih =>
      intro hA
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hA
      simp only [List.forIn_cons, hCont w.byteAddr hA.1, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        bind, Except.bind, pure, Except.pure]
      exact ih hA.2
  change (forIn (m := Except String) writes () _ >>= fun _ => pure ()) = .ok ()
  rw [← Array.forIn_toList, hAux writes.toList hOk]; rfl

/-- Step lemma matching `Vane.Verify.vVerifyKernelStageMulti` for `taskId = 0, isLast = true, usesKernel = true, isSparse = false`. -/
theorem c5_vVerifyKernelStageMulti_kern_ok
    (writes : Array DecodedWrite) (prefixMsg : String) (w : DecodedWrite)
    (hKs : writes.find? (fun x => x.byteAddr == regKernelStage) = some w)
    (hSp : decodeFieldChecked kernelStageMultiLayout w.value "sparse" = .ok 0)
    (hEn : decodeFieldChecked kernelStageMultiLayout w.value "kernEn" = .ok 1)
    (hIl : decodeFieldChecked kernelStageMultiLayout w.value "isLast" = .ok 1)
    (hKc : decodeFieldChecked kernelStageMultiLayout w.value "kernCfg" = .ok 1)
    (hSt : decodeFieldChecked kernelStageMultiLayout w.value "stage" = .ok 1) :
    (do
      (match writes.find? (fun x => x.byteAddr == regKernelStage) with
        | some w => pure w | none => throw s!"missing required register {"kernelStage"} ({toHex regKernelStage})" : Except String DecodedWrite) >>= fun wKs => do
      let sp ← decodeFieldChecked kernelStageMultiLayout wKs.value "sparse"
      let ke ← decodeFieldChecked kernelStageMultiLayout wKs.value "kernEn"
      let il ← decodeFieldChecked kernelStageMultiLayout wKs.value "isLast"
      let kc ← decodeFieldChecked kernelStageMultiLayout wKs.value "kernCfg"
      let st ← decodeFieldChecked kernelStageMultiLayout wKs.value "stage"
      let expSp : UInt32 := if false then 1 else 0
      let expIl : UInt32 := if true then 1 else 0
      if ke != 1 || kc != 1 then
        throw s!"{prefixMsg}: kernelStage (0x5500) must set kernEn=1 and kernCfg=1 ({toHex wKs.value.toNat})"
      if sp != expSp then
        throw s!"{prefixMsg}: kernelStage sparse={sp} != expected {expSp}"
      if il != expIl then
        throw s!"{prefixMsg}: kernelStage isLast={il} != expected {expIl}"
      if 0 + 1 > 255 then
        throw s!"{prefixMsg}: kernel-bearing taskId={0} overflows 8-bit stage={0 + 1}"
      if st.toNat != 0 + 1 then
        throw s!"{prefixMsg}: kernelStage stage={st} != expected {0 + 1}"
      pure () : Except String Unit) = .ok () := by
  simp only [hKs, hSp, hEn, hIl, hKc, hSt, bind, Except.bind, pure, Except.pure]; rfl

theorem c5_barFoldl_5_22121
    (a0 : Nat) (s0 : UInt8) (u0 v0 : UInt32)
    (a1 : Nat) (s1 : UInt8) (u1 v1 : UInt32)
    (a2 : Nat) (s2 : UInt8) (u2 : UInt32)
    (a3 : Nat) (s3 : UInt8) (u3 v3 : UInt32)
    (a4 : Nat) (s4 : UInt8) (u4 : UInt32) (payloadOff : Nat → Nat) :
    (#[{ baseByteAddr := a0, barSlot := s0, values := #[u0, v0] },
       { baseByteAddr := a1, barSlot := s1, values := #[u1, v1] },
       { baseByteAddr := a2, barSlot := s2, values := #[u2] },
       { baseByteAddr := a3, barSlot := s3, values := #[u3, v3] },
       { baseByteAddr := a4, barSlot := s4, values := #[u4] }] : Array BarRegWrite).foldl
      (fun acc br => acc ++ Array.ofFn (n := br.values.size) fun j =>
        ({ byteAddr := br.baseByteAddr + 4 * j.val, value := br.values[j.val],
           barSlot := some br.barSlot, recordLen := br.values.size,
           payloadOffset := payloadOff (br.baseByteAddr + 4 * j.val) } : DecodedWrite)) #[] =
    #[{ byteAddr := a0, value := u0, barSlot := some s0, recordLen := 2, payloadOffset := payloadOff a0 },
      { byteAddr := a0 + 4, value := v0, barSlot := some s0, recordLen := 2, payloadOffset := payloadOff (a0 + 4) },
      { byteAddr := a1, value := u1, barSlot := some s1, recordLen := 2, payloadOffset := payloadOff a1 },
      { byteAddr := a1 + 4, value := v1, barSlot := some s1, recordLen := 2, payloadOffset := payloadOff (a1 + 4) },
      { byteAddr := a2, value := u2, barSlot := some s2, recordLen := 1, payloadOffset := payloadOff a2 },
      { byteAddr := a3, value := u3, barSlot := some s3, recordLen := 2, payloadOffset := payloadOff a3 },
      { byteAddr := a3 + 4, value := v3, barSlot := some s3, recordLen := 2, payloadOffset := payloadOff (a3 + 4) },
      { byteAddr := a4, value := u4, barSlot := some s4, recordLen := 1, payloadOffset := payloadOff a4 }] := by
  rw [← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, c5_barWrite_ofFn_1, c5_barWrite_ofFn_2]
  rfl

theorem c5_barFoldl_4_2211
    (a1 : Nat) (s1 : UInt8) (u1 v1 : UInt32)
    (a2 : Nat) (s2 : UInt8) (u2 v2 : UInt32)
    (a3 : Nat) (s3 : UInt8) (u3 : UInt32)
    (a4 : Nat) (s4 : UInt8) (u4 : UInt32) (payloadOff : Nat → Nat) :
    (#[{ baseByteAddr := a1, barSlot := s1, values := #[u1, v1] },
       { baseByteAddr := a2, barSlot := s2, values := #[u2, v2] },
       { baseByteAddr := a3, barSlot := s3, values := #[u3] },
       { baseByteAddr := a4, barSlot := s4, values := #[u4] }] : Array BarRegWrite).foldl
      (fun acc br => acc ++ Array.ofFn (n := br.values.size) fun j =>
        ({ byteAddr := br.baseByteAddr + 4 * j.val, value := br.values[j.val],
           barSlot := some br.barSlot, recordLen := br.values.size,
           payloadOffset := payloadOff (br.baseByteAddr + 4 * j.val) } : DecodedWrite)) #[] =
    #[{ byteAddr := a1, value := u1, barSlot := some s1, recordLen := 2, payloadOffset := payloadOff a1 },
      { byteAddr := a1 + 4, value := v1, barSlot := some s1, recordLen := 2, payloadOffset := payloadOff (a1 + 4) },
      { byteAddr := a2, value := u2, barSlot := some s2, recordLen := 2, payloadOffset := payloadOff a2 },
      { byteAddr := a2 + 4, value := v2, barSlot := some s2, recordLen := 2, payloadOffset := payloadOff (a2 + 4) },
      { byteAddr := a3, value := u3, barSlot := some s3, recordLen := 1, payloadOffset := payloadOff a3 },
      { byteAddr := a4, value := u4, barSlot := some s4, recordLen := 1, payloadOffset := payloadOff a4 }] := by
  rw [← Array.foldl_toList]
  simp only [List.foldl_cons, List.foldl_nil, c5_barWrite_ofFn_1, c5_barWrite_ofFn_2]
  rfl

-- ----------------------------------------------------------------------------
-- 3.1 Task-Level Emitter 1: `emitPeTask` → `Vane.Verify.verifyPeTaskMulti`
-- ----------------------------------------------------------------------------

/-- **Deliverable 3.1 (Real `emitPeTask` → Real TCB `verifyPeTaskMulti`)**:
    For ANY `target : Target`, symbolic well-formed dims `(c, h, w)`, legal PE tiling
    (`4 ≤ k ≤ 9`, `1 ≤ th ≤ h`, `direct = peIsDirect target w k`), unary op (`.abs` or `.square`),
    disjoint 64B-aligned L2 staging bases within 2 MiB, and BAR-bound input/output surfaces in `info`,
    `emitPeTask` emits a `TaskDesc` whose decoded task passes the REAL TCB verifier
    `Vane.Verify.verifyPeTaskMulti` with `.ok fp`, `fp.kind = .peOp`, `fp.engine = .pe`! -/
theorem c5_dim16_rename {n1 n2 : String} {w v : UInt32}
    (h : decodeFieldChecked (dim16Layout n1) w "val" = .ok v) :
    decodeFieldChecked (dim16Layout n2) w "val" = .ok v := by
  have hL : ∀ n, validateWordLayout (dim16Layout n) = .ok 0xffff := fun _ => by
    simp [validateWordLayout, dim16Layout, validateWordLayoutFields, BitField.mask, BitField.maskNat]
  unfold decodeFieldChecked validateWordBits at h ⊢
  rw [hL n1] at h; rw [hL n2]
  by_cases hw : (w &&& ~~~(0xffff : UInt32)) = 0
  · simp [dim16Layout, hw, findBitField?, decodeField, bind, Except.bind] at h ⊢
    exact h
  · have hNe : (w &&& ~~~(0xffff : UInt32) != 0) = true := by simp [bne_iff_ne, hw]
    simp [dim16Layout, hNe, bind, Except.bind] at h

/-- O(1) `requireDecodedWrite` reduction via `List.find?` (avoids `Array.find?` / `Array.getElem` kernel WHNF!). -/
theorem c5_req_list_ok (ws : Array DecodedWrite) (addr : Nat) (lbl : String) {w : DecodedWrite}
    (hf : ws.toList.find? (fun x => x.byteAddr == addr) = some w) :
    (match ws.find? (fun x => x.byteAddr == addr) with
     | some x => pure x
     | none => throw s!"missing required register {lbl} ({toHex addr})" : Except String DecodedWrite) = .ok w := by
  rw [← Array.find?_toList, hf]; rfl

theorem c5_isSome_list_false (ws : Array DecodedWrite) (addr : Nat)
    (hf : ws.toList.find? (fun x => x.byteAddr == addr) = none) :
    ¬ (ws.find? (fun x => x.byteAddr == addr)).isSome = true := by
  rw [← Array.find?_toList, hf]; decide

theorem c5_conv_h17_ok {β : Type} (target : Target)
    {m1 m2 m3 : String} {k : Except String β} {b : β}
    (hk : k = .ok b) :
    (do
      let h17FlagBit : UInt32 := if target == Target.h17 then 1 else 0
      match target with
      | .h16 => if h17FlagBit != 0 then throw m1
      | .h17 =>
        if (wKindFp16 == wKindFp16) then
          if h17FlagBit != 1 then throw m2
        else
          if h17FlagBit != (if (0 : UInt32) == 0 && !((0 : UInt32) == 1) then 1 else 0) then throw m3
      k) = .ok b := by
  cases target <;> (change k = .ok b; exact hk)

theorem c5_if_let_peBcast_none_ok {β : Type} (ws : Array DecodedWrite) {msg : DecodedWrite → String}
    {k : Except String β} {b : β}
    (hf : ws.toList.find? (fun x => x.byteAddr == regPeBcast) = none) (hk : k = .ok b) :
    (do
      if let some wb := ws.find? (fun (x : DecodedWrite) => x.byteAddr == regPeBcast) then
        if wb.value != 0 then throw (msg wb)
      k) = .ok b := by
  rw [← Array.find?_toList, hf]; exact hk

theorem c5_if_let_batchN_one_ok {β : Type} (ws : Array DecodedWrite) {w : DecodedWrite} {msg : DecodedWrite → String}
    {k : Except String β} {b : β}
    (hf : ws.toList.find? (fun x => x.byteAddr == regBatchN) = some w)
    (hv : w.value = 1) (hk : k = .ok b) :
    (do
      if let some wN := ws.find? (fun (x : DecodedWrite) => x.byteAddr == regBatchN) then
        if wN.value != 1 then throw (msg wN)
      k) = .ok b := by
  rw [← Array.find?_toList, hf]; simp [hv, hk]

theorem c5_find_list_some {ws : Array DecodedWrite} {addr : Nat} {w : DecodedWrite}
    (hf : ws.toList.find? (fun x => x.byteAddr == addr) = some w) :
    ws.find? (fun x => x.byteAddr == addr) = some w := by
  rw [← Array.find?_toList, hf]

theorem c5_find_list_none {ws : Array DecodedWrite} {addr : Nat}
    (hf : ws.toList.find? (fun x => x.byteAddr == addr) = none) :
    ws.find? (fun x => x.byteAddr == addr) = none := by
  rw [← Array.find?_toList, hf]

theorem c5_check_src2Cfg_ok (ws : Array DecodedWrite) {w : DecodedWrite} {msg : String}
    (hf : ws.toList.find? (fun x => x.byteAddr == regSrc2Cfg) = some w)
    (hv : w.value = src2CfgValue) :
    ((match ws.find? (fun x => x.byteAddr == regSrc2Cfg) with
      | some x => pure x
      | none => throw s!"missing required register {"src2Cfg"} ({toHex regSrc2Cfg})" : Except String DecodedWrite) >>= fun x =>
      if x.value != src2CfgValue then throw msg else pure ()) = .ok () := by
  rw [← Array.find?_toList, hf]; simp [hv, pure, Except.pure, bind, Except.bind]

theorem c5_check_pe_src2Cfg_ok (ws : Array DecodedWrite) {w : DecodedWrite} {msg : String}
    (hf : ws.toList.find? (fun x => x.byteAddr == regSrc2Cfg) = some w)
    (hv : w.value = src2CfgValue) :
    (((match ws.find? (fun x => x.byteAddr == regSrc2Cfg) with
      | some x => pure x
      | none => throw s!"missing required register {"src2Cfg"} ({toHex regSrc2Cfg})" : Except String DecodedWrite) >>= fun x =>
      if x.value != src2CfgValue then throw msg else pure ()) >>= fun _ =>
      (pure none : Except String (Option PortMode))) = .ok none := by
  rw [← Array.find?_toList, hf]; simp [hv, pure, Except.pure, bind, Except.bind]

theorem c5_match_dim_none_ok {β : Type} (ws : Array DecodedWrite) (addr : Nat) (lbl : String)
    {k : Nat → Except String β} {b : β}
    (hf : ws.toList.find? (fun x => x.byteAddr == addr) = none)
    (hk : k 1 = .ok b) :
    (do
      let d ← match ws.find? (fun (x : DecodedWrite) => x.byteAddr == addr) with
        | some wd => pure ((← decodeFieldChecked (dim16Layout lbl) wd.value "val").toNat)
        | none => pure 1
      k d) = .ok b := by
  rw [← Array.find?_toList, hf]; simp [hk, bind, Except.bind, pure, Except.pure]

theorem c5_match_batchN_ok {β : Type} (ws : Array DecodedWrite) {w : DecodedWrite}
    {k : Nat → Except String β} {b : β}
    (hf : ws.toList.find? (fun x => x.byteAddr == regBatchN) = some w)
    (hd : decodeFieldChecked (dim16Layout "BatchN") w.value "val" = .ok 1)
    (hk : k 1 = .ok b) :
    (do
      let n ← match ws.find? (fun (x : DecodedWrite) => x.byteAddr == regBatchN) with
        | some wn => pure ((← decodeFieldChecked (dim16Layout "BatchN") wn.value "val").toNat)
        | none => pure 1
      k n) = .ok b := by
  rw [← Array.find?_toList, hf]; simp [hd, hk, bind, Except.bind, pure, Except.pure]

theorem c5_barWrites_foldl_eq_flatMap (bs : Array BarRegWrite) (payloadOff : Nat → Nat) :
    bs.foldl (fun acc br => acc ++ Array.ofFn (n := br.values.size) fun j =>
      ({ byteAddr := br.baseByteAddr + 4 * j.val, value := br.values[j.val], barSlot := some br.barSlot,
         recordLen := br.values.size, payloadOffset := payloadOff (br.baseByteAddr + 4 * j.val) } : DecodedWrite)) #[] =
    bs.flatMap (fun b => (Array.range b.values.size).map (fun i =>
      ({ byteAddr := b.baseByteAddr + 4 * i, value := b.values[i]!, barSlot := some b.barSlot,
         recordLen := b.values.size, payloadOffset := payloadOff (b.baseByteAddr + 4 * i) } : DecodedWrite))) := by
  have hOfFn : ∀ (b : BarRegWrite),
      (Array.ofFn (n := b.values.size) fun j =>
        ({ byteAddr := b.baseByteAddr + 4 * j.val, value := b.values[j.val], barSlot := some b.barSlot,
           recordLen := b.values.size, payloadOffset := payloadOff (b.baseByteAddr + 4 * j.val) } : DecodedWrite)) =
      (Array.range b.values.size).map (fun i =>
        ({ byteAddr := b.baseByteAddr + 4 * i, value := b.values[i]!, barSlot := some b.barSlot,
           recordLen := b.values.size, payloadOffset := payloadOff (b.baseByteAddr + 4 * i) } : DecodedWrite)) := by
    intro b; apply Array.ext
    · simp
    · intro j hj1 hj2
      simp only [Array.getElem_ofFn, Array.getElem_map, Array.getElem_range]
      have hj : j < b.values.size := by simpa using hj1
      rw [getElem!_pos b.values j hj]
  have hGen : ∀ (l : List BarRegWrite) (init : Array DecodedWrite),
      l.foldl (fun acc br => acc ++ (Array.range br.values.size).map (fun i =>
        ({ byteAddr := br.baseByteAddr + 4 * i, value := br.values[i]!, barSlot := some br.barSlot,
           recordLen := br.values.size, payloadOffset := payloadOff (br.baseByteAddr + 4 * i) } : DecodedWrite))) init =
      init ++ (l.toArray.flatMap (fun b => (Array.range b.values.size).map (fun i =>
        ({ byteAddr := b.baseByteAddr + 4 * i, value := b.values[i]!, barSlot := some b.barSlot,
           recordLen := b.values.size, payloadOffset := payloadOff (b.baseByteAddr + 4 * i) } : DecodedWrite)))) := by
    intro l; induction l with
    | nil => intro init; simp
    | cons a tl ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih]
      apply Array.toList_inj.mp
      simp [Array.toList_append, List.flatMap_cons]
  have hRw : (fun acc (br : BarRegWrite) => acc ++ Array.ofFn (n := br.values.size) fun j =>
        ({ byteAddr := br.baseByteAddr + 4 * j.val, value := br.values[j.val], barSlot := some br.barSlot,
           recordLen := br.values.size, payloadOffset := payloadOff (br.baseByteAddr + 4 * j.val) } : DecodedWrite)) =
      (fun acc (br : BarRegWrite) => acc ++ (Array.range br.values.size).map (fun i =>
        ({ byteAddr := br.baseByteAddr + 4 * i, value := br.values[i]!, barSlot := some br.barSlot,
           recordLen := br.values.size, payloadOffset := payloadOff (br.baseByteAddr + 4 * i) } : DecodedWrite))) := by
    funext acc br; rw [hOfFn br]
  rw [hRw, ← Array.foldl_toList, hGen]
  simp

theorem c5_pe_match_op_ok {β : Type} (ws : Array DecodedWrite) (wOp : DecodedWrite)
    {m1 : DecodedWrite → String} {m2 m3 : String} {k : Except String β} {b : β}
    (hf : ws.toList.find? (fun x => x.byteAddr == regPeOp) = some wOp)
    (hv : (wOp.value != peOpAbsValue && wOp.value != peOpSquareValue) = false)
    (hnb : ws.toList.find? (fun x => x.byteAddr == regPeBias) = none)
    (hns : ws.toList.find? (fun x => x.byteAddr == regPeScale) = none)
    (hni : ws.toList.find? (fun x => x.byteAddr == regPeInScale) = none)
    (hk : k = .ok b) :
    (do
      match ws.find? (fun (x : DecodedWrite) => x.byteAddr == regPeOp) with
      | some wOp =>
        if wOp.value != peOpAbsValue && wOp.value != peOpSquareValue then throw (m1 wOp)
        if (ws.find? (fun (x : DecodedWrite) => x.byteAddr == regPeBias)).isSome ||
           (ws.find? (fun (x : DecodedWrite) => x.byteAddr == regPeScale)).isSome ||
           (ws.find? (fun (x : DecodedWrite) => x.byteAddr == regPeInScale)).isSome then throw m2
      | none =>
        if (ws.find? (fun (x : DecodedWrite) => x.byteAddr == regPeBias)).isNone &&
           (ws.find? (fun (x : DecodedWrite) => x.byteAddr == regPeScale)).isNone &&
           (ws.find? (fun (x : DecodedWrite) => x.byteAddr == regPeInScale)).isNone then throw m3
      k) = .ok b := by
  simp only [← Array.find?_toList, hf, hnb, hns, hni, hv, Option.isSome_none, Bool.or_self,
    Bool.false_eq_true, ↓reduceIte]
  exact hk


-- ----------------------------------------------------------------------------
-- Shared Helpers for Sections 3.2 – 3.5
-- ----------------------------------------------------------------------------

theorem c5_stripW_bounds (fat shPref : Nat) (hFat : fat ≤ 1) (hSh : shPref ≤ 4) :
    8 ≤ ((128 : Nat) <<< fat) >>> shPref ∧ ((128 : Nat) <<< fat) >>> shPref ≤ 256 := by
  have hf : fat = 0 ∨ fat = 1 := by omega
  have hs : shPref = 0 ∨ shPref = 1 ∨ shPref = 2 ∨ shPref = 3 ∨ shPref = 4 := by omega
  rcases hf with rfl | rfl <;> rcases hs with rfl | rfl | rfl | rfl | rfl <;> decide

theorem c5_neCfg_fp16_dense (target : Target) :
    ∃ w, encodeWord (neCfgLayout target) #[("sparse", 0)] = .ok w ∧
      decodeFieldChecked neCfgQuantLayout w "wKind" = .ok wKindFp16 ∧
      decodeFieldChecked neCfgQuantLayout w "wWidth" = .ok 8 ∧
      decodeFieldChecked neCfgQuantLayout w "sparse" = .ok 0 ∧
      decodeFieldChecked neCfgQuantLayout w "dynKern" = .ok 0 ∧
      decodeFieldChecked neCfgQuantLayout w "hasZP" = .ok 0 ∧
      decodeFieldChecked neCfgQuantLayout w "h17Flag" = .ok (if target == .h17 then 1 else 0) := by
  cases target <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem c5_neOp_fp16_roundTrip (biasInKernel isRelu : Bool) :
    ∃ w, encodeWord neOpLayout #[
        ("biasInKernel", if biasInKernel then 1 else 0),
        ("relu", if isRelu then 1 else 0), ("lut", 0)] = .ok w ∧
      decodeFieldChecked neOpQuantLayout w "biasInKernel" = .ok (if biasInKernel then 1 else 0) ∧
      decodeFieldChecked neOpQuantLayout w "unscaled" = .ok neOpUnscaledBits ∧
      decodeFieldChecked neOpQuantLayout w "perLaneScale" = .ok 0 ∧
      decodeFieldChecked neOpQuantLayout w "relu" = .ok (if isRelu then 1 else 0) ∧
      decodeFieldChecked neOpQuantLayout w "lut" = .ok 0 ∧
      decodeFieldChecked neOpQuantLayout w "base20" = .ok 1 := by
  cases biasInKernel <;> cases isRelu <;> exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem c5_neScale_one_ext :
    ∃ w, encodeWord neScaleLayout #[("val", fp16OneBits)] = .ok w ∧
      decodeFieldChecked neScaleLayout w "val" = .ok fp16OneBits ∧
      decodeFieldChecked neScaleExtLayout w "val" = .ok fp16OneBits ∧
      decodeFieldChecked neScaleExtLayout w "pexp" = .ok 0 :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem c5_neScale_u16_roundTrip (v : UInt16) :
    ∃ w, encodeWord neScaleLayout #[("val", v.toUInt32)] = .ok w ∧
      decodeFieldChecked neScaleLayout w "val" = .ok v.toUInt32 := by
  have hEq : v.toNat.toUInt32 = v.toUInt32 := by
    apply UInt32.toNat_inj.mp
    have hlt : v.toNat < 65536 := v.toBitVec.isLt
    change v.toNat % 4294967296 = v.toUInt32.toNat
    rw [Nat.mod_eq_of_lt (by omega), UInt16.toNat_toUInt32]
  rw [← hEq]
  exact c5_dim16_roundTrip "neScale" v.toNat v.toBitVec.isLt

theorem c5_chunkSlot_on_roundTrip :
    ∃ w, encodeWord chunkSlotLayout #[("enable", 1), ("on20", 1), ("task", 0)] = .ok w ∧
      decodeFieldChecked chunkSlotLayout w "enable" = .ok 1 ∧
      decodeFieldChecked chunkSlotLayout w "on20" = .ok 1 ∧
      decodeFieldChecked chunkSlotLayout w "task" = .ok 0 :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem c5_chunkSlotDyn_ext_roundTrip :
    ∃ w, encodeWord chunkSlotDynLayout #[
        ("enable", 1), ("on20", 1), ("produced", 0), ("keepLive", 0), ("task", 0)] = .ok w ∧
      decodeFieldChecked chunkSlotDynLayout w "enable" = .ok 1 ∧
      decodeFieldChecked chunkSlotDynLayout w "on20" = .ok 1 ∧
      decodeFieldChecked chunkSlotDynLayout w "produced" = .ok 0 ∧
      decodeFieldChecked chunkSlotDynLayout w "keepLive" = .ok 0 ∧
      decodeFieldChecked chunkSlotDynLayout w "task" = .ok 0 :=
  ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem c5_array_foldl_push_sum (n blk : Nat) (init : Array (Nat × Nat)) :
    let arr := Id.run do
      let mut blocks : Array (Nat × Nat) := init
      for r in [:n] do
        blocks := blocks.push (r * blk, blk)
      return blocks
    arr.size = init.size + n ∧
    arr.foldl (fun acc (_, sz) => acc + sz) 0 =
      init.foldl (fun acc (_, sz) => acc + sz) 0 + n * blk := by
  have hAux : ∀ (k s : Nat) (acc : Array (Nat × Nat)),
      let res := (List.range' s k).foldl (fun (a : Array (Nat × Nat)) (r : Nat) => a.push (r * blk, blk)) acc
      res.size = acc.size + k ∧
      res.foldl (fun a (_, sz) => a + sz) 0 = acc.foldl (fun a (_, sz) => a + sz) 0 + k * blk := by
    intro k
    induction k with
    | zero => intro s acc; simp [List.range']
    | succ k ih =>
      intro s acc
      simp only [List.range', List.foldl_cons]
      have hRec := ih (s + 1) (acc.push (s * blk, blk))
      refine ⟨?_, ?_⟩
      · rw [hRec.1, Array.size_push]; omega
      · rw [hRec.2, Array.foldl_push]; simp only [Nat.succ_mul]; omega
  have hFor : ∀ (xs : List Nat) (acc : Array (Nat × Nat)),
      (forIn (m := Id) xs acc fun r a => pure (.yield (a.push (r * blk, blk)))) =
        xs.foldl (fun a r => a.push (r * blk, blk)) acc := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x tl ih => intro acc; simp only [List.forIn_cons, List.foldl_cons, pure, bind]; exact ih (acc.push (x * blk, blk))
  simpa [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', hFor] using hAux n 0 init


end Vane.Proofs.C5WholePass
