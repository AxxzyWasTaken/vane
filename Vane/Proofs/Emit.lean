module

public import Vane.Backend.SyncAndEmit
import all Vane.Pe
import all Vane.Pool
import all Vane.View
import all Vane.Backend.SyncAndEmit

public section

namespace Vane.Proofs.Emit

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Program
open Vane.Tiling
open Vane.Quant
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Matmul
open Vane.Verify
open Vane.Ane
open Vane.Machine
open Vane.Backend.SyncAndEmit

-- ============================================================================
-- Pillar 4: Unified 5-Engine Emission → Verifier Soundness
-- ============================================================================

private theorem alignUp_dvd_64 (n : Nat) : alignUp n 64 % 64 = 0 := by
  unfold alignUp
  simp only [show ((64 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h; exact beq_iff_eq.mp h
  · rw [show n + (64 - n % 64) = (n / 64 + 1) * 64 by omega, Nat.mul_mod_left]

private theorem alignUp_ge_local (n m : Nat) : n ≤ alignUp n m := by
  unfold alignUp; split
  · exact Nat.le_refl _
  · dsimp only; split
    · exact Nat.le_refl _
    · exact Nat.le_add_right _ _

private theorem alignUp_add_dvd_64 (n k : Nat) (hk : k % 64 = 0) :
    alignUp (n + k) 64 = alignUp n 64 + k := by
  unfold alignUp
  simp only [show ((64 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [show (n + k) % 64 = n % 64 by rw [Nat.add_mod, hk, Nat.add_zero, Nat.mod_mod]]
  split
  · rfl
  · omega

private theorem mul_mod_64 (a : Nat) {b : Nat} (hb : b % 64 = 0) : (a * b) % 64 = 0 := by
  rw [Nat.mul_mod, hb, Nat.mul_zero, Nat.zero_mod]

private theorem add_mod_64 {a b : Nat} (ha : a % 64 = 0) (hb : b % 64 = 0) : (a + b) % 64 = 0 := by
  rw [Nat.add_mod, ha, hb]

private theorem mul_pred_add {a : Nat} (ha : a > 0) (b : Nat) : (a - 1) * b + b = a * b := by
  cases a with | zero => cases ha | succ _ => simp [Nat.succ_mul]

private theorem natToU32_lt {n k : Nat} (h : n < k) (label : String) (hk : k ≤ 256 := by decide) :
    natToU32Checked n label = .ok n.toUInt32 := by
  have hle : n ≤ maxU32Nat := Nat.le_trans (Nat.le_of_lt (Nat.lt_of_lt_of_le h hk)) (by decide)
  simp [natToU32Checked, Nat.not_lt.mpr hle]

private theorem nat_toUInt32_lt {n k : Nat} (h : n < k) (hk : k ≤ 256 := by decide) :
    n.toUInt32.toNat < k := by
  change n % 2 ^ 32 < k
  rwa [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h hk) (by decide))]

private theorem bool_ite_u32_lt (b : Bool) {k : Nat} (hk : 1 < k := by decide) :
    (if b then (1 : UInt32) else 0).toNat < k := by
  cases b
  · exact Nat.lt_trans Nat.zero_lt_one hk
  · exact hk

private theorem le4_lt8 {n : Nat} (h : n ≤ 4) : n < 8 := Nat.lt_of_le_of_lt h (by decide)

private theorem except_bind_ok {α β : Type} {x : Except String α} {f : α → Except String β} {v : β}
    (h : (x >>= f) = .ok v) : ∃ a, x = .ok a ∧ f a = .ok v := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

private theorem except_if_err_ok {α : Type} {c : Prop} [Decidable c] {e : String}
    {k : Except String α} {v : α}
    (h : (if c then Except.error e else k) = .ok v) : ¬ c ∧ k = .ok v := by
  by_cases hc : c <;> simp [hc] at h
  exact ⟨hc, h⟩

-- ============================================================================
-- General WordLayout Encode/Decode Round-Trip Infrastructure
-- ============================================================================

private theorem u32_eq_of_testBit {a b : UInt32}
    (h : ∀ i < 32, a.toNat.testBit i = b.toNat.testBit i) : a = b := by
  apply UInt32.toNat_inj.mp; apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < 32
  · exact h i hi
  · have h32 : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.toNat_lt h32),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.toNat_lt h32)]

private theorem u32_and_eq_zero_mp {a b : UInt32} (h : a &&& b = 0) :
    ∀ i < 32, a.toNat.testBit i = true → b.toNat.testBit i = false := fun i _ ha => by
  have hi := congrArg (fun u : UInt32 => u.toNat.testBit i) h
  rwa [UInt32.toNat_and, Nat.testBit_and, ha, Bool.true_and, UInt32.toNat_zero, Nat.zero_testBit] at hi

private theorem u32_and_not_eq_zero_iff (a m : UInt32) :
    a &&& ~~~m = 0 ↔ ∀ i < 32, a.toNat.testBit i = true → m.toNat.testBit i = true := by
  have hnot : ∀ {i : Nat} (_ : i < 32), (~~~m).toNat.testBit i = !m.toNat.testBit i := fun {i} hi => by
    have h1 : (~~~m).toBitVec[i] = (~~~m).toNat.testBit i := by rw [BitVec.getElem_eq_testBit_toNat]; rfl
    have h2 : m.toBitVec[i] = m.toNat.testBit i := by rw [BitVec.getElem_eq_testBit_toNat]; rfl
    rw [← h1, ← h2, UInt32.toBitVec_not, BitVec.getElem_not]
  refine ⟨fun h i hi ha => by have hn := u32_and_eq_zero_mp h i hi ha; rwa [hnot hi, Bool.not_eq_false'] at hn,
          fun h => u32_eq_of_testBit fun i hi => ?_⟩
  rw [UInt32.toNat_and, Nat.testBit_and, hnot hi, UInt32.toNat_zero, Nat.zero_testBit]
  cases ha : a.toNat.testBit i
  · rfl
  · rw [h i hi ha]; rfl

private theorem bitField_mask_testBit (f : BitField) {i : Nat} (hi : i < 32) :
    f.mask.toNat.testBit i = (decide (f.lo ≤ i) && decide (i - f.lo < f.width)) := by
  change (f.maskNat % 2 ^ 32).testBit i = _
  rw [Nat.testBit_mod_two_pow, BitField.maskNat, Nat.testBit_shiftLeft,
      Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; simp [hi]

private theorem u32_lo_mod {lo : Nat} (hlo : lo < 32) : lo.toUInt32.toNat % 32 = lo := by
  change (lo % 2 ^ 32) % 32 = lo
  rw [Nat.mod_eq_of_lt (Nat.lt_trans hlo (by decide)), Nat.mod_eq_of_lt hlo]

private theorem u32_shiftLeft_testBit (v : UInt32) {lo i : Nat} (hlo : lo < 32) (hi : i < 32) :
    (v <<< lo.toUInt32).toNat.testBit i = (decide (lo ≤ i) && v.toNat.testBit (i - lo)) := by
  rw [UInt32.toNat_shiftLeft, u32_lo_mod hlo]
  change ((v.toNat <<< lo) % 2 ^ 32).testBit i = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]; simp [hi]

private theorem decodeField_eq_of_bits (w v : UInt32) (f : BitField)
    (hw : f.width ≥ 1) (hhi : f.lo + f.width ≤ 32) (hv : v.toNat < (1 : Nat) <<< f.width)
    (hbits : ∀ i < 32, f.mask.toNat.testBit i = true → w.toNat.testBit i = v.toNat.testBit (i - f.lo)) :
    decodeField w f = v := by
  apply u32_eq_of_testBit; intro k hk
  unfold decodeField
  rw [UInt32.toNat_and, Nat.testBit_and, UInt32.toNat_shiftRight, u32_lo_mod (by omega), Nat.testBit_shiftRight]
  have hmaskBit : ((((1 : Nat) <<< f.width) - 1).toUInt32).toNat.testBit k = decide (k < f.width) := by
    change ((((1 : Nat) <<< f.width) - 1) % 2 ^ 32).testBit k = _
    rw [Nat.testBit_mod_two_pow, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; simp [hk]
  rw [hmaskBit]
  by_cases hkw : k < f.width
  · have hlk : f.lo + k < 32 := by omega
    simp only [hkw, decide_true, Bool.and_true]
    rw [hbits (f.lo + k) hlk (by rw [bitField_mask_testBit f hlk]; simp [Nat.le_add_right, Nat.add_sub_cancel_left, hkw]),
        Nat.add_sub_cancel_left]
  · simp only [hkw, decide_false, Bool.and_false]
    rw [Nat.shiftLeft_eq, Nat.one_mul] at hv
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hkw)))).symm

private theorem find?_eq_of_key_nodup {α : Type} (key : α → String) (l : List α) (x : α)
    (hnd : (l.map key).Nodup) (hmem : x ∈ l) :
    l.find? (fun y => decide (key y = key x)) = some x := by
  induction l with
  | nil => cases hmem
  | cons y ys ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    cases hmem with
    | head => simp [List.find?]
    | tail _ htl =>
      have hne : key y ≠ key x := fun h => hnd.1 (h ▸ List.mem_map_of_mem htl)
      simp [List.find?, hne, ih hnd.2 htl]

private def foldWord : List BitField → List (String × UInt32) → UInt32 → UInt32
  | f :: fs, (_, v) :: vs, acc => foldWord fs vs (acc ||| (v <<< f.lo.toUInt32))
  | _, _, acc => acc

private def fieldBoundsOk : List BitField → List (String × UInt32) → Prop
  | f :: fs, (_, v) :: vs => v.toNat < (1 : Nat) <<< f.width ∧ fieldBoundsOk fs vs
  | [], [] => True
  | _, _ => False

private def decAll (layout : WordLayout) (w : UInt32) : List (String × UInt32) → Prop
  | [] => True
  | [(fn, v)] => decodeFieldChecked layout w fn = .ok v
  | (fn, v) :: rest => decodeFieldChecked layout w fn = .ok v ∧ decAll layout w rest

private theorem encodeWordFields_roundtrip (nm : String) (fixedMask : UInt32)
    (allVals : List (String × UInt32)) (hAllNd : (allVals.map Prod.fst).Nodup)
    (fs : List BitField) (vs : List (String × UInt32))
    (used finalMask word : UInt32) (seen : List String)
    (hVL : validateWordLayoutFields nm fixedMask fs used seen = .ok finalMask)
    (hSub : ∀ p ∈ vs, p ∈ allVals)
    (hNames : vs.map Prod.fst = fs.map BitField.name)
    (hBounds : fieldBoundsOk fs vs)
    (hWordSub : ∀ i < 32, word.toNat.testBit i = true → used.toNat.testBit i = true) :
    let out := foldWord fs vs word
    encodeWordFields nm allVals fs word = .ok out ∧
    (∀ i < 32, out.toNat.testBit i = true → finalMask.toNat.testBit i = true) ∧
    (∀ i < 32, used.toNat.testBit i = true → out.toNat.testBit i = word.toNat.testBit i) ∧
    (∀ p ∈ vs, ∃ f ∈ fs, f.name = p.1 ∧ decodeField out f = p.2) := by
  induction fs generalizing vs used word seen with
  | nil =>
    cases vs with
    | cons _ _ => cases hNames
    | nil =>
      simp only [validateWordLayoutFields, Except.ok.injEq] at hVL; subst hVL
      exact ⟨rfl, hWordSub, fun _ _ _ => rfl, fun _ hm => nomatch hm⟩
  | cons f rest ih =>
    cases vs with
    | nil => cases hNames
    | cons p ps =>
      rcases p with ⟨fn, v⟩
      simp only [List.map_cons, List.cons.injEq] at hNames
      rcases hNames with ⟨rfl, hNamesRest⟩; rcases hBounds with ⟨hv, hBoundsRest⟩
      unfold validateWordLayoutFields at hVL
      obtain ⟨hw0, hVL⟩ := except_if_err_ok hVL; obtain ⟨hhi, hVL⟩ := except_if_err_ok hVL
      obtain ⟨_, hVL⟩ := except_if_err_ok hVL; dsimp only at hVL
      obtain ⟨_, hVL⟩ := except_if_err_ok hVL; obtain ⟨husedDisj, hVLRest⟩ := except_if_err_ok hVL
      have hw1 : f.width ≥ 1 := Nat.pos_of_ne_zero (by simpa using hw0)
      have hhiLe : f.lo + f.width ≤ 32 := Nat.le_of_not_lt hhi
      have hloLt : f.lo < 32 := by omega
      have hused0 := u32_and_eq_zero_mp (by simpa using husedDisj)
      have hshiftSub : ∀ i < 32, (v <<< f.lo.toUInt32).toNat.testBit i = true → f.mask.toNat.testBit i = true := fun i hi hs => by
        rw [u32_shiftLeft_testBit v hloLt hi, Bool.and_eq_true] at hs
        rw [bitField_mask_testBit f hi, Bool.and_eq_true]
        refine ⟨hs.1, decide_eq_true (Nat.lt_of_not_ge fun hge => ?_)⟩
        rw [Nat.shiftLeft_eq, Nat.one_mul] at hv
        have hf := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) hge))
        rw [hf] at hs; cases hs.2
      let word' := word ||| (v <<< f.lo.toUInt32)
      have hWordSub' : ∀ i < 32, word'.toNat.testBit i = true → (used ||| f.mask).toNat.testBit i = true := fun i hi hbit => by
        rw [UInt32.toNat_or, Nat.testBit_or, Bool.or_eq_true] at hbit ⊢
        exact hbit.imp (hWordSub i hi) (hshiftSub i hi)
      obtain ⟨hEncRest, hOutSub, hOutKeep, hOutDec⟩ :=
        ih ps (used ||| f.mask) word' (f.name :: seen) hVLRest
          (fun q hq => hSub q (List.mem_cons_of_mem _ hq)) hNamesRest hBoundsRest hWordSub'
      have hFind := find?_eq_of_key_nodup Prod.fst allVals (f.name, v) hAllNd (hSub _ List.mem_cons_self)
      refine ⟨by unfold encodeWordFields; simp only [hFind, Nat.not_le.mpr hv, ↓reduceIte]; exact hEncRest, hOutSub, ?_, ?_⟩
      · intro i hi hu; dsimp only [foldWord]
        rw [hOutKeep i hi (by rw [UInt32.toNat_or, Nat.testBit_or, hu, Bool.true_or]), UInt32.toNat_or, Nat.testBit_or]
        cases hsb : (v <<< f.lo.toUInt32).toNat.testBit i
        · exact Bool.or_false _
        · have := hused0 i hi (hshiftSub i hi hsb); rw [hu] at this; cases this
      · intro q hq; cases hq with
        | head =>
          refine ⟨f, List.mem_cons_self, rfl, decodeField_eq_of_bits _ v f hw1 hhiLe hv fun i hi hfm => ?_⟩
          dsimp only [foldWord]
          rw [hOutKeep i hi (by rw [UInt32.toNat_or, Nat.testBit_or, hfm, Bool.or_true]), UInt32.toNat_or, Nat.testBit_or]
          have hw0' : word.toNat.testBit i = false := by
            cases hwb : word.toNat.testBit i
            · rfl
            · have := hused0 i hi hfm; rw [hWordSub i hi hwb] at this; cases this
          rw [hw0', Bool.false_or, u32_shiftLeft_testBit v hloLt hi]
          rw [bitField_mask_testBit f hi, Bool.and_eq_true] at hfm; rw [hfm.1, Bool.true_and]
        | tail _ htl =>
          obtain ⟨g, hg, hgn, hgd⟩ := hOutDec q htl; exact ⟨g, List.mem_cons_of_mem _ hg, hgn, hgd⟩

private theorem encodeWord_roundtrip {layout : WordLayout} {vals : Array (String × UInt32)}
    (hBounds : fieldBoundsOk layout.fields.toList vals.toList)
    (hVL : ∃ m, validateWordLayout layout = .ok m)
    (hNames : vals.toList.map Prod.fst = layout.fields.toList.map BitField.name)
    (hVE : validateEncodeValues layout.name layout.fields.toList vals.toList [] = .ok ())
    (hFsNd : (layout.fields.toList.map BitField.name).Nodup) :
    let w := foldWord layout.fields.toList vals.toList layout.fixedValue
    encodeWord layout vals = .ok w ∧ decAll layout w vals.toList := by
  obtain ⟨usedMask, hVL⟩ := hVL
  have hVL' := hVL; unfold validateWordLayout at hVL'
  obtain ⟨hfixOk, hVLF⟩ := except_if_err_ok hVL'
  have hFixSub := (u32_and_not_eq_zero_iff _ _).mp (by simpa using hfixOk)
  obtain ⟨hEncF, hOutSub, hOutKeep, hOutDec⟩ :=
    encodeWordFields_roundtrip layout.name layout.fixedMask
      vals.toList (hNames ▸ hFsNd) layout.fields.toList vals.toList layout.fixedMask usedMask layout.fixedValue []
      hVLF (fun _ h => h) hNames hBounds hFixSub
  let w := foldWord layout.fields.toList vals.toList layout.fixedValue
  have hOutFixEq : w &&& layout.fixedMask = layout.fixedValue := u32_eq_of_testBit fun i hi => by
    rw [UInt32.toNat_and, Nat.testBit_and]
    cases hfm : layout.fixedMask.toNat.testBit i
    · rw [Bool.and_false]
      cases hfv : layout.fixedValue.toNat.testBit i
      · rfl
      · have := hFixSub i hi hfv; rw [hfm] at this; cases this
    · rw [Bool.and_true]; exact hOutKeep i hi hfm
  have hVWB : validateWordBits layout w = .ok () := by
    unfold validateWordBits
    simp only [bind, Except.bind, hVL, hOutFixEq, (u32_and_not_eq_zero_iff w usedMask).mpr hOutSub,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  have hDec : ∀ p ∈ vals.toList, decodeFieldChecked layout w p.1 = .ok p.2 := fun p hp => by
    obtain ⟨f, hf, hfn, hdec⟩ := hOutDec p hp
    unfold decodeFieldChecked
    have hfind : findBitField? layout.fields.toList p.1 = some f := by
      unfold findBitField?; rw [← hfn]; exact find?_eq_of_key_nodup BitField.name layout.fields.toList f hFsNd hf
    simp only [bind, Except.bind, hVWB, hfind]; exact congrArg Except.ok hdec
  refine ⟨by unfold encodeWord; simp only [bind, Except.bind, hVL, hVE]; exact hEncF, ?_⟩
  suffices ∀ vs, (∀ p ∈ vs, decodeFieldChecked layout w p.1 = .ok p.2) → decAll layout w vs from this _ hDec
  intro vs; induction vs with
  | nil => intro _; trivial
  | cons p rest ih =>
    intro h; cases rest with
    | nil => exact h p List.mem_cons_self
    | cons _ _ => exact ⟨h p List.mem_cons_self, ih fun q hq => h q (List.mem_cons_of_mem _ hq)⟩

private theorem encodeWord_eq_foldWord {layout : WordLayout} {vals : Array (String × UInt32)}
    (hBounds : fieldBoundsOk layout.fields.toList vals.toList)
    (hVL : ∃ m, validateWordLayout layout = .ok m := by exact ⟨_, rfl⟩)
    (hNames : vals.toList.map Prod.fst = layout.fields.toList.map BitField.name := by rfl)
    (hVE : validateEncodeValues layout.name layout.fields.toList vals.toList [] = .ok () := by rfl)
    (hFsNd : (layout.fields.toList.map BitField.name).Nodup := by decide) :
    encodeWord layout vals = .ok (foldWord layout.fields.toList vals.toList layout.fixedValue) :=
  (encodeWord_roundtrip hBounds hVL hNames hVE hFsNd).1

private theorem encodeWord_roundtrip_ex {layout : WordLayout} {vals : Array (String × UInt32)}
    {P : UInt32 → Prop}
    (hBounds : fieldBoundsOk layout.fields.toList vals.toList)
    (hP : ∀ w, decAll layout w vals.toList → P w)
    (hVL : ∃ m, validateWordLayout layout = .ok m := by exact ⟨_, rfl⟩)
    (hNames : vals.toList.map Prod.fst = layout.fields.toList.map BitField.name := by rfl)
    (hVE : validateEncodeValues layout.name layout.fields.toList vals.toList [] = .ok () := by rfl)
    (hFsNd : (layout.fields.toList.map BitField.name).Nodup := by decide) :
    ∃ w, encodeWord layout vals = .ok w ∧ P w :=
  let h := encodeWord_roundtrip hBounds hVL hNames hVE hFsNd
  ⟨_, h.1, hP _ h.2⟩

private theorem encodeWord_isOk {layout : WordLayout} {vals : Array (String × UInt32)}
    (hBounds : fieldBoundsOk layout.fields.toList vals.toList)
    (hVL : ∃ m, validateWordLayout layout = .ok m := by exact ⟨_, rfl⟩)
    (hNames : vals.toList.map Prod.fst = layout.fields.toList.map BitField.name := by rfl)
    (hVE : validateEncodeValues layout.name layout.fields.toList vals.toList [] = .ok () := by rfl)
    (hFsNd : (layout.fields.toList.map BitField.name).Nodup := by decide) :
    (encodeWord layout vals).isOk = true := by
  rw [(encodeWord_roundtrip hBounds hVL hNames hVE hFsNd).1]; rfl

-- ============================================================================
-- 4A. Shared Multi-Task Port, Dependency & Control Register Soundness
-- ============================================================================

/-- `encodeSrcPortCfgMulti` ALWAYS succeeds at the register-layout level for every boolean
    combination and decodes back to the exact field values.
    Note: `Vane.Verify.vDecodeSrcPortCfg` additionally enforces `isFirst = true → isL2 = false`
    (first task cannot use L2-resident input mode=0) and non-dangling wait/handoff bits. -/
theorem encodeSrcPortCfgMulti_succeeds
    (name : String) (isFirst isL2 waitNe5 waitPe22 handoffNe handoffPe : Bool) :
    ∃ w, encodeSrcPortCfgMulti name isFirst isL2 waitNe5 waitPe22 handoffNe handoffPe = .ok w ∧
      decodeFieldChecked (portCfgMultiLayout name) w "P" = .ok 1 ∧
      decodeFieldChecked (portCfgMultiLayout name) w "mode" = .ok (if isL2 then portModeL2 else portModeDma) ∧
      decodeFieldChecked (portCfgMultiLayout name) w "dmaFlag" = .ok (if isL2 then 0 else 1) ∧
      decodeFieldChecked (portCfgMultiLayout name) w "waitNe4" = .ok (if isFirst then 1 else 0) ∧
      decodeFieldChecked (portCfgMultiLayout name) w "waitPe20" = .ok (if isFirst then 1 else 0) ∧
      decodeFieldChecked (portCfgMultiLayout name) w "waitNe5" = .ok (if isFirst || waitNe5 then 1 else 0) ∧
      decodeFieldChecked (portCfgMultiLayout name) w "waitPe22" = .ok (if isFirst || waitPe22 then 1 else 0) ∧
      decodeFieldChecked (portCfgMultiLayout name) w "handoffNe" = .ok (if !isFirst && isL2 && handoffNe then 1 else 0) ∧
      decodeFieldChecked (portCfgMultiLayout name) w "handoffPe" = .ok (if !isFirst && isL2 && handoffPe then 1 else 0) := by
  have hVL : ∃ m, validateWordLayout (portCfgMultiLayout name) = .ok m :=
    ⟨0x00500f7f, by simp [validateWordLayout, portCfgMultiLayout, validateWordLayoutFields, BitField.mask, BitField.maskNat]; rfl⟩
  have hMode : (if isL2 then portModeL2 else portModeDma).toNat < 4 := by cases isL2 <;> decide
  have hDma : (if isL2 then (0 : UInt32) else 1).toNat < 2 := by cases isL2 <;> decide
  unfold encodeSrcPortCfgMulti
  exact encodeWord_roundtrip_ex
    ⟨hMode, bool_ite_u32_lt _, bool_ite_u32_lt _, bool_ite_u32_lt _, bool_ite_u32_lt _,
      hDma, by decide, bool_ite_u32_lt _, bool_ite_u32_lt _, trivial⟩
    (fun _ h => ⟨h.2.2.2.2.2.2.1, h.1, h.2.2.2.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2.2.2.2, h.2.1, h.2.2.1⟩) hVL
    (hFsNd := (by decide : ((portCfgMultiLayout "").fields.toList.map BitField.name).Nodup))

/-- `encodeResPortCfgMulti` ALWAYS succeeds for every boolean combination and decodes back through
    `resCfgMultiLayout` to exact verifier-compliant bits (`P=1`, `dmaFlag=1`, `isL2 → direct=0`,
    and first-task wait mask bits!). -/
theorem encodeResPortCfgMulti_succeeds (isFirst isL2 direct : Bool) :
    ∃ w, encodeResPortCfgMulti isFirst isL2 direct = .ok w ∧
      decodeFieldChecked resCfgMultiLayout w "P" = .ok 1 ∧
      decodeFieldChecked resCfgMultiLayout w "dmaFlag" = .ok 1 ∧
      decodeFieldChecked resCfgMultiLayout w "mode" = .ok (if isL2 then portModeL2 else portModeDma) ∧
      decodeFieldChecked resCfgMultiLayout w "direct" = .ok (if !isL2 && direct then 1 else 0) ∧
      decodeFieldChecked resCfgMultiLayout w "waitNe4" = .ok (if isFirst then 1 else 0) ∧
      decodeFieldChecked resCfgMultiLayout w "waitNe5" = .ok (if isFirst then 1 else 0) ∧
      decodeFieldChecked resCfgMultiLayout w "waitPe20" = .ok (if isFirst then 1 else 0) ∧
      decodeFieldChecked resCfgMultiLayout w "waitPe22" = .ok (if isFirst then 1 else 0) := by
  have hMode : (if isL2 then portModeL2 else portModeDma).toNat < 4 := by cases isL2 <;> decide
  unfold encodeResPortCfgMulti
  exact encodeWord_roundtrip_ex
    ⟨hMode, bool_ite_u32_lt _, bool_ite_u32_lt _, bool_ite_u32_lt _, by decide, by decide,
      bool_ite_u32_lt _, bool_ite_u32_lt _, trivial⟩
    fun _ h => ⟨h.2.2.2.2.2.1, h.2.2.2.2.1, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- `encodeSrcDepMulti` succeeds for any hardware-legal `(taskId < 256, depKind ≤ 2, depDist < 16)`. -/
theorem encodeSrcDepMulti_succeeds (name : String) (taskId depKind depDist : Nat)
    (ht : taskId < 256) (hk : depKind ≤ 2) (hd : depDist < 16) :
    encodeSrcDepMulti name taskId depKind depDist =
      .ok (((((0 : UInt32) ||| (srcDepCodeDma <<< 0)) ||| (taskId.toUInt32 <<< 16)) |||
        (depDist.toUInt32 <<< 24)) ||| (depKind.toUInt32 <<< 28)) := by
  have hk4 : depKind < 4 := Nat.lt_of_le_of_lt hk (by decide)
  unfold encodeSrcDepMulti; simp only [bind, Except.bind, natToU32_lt ht, natToU32_lt hk4, natToU32_lt hd]
  have hVL : ∃ m, validateWordLayout (srcDepMultiLayout name) = .ok m :=
    ⟨0x3fff00ff, by simp [validateWordLayout, srcDepMultiLayout, validateWordLayoutFields, BitField.mask, BitField.maskNat]; rfl⟩
  exact encodeWord_eq_foldWord ⟨by decide, nat_toUInt32_lt ht, nat_toUInt32_lt hd, nat_toUInt32_lt hk4, trivial⟩ hVL
    (hFsNd := (by decide : ((srcDepMultiLayout "").fields.toList.map BitField.name).Nodup))

/-- `encodeKernelStageMulti` succeeds for any `taskId < 255` (the exact `__KERN_0` hardware limit!). -/
theorem encodeKernelStageMulti_succeeds (taskId : Nat) (isLast isSparse : Bool)
    (ht : taskId < 255) :
    (encodeKernelStageMulti taskId isLast isSparse).isOk = true := by
  have ht1 : taskId + 1 < 256 := Nat.succ_lt_succ ht
  unfold encodeKernelStageMulti; simp only [bind, Except.bind, natToU32_lt ht1]
  exact encodeWord_isOk ⟨bool_ite_u32_lt _, by decide, bool_ite_u32_lt _, by decide, nat_toUInt32_lt ht1, trivial⟩

/-- `outputStageWrites` succeeds for every `taskId < 256` and emits all 6 exact output stage registers
    `regOut0 .. regOut5`. -/
theorem outputStageWrites_succeeds (taskId : Nat) (ht : taskId < 256) :
    ∃ ws, outputStageWrites taskId = .ok ws ∧ ws.size = 6 ∧
      ws[0]!.byteAddr = regOut0 ∧ ws[1]!.byteAddr = regOut1 ∧ ws[2]!.byteAddr = regOut2 ∧
      ws[3]!.byteAddr = regOut3 ∧ ws[4]!.byteAddr = regOut4 ∧ ws[5]!.byteAddr = regOut5 := by
  unfold outputStageWrites; simp only [bind, Except.bind, pure, Except.pure, natToU32_lt ht]
  have hEnc : encodeWord out2Layout #[("form", out2FormValue), ("task", taskId.toUInt32)] =
      .ok _ := encodeWord_eq_foldWord ⟨by decide, nat_toUInt32_lt ht, trivial⟩
  rw [hEnc]; exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- 4B. Engine Family 1: `neConv` (fp16 & quantized) → Verifier Soundness
-- ============================================================================

/-- Every valid `QuantFormat` (`fmt.isValid = true`) satisfies `Vane.Verify.isLegalNeWeightFormat`! -/
theorem quantFormat_isLegalNeWeightFormat (fmt : QuantFormat) (hv : fmt.isValid = true) :
    isLegalNeWeightFormat fmt.wKind fmt.wWidth = true := by
  cases fmt with
  | pal _ =>
    unfold QuantFormat.isValid at hv; simp only [Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv with (((rfl | rfl) | rfl) | rfl) | rfl <;> decide
  | _ => decide

/-- Every valid `QuantFormat` has `wKind < 8` and `wWidth < 16` (strictly within `neCfgQuantLayout` bitfields). -/
theorem quantFormat_field_bounds (fmt : QuantFormat) (hv : fmt.isValid = true) :
    fmt.wKind < 8 ∧ fmt.wWidth < 16 := by
  cases fmt with
  | pal _ =>
    unfold QuantFormat.isValid at hv; simp only [Bool.or_eq_true, beq_iff_eq] at hv
    rcases hv with (((rfl | rfl) | rfl) | rfl) | rfl <;> decide
  | _ => decide

/-- fp16 `neCfgLayout target` word (`0x4900`) is legal under `Vane.Verify`'s unified `neCfgQuantLayout`:
    its `wKind` is `wKindFp16`, `wWidth = 8`, `dynKern = 0`, `hasZP = 0`, and
    `isLegalNeWeightFormat wKindFp16 8 = true`! -/
theorem neConv_fp16_neCfg_legal (target : Target) (sparse : Bool) :
    ∃ w, encodeWord (neCfgLayout target) #[("sparse", if sparse then 1 else 0)] = .ok w ∧
      decodeFieldChecked neCfgQuantLayout w "wKind" = .ok wKindFp16 ∧
      decodeFieldChecked neCfgQuantLayout w "wWidth" = .ok 8 ∧
      decodeFieldChecked neCfgQuantLayout w "dynKern" = .ok 0 ∧
      decodeFieldChecked neCfgQuantLayout w "hasZP" = .ok 0 ∧
      decodeFieldChecked neCfgQuantLayout w "sparse" = .ok (if sparse then 1 else 0) ∧
      isLegalNeWeightFormat wKindFp16 8 = true := by
  cases target <;> cases sparse <;>
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- Quantized `neCommon` bit 27 (`neCommonQuantBit27`) is always in `{0, 1}` (`< 2`) and
    strictly cleared whenever `hasZeroPoint = true` or `wKind` is unsigned (`uint8` / `uint4`)
    (matching `Vane.Verify`!). -/
theorem neConv_quant_bit27_legal (wide3x3 hasZP : Bool) (wKind : UInt32) :
    neCommonQuantBit27 wide3x3 hasZP wKind < 2 ∧
    ((hasZP = true ∨ isUnsignedWeightKind wKind = true) →
      neCommonQuantBit27 wide3x3 hasZP wKind = 0) := by
  unfold neCommonQuantBit27
  refine ⟨by split <;> decide, fun h => ?_⟩
  split
  · rename_i hc; rcases h with h | h <;> simp [h] at hc
  · rfl

/-- `neTile` work-unit invariant: whenever `f + fat ≤ logNE` and `logNE - f - fat ≤ 3`,
    the emitted `WU = t.wu` satisfies `Vane.Verify`'s exact check `WU + F + fat = logNE ∧ WU ≤ 3`. -/
theorem neConv_neTile_wu_invariant (t : Tiling) (hSum : t.f + t.fat ≤ t.logNE)
    (hWu : t.logNE - t.f - t.fat ≤ 3) :
    t.wu ≤ 3 ∧ t.wu + t.f + t.fat = t.logNE := by
  unfold Tiling.wu; omega

/-- `ConvSpec` 1×1 `convCfg` field bounds: for any 1×1 stride-`(1,1)` `ConvSpec` with positive dims,
    `(kw=1, kh=1, sx=1, sy=1, pl=0, pt=0, hx=1, vy=1)` and `outHq = h > 0`, `outWq = w > 0`. -/
theorem neConv_1x1_convCfg_legal (sh : ConvSpec)
    (h1x1 : sh.is1x1 = true)
    (hh : sh.h > 0) (hw : sh.w > 0) :
    sh.padLeft = 0 ∧ sh.padTop = 0 ∧ sh.outHq = sh.h ∧ sh.outWq = sh.w ∧
    sh.outHq > 0 ∧ sh.outWq > 0 ∧
    ∃ wCfg, encodeWord convCfgLayout #[
      ("kw", sh.kw.toUInt32), ("kh", sh.kh.toUInt32),
      ("sx", sh.sx.toUInt32), ("sy", sh.sy.toUInt32),
      ("pl", sh.padLeft.toUInt32), ("pt", sh.padTop.toUInt32),
      ("hx", 1), ("vy", 1)
    ] = .ok wCfg ∧
      decodeFieldChecked convCfgLayout wCfg "kw" = .ok 1 ∧
      decodeFieldChecked convCfgLayout wCfg "kh" = .ok 1 ∧
      decodeFieldChecked convCfgLayout wCfg "sx" = .ok 1 ∧
      decodeFieldChecked convCfgLayout wCfg "sy" = .ok 1 ∧
      decodeFieldChecked convCfgLayout wCfg "pl" = .ok 0 ∧
      decodeFieldChecked convCfgLayout wCfg "pt" = .ok 0 := by
  have hpl : sh.padLeft = 0 := by simp [ConvSpec.padLeft, h1x1]
  have hpt : sh.padTop = 0 := by simp [ConvSpec.padTop, h1x1]
  have hoH : sh.outHq = sh.h := by simp [ConvSpec.outHq, h1x1]
  have hoW : sh.outWq = sh.w := by simp [ConvSpec.outWq, h1x1]
  unfold ConvSpec.is1x1 at h1x1; simp only [Bool.and_eq_true, beq_iff_eq] at h1x1
  rcases h1x1 with ⟨⟨⟨hkh, hkw⟩, hsy⟩, hsx⟩
  refine ⟨hpl, hpt, hoH, hoW, hoH ▸ hh, hoW ▸ hw, ?_⟩
  rw [hkh, hkw, hsy, hsx, hpl, hpt]; exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `ConvSpec` 3×3 `convCfg` round-trip for all legal padding modes (`.same`, `.valid`, `.strip pt pb`
    with `pt, pb ≤ 1`) and `stride ∈ {1, 2}`. -/
theorem neConv_3x3_convCfg_legal (stride pl pt : Nat)
    (hs : stride = 1 ∨ stride = 2) (hpl : pl ≤ 1) (hpt : pt ≤ 1) :
    ∃ wCfg, encodeWord convCfgLayout #[
      ("kw", 3), ("kh", 3), ("sx", stride.toUInt32), ("sy", stride.toUInt32),
      ("pl", pl.toUInt32), ("pt", pt.toUInt32), ("hx", 1), ("vy", 1)
    ] = .ok wCfg ∧
      decodeFieldChecked convCfgLayout wCfg "kw" = .ok 3 ∧
      decodeFieldChecked convCfgLayout wCfg "kh" = .ok 3 ∧
      decodeFieldChecked convCfgLayout wCfg "sx" = .ok stride.toUInt32 ∧
      decodeFieldChecked convCfgLayout wCfg "sy" = .ok stride.toUInt32 ∧
      decodeFieldChecked convCfgLayout wCfg "pl" = .ok pl.toUInt32 ∧
      decodeFieldChecked convCfgLayout wCfg "pt" = .ok pt.toUInt32 := by
  have hsLt : stride < 4 := by rcases hs with rfl | rfl <;> decide
  exact encodeWord_roundtrip_ex
    ⟨by decide, by decide, nat_toUInt32_lt hsLt, nat_toUInt32_lt hsLt,
      nat_toUInt32_lt (Nat.lt_of_le_of_lt hpl (by decide)),
      nat_toUInt32_lt (Nat.lt_of_le_of_lt hpt (by decide)), by decide, by decide, trivial⟩
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- `ConvKernCacheKey` equality soundness: if two `neConv` tasks match on `ConvKernCacheKey`
    and `(weight, bias, lut)` payloads, then all kernel-packing parameters (`kernelSize`, `mode`,
    `cin`, `cout`, `stride`, `hasBias`, `logNE`, `f`, `fat`, `ocg`) are identical,
    guaranteeing bit-identical `__KERN_0` chunk payloads! -/
theorem convKernCacheKey_sound (k1 k2 : ConvKernCacheKey) (hEq : (k1 == k2) = true) :
    k1.weightGroupId = k2.weightGroupId ∧
    k1.kernelSize = k2.kernelSize ∧
    k1.mode = k2.mode ∧
    k1.cin = k2.cin ∧
    k1.cout = k2.cout ∧
    k1.stride = k2.stride ∧
    k1.hasBias = k2.hasBias ∧
    k1.logNE = k2.logNE ∧
    k1.f = k2.f ∧
    k1.fat = k2.fat ∧
    k1.ocg = k2.ocg ∧
    k1.hx = k2.hx ∧
    k1.vy = k2.vy := by
  cases k1 with | mk _ _ a3 _ _ _ _ _ _ _ _ _ _ _ _ =>
  cases k2 with | mk _ _ b3 _ _ _ _ _ _ _ _ _ _ _ _ =>
    simp only [BEq.beq, instBEqConvKernCacheKey.beq, Bool.and_eq_true] at hEq
    rcases hEq with ⟨h1, h2, h3, h4, h5, h6, _, h8, _, h10, h11, h12, h13, h14, h15⟩
    have hMode : a3 = b3 := by cases a3 <;> cases b3 <;> first | rfl | cases h3
    exact ⟨beq_iff_eq.mp h1, beq_iff_eq.mp h2, hMode, beq_iff_eq.mp h4, beq_iff_eq.mp h5,
           beq_iff_eq.mp h6, beq_iff_eq.mp h8, beq_iff_eq.mp h10, beq_iff_eq.mp h11,
           beq_iff_eq.mp h12, beq_iff_eq.mp h13, beq_iff_eq.mp h14, beq_iff_eq.mp h15⟩

/-- Direct soundness of `encodeNeConvQuantCfgWord` (called inside `emitNeConvTask`):
    for ANY target, valid `QuantFormat` (`fmt.isValid = true`), and `hasZeroPoint` obeying the
    verifier rule `fmt.isPalette = true → hasZeroPoint = false`, `encodeNeConvQuantCfgWord`
    succeeds and satisfies EVERY `neCfg` (`0x4900`) check in `Vane.Verify` (`wKind`, `wWidth`,
    `isLegalNeWeightFormat`, `sparse = 0`, `dynKern = 0`, `hasZP`, and `h17Flag`)! -/
theorem encodeNeConvQuantCfgWord_verifier_sound
    (target : Target) (fmt : QuantFormat) (hFmt : fmt.isValid = true)
    (hasZeroPoint : Bool) (hNoPalZP : fmt.isPalette = true → hasZeroPoint = false) :
    ∃ w, encodeNeConvQuantCfgWord target fmt.wKind fmt.wWidth hasZeroPoint = .ok w ∧
      decodeFieldChecked neCfgQuantLayout w "wKind" = .ok fmt.wKind ∧
      decodeFieldChecked neCfgQuantLayout w "wWidth" = .ok fmt.wWidth.toUInt32 ∧
      decodeFieldChecked neCfgQuantLayout w "sparse" = .ok 0 ∧
      decodeFieldChecked neCfgQuantLayout w "dynKern" = .ok 0 ∧
      decodeFieldChecked neCfgQuantLayout w "hasZP" = .ok (if hasZeroPoint then 1 else 0) ∧
      decodeFieldChecked neCfgQuantLayout w "h17Flag" =
        .ok (if target == .h17 && !hasZeroPoint then 1 else 0) ∧
      isLegalNeWeightFormat fmt.wKind fmt.wWidth = true ∧
      (fmt.wKind = wKindPal → hasZeroPoint = false) := by
  have hB := quantFormat_field_bounds fmt hFmt
  have hPal : fmt.wKind = wKindPal → hasZeroPoint = false := by
    cases fmt with | pal _ => exact fun _ => hNoPalZP rfl | _ => exact fun h => nomatch h
  unfold encodeNeConvQuantCfgWord; simp only [bind, Except.bind, natToU32_lt hB.2]
  exact encodeWord_roundtrip_ex
    ⟨Nat.lt_trans hB.1 (by decide), nat_toUInt32_lt hB.2, by decide, by decide,
      bool_ite_u32_lt _, bool_ite_u32_lt _, trivial⟩
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
      quantFormat_isLegalNeWeightFormat fmt hFmt, hPal⟩

/-- Direct soundness of `encodeNeConvQuantOpWord` (called inside `emitNeConvTask`):
    succeeds for all boolean flags and decodes cleanly to `Vane.Verify`'s `neOpQuantLayout`. -/
theorem encodeNeConvQuantOpWord_verifier_sound (biasInKernel isPalette perLaneScale isRelu : Bool) :
    ∃ w, encodeNeConvQuantOpWord biasInKernel isPalette perLaneScale isRelu = .ok w ∧
      decodeFieldChecked neOpQuantLayout w "biasInKernel" = .ok (if biasInKernel then 1 else 0) ∧
      decodeFieldChecked neOpQuantLayout w "unscaled" = .ok (if isPalette then neOpUnscaledBits else 0) ∧
      decodeFieldChecked neOpQuantLayout w "perLaneScale" = .ok (if perLaneScale then 1 else 0) ∧
      decodeFieldChecked neOpQuantLayout w "relu" = .ok (if isRelu then 1 else 0) ∧
      decodeFieldChecked neOpQuantLayout w "lut" = .ok 0 ∧
      decodeFieldChecked neOpQuantLayout w "base20" = .ok 1 := by
  have hUnsc : (if isPalette then neOpUnscaledBits else 0).toNat < 16 := by cases isPalette <;> decide
  unfold encodeNeConvQuantOpWord; simp only [Bool.not_false, Bool.and_true]
  exact encodeWord_roundtrip_ex
    ⟨bool_ite_u32_lt _, hUnsc, bool_ite_u32_lt _, bool_ite_u32_lt _, by decide, by decide, by decide, trivial⟩
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Direct soundness of `encodeNeConvCommonWord` (called inside `emitNeConvTask` & `emitNeActTask`):
    for any verifier-legal shifts `shPref ≤ shMax ≤ 4`, `f ≤ 4`, and `bit27Val < 2`,
    succeeds and decodes `kind = 0`, `shMin = shPref ≤ shMax ≤ 4`, `F = f`, `wide3x3 = bit27Val`. -/
theorem encodeNeConvCommonWord_verifier_sound
    (shPref shMax f : Nat) (bit27Val : UInt32)
    (hSh : shPref ≤ shMax) (hMax : shMax ≤ 4) (hf : f ≤ 4) (hb : bit27Val < 2) :
    ∃ w, encodeNeConvCommonWord shPref shMax f bit27Val = .ok w ∧
      decodeFieldChecked neCommonLayout w "kind" = .ok 0 ∧
      decodeFieldChecked neCommonLayout w "shPref" = .ok shPref.toUInt32 ∧
      decodeFieldChecked neCommonLayout w "shMin" = .ok shPref.toUInt32 ∧
      decodeFieldChecked neCommonLayout w "shMax" = .ok shMax.toUInt32 ∧
      decodeFieldChecked neCommonLayout w "F" = .ok f.toUInt32 ∧
      decodeFieldChecked neCommonLayout w "wide3x3" = .ok bit27Val := by
  have hsp := le4_lt8 (Nat.le_trans hSh hMax); have hsm := le4_lt8 hMax; have hfc := le4_lt8 hf
  unfold encodeNeConvCommonWord; simp only [bind, Except.bind, natToU32_lt hsp, natToU32_lt hsm, natToU32_lt hfc]
  exact encodeWord_roundtrip_ex
    ⟨by decide, nat_toUInt32_lt hsp, nat_toUInt32_lt hsp, nat_toUInt32_lt hsm, nat_toUInt32_lt hfc, hb, trivial⟩
    fun _ h => h

/-- Direct soundness of `encodeNeConvTileWord` (called inside `emitNeConvTask`, `emitNeActTask`,
    and `emitDmaViewTask`): for `ocg ≤ 4`, `fat ≤ 1`, `wu ≤ 3`, succeeds and decodes identically. -/
theorem encodeNeConvTileWord_verifier_sound
    (ocg fat wu : Nat) (hocg : ocg ≤ 4) (hfat : fat ≤ 1) (hwu : wu ≤ 3) :
    ∃ w, encodeNeConvTileWord ocg fat wu = .ok w ∧
      decodeFieldChecked neTileLayout w "ocg" = .ok ocg.toUInt32 ∧
      decodeFieldChecked neTileLayout w "fat" = .ok fat.toUInt32 ∧
      decodeFieldChecked neTileLayout w "WU" = .ok wu.toUInt32 := by
  have ho := le4_lt8 hocg; have hf : fat < 2 := Nat.lt_of_le_of_lt hfat (by decide)
  have hw : wu < 4 := Nat.lt_of_le_of_lt hwu (by decide)
  unfold encodeNeConvTileWord; simp only [bind, Except.bind, natToU32_lt ho, natToU32_lt hf, natToU32_lt hw]
  exact encodeWord_roundtrip_ex ⟨nat_toUInt32_lt ho, nat_toUInt32_lt hf, nat_toUInt32_lt hw, trivial⟩ fun _ h => h

private theorem checkConvDenseChunks64KLoop_sound
    (sh : ConvSpec) (t : Tiling) (extraChunkBytes : Nat) (hasBiasInKernel : Bool)
    (groups : Nat) :
    ∀ rem g0, rem = groups - g0 →
      checkConvDenseChunks64KLoop sh t extraChunkBytes hasBiasInKernel groups g0 = .ok () →
      ∀ g, g0 ≤ g → g < groups →
        (groupOutputBlocksConv sh t g).foldl (fun (acc : Nat) (_, n) => acc + n) 0 > 0 →
        convDenseGroupChunkBytes sh t extraChunkBytes hasBiasInKernel g % 64 = 0 ∧
        convDenseGroupChunkBytes sh t extraChunkBytes hasBiasInKernel g ≤ maxKernelChunkBytes := by
  intro rem; induction rem with
  | zero => intro g0 hrem _ g hge hlt; omega
  | succ r ih =>
    intro g0 hrem hOk g hge hlt hPos
    unfold checkConvDenseChunks64KLoop at hOk; simp only [Nat.lt_of_le_of_lt hge hlt, ↓reduceIte] at hOk
    by_cases hEq : g = g0
    · subst hEq; simp only [hPos, ↓reduceIte] at hOk
      exact ⟨alignUp_dvd_64 _, Nat.le_of_not_lt (except_if_err_ok hOk).1⟩
    · exact ih (g0 + 1) (by omega)
        (by split at hOk <;> first | exact (except_if_err_ok hOk).2 | exact hOk) g (by omega) hlt hPos

/-- Direct soundness of `Vane.Tiling.checkConvDenseChunks64K` (called by `chooseConvTaskPlan`
    and `ChannelSplit`): whenever `sh.isSparse = false` and `checkConvDenseChunks64K = .ok ()`,
    every non-empty output group's `__KERN_0` chunk size is 64B-aligned AND `≤ maxKernelChunkBytes` (64 KiB)! -/
theorem checkConvDenseChunks64K_sound
    (sh : ConvSpec) (t : Tiling) (extraChunkBytes : Nat) (hasBiasInKernel : Bool)
    (hNotSparse : sh.isSparse = false)
    (hOk : checkConvDenseChunks64K sh t extraChunkBytes hasBiasInKernel = .ok ()) :
    ∀ g < (1 : Nat) <<< t.f,
      (groupOutputBlocksConv sh t g).foldl (fun (acc : Nat) (_, n) => acc + n) 0 > 0 →
      convDenseGroupChunkBytes sh t extraChunkBytes hasBiasInKernel g % 64 = 0 ∧
      convDenseGroupChunkBytes sh t extraChunkBytes hasBiasInKernel g ≤ maxKernelChunkBytes := by
  unfold checkConvDenseChunks64K at hOk; simp only [hNotSparse, Bool.not_false, ↓reduceIte] at hOk
  exact fun g hg hPos => checkConvDenseChunks64KLoop_sound sh t extraChunkBytes hasBiasInKernel
    ((1 : Nat) <<< t.f) ((1 : Nat) <<< t.f) 0 (Nat.sub_zero _).symm hOk g (Nat.zero_le _) hg hPos

/-- `validateConvOcgSafety` guarantees `ocg = 0` for depthwise and `ocg ≤ 4` (strictly within
    target profile limits) for ALL targets and conv modes! -/
theorem convOcgSafety_bounds (target : Target) (sh : ConvSpec) (t : Tiling)
    (hOk : validateConvOcgSafety target sh t = .ok ()) :
    t.ocg ≤ 4 ∧ (sh.effMode = .depthwise → t.ocg = 0) := by
  unfold validateConvOcgSafety at hOk
  cases hMode : sh.effMode with
  | depthwise =>
    rw [hMode] at hOk; dsimp only at hOk
    have h0 : t.ocg = 0 := by simpa using (except_if_err_ok hOk).1
    exact ⟨h0 ▸ Nat.zero_le 4, fun _ => h0⟩
  | dense =>
    rw [hMode] at hOk; dsimp only at hOk
    have hMaxLe4 : (if !sh.is1x1 && sh.sx == 1 && sh.sy == 1 then
        target.profile.dense3x3Stride1MaxOcg else 4) ≤ 4 := by
      split
      · cases target <;> decide
      · exact Nat.le_refl 4
    exact ⟨Nat.le_trans (Nat.le_of_not_lt (except_if_err_ok hOk).1) hMaxLe4, fun h => nomatch h⟩

-- ============================================================================
-- 4C. Engine Family 2 & 3: `pe` & `neAct` (LUT / Pool / Reduce) → Verifier Soundness
-- ============================================================================

/-- `peTileM` matches `Vane.Verify`'s exact check `expM = min (maxK - k) (ceilLog2 th)` and fits in 4 bits. -/
theorem pe_peTileM_matches_verifier (twoSource : Bool) (k th : Nat)
    (hkLo : 4 ≤ k) (hkHi : k ≤ peMaxK twoSource) :
    peTileM twoSource k th = min ((if twoSource then 8 else 9) - k) (ceilLog2 th) ∧
    peTileM twoSource k th < 16 ∧ k < 16 := by
  unfold peTileM peMaxK at *
  have h9 : (if twoSource then 8 else 9) ≤ 9 := by cases twoSource <;> decide
  exact ⟨rfl, Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (by omega), Nat.lt_of_le_of_lt hkHi (by omega)⟩

/-- `broadcastDims` legality: whenever `broadcastDims s1 s2 = .ok out`, the emitted `peBcast` flags
    satisfy BOTH `Vane.Verify` broadcast invariants:
    1. never sets a broadcast flag on an axis of size `1`,
    2. never broadcasts both sources on the same axis! -/
theorem pe_broadcastDims_verifier_legal (s1 s2 out : TensorDims)
    (hOk : broadcastDims s1 s2 = .ok out) :
    let b1W := if s1.w != out.w then 1 else 0
    let b1H := if s1.h != out.h then 1 else 0
    let b1C := if s1.c != out.c then 1 else 0
    let b2W := if s2.w != out.w then 1 else 0
    let b2H := if s2.h != out.h then 1 else 0
    let b2C := if s2.c != out.c then 1 else 0
    (b1W = 1 → out.w > 1) ∧ (b1H = 1 → out.h > 1) ∧ (b1C = 1 → out.c > 1) ∧
    (b2W = 1 → out.w > 1) ∧ (b2H = 1 → out.h > 1) ∧ (b2C = 1 → out.c > 1) ∧
    ¬ (b1W = 1 ∧ b2W = 1) ∧ ¬ (b1H = 1 ∧ b2H = 1) ∧ ¬ (b1C = 1 ∧ b2C = 1) := by
  have hValAxis : ∀ a b lbl ax, validateBroadcastAxis a b lbl ax = .ok () → a = 1 ∨ a = b := fun a b _ _ h => by
    unfold validateBroadcastAxis at h; have hc := (except_if_err_ok h).1
    by_cases h1 : a = 1
    · exact Or.inl h1
    · by_cases h2 : a = b
      · exact Or.inr h2
      · exact absurd (by simp [h1, h2]) hc
  have hValDims : ∀ d lbl, validateTensorDims d lbl = .ok () → d.c > 0 ∧ d.h > 0 ∧ d.w > 0 := fun d _ h => by
    unfold validateTensorDims at h; simp only [bind, Except.bind, pure, Except.pure] at h
    obtain ⟨hc, h⟩ := except_if_err_ok h; obtain ⟨hh, h⟩ := except_if_err_ok h; obtain ⟨hw, _⟩ := except_if_err_ok h
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc hh hw
    exact ⟨Nat.pos_of_ne_zero hc.1, Nat.pos_of_ne_zero hh.1, Nat.pos_of_ne_zero hw.1⟩
  have hAxisRule : ∀ a b : Nat, a > 0 → b > 0 → (a = 1 ∨ a = max a b) → (b = 1 ∨ b = max a b) →
      ((if a != max a b then 1 else 0) = 1 → max a b > 1) ∧
      ((if b != max a b then 1 else 0) = 1 → max a b > 1) ∧
      ¬ ((if a != max a b then 1 else 0) = 1 ∧ (if b != max a b then 1 else 0) = 1) := by
    intro a b ha hb h1 h2
    have hne : ∀ x m : Nat, (if x != m then 1 else 0) = 1 → x ≠ m := fun x m h he => by simp [he] at h
    exact ⟨fun h => by have := hne _ _ h; omega, fun h => by have := hne _ _ h; omega,
           fun ⟨hA, hB⟩ => by have := hne _ _ hA; have := hne _ _ hB; omega⟩
  unfold broadcastDims at hOk
  obtain ⟨_, hv1, hOk⟩ := except_bind_ok hOk; obtain ⟨_, hv2, hOk⟩ := except_bind_ok hOk
  obtain ⟨_, ha1, hOk⟩ := except_bind_ok hOk; obtain ⟨_, ha2, hOk⟩ := except_bind_ok hOk
  obtain ⟨_, ha3, hOk⟩ := except_bind_ok hOk; obtain ⟨_, ha4, hOk⟩ := except_bind_ok hOk
  obtain ⟨_, ha5, hOk⟩ := except_bind_ok hOk; obtain ⟨_, ha6, hOk⟩ := except_bind_ok hOk; cases hOk
  have ⟨hc1, hh1, hw1⟩ := hValDims s1 "src1" hv1; have ⟨hc2, hh2, hw2⟩ := hValDims s2 "src2" hv2
  have rc := hAxisRule s1.c s2.c hc1 hc2 (hValAxis _ _ _ _ ha1) (hValAxis _ _ _ _ ha4)
  have rh := hAxisRule s1.h s2.h hh1 hh2 (hValAxis _ _ _ _ ha2) (hValAxis _ _ _ _ ha5)
  have rw' := hAxisRule s1.w s2.w hw1 hw2 (hValAxis _ _ _ _ ha3) (hValAxis _ _ _ _ ha6)
  exact ⟨rw'.1, rh.1, rc.1, rw'.2.1, rh.2.1, rc.2.1, rw'.2.2, rh.2.2, rc.2.2⟩

/-- Every `PeBinOp.regValue` matches one of the 5 verifier-accepted `regPeOp` encodings. -/
theorem peBinOp_regValue_valid (op : PeBinOp) :
    op.regValue = peOpAddValue ∨ op.regValue = peOpSubValue ∨ op.regValue = peOpMulValue ∨
    op.regValue = peOpMaxValue ∨ op.regValue = peOpMinValue := by
  cases op <;> simp [PeBinOp.regValue]

/-- PE anti-hang L2 channel stride invariant: `2 * min (alignUp w 8) (max (peStripWidth k) 32)`
    is always at least `2 * min (alignUp w 8) 32` (never below 64B when `w ≥ 32`) and even. -/
theorem pe_stage_chanStride_antihang (w k : Nat) :
    let chs := 2 * min (alignUp w 8) (max (peStripWidth k) 32)
    chs % 2 = 0 ∧ (w ≥ 32 → chs ≥ 64) :=
  ⟨Nat.mul_mod_right 2 _, fun hw =>
    Nat.mul_le_mul_left 2 (Nat.le_min.mpr ⟨Nat.le_trans hw (alignUp_ge_local w 8), Nat.le_max_right _ _⟩)⟩

/-- Direct soundness of `encodePeTileWord` (called inside `emitPeTask`): for any legal
    `4 ≤ k ≤ peMaxK twoSource`, succeeds and decodes `(k, peTileM twoSource k th)` identically. -/
theorem encodePeTileWord_verifier_sound (twoSource : Bool) (k th : Nat)
    (hkLo : 4 ≤ k) (hkHi : k ≤ peMaxK twoSource) :
    ∃ w, encodePeTileWord twoSource k th = .ok w ∧
      decodeFieldChecked peTileLayout w "k" = .ok k.toUInt32 ∧
      decodeFieldChecked peTileLayout w "m" = .ok (peTileM twoSource k th).toUInt32 := by
  have hM := pe_peTileM_matches_verifier twoSource k th hkLo hkHi
  unfold encodePeTileWord; simp only [bind, Except.bind, natToU32_lt hM.2.2, natToU32_lt hM.2.1]
  exact encodeWord_roundtrip_ex ⟨nat_toUInt32_lt hM.2.2, nat_toUInt32_lt hM.2.1, trivial⟩ fun _ h => h

/-- Direct soundness of `encodePeBcastWord` (called inside `emitPeTask`): succeeds for any
    `broadcastDims`-validated `(s1, s2, out)`, decodes every broadcast bit back identically,
    and guarantees `Vane.Verify`'s two broadcast invariants (never on axis=1, never both sources). -/
theorem encodePeBcastWord_verifier_sound (s1 s2 out : TensorDims)
    (hOk : broadcastDims s1 s2 = .ok out) :
    ∃ w, encodePeBcastWord s1 s2 out = .ok w ∧
      decodeFieldChecked peBcastLayout w "src1W" = .ok (if s1.w != out.w then 1 else 0) ∧
      decodeFieldChecked peBcastLayout w "src1H" = .ok (if s1.h != out.h then 1 else 0) ∧
      decodeFieldChecked peBcastLayout w "src1C" = .ok (if s1.c != out.c then 1 else 0) ∧
      decodeFieldChecked peBcastLayout w "src2W" = .ok (if s2.w != out.w then 1 else 0) ∧
      decodeFieldChecked peBcastLayout w "src2H" = .ok (if s2.h != out.h then 1 else 0) ∧
      decodeFieldChecked peBcastLayout w "src2C" = .ok (if s2.c != out.c then 1 else 0) ∧
      ¬ (s1.w != out.w ∧ s2.w != out.w) ∧
      ¬ (s1.h != out.h ∧ s2.h != out.h) ∧
      ¬ (s1.c != out.c ∧ s2.c != out.c) := by
  have hBr := pe_broadcastDims_verifier_legal s1 s2 out hOk
  unfold encodePeBcastWord
  exact encodeWord_roundtrip_ex
    ⟨bool_ite_u32_lt _, bool_ite_u32_lt _, bool_ite_u32_lt _,
      bool_ite_u32_lt _, bool_ite_u32_lt _, bool_ite_u32_lt _, trivial⟩
    fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2,
      fun ⟨ha, hb⟩ => hBr.2.2.2.2.2.2.1 ⟨by simp [ha], by simp [hb]⟩,
      fun ⟨ha, hb⟩ => hBr.2.2.2.2.2.2.2.1 ⟨by simp [ha], by simp [hb]⟩,
      fun ⟨ha, hb⟩ => hBr.2.2.2.2.2.2.2.2 ⟨by simp [ha], by simp [hb]⟩⟩

/-- Standalone `neAct` register consistency directly on `encodeNeActOpWord` (called inside `emitNeActTask`). -/
theorem neAct_control_regs_sound (hasShift isRelu isLut : Bool) :
    (∃ wDw, encodeWord dwGroupsLayout #[("perGroupIn", 1)] = .ok wDw ∧
      decodeFieldChecked dwGroupsLayout wDw "perGroupIn" = .ok 1) ∧
    (∃ wOp, encodeNeActOpWord hasShift isRelu isLut = .ok wOp ∧
      decodeFieldChecked neActOpLayout wOp "noShift" = .ok (if hasShift then 0 else 1) ∧
      decodeFieldChecked neActOpLayout wOp "relu" = .ok (if isRelu then 1 else 0) ∧
      decodeFieldChecked neActOpLayout wOp "lut" = .ok (if isLut then 1 else 0)) := by
  have hNoSh : (if hasShift then (0 : UInt32) else 1).toNat < 2 := by cases hasShift <;> decide
  refine ⟨⟨_, rfl, rfl⟩, ?_⟩; unfold encodeNeActOpWord
  exact encodeWord_roundtrip_ex ⟨hNoSh, bool_ite_u32_lt _, bool_ite_u32_lt _, trivial⟩ fun _ h => h

/-- `neAct` LUT table size is 128B (64B-aligned) and `encodeNeActLutCfgWord` (called inside
    `emitNeActTask`) encodes cleanly for any `taskId < 255`. -/
theorem neAct_lut_table_and_cfg_sound (taskId : Nat) (ht : taskId < 255) :
    lutTableBytes = 128 ∧ lutTableBytes % 64 = 0 ∧
    (encodeNeActLutCfgWord taskId).isOk = true := by
  refine ⟨rfl, by decide, ?_⟩
  have ht256 : taskId < 256 := Nat.lt_trans ht (by decide)
  unfold encodeNeActLutCfgWord; simp only [bind, Except.bind, natToU32_lt ht256]
  exact encodeWord_isOk ⟨by decide, by decide, nat_toUInt32_lt ht256, trivial⟩

/-- `peReduceAxes` preserves exact total elements (`sN * sC * sD * sH = c * h`) for all 4
    `(reduceC, reduceH)` axis combinations (matching `verifyPeReduceTaskMulti`!). -/
theorem peReduceAxes_element_conservation (c h : Nat) (reduceC reduceH : Bool) :
    let ax := peReduceAxes c h reduceC reduceH
    ax.sN * ax.sC * ax.sD * ax.sH = c * h := by
  cases reduceC <;> cases reduceH
  · by_cases hc : c = 1 <;> simp [peReduceAxes, hc, Nat.mul_comm]
  · simp [peReduceAxes, Nat.mul_comm]
  · simp [peReduceAxes, Nat.mul_comm]
  · by_cases hlt : h < c <;> simp [peReduceAxes, hlt, Nat.mul_comm]

-- ============================================================================
-- 4D. Engine Family 4: `dmaView` → Verifier Soundness
-- ============================================================================

/-- Direct soundness of `encodeDmaViewCommonWord` (called inside `emitDmaViewTask`):
    for verifier-legal shifts `shPref ≤ shMax ≤ 4` and `f ≤ 4`, succeeds and decodes
    `kind = 0`, `shMin = shPref ≤ shMax ≤ 4`, `F = f`, `transposeOut`, `transposeWideGroup`. -/
theorem encodeDmaViewCommonWord_verifier_sound
    (shPref shMax f : Nat) (transposeOut transposeWideGroup : Bool)
    (hSh : shPref ≤ shMax) (hMax : shMax ≤ 4) (hf : f ≤ 4) :
    ∃ w, encodeDmaViewCommonWord shPref shMax f transposeOut transposeWideGroup = .ok w ∧
      decodeFieldChecked neViewCommonLayout w "kind" = .ok 0 ∧
      decodeFieldChecked neViewCommonLayout w "shPref" = .ok shPref.toUInt32 ∧
      decodeFieldChecked neViewCommonLayout w "shMin" = .ok shPref.toUInt32 ∧
      decodeFieldChecked neViewCommonLayout w "shMax" = .ok shMax.toUInt32 ∧
      decodeFieldChecked neViewCommonLayout w "F" = .ok f.toUInt32 ∧
      decodeFieldChecked neViewCommonLayout w "transposeOut" = .ok (if transposeOut then 1 else 0) ∧
      decodeFieldChecked neViewCommonLayout w "transposeWideGroup" = .ok (if transposeWideGroup then 1 else 0) := by
  have hsp := le4_lt8 (Nat.le_trans hSh hMax); have hsm := le4_lt8 hMax; have hfc := le4_lt8 hf
  unfold encodeDmaViewCommonWord; simp only [bind, Except.bind, natToU32_lt hsp, natToU32_lt hsm, natToU32_lt hfc]
  exact encodeWord_roundtrip_ex
    ⟨by decide, nat_toUInt32_lt hsp, nat_toUInt32_lt hsp, nat_toUInt32_lt hsm, nat_toUInt32_lt hfc,
      bool_ite_u32_lt _, bool_ite_u32_lt _, trivial⟩ fun _ h => h

/-- `dmaView` T-mode (`transposeCW = true`) groupCode / ocg / channel-group coverage consistency
    matches `verifyNeViewTaskMulti`'s checks for all `c ≤ 128`! -/
theorem dmaView_tmode_matches_verifier (c : Nat) :
    groupCode c = (1 : Nat) <<< groupCodeLog2 c ∧
    groupCodeLog2 c ≤ 3 ∧
    (c ≤ 128 → c ≤ (1 : Nat) <<< (4 + groupCodeLog2 c)) := by
  unfold groupCode groupCodeLog2
  split
  · rename_i h; exact ⟨rfl, by decide, fun _ => h⟩
  · split
    · rename_i h; exact ⟨rfl, by decide, fun _ => h⟩
    · split
      · rename_i h; exact ⟨rfl, by decide, fun _ => h⟩
      · exact ⟨rfl, by decide, fun hc => hc⟩

/-- `dmaView` `pack_out` DMA tile extent soundness (supporting `n ≥ 1` batch strides!):
    for any `OutputSlot` packed by `packOutputSlots` with `n, c, h, w ≥ 1`, the `ane_hx_dma_tile`
    raw extent `2 * w + (h - 1) * rSt + (c - 1) * pSt + (n - 1) * bSt` aligned up to 64B equals
    `slot.byteSize` EXACTLY, and therefore `slot.byteOffset + alignedExt ≤ totalBytes`! -/
theorem dmaView_packOut_dma_tile_bounds (n c h w : Nat)
    (hn : n > 0) (hc : c > 0) (hh : h > 0) :
    let rSt := alignUp (2 * w) 64
    let pSt := h * rSt
    let bSt := c * pSt
    let rawExt := 2 * w + (h - 1) * rSt + (c - 1) * pSt + (n - 1) * bSt
    let alignedExt := alignUp rawExt 64
    alignedExt % 64 = 0 ∧ alignedExt = n * bSt := by
  intro rSt pSt bSt rawExt alignedExt
  have hRow64 := alignUp_dvd_64 (2 * w); have hp64 := mul_mod_64 h hRow64
  have hTail64 := add_mod_64 (add_mod_64 (mul_mod_64 (h - 1) hRow64) (mul_mod_64 (c - 1) hp64))
    (mul_mod_64 (n - 1) (mul_mod_64 c hp64))
  refine ⟨alignUp_dvd_64 rawExt, ?_⟩
  calc alignedExt
      = rSt + ((h - 1) * rSt + (c - 1) * pSt + (n - 1) * bSt) := by
        dsimp [alignedExt]
        rw [show rawExt = 2 * w + ((h - 1) * rSt + (c - 1) * pSt + (n - 1) * bSt) by dsimp [rawExt]; simp only [Nat.add_assoc],
            alignUp_add_dvd_64 _ _ hTail64]
    _ = ((h - 1) * rSt + rSt) + (c - 1) * pSt + (n - 1) * bSt := by omega
    _ = ((c - 1) * pSt + pSt) + (n - 1) * bSt := by rw [mul_pred_add hh rSt, Nat.add_comm pSt]
    _ = (n - 1) * bSt + bSt := by rw [mul_pred_add hc pSt, Nat.add_comm bSt]
    _ = n * bSt := mul_pred_add hn bSt

/-- H-stripped multi-output `pack_out_{oi}_s{si}` DMA tile bounds:
    for strip `rowOff` with `rowOff + stripH ≤ fullH` and `stripH > 0, c > 0`,
    `subviewByteOff = slotOff + rowOff * rSt` is 64B-aligned and the aligned DMA extent
    stays strictly within `[slotOff, slotOff + c * fullH * rSt)`! -/
theorem dmaView_packOut_strip_dma_bounds (slotOff rowOff stripH fullH c w : Nat)
    (hSlot64 : slotOff % 64 = 0) (hc : c > 0) (hStrip : stripH > 0)
    (hBound : rowOff + stripH ≤ fullH) :
    let rSt := alignUp (2 * w) 64
    let pSt := fullH * rSt
    let subOff := slotOff + rowOff * rSt
    let rawExt := 2 * w + (stripH - 1) * rSt + (c - 1) * pSt
    subOff % 64 = 0 ∧ alignUp rawExt 64 % 64 = 0 ∧
    subOff + alignUp rawExt 64 ≤ slotOff + c * pSt := by
  intro rSt pSt subOff rawExt
  have hRow64 := alignUp_dvd_64 (2 * w)
  have hTail64 := add_mod_64 (mul_mod_64 (stripH - 1) hRow64) (mul_mod_64 (c - 1) (mul_mod_64 fullH hRow64))
  have hExtEq : alignUp rawExt 64 = stripH * rSt + (c - 1) * pSt := by
    rw [show rawExt = 2 * w + ((stripH - 1) * rSt + (c - 1) * pSt) by dsimp [rawExt]; rw [Nat.add_assoc],
      alignUp_add_dvd_64 _ _ hTail64, ← Nat.add_assoc, Nat.add_comm rSt, mul_pred_add hStrip rSt]
  refine ⟨add_mod_64 hSlot64 (mul_mod_64 _ hRow64), alignUp_dvd_64 rawExt, ?_⟩
  have hRowFit : rowOff * rSt + stripH * rSt ≤ pSt := by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right rSt hBound
  have hSplitC := mul_pred_add hc pSt
  rw [hExtEq]; dsimp [subOff]; omega

-- ============================================================================
-- 4E. Engine Family 5: `neMatmul` → Verifier Soundness
-- ============================================================================

/-- Direct soundness of `encodeMatmulCommonWord` (called inside `Vane.Matmul.buildMatmulTaskMulti`):
    for `shPref ≤ shMax ≤ 4`, `f ≤ 4`, and `isDyn := m * b > 1`, succeeds and matches EVERY check
    of `Vane.Verify` (`lo2 = if alignUp n 8 ≤ 64 then 1 else 0`, `shMin = shPref ≤ shMax ≤ 4`,
    `F = f`, and `dynKern = if isDyn then 1 else 0` — strictly `0` when `m * b = 1`)! -/
theorem encodeMatmulCommonWord_verifier_sound
    (n shPref shMax f : Nat) (isDyn : Bool)
    (hSh : shPref ≤ shMax) (hMax : shMax ≤ 4) (hf : f ≤ 4) :
    ∃ w, encodeMatmulCommonWord n shPref shMax f isDyn = .ok w ∧
      decodeFieldChecked neMatmulCommonLayout w "lo2" = .ok (if alignUp n 8 ≤ 64 then 1 else 0) ∧
      decodeFieldChecked neMatmulCommonLayout w "shPref" = .ok shPref.toUInt32 ∧
      decodeFieldChecked neMatmulCommonLayout w "shMin" = .ok shPref.toUInt32 ∧
      decodeFieldChecked neMatmulCommonLayout w "shMax" = .ok shMax.toUInt32 ∧
      decodeFieldChecked neMatmulCommonLayout w "F" = .ok f.toUInt32 ∧
      decodeFieldChecked neMatmulCommonLayout w "dynKern" = .ok (if isDyn then 1 else 0) := by
  have hsp := le4_lt8 (Nat.le_trans hSh hMax); have hsm := le4_lt8 hMax; have hfc := le4_lt8 hf
  have hLo : (if alignUp n 8 ≤ 64 then (1 : UInt32) else 0).toNat < 2 := by split <;> decide
  unfold encodeMatmulCommonWord; simp only [bind, Except.bind, natToU32_lt hsp, natToU32_lt hsm, natToU32_lt hfc]
  exact encodeWord_roundtrip_ex
    ⟨hLo, nat_toUInt32_lt hsp, nat_toUInt32_lt hsp, nat_toUInt32_lt hsm, nat_toUInt32_lt hfc,
      bool_ite_u32_lt _, trivial⟩ fun _ h => h

/-- Direct soundness of `encodeMatmulKernelStageWord` (called inside `Vane.Matmul.buildMatmulTaskMulti`):
    for `taskId < 255`, succeeds and satisfies EVERY `kernelStage` (`0x5500`) check in `Vane.Verify`
    (`sparse = 0`, `kernEn = 1`, `kernCfg = 1`, `isLast`, `h17Dyn = target.profile.dynKernelStageBit && isDyn`,
    and `stage = taskId + 1`)! -/
theorem encodeMatmulKernelStageWord_verifier_sound
    (target : Target) (isLast isDyn : Bool) (taskId : Nat) (ht : taskId < 255) :
    encodeMatmulKernelStageWord target isLast isDyn taskId =
      .ok (((((((0 : UInt32) ||| ((0 : UInt32) <<< 5)) ||| ((1 : UInt32) <<< 6)) |||
        ((if isLast then (1 : UInt32) else 0) <<< 7)) ||| ((1 : UInt32) <<< 9)) |||
        ((if target.profile.dynKernelStageBit && isDyn then (1 : UInt32) else 0) <<< 10)) |||
        ((taskId + 1).toUInt32 <<< 16)) := by
  have ht1 : taskId + 1 < 256 := Nat.succ_lt_succ ht
  unfold encodeMatmulKernelStageWord; simp only [bind, Except.bind, natToU32_lt ht1]
  exact encodeWord_eq_foldWord
    ⟨by decide, by decide, bool_ite_u32_lt _, by decide, bool_ite_u32_lt _, nat_toUInt32_lt ht1, trivial⟩

/-- `neMatmul` 1×1 stride-1 `convCfg`, `neMatmulCfg` (`dynKern=1`), and `neTile` (`ocg=0, fat=0, WU=0`)
    encode cleanly and satisfy `verifyNeMatmulTaskMulti`'s register checks for all targets! -/
theorem neMatmul_static_regs_sound (target : Target) :
    (∃ wConv, encodeWord convCfgLayout #[
        ("kw", 1), ("kh", 1), ("sx", 1), ("sy", 1), ("pl", 0), ("pt", 0), ("hx", 1), ("vy", 1)
      ] = .ok wConv ∧
      decodeFieldChecked convCfgLayout wConv "kw" = .ok 1 ∧
      decodeFieldChecked convCfgLayout wConv "kh" = .ok 1 ∧
      decodeFieldChecked convCfgLayout wConv "sx" = .ok 1 ∧
      decodeFieldChecked convCfgLayout wConv "sy" = .ok 1 ∧
      decodeFieldChecked convCfgLayout wConv "pl" = .ok 0 ∧
      decodeFieldChecked convCfgLayout wConv "pt" = .ok 0 ∧
      decodeFieldChecked convCfgLayout wConv "hx" = .ok 1 ∧
      decodeFieldChecked convCfgLayout wConv "vy" = .ok 1) ∧
    (decodeFieldChecked (neMatmulCfgLayout target) (neCfgDynValue target) "dynKern" = .ok 1) ∧
    (∃ wTile, encodeWord neTileLayout #[("ocg", 0), ("fat", 0), ("WU", 0)] = .ok wTile ∧
      decodeFieldChecked neTileLayout wTile "ocg" = .ok 0 ∧
      decodeFieldChecked neTileLayout wTile "fat" = .ok 0 ∧
      decodeFieldChecked neTileLayout wTile "WU" = .ok 0) := by
  refine ⟨⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, ⟨_, rfl, rfl, rfl, rfl⟩⟩
  cases target <;> rfl

/-- `neMatmul` M-slice bound soundness: for any `1 ≤ m ≤ 16`, `f = ceilLog2 m` satisfies
    `f ≤ 4` and `m ≤ (1 : Nat) <<< f` (the exact `verifyNeMatmulTaskMulti` checks!). -/
theorem neMatmul_m_slice_f_sound (m : Nat) (h1 : 1 ≤ m) (h16 : m ≤ 16) :
    ceilLog2 m ≤ 4 ∧ m ≤ (1 : Nat) <<< ceilLog2 m :=
  (show ∀ k < 17, 1 ≤ k → ceilLog2 k ≤ 4 ∧ k ≤ (1 : Nat) <<< ceilLog2 k by decide) m (Nat.lt_succ_of_le h16) h1

/-- `neMatmul` kernel chunk size and M-slice offset `m0 * matmulChunkSize k` are always 64B-aligned. -/
theorem neMatmul_kernel_offset_aligned_64 (m0 k : Nat) :
    matmulChunkSize k % 64 = 0 ∧ (m0 * matmulChunkSize k) % 64 = 0 :=
  have h1 := alignUp_dvd_64 (2 * k)
  ⟨h1, mul_mod_64 m0 h1⟩

/-- `neMatmul` `planMatmulScratchTranspose` workspace soundness:
    whenever `planMatmulScratchTranspose b rows cols = .ok (cp, reqScratch)`:
    1. `reqScratch` is 64B-aligned,
    2. `reqScratch` covers the actual transposed tensor span `b * cols * alignUp (2 * rows) 64`,
    3. all active DMA strides (`inPlaneStride`, `inNStride`, `outPlaneStride`, `outNStride`) are 64B-aligned,
    4. if `cp.transposeCW = true`, then `rows ≤ 128` (satisfying the T-mode channel coverage bound)! -/
theorem neMatmul_scratch_transpose_workspace_sound (b rows cols : Nat) (cp : ViewCopy) (reqScratch : Nat)
    (hOk : planMatmulScratchTranspose b rows cols = .ok (cp, reqScratch)) :
    reqScratch % 64 = 0 ∧
    b * cols * alignUp (2 * rows) 64 ≤ reqScratch ∧
    cp.inPlaneStride % 64 = 0 ∧ cp.inNStride % 64 = 0 ∧
    cp.outPlaneStride % 64 = 0 ∧ cp.outNStride % 64 = 0 ∧
    (cp.transposeCW = true → rows ≤ 128) := by
  have hIte64 : ∀ (p : Prop) [Decidable p] {x : Nat}, x % 64 = 0 → (if p then x else 0) % 64 = 0 :=
    fun _ _ _ hx => by split <;> first | exact hx | rfl
  unfold planMatmulScratchTranspose at hOk; simp only [bind, Except.bind, pure, Except.pure] at hOk
  obtain ⟨_, hOk⟩ := except_if_err_ok hOk
  split at hOk
  · rename_i h11
    simp only [Bool.and_eq_true, beq_iff_eq] at h11
    simp only [Except.ok.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨rfl, rfl⟩
    refine ⟨alignUp_dvd_64 _, ?_, rfl, hIte64 _ rfl, rfl, hIte64 _ rfl, fun h => nomatch h⟩
    rw [h11.1, h11.2, Nat.mul_one, show alignUp (2 * 1) 64 = 64 by decide]
    exact alignUp_ge_local (b * dmaLineBytes) 64
  · obtain ⟨hLe128, hOk⟩ := except_if_err_ok hOk
    simp only [Except.ok.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨rfl, rfl⟩
    have hInRow64 := alignUp_dvd_64 (2 * cols); have hOutRow64 := alignUp_dvd_64 (2 * rows)
    refine ⟨alignUp_dvd_64 _, Nat.le_trans (Nat.le_max_left _ _) (alignUp_ge_local _ 64),
      hIte64 _ hInRow64, hIte64 _ (mul_mod_64 _ hInRow64),
      hIte64 _ hOutRow64, hIte64 _ (mul_mod_64 _ hOutRow64),
      fun _ => Nat.le_of_not_lt hLe128⟩

end Vane.Proofs.Emit
