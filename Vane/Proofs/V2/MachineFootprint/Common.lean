import Vane.Spec.MachineMicroOp
import Vane.Proofs.V2.ConcurrentSync.Core

/-!
# MachineFootprint Common Infrastructure

Low-level `MemPort`, `writeRegion`, `poisonRange`, `allCoords`, `ProgState` lemmas,
decoder invariants, and `TaskOpWithinFootprint` shared across `MachineFootprint` submodules.
-/

namespace Vane.Proofs.V2

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

-- ============================================================================
-- 1. Low-Level `MemPort`, `writeRegion`, `poisonRange`, `allCoords`, `ProgState` Lemmas
-- ============================================================================

theorem ex_bind_mf {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem ex_ite_err {α : Type} {c : Bool} {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if c = true then (Except.error msg >>= k) else k ()) = .ok r) :
    c = false ∧ k () = .ok r := by
  cases c with
  | true => cases h
  | false => exact ⟨rfl, h⟩

theorem ex_ite_prop_err {α : Type} {P : Prop} [Decidable P] {msg : String}
    {k : Unit → Except String α} {r : α}
    (h : (if P then (Except.error msg >>= k) else k ()) = .ok r) :
    ¬ P ∧ k () = .ok r := by
  by_cases hP : P
  · simp [hP, bind, Except.bind] at h
  · simp only [hP, ↓reduceIte] at h; exact ⟨hP, h⟩

theorem ex_map_ok {ε α β : Type} {x : Except ε α} {f : α → β} {b : β}
    (h : (f <$> x) = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error _ => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

theorem alignUp64_ge_mf (n : Nat) : n ≤ alignUp n 64 := by
  unfold alignUp
  simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

private theorem alignUp64_dvd_mf (n : Nat) : alignUp n 64 % 64 = 0 := by
  unfold alignUp
  simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split
  · next h => exact beq_iff_eq.mp h
  · next h =>
    have hne : n % 64 ≠ 0 := by simpa using h
    have hlt : n % 64 < 64 := Nat.mod_lt _ (by omega)
    omega

theorem alignUp64_add_left {a b : Nat} (ha : a % 64 = 0) :
    alignUp (a + b) 64 = a + alignUp b 64 := by
  unfold alignUp
  simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have hmod : (a + b) % 64 = b % 64 := by omega
  rw [hmod]
  split <;> omega

/-- Validated alignment and non-overlap stride invariant for a `c × h × w` `MemPort`. -/
def mfPortStridesOk (p : MemPort) (c h w : Nat) : Prop :=
  match p.layout with
  | .chw =>
    p.base % 64 = 0 ∧ p.rowStride % 64 = 0 ∧ p.chanStride % 64 = 0 ∧
    2 * w ≤ p.rowStride ∧ h * p.rowStride ≤ p.chanStride
  | .hcw =>
    p.base % 64 = 0 ∧ p.chanStride % 16 = 0 ∧ p.rowStride % 16 = 0 ∧
    2 * w ≤ p.chanStride ∧ c * p.chanStride ≤ p.rowStride

private theorem mf_checkStrides_elim {p : MemPort} {c h w : Nat} {name : String}
    (hOk : p.checkStrides c h w name = .ok ()) : mfPortStridesOk p c h w := by
  unfold MemPort.checkStrides at hOk; unfold mfPortStridesOk
  cases hl : p.layout <;> simp only [hl] at hOk ⊢ <;>
  · split at hOk
    · cases hOk
    · rename_i hAlign
      split at hOk
      · cases hOk
      · rename_i hStride
        simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq, not_or, Nat.not_lt] at hAlign hStride
        exact ⟨by omega, by omega, by omega, hStride.1, hStride.2⟩

theorem mf_port_offset_even {p : MemPort} {c h w : Nat}
    (hs : mfPortStridesOk p c h w) (ch y x : Nat) : p.offset ch y x % 2 = 0 := by
  unfold MemPort.offset mfPortStridesOk at *
  cases hl : p.layout <;> rw [hl] at hs
  · rcases hs with ⟨hb, hr, hc, _, _⟩
    have hc2 : p.chanStride % 2 = 0 := by omega
    have hr2 : p.rowStride % 2 = 0 := by omega
    have h1 : (ch * p.chanStride) % 2 = 0 := by rw [Nat.mul_mod, hc2]; simp
    have h2 : (y * p.rowStride) % 2 = 0 := by rw [Nat.mul_mod, hr2]; simp
    omega
  · rcases hs with ⟨hb, hc, hr, _, _⟩
    have hc2 : p.chanStride % 2 = 0 := by omega
    have hr2 : p.rowStride % 2 = 0 := by omega
    have h1 : (ch * p.chanStride) % 2 = 0 := by rw [Nat.mul_mod, hc2]; simp
    have h2 : (y * p.rowStride) % 2 = 0 := by rw [Nat.mul_mod, hr2]; simp
    omega

theorem mf_port_base_ext_even {p : MemPort} {c h w : Nat}
    (hs : mfPortStridesOk p c h w) : (p.base + p.extent c h w) % 2 = 0 := by
  have he : p.extent c h w % 64 = 0 := by unfold MemPort.extent; cases p.layout <;> exact alignUp64_dvd_mf _
  have hb : p.base % 64 = 0 := by
    unfold mfPortStridesOk at hs; cases hl : p.layout <;> rw [hl] at hs <;> exact hs.1
  omega

theorem mf_port_offset_in_extent {p : MemPort} {c h w ch y x : Nat}
    (hs : mfPortStridesOk p c h w) (hch : ch < c) (hy : y < h) (hx : x < w) :
    p.base ≤ p.offset ch y x ∧ p.offset ch y x + 1 < p.base + p.extent c h w := by
  unfold MemPort.offset MemPort.extent mfPortStridesOk at *
  cases hl : p.layout <;> simp only [hl] at hs ⊢
  · rcases hs with ⟨_, _, _, hrow, hchan⟩
    have hge := alignUp64_ge_mf (2 * w + (h - 1) * p.rowStride + (c - 1) * p.chanStride)
    have h1 : ch * p.chanStride ≤ (c - 1) * p.chanStride := Nat.mul_le_mul_right _ (by omega)
    have h2 : y * p.rowStride ≤ (h - 1) * p.rowStride := Nat.mul_le_mul_right _ (by omega)
    omega
  · rcases hs with ⟨_, _, _, hchan, hrow⟩
    have hge := alignUp64_ge_mf (h * p.rowStride)
    have h1 : ch * p.chanStride + 2 * x + 1 < (ch + 1) * p.chanStride := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h2 : (ch + 1) * p.chanStride ≤ c * p.chanStride := Nat.mul_le_mul_right _ hch
    have h3 : y * p.rowStride + ch * p.chanStride + 2 * x + 1 < (y + 1) * p.rowStride := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h4 : (y + 1) * p.rowStride ≤ h * p.rowStride := Nat.mul_le_mul_right _ hy
    omega

private theorem mf_port_coordOf_bounds {p : MemPort} {c h w b ch y x : Nat}
    (hEq : p.coordOf c h w b = some (ch, y, x)) : ch < c ∧ y < h ∧ x < w := by
  unfold MemPort.coordOf at hEq
  split at hEq
  · cases hEq
  · cases hl : p.layout <;> rw [hl] at hEq <;> dsimp only at hEq <;>
    · split at hEq
      · rename_i hc; cases hEq; exact ⟨hc.1, hc.2.1, hc.2.2.2⟩
      · cases hEq

private theorem mf_port_coordOf_disjoint {p : MemPort} {c h w b : Nat}
    (hs : mfPortStridesOk p c h w) (hc0 : 0 < c) (hh0 : 0 < h) (hw0 : 0 < w)
    (hDisj : b < p.base ∨ p.base + p.extent c h w ≤ b) :
    p.coordOf c h w b = none := by
  unfold MemPort.coordOf
  rcases hDisj with hlt | hge
  · simp [hlt]
  · simp only [show ¬(b < p.base) by omega, ↓reduceIte]
    unfold MemPort.extent mfPortStridesOk at *
    cases hl : p.layout <;> simp only [hl] at hs hge ⊢
    · rcases hs with ⟨_, _, _, hrow, hchan⟩
      have hgeExt := alignUp64_ge_mf (2 * w + (h - 1) * p.rowStride + (c - 1) * p.chanStride)
      split
      · rename_i hcond; rcases hcond with ⟨hch, hy, _, hx⟩
        have h1 := Nat.div_add_mod (b - p.base) p.chanStride
        have h2 := Nat.div_add_mod ((b - p.base) % p.chanStride) p.rowStride
        rw [Nat.mul_comm p.chanStride] at h1
        rw [Nat.mul_comm p.rowStride] at h2
        have h3 : (b - p.base) / p.chanStride * p.chanStride ≤ (c - 1) * p.chanStride :=
          Nat.mul_le_mul_right _ (by omega)
        have h4 : (b - p.base) % p.chanStride / p.rowStride * p.rowStride ≤ (h - 1) * p.rowStride :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · rfl
    · rcases hs with ⟨_, _, _, hchan, hrow⟩
      have hgeExt := alignUp64_ge_mf (h * p.rowStride)
      have hrowPos : 0 < p.rowStride := Nat.lt_of_lt_of_le (Nat.mul_pos hc0 (by omega)) hrow
      split
      · rename_i hcond; rcases hcond with ⟨_, hy, _, _⟩
        have h1 := Nat.div_add_mod (b - p.base) p.rowStride
        rw [Nat.mul_comm p.rowStride] at h1
        have hmod : (b - p.base) % p.rowStride < p.rowStride := Nat.mod_lt _ hrowPos
        have h2 : ((b - p.base) / p.rowStride + 1) * p.rowStride ≤ h * p.rowStride :=
          Nat.mul_le_mul_right _ hy
        rw [Nat.add_mul, Nat.one_mul] at h2; omega
      · rfl

private theorem mf_port_coordOf_in_extent {p : MemPort} {c h w i : Nat} {coord : Nat × Nat × Nat}
    (hs : mfPortStridesOk p c h w) (hc0 : 0 < c) (hh0 : 0 < h) (hw0 : 0 < w)
    (hSome : p.coordOf c h w (2 * i) = some coord) :
    p.base ≤ 2 * i ∧ 2 * i < p.base + p.extent c h w := by
  by_cases hIn : p.base ≤ 2 * i ∧ 2 * i < p.base + p.extent c h w
  · exact hIn
  · exfalso
    have hDisj : 2 * i < p.base ∨ p.base + p.extent c h w ≤ 2 * i := by omega
    have hNone := mf_port_coordOf_disjoint hs hc0 hh0 hw0 hDisj
    rw [hNone] at hSome; cases hSome

theorem writeRegion_val_congr (buf : Surface UInt16) (p : MemPort) (c h w ext : Nat)
    {v1 v2 : Nat → Nat → Nat → Option UInt16}
    (hEq : ∀ ch < c, ∀ y < h, ∀ x < w, v1 ch y x = v2 ch y x) :
    writeRegion buf p c h w ext v1 = writeRegion buf p c h w ext v2 := by
  unfold writeRegion
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_ofFn]
    cases hc : p.coordOf c h w (2 * i) with
    | none => rfl
    | some coord =>
      rcases coord with ⟨ch, y, x⟩
      have ⟨hch, hy, hx⟩ := mf_port_coordOf_bounds hc
      exact hEq ch hch y hy x hx

private theorem mf_port_inWrittenRow_false_of_disjoint (p : MemPort) (c h w ext b : Nat)
    (hDisj : b < p.base ∨ p.base + ext ≤ b) :
    p.inWrittenRow c h w ext b = false := by
  unfold MemPort.inWrittenRow
  cases p.layout <;> simp only [Bool.or_eq_true, decide_eq_true_eq]
  · split
    · rfl
    · rename_i h; omega
  · simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega

theorem writeRegion_getD_outside (buf : Surface UInt16) {p : MemPort} {c h w i : Nat}
    (hs : mfPortStridesOk p c h w) (hc0 : 0 < c) (hh0 : 0 < h) (hw0 : 0 < w)
    (hDisj : 2 * i < p.base ∨ p.base + p.extent c h w ≤ 2 * i)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeRegion buf p c h w (p.extent c h w) val).getD i none = buf.getD i none := by
  have hNotIn : p.inWrittenRow c h w (p.extent c h w) (2 * i) = false :=
    mf_port_inWrittenRow_false_of_disjoint p c h w (p.extent c h w) (2 * i) hDisj
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : i < max buf.size ((p.base + p.extent c h w) / 2)
  · simp only [writeRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some,
      mf_port_coordOf_disjoint hs hc0 hh0 hw0 hDisj, hNotIn, Bool.false_eq_true, ↓reduceIte]
  · simp only [writeRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl

theorem poisonRange_getD_outside (buf : Surface UInt16) {lo hi i : Nat}
    (hDisj : hi ≤ 2 * i ∨ 2 * i < lo) :
    (poisonRange buf lo hi).getD i none = buf.getD i none := by
  have hNotIn : ¬(lo ≤ 2 * i ∧ 2 * i < hi) := by omega
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : i < buf.size
  · simp only [poisonRange, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hNotIn, ↓reduceIte]
  · simp only [poisonRange, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl

theorem poisonRanges_getD_outside :
    ∀ (rs : List L2Range) (buf : Surface UInt16) {i : Nat},
      (∀ r ∈ rs, r.hi ≤ 2 * i ∨ 2 * i < r.lo) →
      (poisonRanges buf rs).getD i none = buf.getD i none
  | [], _, _, _ => rfl
  | r :: rs, buf, i, hDisj => by
    unfold poisonRanges
    rw [poisonRanges_getD_outside rs (poisonRange buf r.lo r.hi)
      (fun r' hr' => hDisj r' (List.mem_cons_of_mem _ hr'))]
    exact poisonRange_getD_outside buf (hDisj r (List.mem_cons_self ..))

theorem poisonRanges_append (buf : Surface UInt16) (rs1 rs2 : List L2Range) :
    poisonRanges buf (rs1 ++ rs2) = poisonRanges (poisonRanges buf rs1) rs2 := by
  induction rs1 generalizing buf with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append, poisonRanges]
    exact ih (poisonRange buf r.lo r.hi)

theorem poisonRange_size (buf : Surface UInt16) (lo hi : Nat) :
    (poisonRange buf lo hi).size = buf.size := by
  simp [poisonRange]

private theorem poisonRange_comm (buf : Surface UInt16) (lo1 hi1 lo2 hi2 : Nat) :
    poisonRange (poisonRange buf lo1 hi1) lo2 hi2 =
    poisonRange (poisonRange buf lo2 hi2) lo1 hi1 := by
  unfold poisonRange
  apply Array.ext
  · simp
  · intro i hiL hiR
    have hlt : i < buf.size := by simpa using hiL
    simp only [Array.getElem_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hlt,
      ↓reduceDIte, Option.getD_some]
    by_cases h1 : lo1 ≤ 2 * i ∧ 2 * i < hi1 <;> by_cases h2 : lo2 ≤ 2 * i ∧ 2 * i < hi2 <;>
      simp [h1, h2]

private theorem poisonRange_poisonRanges_comm (buf : Surface UInt16) (lo hi : Nat) (rs : List L2Range) :
    poisonRange (poisonRanges buf rs) lo hi = poisonRanges (poisonRange buf lo hi) rs := by
  induction rs generalizing buf with
  | nil => rfl
  | cons r rs ih =>
    simp only [poisonRanges]
    rw [ih (poisonRange buf r.lo r.hi), poisonRange_comm]

theorem poisonRanges_comm (buf : Surface UInt16) (rs1 rs2 : List L2Range) :
    poisonRanges (poisonRanges buf rs1) rs2 = poisonRanges (poisonRanges buf rs2) rs1 := by
  induction rs1 generalizing buf with
  | nil => rfl
  | cons r rs ih =>
    simp only [poisonRanges]
    rw [ih (poisonRange buf r.lo r.hi), ← poisonRange_poisonRanges_comm]

private theorem writeRegion_poisonRange_comm (buf : Surface UInt16) {p : MemPort} {c h w lo hi : Nat}
    (hs : mfPortStridesOk p c h w) (hc0 : 0 < c) (hh0 : 0 < h) (hw0 : 0 < w)
    (hDisj : hi ≤ p.base ∨ p.base + p.extent c h w ≤ lo)
    (val : Nat → Nat → Nat → Option UInt16) :
    poisonRange (writeRegion buf p c h w (p.extent c h w) val) lo hi =
    writeRegion (poisonRange buf lo hi) p c h w (p.extent c h w) val := by
  unfold poisonRange writeRegion
  apply Array.ext
  · simp
  · intro i hiL hiR
    have hltMax : i < max buf.size ((p.base + p.extent c h w) / 2) := by simpa using hiL
    simp only [Array.getElem_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hltMax,
      ↓reduceDIte, Option.getD_some]
    by_cases hInP : lo ≤ 2 * i ∧ 2 * i < hi
    · have hOutW : 2 * i < p.base ∨ p.base + p.extent c h w ≤ 2 * i := by omega
      have hNotInW : p.inWrittenRow c h w (p.extent c h w) (2 * i) = false :=
        mf_port_inWrittenRow_false_of_disjoint p c h w (p.extent c h w) (2 * i) hOutW
      simp only [hInP, and_self, ↓reduceIte, mf_port_coordOf_disjoint hs hc0 hh0 hw0 hOutW,
        hNotInW, Bool.false_eq_true]
      by_cases hB : i < buf.size
      · simp [hB]
      · simp [hB]
    · simp only [hInP, ↓reduceIte]
      cases hco : p.coordOf c h w (2 * i) with
      | some coord => rfl
      | none =>
        cases hInW : p.inWrittenRow c h w (p.extent c h w) (2 * i) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hB : i < buf.size
          · simp [hB]
          · simp [hB]

theorem writeRegion_poisonRanges_comm (rs : List L2Range) (buf : Surface UInt16)
    {p : MemPort} {c h w : Nat}
    (hs : mfPortStridesOk p c h w) (hc0 : 0 < c) (hh0 : 0 < h) (hw0 : 0 < w)
    (hDisj : ∀ r ∈ rs, r.hi ≤ p.base ∨ p.base + p.extent c h w ≤ r.lo)
    (val : Nat → Nat → Nat → Option UInt16) :
    poisonRanges (writeRegion buf p c h w (p.extent c h w) val) rs =
    writeRegion (poisonRanges buf rs) p c h w (p.extent c h w) val := by
  induction rs generalizing buf with
  | nil => rfl
  | cons r rs ih =>
    simp only [poisonRanges]
    rw [writeRegion_poisonRange_comm buf hs hc0 hh0 hw0 (hDisj r (List.mem_cons_self ..)) val]
    exact ih (poisonRange buf r.lo r.hi) (fun r' hr' => hDisj r' (List.mem_cons_of_mem _ hr'))

theorem writeRegion_writeRegion_comm (buf : Surface UInt16)
    {p1 p2 : MemPort} {c1 h1 w1 c2 h2 w2 : Nat}
    (hs1 : mfPortStridesOk p1 c1 h1 w1) (hc1 : 0 < c1) (hh1 : 0 < h1) (hw1 : 0 < w1)
    (hs2 : mfPortStridesOk p2 c2 h2 w2) (hc2 : 0 < c2) (hh2 : 0 < h2) (hw2 : 0 < w2)
    (hDisj : p1.base + p1.extent c1 h1 w1 ≤ p2.base ∨ p2.base + p2.extent c2 h2 w2 ≤ p1.base)
    (v1 v2 : Nat → Nat → Nat → Option UInt16) :
    writeRegion (writeRegion buf p1 c1 h1 w1 (p1.extent c1 h1 w1) v1) p2 c2 h2 w2 (p2.extent c2 h2 w2) v2 =
    writeRegion (writeRegion buf p2 c2 h2 w2 (p2.extent c2 h2 w2) v2) p1 c1 h1 w1 (p1.extent c1 h1 w1) v1 := by
  have hev1 := mf_port_base_ext_even hs1
  have hev2 := mf_port_base_ext_even hs2
  apply Array.ext
  · simp only [writeRegion, Array.size_ofFn]; omega
  · intro i hiL hiR
    have hL : (writeRegion (writeRegion buf p1 c1 h1 w1 (p1.extent c1 h1 w1) v1) p2 c2 h2 w2 (p2.extent c2 h2 w2) v2)[i] =
        match p2.coordOf c2 h2 w2 (2 * i) with
        | some (ch, y, x) => v2 ch y x
        | none =>
          if p2.inWrittenRow c2 h2 w2 (p2.extent c2 h2 w2) (2 * i) then none
          else (writeRegion buf p1 c1 h1 w1 (p1.extent c1 h1 w1) v1).getD i none := by
      simp [writeRegion]; rfl
    have hR : (writeRegion (writeRegion buf p2 c2 h2 w2 (p2.extent c2 h2 w2) v2) p1 c1 h1 w1 (p1.extent c1 h1 w1) v1)[i] =
        match p1.coordOf c1 h1 w1 (2 * i) with
        | some (ch, y, x) => v1 ch y x
        | none =>
          if p1.inWrittenRow c1 h1 w1 (p1.extent c1 h1 w1) (2 * i) then none
          else (writeRegion buf p2 c2 h2 w2 (p2.extent c2 h2 w2) v2).getD i none := by
      simp [writeRegion]; rfl
    rw [hL, hR]
    by_cases hIn1 : p1.base ≤ 2 * i ∧ 2 * i < p1.base + p1.extent c1 h1 w1
    · have hOut2 : 2 * i < p2.base ∨ p2.base + p2.extent c2 h2 w2 ≤ 2 * i := by omega
      have hNotIn2 := mf_port_inWrittenRow_false_of_disjoint p2 c2 h2 w2 (p2.extent c2 h2 w2) (2 * i) hOut2
      have hlt1 : i < max buf.size ((p1.base + p1.extent c1 h1 w1) / 2) := by omega
      rw [mf_port_coordOf_disjoint hs2 hc2 hh2 hw2 hOut2, hNotIn2,
        writeRegion_getD_outside buf hs2 hc2 hh2 hw2 hOut2 v2]
      simp only [Bool.false_eq_true, ↓reduceIte, writeRegion, Array.getD_eq_getD_getElem?,
        Array.getElem?_ofFn, hlt1, ↓reduceDIte, Option.getD_some]; rfl
    · by_cases hIn2 : p2.base ≤ 2 * i ∧ 2 * i < p2.base + p2.extent c2 h2 w2
      · have hOut1 : 2 * i < p1.base ∨ p1.base + p1.extent c1 h1 w1 ≤ 2 * i := by omega
        have hNotIn1 := mf_port_inWrittenRow_false_of_disjoint p1 c1 h1 w1 (p1.extent c1 h1 w1) (2 * i) hOut1
        have hlt2 : i < max buf.size ((p2.base + p2.extent c2 h2 w2) / 2) := by omega
        rw [mf_port_coordOf_disjoint hs1 hc1 hh1 hw1 hOut1, hNotIn1,
          writeRegion_getD_outside buf hs1 hc1 hh1 hw1 hOut1 v1]
        simp only [Bool.false_eq_true, ↓reduceIte, writeRegion, Array.getD_eq_getD_getElem?,
          Array.getElem?_ofFn, hlt2, ↓reduceDIte, Option.getD_some]; rfl
      · have hOut1 : 2 * i < p1.base ∨ p1.base + p1.extent c1 h1 w1 ≤ 2 * i := by omega
        have hOut2 : 2 * i < p2.base ∨ p2.base + p2.extent c2 h2 w2 ≤ 2 * i := by omega
        have hNotIn1 := mf_port_inWrittenRow_false_of_disjoint p1 c1 h1 w1 (p1.extent c1 h1 w1) (2 * i) hOut1
        have hNotIn2 := mf_port_inWrittenRow_false_of_disjoint p2 c2 h2 w2 (p2.extent c2 h2 w2) (2 * i) hOut2
        rw [mf_port_coordOf_disjoint hs1 hc1 hh1 hw1 hOut1,
          mf_port_coordOf_disjoint hs2 hc2 hh2 hw2 hOut2, hNotIn1, hNotIn2,
          writeRegion_getD_outside buf hs1 hc1 hh1 hw1 hOut1 v1,
          writeRegion_getD_outside buf hs2 hc2 hh2 hw2 hOut2 v2]

private theorem list_all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons]
    rw [h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem list_all_and {α : Type} (l : List α) (p q : α → Bool) :
    l.all (fun x => p x && q x) = (l.all p && l.all q) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, ih]
    cases p a <;> cases q a <;> cases t.all p <;> cases t.all q <;> rfl

theorem allCoords_congr (c h w : Nat) {f1 f2 : Nat → Nat → Nat → Bool}
    (heq : ∀ ch < c, ∀ y < h, ∀ x < w, f1 ch y x = f2 ch y x) :
    allCoords c h w f1 = allCoords c h w f2 := by
  unfold allCoords
  apply list_all_congr; intro ch hch
  rw [List.mem_range] at hch
  apply list_all_congr; intro y hy
  rw [List.mem_range] at hy
  apply list_all_congr; intro x hx
  rw [List.mem_range] at hx
  exact heq ch hch y hy x hx

theorem allCoords_and (c h w : Nat) (f g : Nat → Nat → Nat → Bool) :
    allCoords c h w (fun ch y x => f ch y x && g ch y x) =
    (allCoords c h w f && allCoords c h w g) := by
  unfold allCoords
  have h1 : ∀ ch, ((List.range h).all fun y => (List.range w).all fun x => f ch y x && g ch y x) =
      (((List.range h).all fun y => (List.range w).all fun x => f ch y x) &&
       ((List.range h).all fun y => (List.range w).all fun x => g ch y x)) := by
    intro ch
    have h2 : ∀ y, ((List.range w).all fun x => f ch y x && g ch y x) =
        (((List.range w).all fun x => f ch y x) && ((List.range w).all fun x => g ch y x)) :=
      fun y => list_all_and (List.range w) (f ch y) (g ch y)
    simp only [h2]
    exact list_all_and (List.range h) _ _
  simp only [h1]
  exact list_all_and (List.range c) _ _

theorem bcastIdx_lt {c c1 ch : Nat} (hc : 0 < c) (h1 : c1 = 1 ∨ c1 = c) (hch : ch < c) :
    bcastIdx c1 ch < c1 := by
  unfold bcastIdx
  rcases h1 with rfl | rfl
  · simp
  · split <;> omega

private theorem list_foldl_congr {α β : Type} {l : List α} {f1 f2 : β → α → β} {init : β}
    (h : ∀ b, ∀ a ∈ l, f1 b a = f2 b a) : l.foldl f1 init = l.foldl f2 init := by
  induction l generalizing init with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons, h init x (List.mem_cons_self ..)]
    exact ih (fun b a ha => h b a (List.mem_cons_of_mem _ ha))

private theorem array_foldl_congr {α β : Type} {arr : Array α} {f1 f2 : β → α → β} {init : β}
    (h : ∀ b, ∀ a ∈ arr.toList, f1 b a = f2 b a) : arr.foldl f1 init = arr.foldl f2 init := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact list_foldl_congr h

theorem evalNeConvPixel_read_congr
    {cin hin win cinW kh kw sy sx pt pl oc oy ox : Nat} {isDw : Bool}
    {r1 r2 : Nat → Nat → Nat → UInt16} {weightAt : Nat → Nat → Nat → UInt16} {biasAt : Nat → UInt16}
    (hDw : isDw = true → oc < cin) (hDense : isDw = false → cinW = cin)
    (heq : ∀ ch < cin, ∀ y < hin, ∀ x < win, r1 ch y x = r2 ch y x) :
    evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw r1 weightAt biasAt oc oy ox =
    evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw r2 weightAt biasAt oc oy ox := by
  unfold evalNeConvPixel
  dsimp only
  congr 1
  apply list_foldl_congr
  intro accCi ci hci
  rw [List.mem_range] at hci
  apply array_foldl_congr
  intro accTp tpOpt _
  cases tpOpt with
  | none => rfl
  | some tp =>
    dsimp only
    split
    · rename_i hB
      have hCh : (if isDw = true then oc else ci) < cin := by
        cases isDw
        · simp only [Bool.false_eq_true, ↓reduceIte]; have := hDense rfl; omega
        · simp only [↓reduceIte]; exact hDw rfl
      have hY : (((oy * sy + tp / kw : Nat) : Int) - (pt : Int)).toNat < hin := by omega
      have hX : (((ox * sx + tp % kw : Nat) : Int) - (pl : Int)).toNat < win := by omega
      rw [heq _ hCh _ hY _ hX]
    · rfl

theorem evalPePoolPixel_read_congr
    {cin hin win kh kw sy sx pt pl ch oy ox : Nat} {kind : PePoolKind}
    {r1 r2 : Nat → Nat → Nat → UInt16}
    (hCh : ch < cin)
    (heq : ∀ c < cin, ∀ y < hin, ∀ x < win, r1 c y x = r2 c y x) :
    evalPePoolPixel hin win kh kw sy sx pt pl kind r1 ch oy ox =
    evalPePoolPixel hin win kh kw sy sx pt pl kind r2 ch oy ox := by
  cases kind with
  | max =>
    unfold evalPePoolPixel
    dsimp only
    congr 1
    apply list_foldl_congr
    intro accY ky _
    split
    · rename_i hY
      apply list_foldl_congr
      intro accX kx _
      split
      · rename_i hX
        rw [heq ch hCh _ (by omega) _ (by omega)]
      · rfl
    · rfl
  | avg excludePad =>
    unfold evalPePoolPixel
    dsimp only
    have hRowEq :
        (fun ky =>
          let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
          if 0 ≤ iyInt ∧ iyInt < (hin : Int) then
            let iy := iyInt.toNat
            pePoolSumAxis kw fun kx =>
              let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
              if 0 ≤ ixInt ∧ ixInt < (win : Int) then
                F16Exact.ofBits (r1 ch iy ixInt.toNat)
              else ⟨false, 0, 0⟩
          else ⟨false, 0, 0⟩) =
        (fun ky =>
          let iyInt : Int := (oy * sy + ky : Nat) - (pt : Int)
          if 0 ≤ iyInt ∧ iyInt < (hin : Int) then
            let iy := iyInt.toNat
            pePoolSumAxis kw fun kx =>
              let ixInt : Int := (ox * sx + kx : Nat) - (pl : Int)
              if 0 ≤ ixInt ∧ ixInt < (win : Int) then
                F16Exact.ofBits (r2 ch iy ixInt.toNat)
              else ⟨false, 0, 0⟩
          else ⟨false, 0, 0⟩) := by
      funext ky
      dsimp only
      split
      · rename_i hY
        congr 1
        funext kx
        split
        · rename_i hX
          rw [heq ch hCh _ (by omega) _ (by omega)]
        · rfl
      · rfl
    rw [hRowEq]

theorem evalNePoolPixel_read_congr
    {cin hin win kh kw sy sx pt pl ch oy ox : Nat} {kind : NePoolKind}
    {r1 r2 : Nat → Nat → Nat → UInt16}
    (hCh : ch < cin)
    (heq : ∀ c < cin, ∀ y < hin, ∀ x < win, r1 c y x = r2 c y x) :
    evalNePoolPixel hin win kh kw sy sx pt pl kind r1 ch oy ox =
    evalNePoolPixel hin win kh kw sy sx pt pl kind r2 ch oy ox := by
  cases kind with
  | max =>
    unfold evalNePoolPixel
    dsimp only
    congr 1
    apply list_foldl_congr
    intro accY ky _
    split
    · rename_i hY
      apply list_foldl_congr
      intro accX kx _
      split
      · rename_i hX
        rw [heq ch hCh _ (by omega) _ (by omega)]
      · rfl
    · rfl
  | avg scaleBits =>
    unfold evalNePoolPixel
    dsimp only
    congr 2
    apply list_foldl_congr
    intro accY ky _
    split
    · rename_i hY
      apply list_foldl_congr
      intro accX kx _
      split
      · rename_i hX
        rw [heq ch hCh _ (by omega) _ (by omega)]
      · rfl
    · rfl

-- ============================================================================
-- 1b. PE Reduce & NE Channel Reduce Port/Eval Helpers
-- ============================================================================

private theorem list_all_range_mul (a b : Nat) (p : Nat → Nat → Bool) :
    ((List.range a).all fun i => (List.range b).all fun j => p i j) =
    (List.range (a * b)).all fun k => p (k / b) (k % b) := by
  cases b with
  | zero =>
    simp only [Nat.mul_zero, List.range_zero, List.all_nil]
    induction a with
    | zero => rfl
    | succ n ih => simp [List.range_succ, List.all_append, ih]
  | succ b' =>
    have hb : 0 < b' + 1 := Nat.succ_pos b'
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, List.mem_range]
    constructor
    · intro h k hk
      have h1 : k / (b' + 1) < a := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hk)
      have h2 : k % (b' + 1) < b' + 1 := Nat.mod_lt k hb
      exact h _ h1 _ h2
    · intro h i hi j hj
      have hk : i * (b' + 1) + j < a * (b' + 1) := by
        have hmul : (i + 1) * (b' + 1) ≤ a * (b' + 1) := Nat.mul_le_mul_right _ hi
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      have hdiv : (i * (b' + 1) + j) / (b' + 1) = i := by
        rw [Nat.mul_comm, Nat.mul_add_div hb, Nat.div_eq_of_lt hj, Nat.add_zero]
      have hmod : (i * (b' + 1) + j) % (b' + 1) = j := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      have hRes := h (i * (b' + 1) + j) hk
      rwa [hdiv, hmod] at hRes

theorem allCoords_5d_eq (sN sC sH sD w : Nat) (f : Nat → Nat → Nat → Nat → Nat → Bool) :
    ((List.range sN).all fun n => (List.range sC).all fun c =>
      (List.range sH).all fun h => (List.range sD).all fun d =>
      (List.range w).all fun x => f n c h d x) =
    allCoords (sN * sC) (sH * sD) w (fun nc hd x => f (nc / sC) (nc % sC) (hd / sD) (hd % sD) x) := by
  unfold allCoords
  rw [list_all_range_mul sN sC]
  apply list_all_congr; intro nc _
  exact list_all_range_mul sH sD (fun h d => (List.range w).all fun x => f (nc / sC) (nc % sC) h d x)

private theorem congr_peRedAdd11 {a1 a2 b1 b2 : F16Exact} (ha : a1 = a2) (hb : b1 = b2) :
    peRedAdd11 a1 b1 = peRedAdd11 a2 b2 := by rw [ha, hb]

theorem evalPeReduceCell_read_congr
    {sH sD w : Nat} {kind : PeReduceKind} {r1 r2 : Nat → Nat → Nat → UInt16}
    (heq : ∀ h < sH, ∀ d < sD, ∀ x < w, r1 h d x = r2 h d x) :
    evalPeReduceCell sH sD w kind r1 = evalPeReduceCell sH sD w kind r2 := by
  unfold evalPeReduceCell
  split
  · dsimp only
    congr 1
    apply list_foldl_congr; intro accH h hh; rw [List.mem_range] at hh
    apply list_foldl_congr; intro accD d hd; rw [List.mem_range] at hd
    apply list_foldl_congr; intro accX x hx; rw [List.mem_range] at hx
    rw [heq h hh d hd x hx]
  · dsimp only
    cases kind.eps? <;> cases kind.scale? <;> dsimp only
    all_goals
      apply congrArg (evalPeRedPostOp kind.postOp)
      try apply congrArg (fun x => peRedAdd24 x _)
      try apply congrArg (fun x => peRedMul11 x _)
      apply list_foldl_congr; intro accH h hh; rw [List.mem_range] at hh
      apply list_foldl_congr; intro accD d hd; rw [List.mem_range] at hd
      apply congrArg (peRedAdd24 accD)
      apply congrArg (fun p : F16Exact × F16Exact => peRedAdd24 p.1 p.2)
      apply list_foldl_congr; intro accS s _
      apply congrArg (fun (sv : F16Exact) => if s % 2 == 0 then (peRedAdd24 accS.1 sv, accS.2) else (accS.1, peRedAdd24 accS.2 sv))
      apply list_foldl_congr; intro sv b _
      split
      · rfl
      · apply congrArg (fun (bv : F16Exact) => if b == 0 then bv else peRedAdd11 sv bv)
        have hLeaf : ∀ lane : Nat,
            (if s * 32 + b * 8 + lane < w then
              let v := F16Exact.ofBits (r1 h d (s * 32 + b * 8 + lane))
              if kind.preOp == 0x1c then { v with neg := false }
              else if kind.preOp == 0x01 then peRedMul11 v v
              else v
            else ⟨false, 0, 0⟩) =
            (if s * 32 + b * 8 + lane < w then
              let v := F16Exact.ofBits (r2 h d (s * 32 + b * 8 + lane))
              if kind.preOp == 0x1c then { v with neg := false }
              else if kind.preOp == 0x01 then peRedMul11 v v
              else v
            else ⟨false, 0, 0⟩) := by
          intro lane; split
          · rename_i hlt; rw [heq h hh d hd _ hlt]
          · rfl
        exact congr_peRedAdd11
          (congr_peRedAdd11 (congr_peRedAdd11 (congr_peRedAdd11 (hLeaf 0) (hLeaf 1)) (hLeaf 2))
                            (congr_peRedAdd11 (congr_peRedAdd11 (hLeaf 3) (hLeaf 4)) (hLeaf 5)))
          (congr_peRedAdd11 (hLeaf 6) (hLeaf 7))

theorem evalNeChannelReducePixel_read_congr
    {cin oy ox : Nat} {kind : NeChannelReduceKind} {r1 r2 : Nat → Nat → Nat → UInt16}
    (heq : ∀ ch < cin, r1 ch oy ox = r2 ch oy ox) :
    evalNeChannelReducePixel cin kind r1 oy ox =
    evalNeChannelReducePixel cin kind r2 oy ox := by
  cases kind with
  | max =>
    unfold evalNeChannelReducePixel; dsimp only; congr 1
    apply list_foldl_congr; intro acc ch hch; rw [List.mem_range] at hch
    rw [heq ch hch]
  | min =>
    unfold evalNeChannelReducePixel; dsimp only; congr 1
    apply list_foldl_congr; intro acc ch hch; rw [List.mem_range] at hch
    rw [heq ch hch]
  | sum scaleBits =>
    unfold evalNeChannelReducePixel; dsimp only; congr 2
    apply list_foldl_congr; intro acc ch hch; rw [List.mem_range] at hch
    rw [heq ch hch]

/-- Validated alignment and stride invariant for a 5D `PeRedSrcPort`. -/
def peRedSrcStridesOk (p : PeRedSrcPort) (sN sC sH sD w : Nat) : Prop :=
  p.base % 64 = 0 ∧
  if p.isL2 then
    p.target = .l2 ∧
    (sC > 1 → 2 * alignUp w 8 ≤ p.cStride ∧ p.cStride % 16 = 0) ∧ (sC ≤ 1 → p.cStride = 0) ∧
    (sH > 1 → 2 * alignUp w 8 ≤ p.hStride ∧ p.hStride % 16 = 0) ∧ (sH ≤ 1 → p.hStride = 0) ∧
    (sD > 1 → 2 * alignUp w 8 ≤ p.dStride ∧ p.dStride % 16 = 0) ∧ (sD ≤ 1 → p.dStride = 0) ∧
    (sN > 1 → 2 * alignUp w 8 ≤ p.nStride ∧ p.nStride % 16 = 0) ∧ (sN ≤ 1 → p.nStride = 0)
  else
    p.target ≠ .l2 ∧
    (sH > 1 → alignUp (2 * w) 64 ≤ p.hStride ∧ p.hStride % 64 = 0) ∧ (sH ≤ 1 → p.hStride = 0) ∧
    (sC > 1 → alignUp (2 * w) 64 ≤ p.cStride ∧ p.cStride % 64 = 0) ∧ (sC ≤ 1 → p.cStride = 0) ∧
    (sD > 1 → alignUp (2 * w) 64 ≤ p.dStride ∧ p.dStride % 64 = 0) ∧ (sD ≤ 1 → p.dStride = 0) ∧
    (sN > 1 → alignUp (2 * w) 64 ≤ p.nStride ∧ p.nStride % 64 = 0) ∧ (sN ≤ 1 → p.nStride = 0)

theorem alignUp8_ge_mf (n : Nat) : n ≤ alignUp n 8 := by
  unfold alignUp
  simp only [show (8 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

theorem peRedSrc_offset_even {p : PeRedSrcPort} {sN sC sH sD w : Nat}
    (hs : peRedSrcStridesOk p sN sC sH sD w) (n c h d x : Nat) :
    p.offset n c h d x % 2 = 0 := by
  unfold PeRedSrcPort.offset peRedSrcStridesOk at *
  rcases hs with ⟨hb, hrest⟩
  cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest
  · rcases hrest with ⟨_, hh1, hh0, hc1, hc0, hd1, hd0, hn1, hn0⟩
    have hn2 : p.nStride % 2 = 0 := by
      by_cases hgt : sN > 1
      · have := (hn1 hgt).2; omega
      · rw [hn0 (by omega)]
    have hc2 : p.cStride % 2 = 0 := by
      by_cases hgt : sC > 1
      · have := (hc1 hgt).2; omega
      · rw [hc0 (by omega)]
    have hh2 : p.hStride % 2 = 0 := by
      by_cases hgt : sH > 1
      · have := (hh1 hgt).2; omega
      · rw [hh0 (by omega)]
    have hd2 : p.dStride % 2 = 0 := by
      by_cases hgt : sD > 1
      · have := (hd1 hgt).2; omega
      · rw [hd0 (by omega)]
    have m1 : (n * p.nStride) % 2 = 0 := by rw [Nat.mul_mod, hn2]; simp
    have m2 : (c * p.cStride) % 2 = 0 := by rw [Nat.mul_mod, hc2]; simp
    have m3 : (h * p.hStride) % 2 = 0 := by rw [Nat.mul_mod, hh2]; simp
    have m4 : (d * p.dStride) % 2 = 0 := by rw [Nat.mul_mod, hd2]; simp
    omega
  · rcases hrest with ⟨_, hc1, hc0, hh1, hh0, hd1, hd0, hn1, hn0⟩
    have hn2 : p.nStride % 2 = 0 := by
      by_cases hgt : sN > 1
      · have := (hn1 hgt).2; omega
      · rw [hn0 (by omega)]
    have hc2 : p.cStride % 2 = 0 := by
      by_cases hgt : sC > 1
      · have := (hc1 hgt).2; omega
      · rw [hc0 (by omega)]
    have hh2 : p.hStride % 2 = 0 := by
      by_cases hgt : sH > 1
      · have := (hh1 hgt).2; omega
      · rw [hh0 (by omega)]
    have hd2 : p.dStride % 2 = 0 := by
      by_cases hgt : sD > 1
      · have := (hd1 hgt).2; omega
      · rw [hd0 (by omega)]
    have m1 : (n * p.nStride) % 2 = 0 := by rw [Nat.mul_mod, hn2]; simp
    have m2 : (c * p.cStride) % 2 = 0 := by rw [Nat.mul_mod, hc2]; simp
    have m3 : (h * p.hStride) % 2 = 0 := by rw [Nat.mul_mod, hh2]; simp
    have m4 : (d * p.dStride) % 2 = 0 := by rw [Nat.mul_mod, hd2]; simp
    omega

theorem peRedSrc_offset_in_extent {p : PeRedSrcPort} {sN sC sH sD w n c h d x : Nat}
    (hs : peRedSrcStridesOk p sN sC sH sD w)
    (hn : n < sN) (hc : c < sC) (hh : h < sH) (hd : d < sD) (hx : x < w) :
    p.base ≤ p.offset n c h d x ∧ p.offset n c h d x + 1 < p.base + p.extent sN sC sH sD w := by
  have _ := hs
  unfold PeRedSrcPort.offset PeRedSrcPort.extent
  have h1 : n * p.nStride ≤ (sN - 1) * p.nStride := Nat.mul_le_mul_right _ (by omega)
  have h2 : c * p.cStride ≤ (sC - 1) * p.cStride := Nat.mul_le_mul_right _ (by omega)
  have h3 : h * p.hStride ≤ (sH - 1) * p.hStride := Nat.mul_le_mul_right _ (by omega)
  have h4 : d * p.dStride ≤ (sD - 1) * p.dStride := Nat.mul_le_mul_right _ (by omega)
  cases hL2 : p.isL2
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have ha := alignUp64_ge_mf (2 * w)
    omega
  · simp only [↓reduceIte]
    have ha := alignUp8_ge_mf w
    have hb := alignUp64_ge_mf ((sC - 1) * p.cStride + (sH - 1) * p.hStride + (sD - 1) * p.dStride +
      (sN - 1) * p.nStride + 2 * alignUp w 8)
    omega

/-- Validated alignment and stride invariant for a 2D `PeRedDstPort`. -/
def peRedDstStridesOk (p : PeRedDstPort) (sN sC : Nat) : Prop :=
  p.base % 64 = 0 ∧
  if p.isL2 then
    p.target = .l2 ∧
    (sC > 1 → p.cStride = 16) ∧ (sC ≤ 1 → p.cStride = 0) ∧
    (sN > 1 → p.nStride = sC * 16) ∧ (sN ≤ 1 → p.nStride = 0)
  else
    p.target ≠ .l2 ∧
    (sC > 1 → 64 ≤ p.cStride ∧ p.cStride % 64 = 0) ∧ (sC ≤ 1 → p.cStride = 0) ∧
    (sN > 1 → 64 ≤ p.nStride ∧ p.nStride % 64 = 0) ∧ (sN ≤ 1 → p.nStride = 0)

theorem peRedDst_base_ext_even {p : PeRedDstPort} {sN sC : Nat}
    (hs : peRedDstStridesOk p sN sC) : (p.base + p.extent sN sC) % 2 = 0 := by
  unfold PeRedDstPort.extent
  unfold peRedDstStridesOk at hs
  rcases hs with ⟨hb, hrest⟩
  cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest ⊢
  · rcases hrest with ⟨_, hc1, hc0, hn1, hn0⟩
    have hc64 : p.cStride % 64 = 0 := by
      by_cases hgt : sC > 1
      · exact (hc1 hgt).2
      · rw [hc0 (by omega)]
    have hn64 : p.nStride % 64 = 0 := by
      by_cases hgt : sN > 1
      · exact (hn1 hgt).2
      · rw [hn0 (by omega)]
    have m1 : ((sC - 1) * p.cStride) % 64 = 0 := by rw [Nat.mul_mod, hc64]; simp
    have m2 : ((sN - 1) * p.nStride) % 64 = 0 := by rw [Nat.mul_mod, hn64]; simp
    omega
  · have h64 := alignUp64_dvd_mf (sN * sC * 16)
    omega

theorem peRedDst_coordOf_bounds {p : PeRedDstPort} {sN sC b n c : Nat}
    (hN : 0 < sN) (hC : 0 < sC)
    (hEq : p.coordOf sN sC b = some (n, c)) : n < sN ∧ c < sC := by
  unfold PeRedDstPort.coordOf at hEq
  dsimp only at hEq
  split at hEq
  · cases hEq
  split at hEq
  · split at hEq
    · cases hEq; exact ⟨hN, hC⟩
    · cases hEq
  split at hEq
  · split at hEq
    · rename_i hcond; cases hEq; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact ⟨hN, hcond.1⟩
    · cases hEq
  split at hEq
  · split at hEq
    · rename_i hcond; cases hEq; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact ⟨hcond.1, hC⟩
    · cases hEq
  split at hEq
  · split at hEq
    · rename_i hcond; cases hEq; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact ⟨hcond.1.1, hcond.1.2⟩
    · cases hEq
  · split at hEq
    · rename_i hcond; cases hEq; simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond; exact ⟨hcond.1.1, hcond.1.2⟩
    · cases hEq

theorem peRedDst_coordOf_disjoint {p : PeRedDstPort} {sN sC b : Nat}
    (hs : peRedDstStridesOk p sN sC) (hN : 0 < sN) (hC : 0 < sC)
    (hDisj : b < p.base ∨ p.base + p.extent sN sC ≤ b) :
    p.coordOf sN sC b = none := by
  unfold PeRedDstPort.coordOf
  rcases hDisj with hlt | hge
  · simp [hlt]
  · simp only [show ¬(b < p.base) by omega, ↓reduceIte]
    unfold peRedDstStridesOk at hs
    unfold PeRedDstPort.extent at hge
    rcases hs with ⟨_, hrest⟩
    have hExtPos : 0 < (if p.isL2 = true then alignUp (sN * sC * 16) 64
        else (sC - 1) * p.cStride + (sN - 1) * p.nStride + 64) := by
      cases p.isL2
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte]
        have h1 : 1 ≤ sN * sC := Nat.mul_pos hN hC
        have h2 := alignUp64_ge_mf (sN * sC * 16)
        omega
    by_cases h11 : (sN == 1 && sC == 1) = true
    · simp only [h11, ↓reduceIte]
      split
      · rename_i heq; simp only [beq_iff_eq] at heq; omega
      · rfl
    · simp only [h11, Bool.false_eq_true, ↓reduceIte]
      by_cases hN1 : (sN == 1) = true
      · simp only [hN1, ↓reduceIte]
        have hsN : sN = 1 := beq_iff_eq.mp hN1
        have hsCgt : sC > 1 := by simp only [hN1, Bool.true_and, beq_iff_eq] at h11; omega
        split
        · rename_i hc; exfalso
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          have hdm := Nat.div_add_mod (b - p.base) p.cStride
          rw [Nat.mul_comm] at hdm
          cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest hge
          · have hmul : (b - p.base) / p.cStride * p.cStride ≤ (sC - 1) * p.cStride :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          · have hc16 : p.cStride = 16 := hrest.2.1 hsCgt
            have ha := alignUp64_ge_mf (sN * sC * 16)
            rw [hc16] at hdm hc; rw [hsN, Nat.one_mul] at ha hge; omega
        · rfl
      · simp only [hN1, Bool.false_eq_true, ↓reduceIte]
        have hsNgt : sN > 1 := by simp only [beq_iff_eq] at hN1; omega
        by_cases hC1 : (sC == 1) = true
        · simp only [hC1, ↓reduceIte]
          have hsC : sC = 1 := beq_iff_eq.mp hC1
          split
          · rename_i hc; exfalso
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
            have hdm := Nat.div_add_mod (b - p.base) p.nStride
            rw [Nat.mul_comm] at hdm
            cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest hge
            · have hmul : (b - p.base) / p.nStride * p.nStride ≤ (sN - 1) * p.nStride :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            · have hn16 : p.nStride = sC * 16 := hrest.2.2.2.1 hsNgt
              have ha := alignUp64_ge_mf (sN * sC * 16)
              rw [hsC, Nat.one_mul] at hn16; rw [hn16] at hdm hc; rw [hsC, Nat.mul_one] at ha hge; omega
          · rfl
        · simp only [hC1, Bool.false_eq_true, ↓reduceIte]
          have hsCgt : sC > 1 := by simp only [beq_iff_eq] at hC1; omega
          split
          · rename_i hOrd
            split
            · rename_i hc; exfalso
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
              have hdm1 := Nat.div_add_mod (b - p.base) p.cStride
              have hdm2 := Nat.div_add_mod ((b - p.base) % p.cStride) p.nStride
              rw [Nat.mul_comm p.cStride] at hdm1; rw [Nat.mul_comm p.nStride] at hdm2
              cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest hge
              · have m1 : (b - p.base) / p.cStride * p.cStride ≤ (sC - 1) * p.cStride :=
                  Nat.mul_le_mul_right _ (by omega)
                have m2 : (b - p.base) % p.cStride / p.nStride * p.nStride ≤ (sN - 1) * p.nStride :=
                  Nat.mul_le_mul_right _ (by omega)
                omega
              · have hc16 := hrest.2.1 hsCgt
                have hn16 := hrest.2.2.2.1 hsNgt
                have hgt : sN * (sC * 16) ≥ 2 * (2 * 16) :=
                  Nat.mul_le_mul hsNgt (Nat.mul_le_mul_right 16 hsCgt)
                rw [hc16, hn16] at hOrd; omega
            · rfl
          · split
            · rename_i hc; exfalso
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
              have hdm1 := Nat.div_add_mod (b - p.base) p.nStride
              have hdm2 := Nat.div_add_mod ((b - p.base) % p.nStride) p.cStride
              rw [Nat.mul_comm p.nStride] at hdm1; rw [Nat.mul_comm p.cStride] at hdm2
              cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest hge
              · have m1 : (b - p.base) / p.nStride * p.nStride ≤ (sN - 1) * p.nStride :=
                  Nat.mul_le_mul_right _ (by omega)
                have m2 : (b - p.base) % p.nStride / p.cStride * p.cStride ≤ (sC - 1) * p.cStride :=
                  Nat.mul_le_mul_right _ (by omega)
                omega
              · have hc16 := hrest.2.1 hsCgt
                have hn16 := hrest.2.2.2.1 hsNgt
                have ha := alignUp64_ge_mf (sN * sC * 16)
                rw [hn16] at hc hdm1 hdm2
                rw [hc16] at hc hdm2
                have m1 : (b - p.base) / (sC * 16) * (sC * 16) + (b - p.base) % (sC * 16) / 16 * 16 <
                    ((b - p.base) / (sC * 16) + 1) * (sC * 16) := by
                  rw [Nat.add_mul, Nat.one_mul]; omega
                have m2 : ((b - p.base) / (sC * 16) + 1) * (sC * 16) ≤ sN * (sC * 16) :=
                  Nat.mul_le_mul_right _ hc.1.1
                have hAssoc : sN * (sC * 16) = sN * sC * 16 := (Nat.mul_assoc sN sC 16).symm
                omega
            · rfl

theorem peRedDst_inWrittenRow_false_of_disjoint {p : PeRedDstPort} {sN sC b : Nat}
    (hs : peRedDstStridesOk p sN sC) (hN : 0 < sN) (hC : 0 < sC)
    (hDisj : b < p.base ∨ p.base + p.extent sN sC ≤ b) :
    p.inWrittenRow sN sC b = false := by
  unfold PeRedDstPort.inWrittenRow
  rcases hDisj with hlt | hge
  · simp [hlt]
  · simp only [show ¬(b < p.base) by omega, ↓reduceIte]
    unfold peRedDstStridesOk at hs
    unfold PeRedDstPort.extent at hge
    rcases hs with ⟨_, hrest⟩
    by_cases h11 : (sN == 1 && sC == 1) = true
    · simp only [h11, ↓reduceIte, decide_eq_false_iff_not]
      cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hge ⊢
      · omega
      · have h1 : 1 ≤ sN * sC := Nat.mul_pos hN hC
        have ha := alignUp64_ge_mf (sN * sC * 16)
        omega
    · simp only [h11, Bool.false_eq_true, ↓reduceIte]
      by_cases hN1 : (sN == 1) = true
      · simp only [hN1, ↓reduceIte]
        have hsN : sN = 1 := beq_iff_eq.mp hN1
        have hsCgt : sC > 1 := by simp only [hN1, Bool.true_and, beq_iff_eq] at h11; omega
        cases hB : ((b - p.base) / p.cStride < sC && (b - p.base) % p.cStride < if p.isL2 = true then 16 else 64)
        · rfl
        · exfalso
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
          have hdm := Nat.div_add_mod (b - p.base) p.cStride
          rw [Nat.mul_comm] at hdm
          cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest hge hB
          · have hmul : (b - p.base) / p.cStride * p.cStride ≤ (sC - 1) * p.cStride :=
              Nat.mul_le_mul_right _ (by omega)
            omega
          · have hc16 : p.cStride = 16 := hrest.2.1 hsCgt
            have ha := alignUp64_ge_mf (sN * sC * 16)
            rw [hc16] at hdm hB; rw [hsN, Nat.one_mul] at ha hge; omega
      · simp only [hN1, Bool.false_eq_true, ↓reduceIte]
        have hsNgt : sN > 1 := by simp only [beq_iff_eq] at hN1; omega
        by_cases hC1 : (sC == 1) = true
        · simp only [hC1, ↓reduceIte]
          have hsC : sC = 1 := beq_iff_eq.mp hC1
          cases hB : ((b - p.base) / p.nStride < sN && (b - p.base) % p.nStride < if p.isL2 = true then 16 else 64)
          · rfl
          · exfalso
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
            have hdm := Nat.div_add_mod (b - p.base) p.nStride
            rw [Nat.mul_comm] at hdm
            cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest hge hB
            · have hmul : (b - p.base) / p.nStride * p.nStride ≤ (sN - 1) * p.nStride :=
                Nat.mul_le_mul_right _ (by omega)
              omega
            · have hn16 : p.nStride = sC * 16 := hrest.2.2.2.1 hsNgt
              have ha := alignUp64_ge_mf (sN * sC * 16)
              rw [hsC, Nat.one_mul] at hn16; rw [hn16] at hdm hB; rw [hsC, Nat.mul_one] at ha hge; omega
        · simp only [hC1, Bool.false_eq_true, ↓reduceIte]
          cases hL2 : p.isL2 <;> simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hrest hge ⊢
          · split
            · cases hB : ((b - p.base) % p.cStride / p.nStride < sN && (b - p.base) / p.cStride < sC &&
                  (b - p.base) % p.cStride % p.nStride < 64)
              · rfl
              · exfalso
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
                have hdm1 := Nat.div_add_mod (b - p.base) p.cStride
                have hdm2 := Nat.div_add_mod ((b - p.base) % p.cStride) p.nStride
                rw [Nat.mul_comm p.cStride] at hdm1; rw [Nat.mul_comm p.nStride] at hdm2
                have m1 : (b - p.base) / p.cStride * p.cStride ≤ (sC - 1) * p.cStride :=
                  Nat.mul_le_mul_right _ (by omega)
                have m2 : (b - p.base) % p.cStride / p.nStride * p.nStride ≤ (sN - 1) * p.nStride :=
                  Nat.mul_le_mul_right _ (by omega)
                omega
            · cases hB : ((b - p.base) / p.nStride < sN && (b - p.base) % p.nStride / p.cStride < sC &&
                  (b - p.base) % p.nStride % p.cStride < 64)
              · rfl
              · exfalso
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hB
                have hdm1 := Nat.div_add_mod (b - p.base) p.nStride
                have hdm2 := Nat.div_add_mod ((b - p.base) % p.nStride) p.cStride
                rw [Nat.mul_comm p.nStride] at hdm1; rw [Nat.mul_comm p.cStride] at hdm2
                have m1 : (b - p.base) / p.nStride * p.nStride ≤ (sN - 1) * p.nStride :=
                  Nat.mul_le_mul_right _ (by omega)
                have m2 : (b - p.base) % p.nStride / p.cStride * p.cStride ≤ (sC - 1) * p.cStride :=
                  Nat.mul_le_mul_right _ (by omega)
                omega
          · simp only [decide_eq_false_iff_not, PeRedDstPort.extent, hL2, ↓reduceIte]; omega

theorem writePeRedDstRegion_val_congr (buf : Surface UInt16) (p : PeRedDstPort) (sN sC ext : Nat)
    (hN : 0 < sN) (hC : 0 < sC) {v1 v2 : Nat → Nat → Option UInt16}
    (hEq : ∀ n < sN, ∀ c < sC, v1 n c = v2 n c) :
    writePeRedDstRegion buf p sN sC ext v1 = writePeRedDstRegion buf p sN sC ext v2 := by
  unfold writePeRedDstRegion
  apply Array.ext
  · simp
  · intro i hi1 hi2
    simp only [Array.getElem_ofFn]
    cases hc : p.coordOf sN sC (2 * i) with
    | none => rfl
    | some coord =>
      rcases coord with ⟨n, c⟩
      have ⟨hn, hc'⟩ := peRedDst_coordOf_bounds hN hC hc
      exact hEq n hn c hc'

theorem writePeRedDstRegion_getD_outside (buf : Surface UInt16) {p : PeRedDstPort} {sN sC i : Nat}
    (hs : peRedDstStridesOk p sN sC) (hN : 0 < sN) (hC : 0 < sC)
    (hDisj : 2 * i < p.base ∨ p.base + p.extent sN sC ≤ 2 * i)
    (val : Nat → Nat → Option UInt16) :
    (writePeRedDstRegion buf p sN sC (p.extent sN sC) val).getD i none = buf.getD i none := by
  have hNotIn := peRedDst_inWrittenRow_false_of_disjoint hs hN hC hDisj
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : i < max buf.size ((p.base + p.extent sN sC) / 2)
  · simp only [writePeRedDstRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some,
      peRedDst_coordOf_disjoint hs hN hC hDisj, hNotIn, Bool.false_eq_true, ↓reduceIte]
  · simp only [writePeRedDstRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl

private theorem writePeRedDstRegion_poisonRange_comm (buf : Surface UInt16) {p : PeRedDstPort} {sN sC lo hi : Nat}
    (hs : peRedDstStridesOk p sN sC) (hN : 0 < sN) (hC : 0 < sC)
    (hDisj : hi ≤ p.base ∨ p.base + p.extent sN sC ≤ lo)
    (val : Nat → Nat → Option UInt16) :
    poisonRange (writePeRedDstRegion buf p sN sC (p.extent sN sC) val) lo hi =
    writePeRedDstRegion (poisonRange buf lo hi) p sN sC (p.extent sN sC) val := by
  unfold poisonRange writePeRedDstRegion
  apply Array.ext
  · simp
  · intro i hiL hiR
    have hltMax : i < max buf.size ((p.base + p.extent sN sC) / 2) := by simpa using hiL
    simp only [Array.getElem_ofFn, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hltMax,
      ↓reduceDIte, Option.getD_some]
    by_cases hInP : lo ≤ 2 * i ∧ 2 * i < hi
    · have hOutW : 2 * i < p.base ∨ p.base + p.extent sN sC ≤ 2 * i := by omega
      have hNotInW := peRedDst_inWrittenRow_false_of_disjoint hs hN hC hOutW
      simp only [hInP, and_self, ↓reduceIte, peRedDst_coordOf_disjoint hs hN hC hOutW,
        hNotInW, Bool.false_eq_true]
      by_cases hB : i < buf.size <;> simp [hB]
    · simp only [hInP, ↓reduceIte]
      cases hco : p.coordOf sN sC (2 * i) with
      | some coord => rfl
      | none =>
        cases hInW : p.inWrittenRow sN sC (2 * i) with
        | true => simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hB : i < buf.size <;> simp [hB]

theorem writePeRedDstRegion_poisonRanges_comm (rs : List L2Range) (buf : Surface UInt16)
    {p : PeRedDstPort} {sN sC : Nat}
    (hs : peRedDstStridesOk p sN sC) (hN : 0 < sN) (hC : 0 < sC)
    (hDisj : ∀ r ∈ rs, r.hi ≤ p.base ∨ p.base + p.extent sN sC ≤ r.lo)
    (val : Nat → Nat → Option UInt16) :
    poisonRanges (writePeRedDstRegion buf p sN sC (p.extent sN sC) val) rs =
    writePeRedDstRegion (poisonRanges buf rs) p sN sC (p.extent sN sC) val := by
  induction rs generalizing buf with
  | nil => rfl
  | cons r rs ih =>
    simp only [poisonRanges]
    rw [writePeRedDstRegion_poisonRange_comm buf hs hN hC (hDisj r (List.mem_cons_self ..)) val]
    exact ih (poisonRange buf r.lo r.hi) (fun r' hr' => hDisj r' (List.mem_cons_of_mem _ hr'))

theorem writePeRedBuf_val_congr (st : ProgState) (p : PeRedDstPort) (sN sC : Nat)
    (hN : 0 < sN) (hC : 0 < sC) {v1 v2 : Nat → Nat → Option UInt16}
    (hEq : ∀ n < sN, ∀ c < sC, v1 n c = v2 n c) :
    st.writePeRedBuf p sN sC v1 = st.writePeRedBuf p sN sC v2 := by
  cases p with
  | mk tgt base nS cS isL2 =>
    cases tgt with
    | inputSurf _ _ => rfl
    | outputSurf addr _ =>
      simp only [ProgState.writePeRedBuf]
      split
      · congr 1; congr 1
        apply Array.map_congr_left; intro q _
        split
        · congr 1; exact writePeRedDstRegion_val_congr _ _ _ _ _ hN hC hEq
        · rfl
      · rfl
    | l2 =>
      simp only [ProgState.writePeRedBuf]
      congr 1; congr 1; exact writePeRedDstRegion_val_congr _ _ _ _ _ hN hC hEq
    | scratch _ =>
      simp only [ProgState.writePeRedBuf]
      congr 1; congr 1; exact writePeRedDstRegion_val_congr _ _ _ _ _ hN hC hEq

theorem writePeRedBuf_with_l2 (st : ProgState) (l2' : Surface UInt16) {p : PeRedDstPort}
    (hne : p.target ≠ .l2) (sN sC : Nat) (val : Nat → Nat → Option UInt16) :
    ({ st with l2 := l2' }).writePeRedBuf p sN sC val =
      (st.writePeRedBuf p sN sC val).map (fun st' => { st' with l2 := l2' }) := by
  cases p with
  | mk tgt base nS cS isL2 =>
    dsimp only at hne
    cases tgt <;> simp [ProgState.writePeRedBuf, Except.map] at hne ⊢
    split <;> rfl

theorem writePeRedBuf_nonL2_l2 {st st' : ProgState} {p : PeRedDstPort}
    (hne : p.target ≠ .l2) {sN sC : Nat} {val : Nat → Nat → Option UInt16}
    (hOk : st.writePeRedBuf p sN sC val = .ok st') : st'.l2 = st.l2 := by
  cases p with
  | mk tgt base nS cS isL2 =>
    dsimp only at hne
    cases tgt with
    | inputSurf _ _ => simp [ProgState.writePeRedBuf] at hOk
    | outputSurf _ _ =>
      simp only [ProgState.writePeRedBuf] at hOk
      split at hOk
      · cases hOk; rfl
      · cases hOk
    | l2 => exact absurd rfl hne
    | scratch _ =>
      simp only [ProgState.writePeRedBuf] at hOk
      cases hOk; rfl

theorem readBuf_with_l2 (st : ProgState) (l2' : Surface UInt16) {tgt : MemTarget}
    (hne : tgt ≠ .l2) :
    ({ st with l2 := l2' }).readBuf tgt = st.readBuf tgt := by
  cases tgt <;> simp [ProgState.readBuf] at hne ⊢

theorem writeBuf_with_l2 (st : ProgState) (l2' : Surface UInt16) {tgt : MemTarget}
    (hne : tgt ≠ .l2) (p : MemPort) (c h w : Nat) (val : Nat → Nat → Nat → Option UInt16) :
    ({ st with l2 := l2' }).writeBuf tgt p c h w val =
      (st.writeBuf tgt p c h w val).map (fun st' => { st' with l2 := l2' }) := by
  cases tgt <;> simp [ProgState.writeBuf, Except.map] at hne ⊢
  rename_i addr span
  split <;> rfl

theorem writeBuf_nonL2_l2 {st st' : ProgState} {tgt : MemTarget}
    (hne : tgt ≠ .l2) {p : MemPort} {c h w : Nat} {val : Nat → Nat → Nat → Option UInt16}
    (hOk : st.writeBuf tgt p c h w val = .ok st') : st'.l2 = st.l2 := by
  cases tgt <;> simp [ProgState.writeBuf] at hne hOk
  · split at hOk
    · cases hOk; rfl
    · cases hOk
  · cases hOk; rfl

-- ============================================================================
-- 2. `DecodedTaskOpWf` & Sequential Refinement (`stepTask` ↔ `[s1, s2, c, r]`)
-- ============================================================================

/-- Static well-formedness invariants guaranteed by `decodeTaskOp`. -/
def DecodedTaskOpWf : DecodedTaskOp → Prop
  | .oneSrc c h w src dst srcStage? dstStage? _ =>
    0 < c ∧ 0 < h ∧ 0 < w ∧
    mfPortStridesOk src.port c h w ∧ mfPortStridesOk dst.port c h w ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (src.target ≠ .l2 → srcStage?.isSome = true) ∧
    (dst.target ≠ .l2 → dstStage?.isSome = true) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (oneSrcL2Accesses src dst c h w srcStage? dstStage?) = .ok ()
  | .twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? _ =>
    0 < c ∧ 0 < h ∧ 0 < w ∧
    (c1 = 1 ∨ c1 = c) ∧ (h1 = 1 ∨ h1 = h) ∧ (w1 = 1 ∨ w1 = w) ∧
    (c2 = 1 ∨ c2 = c) ∧ (h2 = 1 ∨ h2 = h) ∧ (w2 = 1 ∨ w2 = w) ∧
    mfPortStridesOk src1.port c1 h1 w1 ∧ mfPortStridesOk src2.port c2 h2 w2 ∧
    mfPortStridesOk dst.port c h w ∧
    (src1.target = .l2 → src1Stage? = none) ∧
    (src2.target = .l2 → src2Stage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, src1Stage? = some r → r.lo < r.hi) ∧
    (∀ r, src2Stage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src1.target ≠ .outputSurf a s) ∧
    (∀ a s, src2.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (twoSrcL2Accesses src1 c1 h1 w1 src2 c2 h2 w2 dst c h w src1Stage? src2Stage? dstStage?) = .ok ()
  | .neConv cin hin win cout hout wout _ _ _ _ _ _ isDw _ src dst srcStage? dstStage? =>
    0 < cin ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧ 0 < hout ∧ 0 < wout ∧
    (isDw = true → cin = cout) ∧
    mfPortStridesOk src.port cin hin win ∧ mfPortStridesOk dst.port cout hout wout ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (neConvL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?) = .ok ()
  | .pePool cin hin win cout hout wout _ _ _ _ _ _ _ src dst srcStage? dstStage? =>
    0 < cin ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧ 0 < hout ∧ 0 < wout ∧ cout = cin ∧
    mfPortStridesOk src.port cin hin win ∧ mfPortStridesOk dst.port cout hout wout ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?) = .ok ()
  | .nePool cin hin win cout hout wout _ _ _ _ _ _ _ src dst srcStage? dstStage? =>
    0 < cin ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧ 0 < hout ∧ 0 < wout ∧ cout = cin ∧
    mfPortStridesOk src.port cin hin win ∧ mfPortStridesOk dst.port cout hout wout ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?) = .ok ()
  | .peReduce sN sC sH sD w _ src dst srcStage? dstStage? =>
    0 < sN ∧ 0 < sC ∧ 0 < sH ∧ 0 < sD ∧ 0 < w ∧
    peRedSrcStridesOk src sN sC sH sD w ∧ peRedDstStridesOk dst sN sC ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (
      (match src.target with
       | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD w }, isWrite := false }]
       | _ => []) ++
      (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
      (match dst.target with
       | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true }]
       | _ => []) ++
      (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList) = .ok ()
  | .neChannelReduce cin h w _ src dst srcStage? dstStage? =>
    0 < cin ∧ 0 < h ∧ 0 < w ∧
    mfPortStridesOk src.port cin h w ∧ mfPortStridesOk dst.port 1 h w ∧
    (src.target = .l2 → srcStage? = none) ∧
    (dst.target = .l2 → dstStage? = none) ∧
    (∀ r, srcStage? = some r → r.lo < r.hi) ∧
    (∀ r, dstStage? = some r → r.lo < r.hi) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (∀ a s, dst.target ≠ .inputSurf a s) ∧
    checkIntraTaskL2 (poolL2Accesses src cin h w dst 1 h w srcStage? dstStage?) = .ok ()

private theorem checkL2Pairwise_mem {a : L2Access} {l : List L2Access}
    (hOk : checkL2Pairwise a l = .ok ()) :
    ∀ b ∈ l, (a.isWrite = true ∨ b.isWrite = true) → a.range.disjoint b.range = true := by
  induction l with
  | nil => intro _ hb; cases hb
  | cons x xs ih =>
    unfold checkL2Pairwise at hOk
    split at hOk
    · cases hOk
    · rename_i hc
      intro b hb hW
      rcases List.mem_cons.mp hb with rfl | hmem
      · simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hc
        cases hd : a.range.disjoint b.range
        · exfalso; exact hc ⟨hW, hd⟩
        · rfl
      · exact ih hOk b hmem hW

theorem checkIntraTaskL2_pairs {l : List L2Access}
    (hOk : checkIntraTaskL2 l = .ok ()) :
    ∀ {l1 l2 : List L2Access} {a b : L2Access},
      l = l1 ++ a :: l2 → b ∈ l2 → (a.isWrite = true ∨ b.isWrite = true) →
      a.range.disjoint b.range = true := by
  induction l with
  | nil =>
    intro l1 _ _ _ heq
    cases l1 <;> cases heq
  | cons x xs ih =>
    unfold checkIntraTaskL2 at hOk
    obtain ⟨⟨⟩, hPw, hRest⟩ := ex_bind_mf hOk
    intro l1 l2 a b heq hb hW
    cases l1 with
    | nil =>
      cases heq
      exact checkL2Pairwise_mem hPw b hb hW
    | cons y ys =>
      cases heq
      exact ih hRest rfl hb hW

theorem decodeDims_pos {ws : Array DecodedWrite} {c h w : Nat}
    (hOk : decodeDims ws = .ok (c, h, w)) : 0 < c ∧ 0 < h ∧ 0 < w := by
  unfold decodeDims at hOk
  obtain ⟨wW, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨wV, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨hW, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨hV, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨cV, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨woW, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨woV, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨hoW, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨hoV, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨coV, _, hOk⟩ := ex_bind_mf hOk
  have ⟨hnz, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  cases hb : ws.find? (·.byteAddr == regBatchN) with
  | none =>
    simp only [hb] at hOk
    cases hOk
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnz
    omega
  | some b =>
    simp only [hb] at hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    cases hOk
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnz
    omega

theorem decodeNeConvDims_pos {ws : Array DecodedWrite} {cin hin win cout hout wout : Nat}
    (hOk : decodeNeConvDims ws = .ok (cin, hin, win, cout, hout, wout)) :
    0 < cin ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧ 0 < hout ∧ 0 < wout := by
  unfold decodeNeConvDims at hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨hnz, hOk⟩ := ex_ite_err hOk
  cases hb : ws.find? (·.byteAddr == regBatchN) with
  | none =>
    simp only [hb] at hOk
    cases hOk
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnz
    omega
  | some b =>
    simp only [hb] at hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    cases hOk
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hnz
    omega

theorem decodePePoolDims_pos {ws : Array DecodedWrite} {cin hin win cout hout wout : Nat}
    (hOk : decodePePoolDims ws = .ok (cin, hin, win, cout, hout, wout)) :
    0 < cin ∧ 0 < hin ∧ 0 < win ∧ 0 < cout ∧ 0 < hout ∧ 0 < wout ∧ cout = cin := by
  unfold decodePePoolDims at hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨hnz, hOk⟩ := ex_ite_err hOk
  have ⟨hEq, hOk⟩ := ex_ite_err hOk
  cases hb : ws.find? (·.byteAddr == regBatchN) with
  | none =>
    simp only [hb] at hOk
    cases hOk
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hnz hEq
    omega
  | some b =>
    simp only [hb] at hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    cases hOk
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hnz hEq
    omega

theorem decodePeReduceDims_pos {ws : Array DecodedWrite} {sN sC sH sD w : Nat}
    (hOk : decodePeReduceDims ws = .ok (sN, sC, sH, sD, w)) :
    0 < sN ∧ 0 < sC ∧ 0 < sH ∧ 0 < sD ∧ 0 < w := by
  unfold decodePeReduceDims at hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨hnz, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  cases hOk
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hnz
  omega

theorem decodeNeChannelReduceDims_pos {ws : Array DecodedWrite} {cin h w : Nat}
    (hOk : decodeNeChannelReduceDims ws = .ok (cin, h, w)) :
    0 < cin ∧ 0 < h ∧ 0 < w := by
  unfold decodeNeChannelReduceDims at hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨hnz, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  cases hb : ws.find? (·.byteAddr == regBatchN) with
  | none =>
    simp only [hb] at hOk; cases hOk
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hnz
    omega
  | some b =>
    simp only [hb] at hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk; cases hOk
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hnz
    omega

theorem decodePeRedSrcPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {sN sC sH sD w : Nat} {p : PeRedSrcPort}
    (hOk : decodePeRedSrcPort info ws sN sC sH sD w = .ok p) :
    peRedSrcStridesOk p sN sC sH sD w ∧ (∀ a s, p.target ≠ .outputSurf a s) := by
  unfold decodePeRedSrcPort at hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨mode, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  split at hOk
  · obtain ⟨bV, _, hOk⟩ := ex_bind_mf hOk
    have ⟨hb64, hOk⟩ := ex_ite_err hOk
    have hCheckL2 : ∀ {ext addr : Nat} {nm : String} {sv : Nat},
        (if ext > 1 then do
            let sv := (← reg ws addr nm).toNat
            if sv < 2 * alignUp w 8 || sv % 16 != 0 then
              .error s!"PE reduce source port: L2 {nm} ({sv}) must be >= {2 * alignUp w 8} and multiple of 16"
            else pure sv
          else
            if (ws.find? (·.byteAddr == addr)).isSome then
              .error s!"PE reduce source port: L2 axis with extent=1 must omit {nm} ({toHex addr})"
            else pure 0) = .ok sv →
        (ext > 1 → 2 * alignUp w 8 ≤ sv ∧ sv % 16 = 0) ∧ (ext ≤ 1 → sv = 0) := by
      intro ext addr nm sv hA
      by_cases hgt : ext > 1
      · simp only [hgt, ↓reduceIte] at hA
        obtain ⟨v, _, hA⟩ := ex_bind_mf hA
        split at hA
        · cases hA
        · rename_i hc; cases hA
          simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or] at hc
          exact ⟨fun _ => ⟨by omega, by omega⟩, fun hle => by omega⟩
      · simp only [hgt, ↓reduceIte] at hA
        split at hA
        · cases hA
        · cases hA; exact ⟨fun h => absurd h hgt, fun _ => rfl⟩
    obtain ⟨cS, hCS, hOk⟩ := ex_bind_mf hOk
    obtain ⟨hS, hHS, hOk⟩ := ex_bind_mf hOk
    obtain ⟨dS, hDS, hOk⟩ := ex_bind_mf hOk
    obtain ⟨nS, hNS, hOk⟩ := ex_bind_mf hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err hOk
    cases hOk
    have hC := hCheckL2 hCS; have hH := hCheckL2 hHS
    have hD := hCheckL2 hDS; have hN := hCheckL2 hNS
    exact ⟨⟨by simpa using hb64, rfl, hC.1, hC.2, hH.1, hH.2, hD.1, hD.2, hN.1, hN.2⟩,
      fun _ _ hc => by cases hc⟩
  · split at hOk
    · obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      cases hLo : ws.find? (·.byteAddr == regSrc1BaseLo) with
      | none => simp [hLo] at hOk
      | some wLo =>
        simp only [hLo] at hOk
        cases hHi : ws.find? (·.byteAddr == regSrc1BaseHi) with
        | none => simp [hHi] at hOk
        | some wHi =>
          simp only [hHi] at hOk
          cases hSl : wLo.barSlot with
          | none => simp [hSl] at hOk
          | some slot =>
            simp only [hSl] at hOk
            have ⟨_, hOk⟩ := ex_ite_err hOk
            have ⟨hb64, hOk⟩ := ex_ite_err hOk
            have hCheckDma : ∀ {ext addr : Nat} {nm : String} {sv : Nat},
                (if ext > 1 then do
                    let sv := (← reg ws addr nm).toNat
                    if sv < alignUp (2 * w) 64 || sv % 64 != 0 then
                      .error s!"PE reduce source port: DMA {nm} ({sv}) must be >= {alignUp (2 * w) 64} and 64-byte aligned"
                    else pure sv
                  else
                    if (ws.find? (·.byteAddr == addr)).isSome then
                      .error s!"PE reduce source port: DMA axis with extent=1 must omit {nm} ({toHex addr})"
                    else pure 0) = .ok sv →
                (ext > 1 → alignUp (2 * w) 64 ≤ sv ∧ sv % 64 = 0) ∧ (ext ≤ 1 → sv = 0) := by
              intro ext addr nm sv hA
              by_cases hgt : ext > 1
              · simp only [hgt, ↓reduceIte] at hA
                obtain ⟨v, _, hA⟩ := ex_bind_mf hA
                split at hA
                · cases hA
                · rename_i hc; cases hA
                  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, not_or] at hc
                  exact ⟨fun _ => ⟨by omega, by omega⟩, fun hle => by omega⟩
              · simp only [hgt, ↓reduceIte] at hA
                split at hA
                · cases hA
                · cases hA; exact ⟨fun h => absurd h hgt, fun _ => rfl⟩
            obtain ⟨hS, hHS, hOk⟩ := ex_bind_mf hOk
            obtain ⟨cS, hCS, hOk⟩ := ex_bind_mf hOk
            obtain ⟨dS, hDS, hOk⟩ := ex_bind_mf hOk
            obtain ⟨nS, hNS, hOk⟩ := ex_bind_mf hOk
            obtain ⟨tgt, _, hOk⟩ := ex_bind_mf hOk
            have hH := hCheckDma hHS; have hC := hCheckDma hCS
            have hD := hCheckDma hDS; have hN := hCheckDma hNS
            cases tgt with
            | surface s =>
              have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
              exact ⟨⟨by simpa using hb64, (fun hc => by cases hc), hH.1, hH.2, hC.1, hC.2, hD.1, hD.2, hN.1, hN.2⟩,
                fun _ _ hc => by cases hc⟩
            | scratch sc =>
              have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
              exact ⟨⟨by simpa using hb64, (fun hc => by cases hc), hH.1, hH.2, hC.1, hC.2, hD.1, hD.2, hN.1, hN.2⟩,
                fun _ _ hc => by cases hc⟩
            | kernel _ => cases hOk
            | configZero => cases hOk
    · cases hOk

theorem decodePeRedDstPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {sN sC : Nat} {p : PeRedDstPort}
    (hOk : decodePeRedDstPort info ws sN sC = .ok p) :
    peRedDstStridesOk p sN sC ∧ (∀ a s, p.target ≠ .inputSurf a s) := by
  unfold decodePeRedDstPort at hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨mode, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  split at hOk
  · obtain ⟨bV, _, hOk⟩ := ex_bind_mf hOk
    have ⟨hb64, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    by_cases hCgt : sC > 1 <;> simp only [hCgt, ↓reduceIte] at hOk
    · obtain ⟨vC, _, hOk⟩ := ex_bind_mf hOk
      cases hCc : (vC.toNat != 16)
      · simp only [hCc, Bool.false_eq_true, ↓reduceIte] at hOk
        obtain ⟨cS, hEqC, hOk⟩ := ex_bind_mf hOk; cases hEqC
        have hC1 : sC > 1 → vC.toNat = 16 := fun _ => by simpa using hCc
        have hC0 : sC ≤ 1 → vC.toNat = 0 := fun h => by omega
        by_cases hNgt : sN > 1 <;> simp only [hNgt, ↓reduceIte] at hOk
        · obtain ⟨vN, _, hOk⟩ := ex_bind_mf hOk
          cases hNc : (vN.toNat != sC * 16)
          · simp only [hNc, Bool.false_eq_true, ↓reduceIte] at hOk
            obtain ⟨nS, hEqN, hOk⟩ := ex_bind_mf hOk; cases hEqN
            have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
            exact ⟨⟨by simpa using hb64, rfl, hC1, hC0, fun _ => by simpa using hNc, fun h => by omega⟩, fun _ _ hc => by cases hc⟩
          · simp only [hNc, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
        · cases hNf : (ws.find? (fun x : DecodedWrite => x.byteAddr == regResRowBytesB)).isSome
          · simp only [hNf, Bool.false_eq_true, ↓reduceIte] at hOk
            obtain ⟨nS, hEqN, hOk⟩ := ex_bind_mf hOk; cases hEqN
            have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
            exact ⟨⟨by simpa using hb64, rfl, hC1, hC0, fun h => absurd h hNgt, fun _ => rfl⟩, fun _ _ hc => by cases hc⟩
          · simp only [hNf, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
      · simp only [hCc, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
    · cases hCf : (ws.find? (fun x : DecodedWrite => x.byteAddr == regResChanStride)).isSome
      · simp only [hCf, Bool.false_eq_true, ↓reduceIte] at hOk
        obtain ⟨cS, hEqC, hOk⟩ := ex_bind_mf hOk; cases hEqC
        have hC1 : sC > 1 → (0 : Nat) = 16 := fun h => absurd h hCgt
        have hC0 : sC ≤ 1 → (0 : Nat) = 0 := fun _ => rfl
        by_cases hNgt : sN > 1 <;> simp only [hNgt, ↓reduceIte] at hOk
        · obtain ⟨vN, _, hOk⟩ := ex_bind_mf hOk
          cases hNc : (vN.toNat != sC * 16)
          · simp only [hNc, Bool.false_eq_true, ↓reduceIte] at hOk
            obtain ⟨nS, hEqN, hOk⟩ := ex_bind_mf hOk; cases hEqN
            have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
            exact ⟨⟨by simpa using hb64, rfl, hC1, hC0, fun _ => by simpa using hNc, fun h => by omega⟩, fun _ _ hc => by cases hc⟩
          · simp only [hNc, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
        · cases hNf : (ws.find? (fun x : DecodedWrite => x.byteAddr == regResRowBytesB)).isSome
          · simp only [hNf, Bool.false_eq_true, ↓reduceIte] at hOk
            obtain ⟨nS, hEqN, hOk⟩ := ex_bind_mf hOk; cases hEqN
            have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
            exact ⟨⟨by simpa using hb64, rfl, hC1, hC0, fun h => absurd h hNgt, fun _ => rfl⟩, fun _ _ hc => by cases hc⟩
          · simp only [hNf, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
      · simp only [hCf, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
  · split at hOk
    · obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      cases hLo : ws.find? (·.byteAddr == regResBaseLo) with
      | none => simp [hLo] at hOk
      | some wLo =>
        simp only [hLo] at hOk
        cases hHi : ws.find? (·.byteAddr == regResBaseHi) with
        | none => simp [hHi] at hOk
        | some wHi =>
          simp only [hHi] at hOk
          cases hSl : wLo.barSlot with
          | none => simp [hSl] at hOk
          | some slot =>
            simp only [hSl] at hOk
            have ⟨_, hOk⟩ := ex_ite_err hOk
            have ⟨hb64, hOk⟩ := ex_ite_err hOk
            have ⟨_, hOk⟩ := ex_ite_err hOk
            by_cases hCgt : sC > 1 <;> simp only [hCgt, ↓reduceIte] at hOk
            · obtain ⟨vC, _, hOk⟩ := ex_bind_mf hOk
              cases hCc : (vC.toNat < 64 || vC.toNat % 64 != 0)
              · simp only [hCc, Bool.false_eq_true, ↓reduceIte] at hOk
                obtain ⟨cS, hEqC, hOk⟩ := ex_bind_mf hOk; cases hEqC
                simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hCc
                have hC1 : sC > 1 → 64 ≤ vC.toNat ∧ vC.toNat % 64 = 0 := fun _ => ⟨by omega, hCc.2⟩
                have hC0 : sC ≤ 1 → vC.toNat = 0 := fun h => by omega
                by_cases hNgt : sN > 1 <;> simp only [hNgt, ↓reduceIte] at hOk
                · obtain ⟨vN, _, hOk⟩ := ex_bind_mf hOk
                  cases hNc : (vN.toNat < 64 || vN.toNat % 64 != 0)
                  · simp only [hNc, Bool.false_eq_true, ↓reduceIte] at hOk
                    obtain ⟨nS, hEqN, hOk⟩ := ex_bind_mf hOk; cases hEqN
                    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hNc
                    have hN1 : sN > 1 → 64 ≤ vN.toNat ∧ vN.toNat % 64 = 0 := fun _ => ⟨by omega, hNc.2⟩
                    have hN0 : sN ≤ 1 → vN.toNat = 0 := fun h => by omega
                    have ⟨_, hOk⟩ := ex_ite_err hOk
                    obtain ⟨tgt, _, hOk⟩ := ex_bind_mf hOk
                    cases tgt with
                    | surface s =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                      exact ⟨⟨by simpa using hb64, (fun hc => by cases hc), hC1, hC0, hN1, hN0⟩, fun _ _ hc => by cases hc⟩
                    | scratch sc =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                      exact ⟨⟨by simpa using hb64, (fun hc => by cases hc), hC1, hC0, hN1, hN0⟩, fun _ _ hc => by cases hc⟩
                    | kernel _ => cases hOk
                    | configZero => cases hOk
                  · simp only [hNc, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
                · cases hNf : (ws.find? (fun x : DecodedWrite => x.byteAddr == regResDmaNStride)).isSome
                  · simp only [hNf, Bool.false_eq_true, ↓reduceIte] at hOk
                    obtain ⟨nS, hEqN, hOk⟩ := ex_bind_mf hOk; cases hEqN
                    have ⟨_, hOk⟩ := ex_ite_err hOk
                    obtain ⟨tgt, _, hOk⟩ := ex_bind_mf hOk
                    cases tgt with
                    | surface s =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                      exact ⟨⟨by simpa using hb64, (fun hc => by cases hc), hC1, hC0, fun h => absurd h hNgt, fun _ => rfl⟩, fun _ _ hc => by cases hc⟩
                    | scratch sc =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                      exact ⟨⟨by simpa using hb64, (fun hc => by cases hc), hC1, hC0, fun h => absurd h hNgt, fun _ => rfl⟩, fun _ _ hc => by cases hc⟩
                    | kernel _ => cases hOk
                    | configZero => cases hOk
                  · simp only [hNf, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
              · simp only [hCc, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
            · cases hCf : (ws.find? (fun x : DecodedWrite => x.byteAddr == regResDmaPlaneStride)).isSome
              · simp only [hCf, Bool.false_eq_true, ↓reduceIte] at hOk
                obtain ⟨cS, hEqC, hOk⟩ := ex_bind_mf hOk; cases hEqC
                have hC1 : sC > 1 → 64 ≤ (0 : Nat) ∧ (0 : Nat) % 64 = 0 := fun h => absurd h hCgt
                have hC0 : sC ≤ 1 → (0 : Nat) = 0 := fun _ => rfl
                by_cases hNgt : sN > 1 <;> simp only [hNgt, ↓reduceIte] at hOk
                · obtain ⟨vN, _, hOk⟩ := ex_bind_mf hOk
                  cases hNc : (vN.toNat < 64 || vN.toNat % 64 != 0)
                  · simp only [hNc, Bool.false_eq_true, ↓reduceIte] at hOk
                    obtain ⟨nS, hEqN, hOk⟩ := ex_bind_mf hOk; cases hEqN
                    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hNc
                    have hN1 : sN > 1 → 64 ≤ vN.toNat ∧ vN.toNat % 64 = 0 := fun _ => ⟨by omega, hNc.2⟩
                    have hN0 : sN ≤ 1 → vN.toNat = 0 := fun h => by omega
                    have ⟨_, hOk⟩ := ex_ite_err hOk
                    obtain ⟨tgt, _, hOk⟩ := ex_bind_mf hOk
                    cases tgt with
                    | surface s =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                      exact ⟨⟨by simpa using hb64, (fun hc => by cases hc), hC1, hC0, hN1, hN0⟩, fun _ _ hc => by cases hc⟩
                    | scratch sc =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                      exact ⟨⟨by simpa using hb64, (fun hc => by cases hc), hC1, hC0, hN1, hN0⟩, fun _ _ hc => by cases hc⟩
                    | kernel _ => cases hOk
                    | configZero => cases hOk
                  · simp only [hNc, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
                · cases hNf : (ws.find? (fun x : DecodedWrite => x.byteAddr == regResDmaNStride)).isSome
                  · simp only [hNf, Bool.false_eq_true, ↓reduceIte] at hOk
                    obtain ⟨nS, hEqN, hOk⟩ := ex_bind_mf hOk; cases hEqN
                    have ⟨_, hOk⟩ := ex_ite_err hOk
                    obtain ⟨tgt, _, hOk⟩ := ex_bind_mf hOk
                    cases tgt with
                    | surface s =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                      exact ⟨⟨by simpa using hb64, (fun hc => by cases hc), hC1, hC0, fun h => absurd h hNgt, fun _ => rfl⟩, fun _ _ hc => by cases hc⟩
                    | scratch sc =>
                      have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                      exact ⟨⟨by simpa using hb64, (fun hc => by cases hc), hC1, hC0, fun h => absurd h hNgt, fun _ => rfl⟩, fun _ _ hc => by cases hc⟩
                    | kernel _ => cases hOk
                    | configZero => cases hOk
                  · simp only [hNf, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
              · simp only [hCf, ↓reduceIte] at hOk; obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
    · cases hOk

theorem srcDims_cases {bcast : UInt32} {pfx : String} {c h w c' h' w' : Nat}
    (hOk : srcDims bcast pfx c h w = .ok (c', h', w')) :
    (c' = 1 ∨ c' = c) ∧ (h' = 1 ∨ h' = h) ∧ (w' = 1 ∨ w' = w) := by
  unfold srcDims at hOk
  obtain ⟨fc, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨fh, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨fw, _, hOk⟩ := ex_bind_mf hOk
  cases hOk
  refine ⟨?_, ?_, ?_⟩ <;> split <;> simp

private theorem decodeDmaMemPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {lo hi rA pA c h w : Nat} {dir : SurfaceDirection} {label : String} {reg : MemRegion}
    (hOk : decodeDmaMemPort info ws lo hi rA pA dir c h w label = .ok reg) :
    mfPortStridesOk reg.port c h w ∧ reg.target ≠ .l2 ∧
    (dir = .input → ∀ a s, reg.target ≠ .outputSurf a s) ∧
    (dir = .output → ∀ a s, reg.target ≠ .inputSurf a s) := by
  unfold decodeDmaMemPort at hOk
  cases hwLo : ws.find? (·.byteAddr == lo) with
  | none => simp [hwLo] at hOk
  | some wLo =>
    simp only [hwLo] at hOk
    cases hwHi : ws.find? (·.byteAddr == hi) with
    | none => simp [hwHi] at hOk
    | some wHi =>
      simp only [hwHi] at hOk
      cases hSlot : wLo.barSlot with
      | none => simp [hSlot] at hOk
      | some slot =>
        simp only [hSlot] at hOk
        have ⟨_, hOk⟩ := ex_ite_err hOk
        cases hRw : ws.find? (·.byteAddr == rA) with
        | none =>
          simp only [hRw] at hOk
          split at hOk
          · obtain ⟨row, _, hOk⟩ := ex_bind_mf hOk
            cases hPl : ws.find? (·.byteAddr == pA) with
            | none =>
              simp only [hPl] at hOk
              split at hOk
              · obtain ⟨plane, _, hOk⟩ := ex_bind_mf hOk
                obtain ⟨⟨⟩, hStr, hOk⟩ := ex_bind_mf hOk
                obtain ⟨tgt, _, hOk⟩ := ex_bind_mf hOk
                cases tgt with
                | surface s =>
                  have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                  refine ⟨mf_checkStrides_elim hStr, (by cases dir <;> simp),
                    (fun hdir => by subst hdir; intro _ _ hc; cases hc),
                    (fun hdir => by subst hdir; intro _ _ hc; cases hc)⟩
                | scratch sc =>
                  have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                  exact ⟨mf_checkStrides_elim hStr, by simp, (fun _ _ _ hc => by cases hc), (fun _ _ _ hc => by cases hc)⟩
                | kernel _ => cases hOk
                | configZero => cases hOk
              · cases hOk
            | some wp =>
              simp only [hPl] at hOk
              obtain ⟨plane, _, hOk⟩ := ex_bind_mf hOk
              obtain ⟨⟨⟩, hStr, hOk⟩ := ex_bind_mf hOk
              obtain ⟨tgt, _, hOk⟩ := ex_bind_mf hOk
              cases tgt with
              | surface s =>
                have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                refine ⟨mf_checkStrides_elim hStr, (by cases dir <;> simp),
                  (fun hdir => by subst hdir; intro _ _ hc; cases hc),
                  (fun hdir => by subst hdir; intro _ _ hc; cases hc)⟩
              | scratch sc =>
                have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                exact ⟨mf_checkStrides_elim hStr, by simp, (fun _ _ _ hc => by cases hc), (fun _ _ _ hc => by cases hc)⟩
              | kernel _ => cases hOk
              | configZero => cases hOk
          · cases hOk
        | some wr =>
          simp only [hRw] at hOk
          obtain ⟨row, _, hOk⟩ := ex_bind_mf hOk
          cases hPl : ws.find? (·.byteAddr == pA) with
          | none =>
            simp only [hPl] at hOk
            split at hOk
            · obtain ⟨plane, _, hOk⟩ := ex_bind_mf hOk
              obtain ⟨⟨⟩, hStr, hOk⟩ := ex_bind_mf hOk
              obtain ⟨tgt, _, hOk⟩ := ex_bind_mf hOk
              cases tgt with
              | surface s =>
                have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                refine ⟨mf_checkStrides_elim hStr, (by cases dir <;> simp),
                  (fun hdir => by subst hdir; intro _ _ hc; cases hc),
                  (fun hdir => by subst hdir; intro _ _ hc; cases hc)⟩
              | scratch sc =>
                have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
                exact ⟨mf_checkStrides_elim hStr, by simp, (fun _ _ _ hc => by cases hc), (fun _ _ _ hc => by cases hc)⟩
              | kernel _ => cases hOk
              | configZero => cases hOk
            · cases hOk
          | some wp =>
            simp only [hPl] at hOk
            obtain ⟨plane, _, hOk⟩ := ex_bind_mf hOk
            obtain ⟨⟨⟩, hStr, hOk⟩ := ex_bind_mf hOk
            obtain ⟨tgt, _, hOk⟩ := ex_bind_mf hOk
            cases tgt with
            | surface s =>
              have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
              refine ⟨mf_checkStrides_elim hStr, (by cases dir <;> simp),
                (fun hdir => by subst hdir; intro _ _ hc; cases hc),
                (fun hdir => by subst hdir; intro _ _ hc; cases hc)⟩
            | scratch sc =>
              have ⟨_, hOk⟩ := ex_ite_err hOk; have ⟨_, hOk⟩ := ex_ite_prop_err hOk; cases hOk
              exact ⟨mf_checkStrides_elim hStr, by simp, (fun _ _ _ hc => by cases hc), (fun _ _ _ hc => by cases hc)⟩
            | kernel _ => cases hOk
            | configZero => cases hOk

theorem decodeSrcMemPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {cfgA : Nat} {cfgN : String} {l2B l2C l2R fmtA lo hi dR dP c h w : Nat} {lbl : String}
    {r : MemRegion}
    (hOk : decodeSrcMemPort info ws cfgA cfgN l2B l2C l2R fmtA lo hi dR dP c h w lbl = .ok r) :
    mfPortStridesOk r.port c h w ∧ (∀ a s, r.target ≠ .outputSurf a s) := by
  unfold decodeSrcMemPort at hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨mode, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨p, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  split at hOk
  · obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    obtain ⟨⟨⟩, hStr, hOk⟩ := ex_bind_mf hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err hOk
    cases hOk
    exact ⟨mf_checkStrides_elim hStr, fun _ _ hc => by cases hc⟩
  · split at hOk
    · obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      have ⟨h1, _, h3, _⟩ := decodeDmaMemPort_props hOk
      exact ⟨h1, h3 rfl⟩
    · cases hOk

theorem decodeResMemPort_props {info : HwxInfo} {ws : Array DecodedWrite}
    {c h w : Nat} {lbl : String} {r : MemRegion}
    (hOk : decodeResMemPort info ws c h w lbl = .ok r) :
    mfPortStridesOk r.port c h w ∧ (∀ a s, r.target ≠ .inputSurf a s) := by
  unfold decodeResMemPort at hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨mode, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨p, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  split at hOk
  · obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
    obtain ⟨⟨⟩, hStr, hOk⟩ := ex_bind_mf hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err hOk
    cases hOk
    exact ⟨mf_checkStrides_elim hStr, fun _ _ hc => by cases hc⟩
  · split at hOk
    · obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      have ⟨h1, _, _, h4⟩ := decodeDmaMemPort_props hOk
      exact ⟨h1, h4 rfl⟩
    · cases hOk

theorem checkStageRange_props {lo sz : Nat} {lbl : String} {r : L2Range}
    (hOk : checkStageRange lo sz lbl = .ok r) : r.lo < r.hi := by
  unfold checkStageRange at hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨hlt, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_prop_err hOk
  cases hOk
  simp only [Bool.not_eq_false', decide_eq_true_eq] at hlt
  exact hlt

theorem decodeSrcStage_props {ws : Array DecodedWrite} {isNe : Bool} {src : MemRegion}
    {sh th bA rA : Nat} {lbl : String} {st? : Option L2Range}
    (hOk : decodeSrcStage ws isNe src sh th bA rA lbl = .ok st?) :
    (src.target = .l2 → st? = none) ∧
    (src.target ≠ .l2 → st?.isSome = true) ∧
    (∀ r, st? = some r → r.lo < r.hi) := by
  unfold decodeSrcStage at hOk
  cases ht : src.target <;> rw [ht] at hOk
  all_goals first
    | (cases hOk; exact ⟨fun _ => rfl, fun hne => absurd rfl hne, fun _ hc => by cases hc⟩)
    | (obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
       obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
       obtain ⟨r, hchk, hEq⟩ := ex_map_ok hOk
       subst hEq
       exact ⟨(fun hc => by cases hc), (fun _ => rfl), (fun r' hr' => by cases hr'; exact checkStageRange_props hchk)⟩)

theorem decodeResStage_props {ws : Array DecodedWrite} {isNe : Bool} {dst : MemRegion}
    {c w th : Nat} {lbl : String} {st? : Option L2Range}
    (hOk : decodeResStage ws isNe dst c w th lbl = .ok st?) :
    (dst.target = .l2 → st? = none) ∧
    (dst.target ≠ .l2 → st?.isSome = true) ∧
    (∀ r, st? = some r → r.lo < r.hi) := by
  unfold decodeResStage at hOk
  cases ht : dst.target <;> rw [ht] at hOk
  all_goals first
    | (cases hOk; exact ⟨fun _ => rfl, fun hne => absurd rfl hne, fun _ hc => by cases hc⟩)
    | (obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
       obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
       obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
       have hFinal : ∃ lo sz, (some <$> checkStageRange lo sz lbl) = .ok st? := by
         split at hOk
         · split at hOk
           · obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
             obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
             obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
             obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
             exact ⟨_, _, hOk⟩
           · obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
             obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
             exact ⟨_, _, hOk⟩
         · obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
           exact ⟨_, _, hOk⟩
       obtain ⟨lo, sz, hMap⟩ := hFinal
       obtain ⟨r, hchk, hEq⟩ := ex_map_ok hMap
       subst hEq
       exact ⟨(fun hc => by cases hc), (fun _ => rfl), (fun r' hr' => by cases hr'; exact checkStageRange_props hchk)⟩)

theorem decodeNeConvSrcStage_props {ws : Array DecodedWrite} {src : MemRegion}
    {kh kw hin sy sx pt hout th : Nat} {lbl : String} {st? : Option L2Range}
    (hOk : decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th lbl = .ok st?) :
    (src.target = .l2 → st? = none) ∧
    (∀ r, st? = some r → r.lo < r.hi) := by
  unfold decodeNeConvSrcStage at hOk
  cases ht : src.target <;> rw [ht] at hOk
  all_goals first
    | (cases hOk; exact ⟨fun _ => rfl, fun _ hc => by cases hc⟩)
    | (obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
       obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
       obtain ⟨r, hchk, hEq⟩ := ex_map_ok hOk
       subst hEq
       exact ⟨(fun hc => by cases hc), (fun r' hr' => by cases hr'; exact checkStageRange_props hchk)⟩)

theorem decodeNeConvResStage_props {ws : Array DecodedWrite} {dst : MemRegion}
    {f effOcg fat th : Nat} {lbl : String} {st? : Option L2Range}
    (hOk : decodeNeConvResStage ws dst f effOcg fat th lbl = .ok st?) :
    (dst.target = .l2 → st? = none) ∧
    (∀ r, st? = some r → r.lo < r.hi) := by
  unfold decodeNeConvResStage at hOk
  cases ht : dst.target <;> rw [ht] at hOk
  all_goals first
    | (cases hOk; exact ⟨fun _ => rfl, fun _ hc => by cases hc⟩)
    | (obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
       obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
       obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
       have hFinal : ∃ lo sz, (some <$> checkStageRange lo sz lbl) = .ok st? := by
         split at hOk
         · exact ⟨_, _, hOk⟩
         · obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
           exact ⟨_, _, hOk⟩
       obtain ⟨lo, sz, hMap⟩ := hFinal
       obtain ⟨r, hchk, hEq⟩ := ex_map_ok hMap
       subst hEq
       exact ⟨(fun hc => by cases hc), (fun r' hr' => by cases hr'; exact checkStageRange_props hchk)⟩)

theorem decodePoolSrcStage_props {ws : Array DecodedWrite} {isNe : Bool} {src : MemRegion}
    {hin kh sy pt hout th : Nat} {lbl : String} {st? : Option L2Range}
    (hOk : decodePoolSrcStage ws isNe src hin kh sy pt hout th lbl = .ok st?) :
    (src.target = .l2 → st? = none) ∧
    (∀ r, st? = some r → r.lo < r.hi) := by
  unfold decodePoolSrcStage at hOk
  cases ht : src.target <;> rw [ht] at hOk
  all_goals first
    | (cases hOk; exact ⟨fun _ => rfl, fun _ hc => by cases hc⟩)
    | (obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
       obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
       obtain ⟨r, hchk, hEq⟩ := ex_map_ok hOk
       subst hEq
       exact ⟨(fun hc => by cases hc), (fun r' hr' => by cases hr'; exact checkStageRange_props hchk)⟩)

theorem writeBuf_val_congr (st : ProgState) (tgt : MemTarget) (p : MemPort) (c h w : Nat)
    {v1 v2 : Nat → Nat → Nat → Option UInt16}
    (hEq : ∀ ch < c, ∀ y < h, ∀ x < w, v1 ch y x = v2 ch y x) :
    st.writeBuf tgt p c h w v1 = st.writeBuf tgt p c h w v2 := by
  cases tgt with
  | inputSurf _ _ => rfl
  | outputSurf addr _ =>
    simp only [ProgState.writeBuf]
    split
    · congr 1; congr 1; apply Array.map_congr_left; intro q _; split
      · congr 1; exact writeRegion_val_congr _ _ _ _ _ _ hEq
      · rfl
    · rfl
  | l2 =>
    simp only [ProgState.writeBuf]
    congr 1; congr 1; exact writeRegion_val_congr _ _ _ _ _ _ hEq
  | scratch _ =>
    simp only [ProgState.writeBuf]
    congr 1; congr 1; exact writeRegion_val_congr _ _ _ _ _ _ hEq

-- ============================================================================
-- `TaskOpWithinFootprint` & Footprint Coverage Predicates
-- ============================================================================

/-- Maps a `MemTarget` to its `BarResource` under a surface-resolution function `surfRes`. -/
def MemTargetRes (info : HwxInfo) (surfRes : ValidatedSurface → BarResource)
    (tgt : MemTarget) (res : BarResource) : Prop :=
  match tgt with
  | .l2 => False
  | .scratch _ => res = .scratch
  | .inputSurf addr _ =>
    ∃ s, info.surfaces.find? (fun x => x.sect.addr == addr) = some s ∧ res = surfRes s
  | .outputSurf addr _ =>
    ∃ s, info.surfaces.find? (fun x => x.sect.addr == addr) = some s ∧ res = surfRes s

/-- Helper: an L2 range `[lo, hi)` is contained in a verified L2 access of `fp` matching
    `role` (with `isWrite` if `needWrite`), touched by micro-op `m`. -/
def L2Covered (fp : VerifiedTaskFootprint) (m : MicroOp) (needWrite : Bool) (lo hi : Nat) : Prop :=
  ∃ a ∈ fp.l2Accesses.toList,
    l2OpTouches m a ∧ (needWrite = false ∨ a.isWrite = true) ∧ a.lo ≤ lo ∧ hi ≤ a.hi

/-- Helper: a DRAM range `[lo, hi)` on `tgt` is contained in a verified DRAM access of `fp`
    performed by micro-op `m`. -/
def DramCovered (info : HwxInfo) (surfRes : ValidatedSurface → BarResource)
    (fp : VerifiedTaskFootprint) (t : Nat) (m : MicroOp) (needWrite : Bool)
    (tgt : MemTarget) (lo hi : Nat) : Prop :=
  ∃ a ∈ fp.dramAccesses.toList,
    m = dramAccessOp t a ∧ MemTargetRes info surfRes tgt a.resource ∧
    a.isWrite = needWrite ∧ a.lo ≤ lo ∧ hi ≤ a.hi

/-- Per-task footprint containment: every L2 resident read/write, L2 staging poison range,
    and DRAM read/write of `op` is contained in a matching entry of `fp`. -/
def TaskOpWithinFootprint (info : HwxInfo) (surfRes : ValidatedSurface → BarResource)
    (t : Nat) (op : DecodedTaskOp) (fp : VerifiedTaskFootprint) : Prop :=
  match op with
  | .oneSrc c h w src dst srcStage? dstStage? _ =>
    (src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent c h w)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent c h w)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent c h w)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent c h w)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? _ =>
    (src1.target = .l2 → L2Covered fp (.s1 t) false src1.port.base (src1.port.base + src1.port.extent c1 h1 w1)) ∧
    (src1.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src1.target src1.port.base (src1.port.base + src1.port.extent c1 h1 w1)) ∧
    (∀ r, src1Stage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (src2.target = .l2 → L2Covered fp (.s2 t) false src2.port.base (src2.port.base + src2.port.extent c2 h2 w2)) ∧
    (src2.target ≠ .l2 → DramCovered info surfRes fp t (.s2 t) false src2.target src2.port.base (src2.port.base + src2.port.extent c2 h2 w2)) ∧
    (∀ r, src2Stage? = some r → L2Covered fp (.s2 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent c h w)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent c h w)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .neConv cin hin win cout hout wout _ _ _ _ _ _ _ _ src dst srcStage? dstStage? =>
    (src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent cin hin win)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent cin hin win)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent cout hout wout)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent cout hout wout)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .pePool cin hin win cout hout wout _ _ _ _ _ _ _ src dst srcStage? dstStage? =>
    (src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent cin hin win)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent cin hin win)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent cout hout wout)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent cout hout wout)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .nePool cin hin win cout hout wout _ _ _ _ _ _ _ src dst srcStage? dstStage? =>
    (src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent cin hin win)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent cin hin win)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent cout hout wout)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent cout hout wout)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .peReduce sN sC sH sD w _ src dst srcStage? dstStage? =>
    (src.target = .l2 → L2Covered fp (.s1 t) false src.base (src.base + src.extent sN sC sH sD w)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.base (src.base + src.extent sN sC sH sD w)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.base (dst.base + dst.extent sN sC)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.base (dst.base + dst.extent sN sC)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)
  | .neChannelReduce cin h w _ src dst srcStage? dstStage? =>
    (src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent cin h w)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent cin h w)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent 1 h w)) ∧
    (dst.target ≠ .l2 → DramCovered info surfRes fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent 1 h w)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi)

end Vane.Proofs.V2
