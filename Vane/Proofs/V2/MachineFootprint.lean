import Vane.Spec.MachineMicroOp
import Vane.Proofs.V2.ConcurrentSync

/-!
# Machine ↔ Verify Footprint Soundness & Concrete Concurrent Refinement

Bridges `Vane.Spec.Machine.runProgram` (actual fp16 HWX semantics),
`Vane.Verify.verifyHwxTasksWithFootprints` (decoded `VerifiedTaskFootprint` L2/DRAM ranges),
and `Vane.Spec.ConcurrentMachine` (unbounded-`N` 4-micro-op concurrent hardware execution):

1. `evalMicroTrace_seqTrace_eq_runProgram`: sequential refinement proving that
   `Machine.runProgram` factors into static `decodeProgramOps` followed by evaluating
   `seqTrace tasks.size` under `machineMicroStep`.
2. `decodeTaskOp_footprint_sound`: per-task footprint containment (`TaskOpWithinFootprint`)
   for all 4 task kinds handled by `Machine.stepTask` (`.peOp`, `.neAct`, `.neView`, `.neConv`).
3. `machineMicroStep_footprintRespecting`: concrete `FootprintRespecting fps (machineMicroStep ops)`
   instance over all `MicroProgState`s.
4. `runProgramConcurrent_eq_runProgram : S_machine_footprint_concurrent`,
   `e2e_core_to_hwx_machine_concurrent_sound : S_e2e_core_to_hwx_machine_concurrent`, and
   `s_e2e_core_to_hwx_machine_concurrent_unfolded`.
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

private theorem ex_bind_mf {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩

private theorem ex_ite_err {α : Type} {c : Bool} {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if c = true then (Except.error msg >>= k) else k ()) = .ok r) :
    c = false ∧ k () = .ok r := by
  cases c with
  | true => cases h
  | false => exact ⟨rfl, h⟩

private theorem ex_ite_prop_err {α : Type} {P : Prop} [Decidable P] {msg : String}
    {k : Unit → Except String α} {r : α}
    (h : (if P then (Except.error msg >>= k) else k ()) = .ok r) :
    ¬ P ∧ k () = .ok r := by
  by_cases hP : P
  · simp [hP, bind, Except.bind] at h
  · simp only [hP, ↓reduceIte] at h; exact ⟨hP, h⟩

private theorem ex_map_ok {ε α β : Type} {x : Except ε α} {f : α → β} {b : β}
    (h : (f <$> x) = .ok b) : ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | error _ => cases h
  | ok a => cases h; exact ⟨a, rfl, rfl⟩

private theorem alignUp64_ge_mf (n : Nat) : n ≤ alignUp n 64 := by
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

private theorem alignUp64_le_of_le_dvd {x y : Nat} (hle : x ≤ y) (hdvd : y % 64 = 0) :
    alignUp x 64 ≤ y := by
  unfold alignUp
  simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  split
  · exact hle
  · next h =>
    have hne : x % 64 ≠ 0 := by simpa using h
    have hlt : x % 64 < 64 := Nat.mod_lt _ (by omega)
    omega

private theorem alignUp64_add_left {a b : Nat} (ha : a % 64 = 0) :
    alignUp (a + b) 64 = a + alignUp b 64 := by
  unfold alignUp
  simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  have hmod : (a + b) % 64 = b % 64 := by omega
  rw [hmod]
  split <;> omega

/-- Validated alignment and non-overlap stride invariant for a `c × h × w` `MemPort`. -/
private def mfPortStridesOk (p : MemPort) (c h w : Nat) : Prop :=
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

private theorem mf_port_offset_even {p : MemPort} {c h w : Nat}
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

private theorem mf_port_base_ext_even {p : MemPort} {c h w : Nat}
    (hs : mfPortStridesOk p c h w) : (p.base + p.extent c h w) % 2 = 0 := by
  have he : p.extent c h w % 64 = 0 := by unfold MemPort.extent; cases p.layout <;> exact alignUp64_dvd_mf _
  have hb : p.base % 64 = 0 := by
    unfold mfPortStridesOk at hs; cases hl : p.layout <;> rw [hl] at hs <;> exact hs.1
  omega

private theorem mf_port_offset_in_extent {p : MemPort} {c h w ch y x : Nat}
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

private theorem writeRegion_val_congr (buf : Surface UInt16) (p : MemPort) (c h w ext : Nat)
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

private theorem writeRegion_getD_outside (buf : Surface UInt16) {p : MemPort} {c h w i : Nat}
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

private theorem poisonRange_getD_outside (buf : Surface UInt16) {lo hi i : Nat}
    (hDisj : hi ≤ 2 * i ∨ 2 * i < lo) :
    (poisonRange buf lo hi).getD i none = buf.getD i none := by
  have hNotIn : ¬(lo ≤ 2 * i ∧ 2 * i < hi) := by omega
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : i < buf.size
  · simp only [poisonRange, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some, hNotIn, ↓reduceIte]
  · simp only [poisonRange, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl

private theorem poisonRanges_getD_outside :
    ∀ (rs : List L2Range) (buf : Surface UInt16) {i : Nat},
      (∀ r ∈ rs, r.hi ≤ 2 * i ∨ 2 * i < r.lo) →
      (poisonRanges buf rs).getD i none = buf.getD i none
  | [], _, _, _ => rfl
  | r :: rs, buf, i, hDisj => by
    unfold poisonRanges
    rw [poisonRanges_getD_outside rs (poisonRange buf r.lo r.hi)
      (fun r' hr' => hDisj r' (List.mem_cons_of_mem _ hr'))]
    exact poisonRange_getD_outside buf (hDisj r (List.mem_cons_self ..))

private theorem poisonRanges_append (buf : Surface UInt16) (rs1 rs2 : List L2Range) :
    poisonRanges buf (rs1 ++ rs2) = poisonRanges (poisonRanges buf rs1) rs2 := by
  induction rs1 generalizing buf with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.cons_append, poisonRanges]
    exact ih (poisonRange buf r.lo r.hi)

private theorem poisonRange_size (buf : Surface UInt16) (lo hi : Nat) :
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

private theorem poisonRanges_comm (buf : Surface UInt16) (rs1 rs2 : List L2Range) :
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

private theorem writeRegion_poisonRanges_comm (rs : List L2Range) (buf : Surface UInt16)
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

private theorem writeRegion_writeRegion_comm (buf : Surface UInt16)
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

private theorem allCoords_congr (c h w : Nat) {f1 f2 : Nat → Nat → Nat → Bool}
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

private theorem allCoords_and (c h w : Nat) (f g : Nat → Nat → Nat → Bool) :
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

private theorem bcastIdx_lt {c c1 ch : Nat} (hc : 0 < c) (h1 : c1 = 1 ∨ c1 = c) (hch : ch < c) :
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

private theorem evalNeConvPixel_read_congr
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

private theorem readBuf_with_l2 (st : ProgState) (l2' : Surface UInt16) {tgt : MemTarget}
    (hne : tgt ≠ .l2) :
    ({ st with l2 := l2' }).readBuf tgt = st.readBuf tgt := by
  cases tgt <;> simp [ProgState.readBuf] at hne ⊢

private theorem writeBuf_with_l2 (st : ProgState) (l2' : Surface UInt16) {tgt : MemTarget}
    (hne : tgt ≠ .l2) (p : MemPort) (c h w : Nat) (val : Nat → Nat → Nat → Option UInt16) :
    ({ st with l2 := l2' }).writeBuf tgt p c h w val =
      (st.writeBuf tgt p c h w val).map (fun st' => { st' with l2 := l2' }) := by
  cases tgt <;> simp [ProgState.writeBuf, Except.map] at hne ⊢
  rename_i addr span
  split <;> rfl

private theorem writeBuf_nonL2_l2 {st st' : ProgState} {tgt : MemTarget}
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
private def DecodedTaskOpWf : DecodedTaskOp → Prop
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

private theorem checkIntraTaskL2_pairs {l : List L2Access}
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

private theorem decodeDims_pos {ws : Array DecodedWrite} {c h w : Nat}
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

private theorem decodeNeConvDims_pos {ws : Array DecodedWrite} {cin hin win cout hout wout : Nat}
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

private theorem srcDims_cases {bcast : UInt32} {pfx : String} {c h w c' h' w' : Nat}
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
        obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
        obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
        obtain ⟨⟨⟩, hStr, hOk⟩ := ex_bind_mf hOk
        obtain ⟨tgt, _, hOk⟩ := ex_bind_mf hOk
        cases tgt with
        | surface s =>
          have ⟨_, hOk⟩ := ex_ite_err hOk
          have ⟨_, hOk⟩ := ex_ite_prop_err hOk
          cases hOk
          refine ⟨mf_checkStrides_elim hStr, ?_, ?_, ?_⟩
          · cases dir <;> simp
          · intro hdir; subst hdir; intro _ _ hc; cases hc
          · intro hdir; subst hdir; intro _ _ hc; cases hc
        | scratch sc =>
          have ⟨_, hOk⟩ := ex_ite_err hOk
          have ⟨_, hOk⟩ := ex_ite_prop_err hOk
          cases hOk
          exact ⟨mf_checkStrides_elim hStr, by simp, (fun _ _ _ hc => by cases hc), (fun _ _ _ hc => by cases hc)⟩
        | kernel _ => cases hOk
        | configZero => cases hOk

private theorem decodeSrcMemPort_props {info : HwxInfo} {ws : Array DecodedWrite}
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

private theorem decodeResMemPort_props {info : HwxInfo} {ws : Array DecodedWrite}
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

private theorem checkStageRange_props {lo sz : Nat} {lbl : String} {r : L2Range}
    (hOk : checkStageRange lo sz lbl = .ok r) : r.lo < r.hi := by
  unfold checkStageRange at hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨hlt, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_prop_err hOk
  cases hOk
  simp only [Bool.not_eq_false', decide_eq_true_eq] at hlt
  exact hlt

private theorem decodeSrcStage_props {ws : Array DecodedWrite} {isNe : Bool} {src : MemRegion}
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

private theorem decodeResStage_props {ws : Array DecodedWrite} {isNe : Bool} {dst : MemRegion}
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

private theorem decodeNeConvSrcStage_props {ws : Array DecodedWrite} {src : MemRegion}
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

private theorem decodeNeConvResStage_props {ws : Array DecodedWrite} {dst : MemRegion}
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

private theorem writeBuf_val_congr (st : ProgState) (tgt : MemTarget) (p : MemPort) (c h w : Nat)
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

private theorem stepOneSrc_eq_decode_and_micro
    {info : HwxInfo} {ws : Array DecodedWrite} {known : List Nat} {isNeAct : Bool}
    {f : UInt16 → UInt16} {st st' : ProgState}
    (hStep : stepOneSrc info ws known isNeAct f st = .ok st') :
    ∃ op, decodeOneSrcOp info ws known isNeAct f = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepOneSrc at hStep
  unfold decodeOneSrcOp
  cases hkn : ws.find? (fun w => !known.contains w.byteAddr) with
  | some w =>
    simp only [hkn, unsupported] at hStep
    obtain ⟨_, hErr, _⟩ := ex_bind_mf hStep
    cases hErr
  | none =>
    simp only [hkn] at hStep ⊢
    obtain ⟨⟨c, h, w⟩, hDims, hStep⟩ := ex_bind_mf hStep
    rw [hDims]; dsimp only [bind, Except.bind]
    obtain ⟨th, hTh, hStep⟩ := ex_bind_mf hStep
    rw [hTh]; dsimp only [bind, Except.bind]
    have hS2 : (match ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
        | some s2 => if (s2.value != src2CfgValue) = true then unsupported "enabled second source port" else pure ()
        | none => pure ()) = .ok () ∧
        (do
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            c h w "source port"
          let dst ← decodeResMemPort info ws c h w "result port"
          checkSrcDstDisjoint src c h w dst c h w "one-source task"
          let srcStage? ← decodeSrcStage ws isNeAct src h th regSrc1Base regSrc1RowStride "source port"
          let dstStage? ← decodeResStage ws isNeAct dst c w th "result port"
          checkIntraTaskL2 (oneSrcL2Accesses src dst c h w srcStage? dstStage?)
          let srcBuf ← st.readBuf src.target
          let read (ch y x : Nat) : Option UInt16 := srcBuf.getD (src.port.offset ch y x / 2) none
          if !allCoords c h w (fun ch y x => (read ch y x).isSome) then
            .error "input element read by the task holds no value"
          let st' ← st.writeBuf dst.target dst.port c h w fun ch y x => (read ch y x).map f
          pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }) = .ok st' := by
      cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
      | none => simp only [hs2] at hStep ⊢; exact ⟨rfl, hStep⟩
      | some s2 =>
        simp only [hs2] at hStep ⊢
        have ⟨hne, hStep'⟩ := ex_ite_err hStep
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, hStep'⟩
    obtain ⟨hS2Ok, hStep⟩ := hS2
    obtain ⟨src, hSrc, hStep⟩ := ex_bind_mf hStep
    obtain ⟨dst, hDst, hStep⟩ := ex_bind_mf hStep
    obtain ⟨⟨⟩, hSD, hStep⟩ := ex_bind_mf hStep
    obtain ⟨srcStage?, hSS, hStep⟩ := ex_bind_mf hStep
    obtain ⟨dstStage?, hDS, hStep⟩ := ex_bind_mf hStep
    obtain ⟨⟨⟩, hL2, hStep⟩ := ex_bind_mf hStep
    have hDecOk : (do
          if let some s2 := ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) then
            if s2.value != src2CfgValue then unsupported "enabled second source port"
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            c h w "source port"
          let dst ← decodeResMemPort info ws c h w "result port"
          checkSrcDstDisjoint src c h w dst c h w "one-source task"
          let srcStage? ← decodeSrcStage ws isNeAct src h th regSrc1Base regSrc1RowStride "source port"
          let dstStage? ← decodeResStage ws isNeAct dst c w th "result port"
          checkIntraTaskL2 (oneSrcL2Accesses src dst c h w srcStage? dstStage?)
          pure (DecodedTaskOp.oneSrc c h w src dst srcStage? dstStage? f)) =
        .ok (.oneSrc c h w src dst srcStage? dstStage? f) := by
      cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
      | none =>
        rw [hSrc]; dsimp only [bind, Except.bind]
        rw [hDst]; dsimp only [bind, Except.bind]
        rw [hSD]; dsimp only [bind, Except.bind]
        rw [hSS]; dsimp only [bind, Except.bind]
        rw [hDS]; dsimp only [bind, Except.bind]
        rw [hL2]; rfl
      | some s2 =>
        rw [hs2] at hS2Ok
        have hne : (s2.value != src2CfgValue) = false := by
          cases hb : (s2.value != src2CfgValue) with
          | false => rfl
          | true => simp [hb, unsupported] at hS2Ok
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        rw [hSrc]; dsimp only [bind, Except.bind]
        rw [hDst]; dsimp only [bind, Except.bind]
        rw [hSD]; dsimp only [bind, Except.bind]
        rw [hSS]; dsimp only [bind, Except.bind]
        rw [hDS]; dsimp only [bind, Except.bind]
        rw [hL2]; rfl
    have ⟨hc0, hh0, hw0⟩ := decodeDims_pos hDims
    have ⟨hsSrc, hSrcNoOut⟩ := decodeSrcMemPort_props hSrc
    have ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
    have ⟨hSSl2, hSSne, hSSlt⟩ := decodeSrcStage_props hSS
    have ⟨hDSl2, hDSne, hDSlt⟩ := decodeResStage_props hDS
    refine ⟨.oneSrc c h w src dst srcStage? dstStage? f, hDecOk,
      ⟨hc0, hh0, hw0, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt, hSSne, hDSne,
        hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
    intro ops t mst hOps hProg
    subst hProg
    obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
    have ⟨hAll, hStep⟩ := ex_ite_err hStep
    obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep
    cases hPure
    have hAllEq : allCoords c h w (fun ch y x =>
        (if ch < c ∧ y < h ∧ x < w then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome) =
        allCoords c h w (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) := by
      apply allCoords_congr; intro ch hch y hy x hx; simp [hch, hy, hx]
    have hAllFalse : (!allCoords c h w (fun ch y x =>
        (if ch < c ∧ y < h ∧ x < w then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome)) = false := by
      rw [hAllEq]; exact hAll
    simp only [evalMicroTrace, bind, Except.bind, machineMicroStep, MicroOp.task, hOps, hRd,
      hAllFalse, Bool.false_eq_true, ↓reduceIte, BEq.refl]
    cases hDt : dst.target with
    | l2 =>
      have hDSnone : dstStage? = none := hDSl2 hDt
      rw [hDt] at hWr
      simp only [ProgState.writeBuf, Except.ok.injEq] at hWr
      subst hWr
      refine ⟨_, rfl, ?_⟩
      simp only [hDSnone, Option.toList_none, List.append_nil]
      congr 1
      have hValEq : writeRegion (poisonRanges mst.prog.l2 srcStage?.toList) dst.port c h w
          (dst.port.extent c h w) (fun ch y x =>
            if ch < c ∧ y < h ∧ x < w then
              (if ch < c ∧ y < h ∧ x < w then srcBuf.getD (src.port.offset ch y x / 2) none else none).map f
            else none) =
          writeRegion (poisonRanges mst.prog.l2 srcStage?.toList) dst.port c h w
          (dst.port.extent c h w) (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).map f) := by
        apply writeRegion_val_congr; intro ch hch y hy x hx; simp [hch, hy, hx]
      rw [hValEq, ← writeRegion_poisonRanges_comm srcStage?.toList mst.prog.l2 hsDst hc0 hh0 hw0]
      intro r hr
      cases hsr : srcStage? with
      | none => rw [hsr] at hr; cases hr
      | some r0 =>
        rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
        have hd := checkIntraTaskL2_pairs hL2 (l1 := (l2AccessOfRegion src c h w false).toList)
          (l2 := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent c h w }, isWrite := true } ::
                 (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
          (a := { range := r, isWrite := true })
          (b := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent c h w }, isWrite := true })
          (by simp [oneSrcL2Accesses, hsr, l2AccessOfRegion, hDt, List.append_assoc])
          (List.mem_cons_self ..) (Or.inl rfl)
        unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
        exact hd
    | inputSurf a sp | outputSurf a sp | scratch sp =>
      have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
      have hValWr : mst.prog.writeBuf dst.target dst.port c h w (fun ch y x =>
          if ch < c ∧ y < h ∧ x < w then
            (if ch < c ∧ y < h ∧ x < w then srcBuf.getD (src.port.offset ch y x / 2) none else none).map f
          else none) = .ok st1 := by
        rw [writeBuf_val_congr mst.prog dst.target dst.port c h w (v2 := fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).map f)
          (fun ch hch y hy x hx => by simp [hch, hy, hx]), hWr]
      have hW2 := writeBuf_with_l2 mst.prog
        (poisonRanges (poisonRanges mst.prog.l2 srcStage?.toList) dstStage?.toList)
        hNeL2 dst.port c h w (fun ch y x =>
          if ch < c ∧ y < h ∧ x < w then
            (if ch < c ∧ y < h ∧ x < w then srcBuf.getD (src.port.offset ch y x / 2) none else none).map f
          else none)
      rw [hValWr] at hW2
      simp only [Except.map] at hW2
      rw [hDt] at hW2
      simp only [BEq.refl, ↓reduceIte, hW2]
      refine ⟨_, rfl, ?_⟩
      have hl2Eq := writeBuf_nonL2_l2 hNeL2 hWr
      rw [← poisonRanges_append, ← hl2Eq]

private theorem stepTwoSrc_eq_decode_and_micro
    {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepTwoSrc info ws st = .ok st') :
    ∃ op, decodeTwoSrcOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepTwoSrc at hStep
  unfold decodeTwoSrcOp
  cases hpo : ws.find? (fun w : DecodedWrite => w.byteAddr == regPeOp) with
  | none =>
    simp only [hpo] at hStep
    obtain ⟨_, hErr, _⟩ := ex_bind_mf hStep; cases hErr
  | some wOp =>
    simp only [hpo] at hStep ⊢
    cases hbo : BinaryOp.ofWord? wOp.value with
    | none =>
      simp only [hbo, unsupported] at hStep
      obtain ⟨_, hErr, _⟩ := ex_bind_mf hStep; cases hErr
    | some op =>
      simp only [hbo] at hStep ⊢
      dsimp only [pure, Except.pure, bind, Except.bind] at hStep ⊢
      cases hkn : ws.find? (fun w => !binaryRegs.contains w.byteAddr) with
  | some w =>
    simp only [hkn, unsupported] at hStep
    cases hStep
  | none =>
    simp only [hkn] at hStep ⊢
    obtain ⟨⟨c, h, w⟩, hDims, hStep⟩ := ex_bind_mf hStep
    rw [hDims]; dsimp only [bind, Except.bind]
    obtain ⟨th, hTh, hStep⟩ := ex_bind_mf hStep
    rw [hTh]; dsimp only [bind, Except.bind]
    obtain ⟨bcast, hBc, hStep⟩ := ex_bind_mf hStep
    rw [hBc]; dsimp only [bind, Except.bind]
    obtain ⟨⟨c1, h1, w1⟩, hD1, hStep⟩ := ex_bind_mf hStep
    rw [hD1]; dsimp only [bind, Except.bind]
    obtain ⟨⟨c2, h2, w2⟩, hD2, hStep⟩ := ex_bind_mf hStep
    rw [hD2]; dsimp only [bind, Except.bind]
    obtain ⟨src1, hSrc1, hStep⟩ := ex_bind_mf hStep
    rw [hSrc1]; dsimp only [bind, Except.bind]
    obtain ⟨src2, hSrc2, hStep⟩ := ex_bind_mf hStep
    rw [hSrc2]; dsimp only [bind, Except.bind]
    obtain ⟨dst, hDst, hStep⟩ := ex_bind_mf hStep
    rw [hDst]; dsimp only [bind, Except.bind]
    obtain ⟨⟨⟩, hSD1, hStep⟩ := ex_bind_mf hStep
    rw [hSD1]; dsimp only [bind, Except.bind]
    obtain ⟨⟨⟩, hSD2, hStep⟩ := ex_bind_mf hStep
    rw [hSD2]; dsimp only [bind, Except.bind]
    obtain ⟨src1Stage?, hSS1, hStep⟩ := ex_bind_mf hStep
    rw [hSS1]; dsimp only [bind, Except.bind]
    obtain ⟨src2Stage?, hSS2, hStep⟩ := ex_bind_mf hStep
    rw [hSS2]; dsimp only [bind, Except.bind]
    obtain ⟨dstStage?, hDS, hStep⟩ := ex_bind_mf hStep
    rw [hDS]; dsimp only [bind, Except.bind]
    obtain ⟨⟨⟩, hL2, hStep⟩ := ex_bind_mf hStep
    rw [hL2]; dsimp only [bind, Except.bind]
    have ⟨hc0, hh0, hw0⟩ := decodeDims_pos hDims
    have ⟨hc1, hh1, hw1⟩ := srcDims_cases hD1
    have ⟨hc2, hh2, hw2⟩ := srcDims_cases hD2
    have ⟨hsSrc1, hS1NoOut⟩ := decodeSrcMemPort_props hSrc1
    have ⟨hsSrc2, hS2NoOut⟩ := decodeSrcMemPort_props hSrc2
    have ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
    have ⟨hS1l2, _, hS1lt⟩ := decodeSrcStage_props hSS1
    have ⟨hS2l2, _, hS2lt⟩ := decodeSrcStage_props hSS2
    have ⟨hDSl2, _, hDSlt⟩ := decodeResStage_props hDS
    refine ⟨.twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? op, rfl,
      ⟨hc0, hh0, hw0, hc1, hh1, hw1, hc2, hh2, hw2, hsSrc1, hsSrc2, hsDst,
        hS1l2, hS2l2, hDSl2, hS1lt, hS2lt, hDSlt, hS1NoOut, hS2NoOut, hDstNoIn, hL2⟩, ?_⟩
    intro ops t mst hOps hProg
    subst hProg
    obtain ⟨buf1, hRd1, hStep⟩ := ex_bind_mf hStep
    obtain ⟨buf2, hRd2, hStep⟩ := ex_bind_mf hStep
    dsimp only at hStep
    have hAll : (!allCoords c h w (fun ch y x =>
        (buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none).isSome &&
        (buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).isSome)) = false := by
      by_cases hA : (!allCoords c h w (fun ch y x =>
          (buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none).isSome &&
          (buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).isSome)) = true
      · simp only [hA, ↓reduceIte] at hStep; cases hStep
      · cases hB : (!allCoords c h w (fun ch y x =>
          (buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none).isSome &&
          (buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).isSome))
        · rfl
        · exact absurd hB hA
    simp only [hAll, Bool.false_eq_true, ↓reduceIte] at hStep
    obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep
    cases hPure
    rw [allCoords_and] at hAll
    have hAllBoth : allCoords c h w (fun ch y x =>
          (buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none).isSome) = true ∧
        allCoords c h w (fun ch y x =>
          (buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).isSome) = true := by
      cases hA1 : allCoords c h w (fun ch y x =>
          (buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none).isSome) <;>
      cases hA2 : allCoords c h w (fun ch y x =>
          (buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).isSome) <;>
      simp_all
    have hA1False : (!allCoords c h w (fun ch y x =>
        (if ch < c ∧ y < h ∧ x < w then
          buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none
         else none).isSome)) = false := by
      have hEq : allCoords c h w (fun ch y x =>
          (if ch < c ∧ y < h ∧ x < w then
            buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none
           else none).isSome) = true := by
        rw [← hAllBoth.1]; apply allCoords_congr; intro ch hch y hy x hx; simp [hch, hy, hx]
      rw [hEq]; rfl
    have hRd2After : ({ mst.prog with l2 := poisonRanges mst.prog.l2 src1Stage?.toList }).readBuf src2.target =
        .ok (match src2.target with | .l2 => poisonRanges mst.prog.l2 src1Stage?.toList | _ => buf2) := by
      cases ht2 : src2.target with
      | l2 => rfl
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        simp only [ht2, ProgState.readBuf] at hRd2 ⊢; exact hRd2
    have hBuf2Eq : ∀ ch < c, ∀ y < h, ∀ x < w,
        (match src2.target with | .l2 => poisonRanges mst.prog.l2 src1Stage?.toList | _ => buf2).getD
          (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none =
        buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none := by
      intro ch hch y hy x hx
      cases ht2 : src2.target with
      | l2 =>
        rw [ht2] at hRd2; simp only [ProgState.readBuf, Except.ok.injEq] at hRd2; subst hRd2
        have hch2 := bcastIdx_lt hc0 hc2 hch
        have hy2 := bcastIdx_lt hh0 hh2 hy
        have hx2 := bcastIdx_lt hw0 hw2 hx
        have hev := mf_port_offset_even hsSrc2 (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x)
        have ⟨hlo, hhi⟩ := mf_port_offset_in_extent hsSrc2 hch2 hy2 hx2
        apply poisonRanges_getD_outside
        intro r hr
        cases hsr : src1Stage? with
        | none => rw [hsr] at hr; cases hr
        | some r0 =>
          rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
          have hd := checkIntraTaskL2_pairs hL2 (l1 := (l2AccessOfRegion src1 c1 h1 w1 false).toList)
            (l2 := { range := { lo := src2.port.base, hi := src2.port.base + src2.port.extent c2 h2 w2 }, isWrite := false } ::
                   ((src2Stage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
                    (l2AccessOfRegion dst c h w true).toList ++
                    (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList))
            (a := { range := r, isWrite := true })
            (b := { range := { lo := src2.port.base, hi := src2.port.base + src2.port.extent c2 h2 w2 }, isWrite := false })
            (by simp [twoSrcL2Accesses, hsr, l2AccessOfRegion, ht2, List.append_assoc])
            (List.mem_cons_self ..) (Or.inl rfl)
          dsimp only at hd hlo hhi
          unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
          omega
      | inputSurf _ _ | outputSurf _ _ | scratch _ => rfl
    have hA2False : (!allCoords c h w (fun ch y x =>
        (if ch < c ∧ y < h ∧ x < w then
          (match src2.target with | .l2 => poisonRanges mst.prog.l2 src1Stage?.toList | _ => buf2).getD
            (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none
         else none).isSome)) = false := by
      have hEq : allCoords c h w (fun ch y x =>
          (if ch < c ∧ y < h ∧ x < w then
            (match src2.target with | .l2 => poisonRanges mst.prog.l2 src1Stage?.toList | _ => buf2).getD
              (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none
           else none).isSome) = true := by
        rw [← hAllBoth.2]; apply allCoords_congr; intro ch hch y hy x hx
        simp [hch, hy, hx, hBuf2Eq ch hch y hy x hx]
      rw [hEq]; rfl
    simp only [evalMicroTrace, bind, Except.bind, machineMicroStep, MicroOp.task, hOps, hRd1,
      hA1False, hRd2After, hA2False, Bool.false_eq_true, ↓reduceIte, BEq.refl]
    have hOutValEq : ∀ ch < c, ∀ y < h, ∀ x < w,
        (if ch < c ∧ y < h ∧ x < w then
          (if ch < c ∧ y < h ∧ x < w then
            buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none
           else none).bind fun a =>
          (if ch < c ∧ y < h ∧ x < w then
            (match src2.target with | .l2 => poisonRanges mst.prog.l2 src1Stage?.toList | _ => buf2).getD
              (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none
           else none).map fun b => peF16Binary op a b
         else none) =
        (buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none).bind fun a =>
          (buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).map fun b =>
            peF16Binary op a b := by
      intro ch hch y hy x hx
      simp [hch, hy, hx, hBuf2Eq ch hch y hy x hx]
    cases hDt : dst.target with
    | l2 =>
      have hDSnone : dstStage? = none := hDSl2 hDt
      rw [hDt] at hWr
      simp only [ProgState.writeBuf, Except.ok.injEq] at hWr
      subst hWr
      refine ⟨_, rfl, ?_⟩
      simp only [hDSnone, Option.toList_none, List.append_nil]
      congr 1
      rw [writeRegion_val_congr _ _ _ _ _ _ hOutValEq, ← poisonRanges_append,
        ← writeRegion_poisonRanges_comm (src1Stage?.toList ++ src2Stage?.toList) mst.prog.l2 hsDst hc0 hh0 hw0]
      intro r hr
      rw [List.mem_append] at hr
      rcases hr with hr1 | hr2
      · cases hsr : src1Stage? with
        | none => rw [hsr] at hr1; cases hr1
        | some r0 =>
          rw [hsr] at hr1; simp only [Option.toList_some, List.mem_singleton] at hr1; subst hr1
          have hd := checkIntraTaskL2_pairs hL2 (l1 := (l2AccessOfRegion src1 c1 h1 w1 false).toList)
            (l2 := (l2AccessOfRegion src2 c2 h2 w2 false).toList ++
                   (src2Stage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
                   ({ range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent c h w }, isWrite := true } ::
                    (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList))
            (a := { range := r, isWrite := true })
            (b := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent c h w }, isWrite := true })
            (by simp [twoSrcL2Accesses, hsr, l2AccessOfRegion, hDt, List.append_assoc])
            (by simp) (Or.inl rfl)
          unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
          exact hd
      · cases hsr : src2Stage? with
        | none => rw [hsr] at hr2; cases hr2
        | some r0 =>
          rw [hsr] at hr2; simp only [Option.toList_some, List.mem_singleton] at hr2; subst hr2
          have hd := checkIntraTaskL2_pairs hL2
            (l1 := (l2AccessOfRegion src1 c1 h1 w1 false).toList ++
                   (src1Stage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
                   (l2AccessOfRegion src2 c2 h2 w2 false).toList)
            (l2 := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent c h w }, isWrite := true } ::
                   (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
            (a := { range := r, isWrite := true })
            (b := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent c h w }, isWrite := true })
            (by simp [twoSrcL2Accesses, hsr, l2AccessOfRegion, hDt, List.append_assoc])
            (List.mem_cons_self ..) (Or.inl rfl)
          unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
          exact hd
    | inputSurf a sp | outputSurf a sp | scratch sp =>
      have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
      let vOut : Nat → Nat → Nat → Option UInt16 := fun ch y x =>
        if ch < c ∧ y < h ∧ x < w then
          (if ch < c ∧ y < h ∧ x < w then
            buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none
           else none).bind fun a =>
          (if ch < c ∧ y < h ∧ x < w then
            (match src2.target with | .l2 => poisonRanges mst.prog.l2 src1Stage?.toList | _ => buf2).getD
              (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none
           else none).map fun b => peF16Binary op a b
         else none
      have hValWr : mst.prog.writeBuf dst.target dst.port c h w vOut = .ok st1 := by
        rw [writeBuf_val_congr mst.prog dst.target dst.port c h w hOutValEq, hWr]
      have hW2 := writeBuf_with_l2 mst.prog
        (poisonRanges (poisonRanges (poisonRanges mst.prog.l2 src1Stage?.toList) src2Stage?.toList) dstStage?.toList)
        hNeL2 dst.port c h w vOut
      rw [hValWr] at hW2
      simp only [Except.map] at hW2
      rw [hDt] at hW2
      simp only [BEq.refl, ↓reduceIte, vOut] at hW2 ⊢
      rw [hW2]
      refine ⟨_, rfl, ?_⟩
      have hl2Eq := writeBuf_nonL2_l2 hNeL2 hWr
      rw [← poisonRanges_append, ← poisonRanges_append, ← hl2Eq]
      simp only [List.append_assoc]

private theorem stepNeConv_eq_decode_and_micro
    {hwx : ByteArray} {info : HwxInfo} {totalTasks taskId : Nat}
    {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepNeConv hwx info totalTasks taskId ws st = .ok st') :
    ∃ op, decodeNeConvOp hwx info totalTasks taskId ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepNeConv at hStep
  unfold decodeNeConvOp
  cases hkn : ws.find? (fun w => !neConvRegs.contains w.byteAddr) with
  | some w =>
    simp only [hkn, unsupported] at hStep
    obtain ⟨_, hErr, _⟩ := ex_bind_mf hStep
    cases hErr
  | none =>
    simp only [hkn] at hStep ⊢
    obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, hDims, hStep⟩ := ex_bind_mf hStep
    rw [hDims]; dsimp only [bind, Except.bind]
    obtain ⟨⟨kh, kw, sy, sx, pt, pl⟩, hCfg, hStep⟩ := ex_bind_mf hStep
    rw [hCfg]; dsimp only [bind, Except.bind]
    obtain ⟨th, hTh, hStep⟩ := ex_bind_mf hStep
    rw [hTh]; dsimp only [bind, Except.bind]
    have hStepS2 : (match ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
        | some s2 => if (s2.value != src2CfgValue) = true then unsupported "enabled second source port" else pure ()
        | none => pure ()) = .ok () ∧
        (do
          let neCom ← reg ws regNeCommon "neCommon"
          if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
             (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
            unsupported "NE conv neCommon kind != 0 or wide3x3 != 0"
          let f := (← decodeFieldChecked neCommonLayout neCom "F").toNat
          let neTile ← reg ws regNeTile "neTile"
          let ocg := (← decodeFieldChecked neTileLayout neTile "ocg").toNat
          let fat := (← decodeFieldChecked neTileLayout neTile "fat").toNat
          let wu := (← decodeFieldChecked neTileLayout neTile "WU").toNat
          let isDw ← match ws.find? (fun w : DecodedWrite => w.byteAddr == regDwGroups) with
            | none => pure false
            | some wDw =>
              if (← decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn") != 1 then
                unsupported "NE conv dwGroups perGroupIn != 1"
              if cin != cout || cin <= 1 then
                .error s!"NE conv dwGroups requires Cin == Cout > 1 (got {cin}, {cout})"
              if ocg != 0 then
                .error s!"NE conv depthwise requires ocg = 0 (got {ocg})"
              if kh == 1 && kw == 1 && sx == 1 && sy == 1 then
                .error "NE conv dwGroups forbidden on 1x1 stride-(1,1)"
              pure true
          let kern ← decodeNeConvKernel hwx info ws taskId (taskId + 1 == totalTasks)
            cin cout kh kw sy sx isDw f ocg fat wu
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            cin hin win "source port"
          let dst ← decodeResMemPort info ws cout hout wout "result port"
          checkSrcDstDisjoint src cin hin win dst cout hout wout "NE conv task"
          let srcStage? ← decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th "source port"
          let effOcg := if isDw then 0 else ocg
          let dstStage? ← decodeNeConvResStage ws dst f effOcg fat th "result port"
          checkIntraTaskL2 (neConvL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
          let srcBuf ← st.readBuf src.target
          let readOpt (ch y x : Nat) : Option UInt16 := srcBuf.getD (src.port.offset ch y x / 2) none
          if !allCoords cin hin win (fun ch y x => (readOpt ch y x).isSome) then
            .error "input element read by the task holds no value"
          let cinW := if isDw then 1 else cin
          let taps := kh * kw
          let readIn (ch y x : Nat) : UInt16 := (readOpt ch y x).getD 0x0000
          let weightAt (oc ci tp : Nat) : UInt16 := kern.weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
          let biasAt (oc : Nat) : UInt16 := kern.bias.getD oc 0x0000
          let st' ← st.writeBuf dst.target dst.port cout hout wout fun oc oy ox =>
            some (neConvPostOp kern.relu kern.pwl?
              (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw readIn weightAt biasAt oc oy ox))
          pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }) = .ok st' := by
      cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
      | none => simp only [hs2] at hStep ⊢; exact ⟨rfl, hStep⟩
      | some s2 =>
        simp only [hs2] at hStep ⊢
        have ⟨hne, hStep'⟩ := ex_ite_err hStep
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        exact ⟨rfl, hStep'⟩
    obtain ⟨hS2Ok, hStep⟩ := hStepS2
    have hS2Rw : (match ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
        | some s2 => if (s2.value != src2CfgValue) = true then unsupported "enabled second source port" else pure ()
        | none => pure ()) = .ok () := hS2Ok
    -- Peel neCommon through checkIntraTaskL2
    obtain ⟨neCom, hNeCom, hStep⟩ := ex_bind_mf hStep
    obtain ⟨kind, hKind, hStep⟩ := ex_bind_mf hStep
    obtain ⟨wide, hWide, hStep⟩ := ex_bind_mf hStep
    have ⟨hKW, hStep⟩ := ex_ite_err hStep
    obtain ⟨fU, hF, hStep⟩ := ex_bind_mf hStep
    obtain ⟨neTile, hNT, hStep⟩ := ex_bind_mf hStep
    obtain ⟨ocgU, hOcg, hStep⟩ := ex_bind_mf hStep
    obtain ⟨fatU, hFat, hStep⟩ := ex_bind_mf hStep
    obtain ⟨wuU, hWu, hStep⟩ := ex_bind_mf hStep
    have hDwMatch : ∃ (isDw : Bool),
        ((ws.find? (fun w : DecodedWrite => w.byteAddr == regDwGroups) = none ∧ isDw = false) ∨
         (∃ wDw pgi,
           ws.find? (fun w : DecodedWrite => w.byteAddr == regDwGroups) = some wDw ∧
           decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn" = .ok pgi ∧
           (pgi != 1) = false ∧
           (cin != cout || cin <= 1) = false ∧
           (ocgU.toNat != 0) = false ∧
           (kh == 1 && kw == 1 && sx == 1 && sy == 1) = false ∧
           isDw = true)) ∧
        (isDw = true → cin = cout) ∧
        (do
          let kern ← decodeNeConvKernel hwx info ws taskId (taskId + 1 == totalTasks)
            cin cout kh kw sy sx isDw fU.toNat ocgU.toNat fatU.toNat wuU.toNat
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            cin hin win "source port"
          let dst ← decodeResMemPort info ws cout hout wout "result port"
          checkSrcDstDisjoint src cin hin win dst cout hout wout "NE conv task"
          let srcStage? ← decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th "source port"
          let effOcg := if isDw then 0 else ocgU.toNat
          let dstStage? ← decodeNeConvResStage ws dst fU.toNat effOcg fatU.toNat th "result port"
          checkIntraTaskL2 (neConvL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
          let srcBuf ← st.readBuf src.target
          let readOpt (ch y x : Nat) : Option UInt16 := srcBuf.getD (src.port.offset ch y x / 2) none
          if !allCoords cin hin win (fun ch y x => (readOpt ch y x).isSome) then
            .error "input element read by the task holds no value"
          let cinW := if isDw then 1 else cin
          let taps := kh * kw
          let readIn (ch y x : Nat) : UInt16 := (readOpt ch y x).getD 0x0000
          let weightAt (oc ci tp : Nat) : UInt16 := kern.weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
          let biasAt (oc : Nat) : UInt16 := kern.bias.getD oc 0x0000
          let st' ← st.writeBuf dst.target dst.port cout hout wout fun oc oy ox =>
            some (neConvPostOp kern.relu kern.pwl?
              (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw readIn weightAt biasAt oc oy ox))
          pure { st' with l2 := poisonRanges st'.l2 (srcStage?.toList ++ dstStage?.toList) }) = .ok st' := by
      cases hwdw : ws.find? (fun w : DecodedWrite => w.byteAddr == regDwGroups) with
      | none =>
        simp only [hwdw] at hStep
        exact ⟨false, Or.inl ⟨rfl, rfl⟩, (fun h => by cases h), hStep⟩
      | some wDw =>
        simp only [hwdw] at hStep
        obtain ⟨pgi, hPgi, hStep⟩ := ex_bind_mf hStep
        have ⟨hPgi1, hStep⟩ := ex_ite_err hStep
        have ⟨hCC, hStep⟩ := ex_ite_err hStep
        have ⟨hOcg0, hStep⟩ := ex_ite_err hStep
        have ⟨h1x1, hStep⟩ := ex_ite_err hStep
        refine ⟨true, Or.inr ⟨wDw, pgi, rfl, hPgi, hPgi1, hCC, hOcg0, h1x1, rfl⟩, ?_, hStep⟩
        intro _
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hCC
        exact hCC.1
    obtain ⟨isDw, hDw, hDwEq, hStep⟩ := hDwMatch
    obtain ⟨kern, hKern, hStep⟩ := ex_bind_mf hStep
    obtain ⟨src, hSrc, hStep⟩ := ex_bind_mf hStep
    obtain ⟨dst, hDst, hStep⟩ := ex_bind_mf hStep
    obtain ⟨⟨⟩, hSD, hStep⟩ := ex_bind_mf hStep
    obtain ⟨srcStage?, hSS, hStep⟩ := ex_bind_mf hStep
    obtain ⟨dstStage?, hDS, hStep⟩ := ex_bind_mf hStep
    obtain ⟨⟨⟩, hL2, hStep⟩ := ex_bind_mf hStep
    have hDecOk : (do
          if let some s2 := ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) then
            if s2.value != src2CfgValue then unsupported "enabled second source port"
          let neCom ← reg ws regNeCommon "neCommon"
          if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
             (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
            unsupported "NE conv neCommon kind != 0 or wide3x3 != 0"
          let f := (← decodeFieldChecked neCommonLayout neCom "F").toNat
          let neTile ← reg ws regNeTile "neTile"
          let ocg := (← decodeFieldChecked neTileLayout neTile "ocg").toNat
          let fat := (← decodeFieldChecked neTileLayout neTile "fat").toNat
          let wu := (← decodeFieldChecked neTileLayout neTile "WU").toNat
          let isDw ← match ws.find? (fun w : DecodedWrite => w.byteAddr == regDwGroups) with
            | none => pure false
            | some wDw =>
              if (← decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn") != 1 then
                unsupported "NE conv dwGroups perGroupIn != 1"
              if cin != cout || cin <= 1 then
                .error s!"NE conv dwGroups requires Cin == Cout > 1 (got {cin}, {cout})"
              if ocg != 0 then
                .error s!"NE conv depthwise requires ocg = 0 (got {ocg})"
              if kh == 1 && kw == 1 && sx == 1 && sy == 1 then
                .error "NE conv dwGroups forbidden on 1x1 stride-(1,1)"
              pure true
          let kern ← decodeNeConvKernel hwx info ws taskId (taskId + 1 == totalTasks)
            cin cout kh kw sy sx isDw f ocg fat wu
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            cin hin win "source port"
          let dst ← decodeResMemPort info ws cout hout wout "result port"
          checkSrcDstDisjoint src cin hin win dst cout hout wout "NE conv task"
          let srcStage? ← decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th "source port"
          let effOcg := if isDw then 0 else ocg
          let dstStage? ← decodeNeConvResStage ws dst f effOcg fat th "result port"
          checkIntraTaskL2 (neConvL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
          pure (DecodedTaskOp.neConv cin hin win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage?)) =
        .ok (.neConv cin hin win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage?) := by
      have hRest : (do
          let neCom ← reg ws regNeCommon "neCommon"
          if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
             (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
            unsupported "NE conv neCommon kind != 0 or wide3x3 != 0"
          let f := (← decodeFieldChecked neCommonLayout neCom "F").toNat
          let neTile ← reg ws regNeTile "neTile"
          let ocg := (← decodeFieldChecked neTileLayout neTile "ocg").toNat
          let fat := (← decodeFieldChecked neTileLayout neTile "fat").toNat
          let wu := (← decodeFieldChecked neTileLayout neTile "WU").toNat
          let isDw ← match ws.find? (fun w : DecodedWrite => w.byteAddr == regDwGroups) with
            | none => pure false
            | some wDw =>
              if (← decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn") != 1 then
                unsupported "NE conv dwGroups perGroupIn != 1"
              if cin != cout || cin <= 1 then
                .error s!"NE conv dwGroups requires Cin == Cout > 1 (got {cin}, {cout})"
              if ocg != 0 then
                .error s!"NE conv depthwise requires ocg = 0 (got {ocg})"
              if kh == 1 && kw == 1 && sx == 1 && sy == 1 then
                .error "NE conv dwGroups forbidden on 1x1 stride-(1,1)"
              pure true
          let kern ← decodeNeConvKernel hwx info ws taskId (taskId + 1 == totalTasks)
            cin cout kh kw sy sx isDw f ocg fat wu
          let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
            regSrc1Base regSrc1ChanStride regSrc1RowStride
            regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
            cin hin win "source port"
          let dst ← decodeResMemPort info ws cout hout wout "result port"
          checkSrcDstDisjoint src cin hin win dst cout hout wout "NE conv task"
          let srcStage? ← decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th "source port"
          let effOcg := if isDw then 0 else ocg
          let dstStage? ← decodeNeConvResStage ws dst f effOcg fat th "result port"
          checkIntraTaskL2 (neConvL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
          pure (DecodedTaskOp.neConv cin hin win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage?)) =
        .ok (.neConv cin hin win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage?) := by
        rw [hNeCom]; dsimp only [bind, Except.bind]
        rw [hKind]; dsimp only [bind, Except.bind]
        rw [hWide]; dsimp only [bind, Except.bind]
        simp only [hKW, Bool.false_eq_true, ↓reduceIte]
        rw [hF]; dsimp only [bind, Except.bind]
        rw [hNT]; dsimp only [bind, Except.bind]
        rw [hOcg]; dsimp only [bind, Except.bind]
        rw [hFat]; dsimp only [bind, Except.bind]
        rw [hWu]; dsimp only [bind, Except.bind]
        rcases hDw with ⟨hwdw, rfl⟩ | ⟨wDw, pgi, hwdw, hPgi, hPgi1, hCC, hOcg0, h1x1, rfl⟩
        · simp only [hwdw]
          dsimp only [pure, Except.pure, bind, Except.bind]
          rw [hKern]; dsimp only [bind, Except.bind]
          rw [hSrc]; dsimp only [bind, Except.bind]
          rw [hDst]; dsimp only [bind, Except.bind]
          rw [hSD]; dsimp only [bind, Except.bind]
          rw [hSS]; dsimp only [bind, Except.bind]
          rw [hDS]; dsimp only [bind, Except.bind]
          rw [hL2]
        · simp only [hwdw]
          rw [hPgi]; dsimp only [bind, Except.bind]
          simp only [hPgi1, hCC, hOcg0, h1x1, Bool.false_eq_true, ↓reduceIte]
          dsimp only [pure, Except.pure, bind, Except.bind]
          rw [hKern]; dsimp only [bind, Except.bind]
          rw [hSrc]; dsimp only [bind, Except.bind]
          rw [hDst]; dsimp only [bind, Except.bind]
          rw [hSD]; dsimp only [bind, Except.bind]
          rw [hSS]; dsimp only [bind, Except.bind]
          rw [hDS]; dsimp only [bind, Except.bind]
          rw [hL2]
      cases hs2 : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
      | none => exact hRest
      | some s2 =>
        rw [hs2] at hS2Rw
        have hne : (s2.value != src2CfgValue) = false := by
          cases hb : (s2.value != src2CfgValue) with
          | false => rfl
          | true => simp [hb, unsupported] at hS2Rw
        simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hRest
    have ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0⟩ := decodeNeConvDims_pos hDims
    have ⟨hsSrc, hSrcNoOut⟩ := decodeSrcMemPort_props hSrc
    have ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
    have ⟨hSSl2, hSSlt⟩ := decodeNeConvSrcStage_props hSS
    have ⟨hDSl2, hDSlt⟩ := decodeNeConvResStage_props hDS
    refine ⟨.neConv cin hin win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage?,
      hDecOk,
      ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, hDwEq, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt,
        hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
    intro ops t mst hOps hProg
    subst hProg
    obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
    have ⟨hAll, hStep⟩ := ex_ite_err hStep
    obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep
    cases hPure
    have hAllEq : allCoords cin hin win (fun ch y x =>
        (if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome) =
        allCoords cin hin win (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) := by
      apply allCoords_congr; intro ch hch y hy x hx; simp [hch, hy, hx]
    have hAllFalse : (!allCoords cin hin win (fun ch y x =>
        (if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none).isSome)) = false := by
      rw [hAllEq]; exact hAll
    simp only [evalMicroTrace, bind, Except.bind, machineMicroStep, MicroOp.task, hOps, hRd,
      hAllFalse, Bool.false_eq_true, ↓reduceIte, BEq.refl]
    have hOutValEq : ∀ oc < cout, ∀ oy < hout, ∀ ox < wout,
        (if oc < cout ∧ oy < hout ∧ ox < wout then
          some (neConvPostOp kern.relu kern.pwl?
            (evalNeConvPixel hin win (if isDw then 1 else cin) kh kw sy sx pt pl isDw
              (fun ch y x => (if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none).getD 0x0000)
              (fun oc ci tp => kern.weights.getD ((oc * (if isDw then 1 else cin) + ci) * (kh * kw) + tp) 0x0000)
              (fun oc => kern.bias.getD oc 0x0000) oc oy ox))
         else none) =
        some (neConvPostOp kern.relu kern.pwl?
          (evalNeConvPixel hin win (if isDw then 1 else cin) kh kw sy sx pt pl isDw
            (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).getD 0x0000)
            (fun oc ci tp => kern.weights.getD ((oc * (if isDw then 1 else cin) + ci) * (kh * kw) + tp) 0x0000)
            (fun oc => kern.bias.getD oc 0x0000) oc oy ox)) := by
      intro oc hoc oy hoy ox hox
      simp only [hoc, hoy, hox, and_self, ↓reduceIte]
      congr 2
      apply evalNeConvPixel_read_congr (cin := cin)
      · intro his; rw [hDwEq his]; exact hoc
      · intro his; simp [his]
      · intro ch hch y hy x hx; simp [hch, hy, hx]
    cases hDt : dst.target with
    | l2 =>
      have hDSnone : dstStage? = none := hDSl2 hDt
      rw [hDt] at hWr
      simp only [ProgState.writeBuf, Except.ok.injEq] at hWr
      subst hWr
      refine ⟨_, rfl, ?_⟩
      simp only [hDSnone, Option.toList_none, List.append_nil]
      congr 1
      rw [writeRegion_val_congr _ _ _ _ _ _ hOutValEq,
        ← writeRegion_poisonRanges_comm srcStage?.toList mst.prog.l2 hsDst hcout0 hhout0 hwout0]
      intro r hr
      cases hsr : srcStage? with
      | none => rw [hsr] at hr; cases hr
      | some r0 =>
        rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
        have hd := checkIntraTaskL2_pairs hL2 (l1 := (l2AccessOfRegion src cin hin win false).toList)
          (l2 := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent cout hout wout }, isWrite := true } ::
                 (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
          (a := { range := r, isWrite := true })
          (b := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent cout hout wout }, isWrite := true })
          (by simp [neConvL2Accesses, hsr, l2AccessOfRegion, hDt, List.append_assoc])
          (List.mem_cons_self ..) (Or.inl rfl)
        unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
        exact hd
    | inputSurf a sp | outputSurf a sp | scratch sp =>
      have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
      let vOut : Nat → Nat → Nat → Option UInt16 := fun oc oy ox =>
        if oc < cout ∧ oy < hout ∧ ox < wout then
          some (neConvPostOp kern.relu kern.pwl?
            (evalNeConvPixel hin win (if isDw then 1 else cin) kh kw sy sx pt pl isDw
              (fun ch y x => (if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none).getD 0x0000)
              (fun oc ci tp => kern.weights.getD ((oc * (if isDw then 1 else cin) + ci) * (kh * kw) + tp) 0x0000)
              (fun oc => kern.bias.getD oc 0x0000) oc oy ox))
        else none
      have hValWr : mst.prog.writeBuf dst.target dst.port cout hout wout vOut = .ok st1 := by
        rw [writeBuf_val_congr mst.prog dst.target dst.port cout hout wout hOutValEq, hWr]
      have hW2 := writeBuf_with_l2 mst.prog
        (poisonRanges (poisonRanges mst.prog.l2 srcStage?.toList) dstStage?.toList)
        hNeL2 dst.port cout hout wout vOut
      rw [hValWr] at hW2
      simp only [Except.map] at hW2
      rw [hDt] at hW2
      simp only [BEq.refl, ↓reduceIte, vOut] at hW2 ⊢
      rw [hW2]
      refine ⟨_, rfl, ?_⟩
      have hl2Eq := writeBuf_nonL2_l2 hNeL2 hWr
      rw [← poisonRanges_append, ← hl2Eq]

private theorem stepTask_eq_decode_and_micro
    {hwx : ByteArray} {info : HwxInfo} {totalTasks taskId : Nat}
    {task : DecodedTask} {st st' : ProgState}
    (hStep : stepTask hwx info totalTasks taskId task st = .ok st') :
    ∃ op, decodeTaskOp hwx info totalTasks taskId task = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepTask at hStep
  unfold decodeTaskOp
  have ⟨hNodup, hStep⟩ := ex_ite_err hStep
  simp only [hNodup, Bool.false_eq_true, ↓reduceIte]
  have hNeActHelper : ∀ (hS : (do
      if (← decodeFieldChecked dwGroupsLayout (← reg task.writes regDwGroups "dwGroups") "perGroupIn") != 1 then
        unsupported "NE activation dwGroups perGroupIn != 1"
      let neCom ← reg task.writes regNeCommon "neCommon"
      if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
         (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
        unsupported "NE activation neCommon kind != 0 or wide3x3 != 0"
      if (← decodeFieldChecked neTileLayout (← reg task.writes regNeTile "neTile") "ocg") != 0 then
        unsupported "NE activation neTile ocg != 0"
      let neOp ← reg task.writes regNeOp "neOp"
      if (← decodeFieldChecked neActOpLayout neOp "noShift") != 1 then
        unsupported "NE activation with input shift enabled"
      let relu ← decodeFieldChecked neActOpLayout neOp "relu"
      let lut ← decodeFieldChecked neActOpLayout neOp "lut"
      if relu == 1 && lut == 1 then
        unsupported "NE activation with both relu and lut enabled"
      if (← decodeFieldChecked neScaleLayout (← reg task.writes regNeScale "neScale") "val") != fp16OneBits then
        unsupported "NE activation pre-LUT scale != 1.0"
      if lut == 0 && relu == 0 then
        stepOneSrc info task.writes neActRegs true neNorm st
      else if lut == 0 && relu == 1 then
        stepOneSrc info task.writes neActRegs true neRelu st
      else if lut == 1 && relu == 0 then
        let pwl ← decodeLutTableAt hwx info task.writes taskId (taskId + 1 == totalTasks)
        stepOneSrc info task.writes neActLutRegs true pwl.eval st
      else
        unsupported "NE activation neOp mode") = .ok st'),
      ∃ op, (do
        if (← decodeFieldChecked dwGroupsLayout (← reg task.writes regDwGroups "dwGroups") "perGroupIn") != 1 then
          unsupported "NE activation dwGroups perGroupIn != 1"
        let neCom ← reg task.writes regNeCommon "neCommon"
        if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
           (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
          unsupported "NE activation neCommon kind != 0 or wide3x3 != 0"
        if (← decodeFieldChecked neTileLayout (← reg task.writes regNeTile "neTile") "ocg") != 0 then
          unsupported "NE activation neTile ocg != 0"
        let neOp ← reg task.writes regNeOp "neOp"
        if (← decodeFieldChecked neActOpLayout neOp "noShift") != 1 then
          unsupported "NE activation with input shift enabled"
        let relu ← decodeFieldChecked neActOpLayout neOp "relu"
        let lut ← decodeFieldChecked neActOpLayout neOp "lut"
        if relu == 1 && lut == 1 then
          unsupported "NE activation with both relu and lut enabled"
        if (← decodeFieldChecked neScaleLayout (← reg task.writes regNeScale "neScale") "val") != fp16OneBits then
          unsupported "NE activation pre-LUT scale != 1.0"
        if lut == 0 && relu == 0 then
          decodeOneSrcOp info task.writes neActRegs true neNorm
        else if lut == 0 && relu == 1 then
          decodeOneSrcOp info task.writes neActRegs true neRelu
        else if lut == 1 && relu == 0 then
          let pwl ← decodeLutTableAt hwx info task.writes taskId (taskId + 1 == totalTasks)
          decodeOneSrcOp info task.writes neActLutRegs true pwl.eval
        else
          unsupported "NE activation neOp mode") = .ok op ∧ DecodedTaskOpWf op ∧
        ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
          ops[t]? = some op → mst.prog = st →
          ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
            mst'.prog = st' := by
    intro hS
    obtain ⟨wDw, hDw, hS⟩ := ex_bind_mf hS
    obtain ⟨pgi, hPgi, hS⟩ := ex_bind_mf hS
    have ⟨h1, hS⟩ := ex_ite_err hS
    obtain ⟨neCom, hNC, hS⟩ := ex_bind_mf hS
    obtain ⟨kind, hKind, hS⟩ := ex_bind_mf hS
    obtain ⟨wide, hWide, hS⟩ := ex_bind_mf hS
    have ⟨hKW, hS⟩ := ex_ite_err hS
    obtain ⟨wNT, hNT, hS⟩ := ex_bind_mf hS
    obtain ⟨ocg, hOcg, hS⟩ := ex_bind_mf hS
    have ⟨h2, hS⟩ := ex_ite_err hS
    obtain ⟨neOp, hNO, hS⟩ := ex_bind_mf hS
    obtain ⟨ns, hNs, hS⟩ := ex_bind_mf hS
    have ⟨h3, hS⟩ := ex_ite_err hS
    obtain ⟨relu, hRelu, hS⟩ := ex_bind_mf hS
    obtain ⟨lut, hLut, hS⟩ := ex_bind_mf hS
    have ⟨h4, hS⟩ := ex_ite_err hS
    obtain ⟨wSc, hSc, hS⟩ := ex_bind_mf hS
    obtain ⟨scv, hScv, hS⟩ := ex_bind_mf hS
    have ⟨h5, hS⟩ := ex_ite_err hS
    rw [hDw]; dsimp only [bind, Except.bind]; rw [hPgi]; dsimp only [bind, Except.bind]
    simp only [h1, Bool.false_eq_true, ↓reduceIte]
    rw [hNC]; dsimp only [bind, Except.bind]; rw [hKind]; dsimp only [bind, Except.bind]
    rw [hWide]; dsimp only [bind, Except.bind]
    simp only [hKW, Bool.false_eq_true, ↓reduceIte]
    rw [hNT]; dsimp only [bind, Except.bind]; rw [hOcg]; dsimp only [bind, Except.bind]
    simp only [h2, Bool.false_eq_true, ↓reduceIte]
    rw [hNO]; dsimp only [bind, Except.bind]; rw [hNs]; dsimp only [bind, Except.bind]
    simp only [h3, Bool.false_eq_true, ↓reduceIte]
    rw [hRelu]; dsimp only [bind, Except.bind]; rw [hLut]; dsimp only [bind, Except.bind]
    simp only [h4, Bool.false_eq_true, ↓reduceIte]
    rw [hSc]; dsimp only [bind, Except.bind]; rw [hScv]; dsimp only [bind, Except.bind]
    simp only [h5, Bool.false_eq_true, ↓reduceIte]
    split at hS
    · rename_i h6; simp only [h6, ↓reduceIte]; exact stepOneSrc_eq_decode_and_micro hS
    · rename_i h6; simp only [h6]
      split at hS
      · rename_i h7; simp only [h7, ↓reduceIte]; exact stepOneSrc_eq_decode_and_micro hS
      · rename_i h7; simp only [h7]
        split at hS
        · rename_i h8; simp only [h8, ↓reduceIte]
          obtain ⟨pwl, hPwl, hS⟩ := ex_bind_mf hS
          rw [hPwl]; dsimp only [bind, Except.bind]
          exact stepOneSrc_eq_decode_and_micro hS
        · cases hS
  cases hCl : classifyTask task <;> rw [hCl] at hStep <;> dsimp only at hStep ⊢
  · exact stepNeConv_eq_decode_and_micro hStep
  · exact hNeActHelper hStep
  · exact hNeActHelper hStep
  · cases hStep
  · obtain ⟨wPc, hPc, hStep⟩ := ex_bind_mf hStep
    obtain ⟨mode, hMode, hStep⟩ := ex_bind_mf hStep
    rw [hPc]; dsimp only [bind, Except.bind]; rw [hMode]; dsimp only [bind, Except.bind]
    split at hStep
    · rename_i h2; simp only [h2, ↓reduceIte]; exact stepTwoSrc_eq_decode_and_micro hStep
    · rename_i h2; simp only [h2]
      split at hStep
      · cases hStep
      · rename_i h1; simp only [h1]
        cases hpo : task.writes.find? (·.byteAddr == regPeOp) with
        | none =>
          simp only [hpo] at hStep ⊢
          obtain ⟨inS, hInS, hStep⟩ := ex_bind_mf hStep
          obtain ⟨bi, hBi, hStep⟩ := ex_bind_mf hStep
          obtain ⟨sc, hSc, hStep⟩ := ex_bind_mf hStep
          have ⟨hC, hStep⟩ := ex_ite_err hStep
          rw [hInS]; dsimp only [bind, Except.bind]
          rw [hBi]; dsimp only [bind, Except.bind]
          rw [hSc]; dsimp only [bind, Except.bind]
          simp only [hC, Bool.false_eq_true, ↓reduceIte]
          exact stepOneSrc_eq_decode_and_micro hStep
        | some w =>
          simp only [hpo] at hStep ⊢
          split at hStep
          · rename_i ha; simp only [ha, ↓reduceIte]; exact stepOneSrc_eq_decode_and_micro hStep
          · rename_i ha; simp only [ha]
            split at hStep
            · rename_i hsq; simp only [hsq, ↓reduceIte]; exact stepOneSrc_eq_decode_and_micro hStep
            · cases hStep
  · cases hStep
  · cases hStep
  · cases hStep
  · cases hStep
  · cases hStep

private theorem evalMicroTrace_append_mf {σ : Type} (sem : MicroOp → σ → Except String σ)
    (tr1 tr2 : List MicroOp) (s : σ) :
    evalMicroTrace sem (tr1 ++ tr2) s = (evalMicroTrace sem tr1 s >>= evalMicroTrace sem tr2) := by
  induction tr1 generalizing s with
  | nil => simp [evalMicroTrace, bind, Except.bind]
  | cons m ms ih =>
    simp only [List.cons_append, evalMicroTrace]
    cases sem m s with
    | error e => rfl
    | ok s' => exact ih s'

private theorem runTasksFrom_to_decode_and_micro
    (hwx : ByteArray) (info : HwxInfo) (totalTasks : Nat) :
    ∀ (taskId : Nat) (ts : List DecodedTask) (st stFinal : ProgState),
      runTasksFrom hwx info totalTasks taskId ts st = .ok stFinal →
      ∃ (opList : List DecodedTaskOp) (hLen : opList.length = ts.length),
        decodeProgramOpsFrom hwx info totalTasks taskId ts = .ok opList ∧
        (∀ k (hk : k < ts.length),
          decodeTaskOp hwx info totalTasks (taskId + k) ts[k] = .ok (opList[k]'(hLen ▸ hk)) ∧
          DecodedTaskOpWf (opList[k]'(hLen ▸ hk))) ∧
        (∀ (ops : Array DecodedTaskOp) (mst : MicroProgState),
          (∀ k (hk : k < ts.length), ops[taskId + k]? = some (opList[k]'(hLen ▸ hk))) →
          mst.prog = st →
          ∃ mst',
            evalMicroTrace (machineMicroStep ops)
              ((List.range ts.length).flatMap fun k => [.s1 (taskId + k), .s2 (taskId + k), .c (taskId + k), .r (taskId + k)])
              mst = .ok mst' ∧
            mst'.prog = stFinal) := by
  intro taskId ts
  induction ts generalizing taskId with
  | nil =>
    intro st stFinal hRun
    simp only [runTasksFrom, Except.ok.injEq] at hRun
    subst hRun
    exact ⟨[], rfl, rfl, (fun _ hk => by cases hk), (fun _ mst _ hProg => ⟨mst, rfl, hProg⟩)⟩
  | cons t rest ih =>
    intro st stFinal hRun
    unfold runTasksFrom at hRun
    obtain ⟨st1, hStep, hRest⟩ := ex_bind_mf hRun
    obtain ⟨op, hDecOp, hWf, hMicro1⟩ := stepTask_eq_decode_and_micro hStep
    obtain ⟨opRest, hLenRest, hDecRest, hEachRest, hMicroRest⟩ := ih (taskId + 1) st1 stFinal hRest
    refine ⟨op :: opRest, by simp [hLenRest], ?_, ?_, ?_⟩
    · unfold decodeProgramOpsFrom
      rw [hDecOp]; dsimp only [bind, Except.bind]
      rw [hDecRest]; rfl
    · intro k hk
      cases k with
      | zero =>
        simp only [Nat.add_zero, List.getElem_cons_zero]
        exact ⟨hDecOp, hWf⟩
      | succ k' =>
        simp only [List.getElem_cons_succ]
        have hk' : k' < rest.length := by simpa using hk
        have hEqIdx : taskId + (k' + 1) = (taskId + 1) + k' := by omega
        rw [hEqIdx]
        exact hEachRest k' hk'
    · intro ops mst hOps hProg
      have hOps0 : ops[taskId]? = some op := by
        have h := hOps 0 (by simp)
        simpa using h
      obtain ⟨mst1, hM1, hProg1⟩ := hMicro1 ops taskId mst hOps0 hProg
      have hOpsRest : ∀ k (hk : k < rest.length), ops[(taskId + 1) + k]? = some (opRest[k]'(hLenRest ▸ hk)) := by
        intro k hk
        have h := hOps (k + 1) (by simpa using Nat.succ_lt_succ hk)
        have hEqIdx : taskId + (k + 1) = (taskId + 1) + k := by omega
        simpa [hEqIdx] using h
      obtain ⟨mstFinal, hMRest, hProgFinal⟩ := hMicroRest ops mst1 hOpsRest hProg1
      have hRangeSplit : (List.range (rest.length + 1)).flatMap
          (fun k => ([.s1 (taskId + k), .s2 (taskId + k), .c (taskId + k), .r (taskId + k)] : List MicroOp)) =
          [.s1 taskId, .s2 taskId, .c taskId, .r taskId] ++
          (List.range rest.length).flatMap
            (fun k => ([.s1 ((taskId + 1) + k), .s2 ((taskId + 1) + k), .c ((taskId + 1) + k), .r ((taskId + 1) + k)] : List MicroOp)) := by
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simp only [Nat.add_zero]
        congr 1
        congr 1
        funext k
        have hEq : taskId + (k + 1) = (taskId + 1) + k := by omega
        simp [hEq]
      simp only [List.length_cons, hRangeSplit, evalMicroTrace_append_mf, hM1, bind, Except.bind]
      exact ⟨mstFinal, hMRest, hProgFinal⟩

private theorem seqTrace_eq_flatMap_range (n : Nat) :
    seqTrace n = (List.range n).flatMap (fun k => [.s1 (0 + k), .s2 (0 + k), .c (0 + k), .r (0 + k)]) := by
  unfold seqTrace
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [seqTraceAux, ih, List.range_succ, List.flatMap_append]
    simp

/-- Sequential refinement: if `Machine.runProgram` succeeds with `outSurfs`, then
    `decodeProgramOps` succeeds with well-formed ops and `runProgramConcurrent` along
    `seqTrace tasks.size` returns `.ok outSurfs`. -/
private theorem evalMicroTrace_seqTrace_eq_runProgram
    {hwx : ByteArray} {info : HwxInfo} {inputs outSurfs : Array (Machine.Surface UInt16)}
    (hRun : Machine.runProgram hwx info inputs = .ok outSurfs) :
    ∃ (text : ByteArray) (tasks : Array DecodedTask) (ops : Array DecodedTaskOp) (hSz : ops.size = tasks.size),
      readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text ∧
      decodeTaskStream info.target text = .ok tasks ∧
      decodeProgramOps hwx info tasks = .ok ops ∧
      (∀ i (hi : i < tasks.size),
        decodeTaskOp hwx info tasks.size i tasks[i] = .ok (ops[i]'(hSz ▸ hi)) ∧
        DecodedTaskOpWf (ops[i]'(hSz ▸ hi))) ∧
      runProgramConcurrent hwx info inputs (seqTrace tasks.size) = .ok outSurfs := by
  unfold Machine.runProgram at hRun
  obtain ⟨text, hText, hRun⟩ := ex_bind_mf hRun
  obtain ⟨tasks, hTasks, hRun⟩ := ex_bind_mf hRun
  have ⟨h1, hRun⟩ := ex_ite_prop_err hRun
  have ⟨h2, hRun⟩ := ex_ite_err hRun
  have ⟨h3, hRun⟩ := ex_ite_err hRun
  have ⟨h4, hRun⟩ := ex_ite_err hRun
  have ⟨h5, hRun⟩ := ex_ite_err hRun
  obtain ⟨stFinal, hTasksRun, hPure⟩ := ex_bind_mf hRun
  cases hPure
  obtain ⟨opList, hLen, hDecFrom, hEach, hMicro⟩ :=
    runTasksFrom_to_decode_and_micro hwx info tasks.size 0 tasks.toList _ stFinal hTasksRun
  have hDecOps : decodeProgramOps hwx info tasks = .ok opList.toArray := by
    unfold decodeProgramOps; rw [hDecFrom]; rfl
  have hSz : opList.toArray.size = tasks.size := by simpa using hLen
  have hOpsAt : ∀ k (hk : k < tasks.toList.length),
      opList.toArray[0 + k]? = some (opList[k]'(hLen ▸ hk)) := by
    intro k hk
    have hk' : k < opList.length := hLen ▸ hk
    simp [Nat.zero_add, hk']
  obtain ⟨mstFinal, hTraceOk, hProgEq⟩ := hMicro opList.toArray (initMicroProgState _) hOpsAt rfl
  refine ⟨text, tasks, opList.toArray, hSz, hText, hTasks, hDecOps, ?_, ?_⟩
  · intro i hi
    have hiL : i < tasks.toList.length := by simpa using hi
    have h := hEach i hiL
    simpa [Nat.zero_add] using h
  · unfold runProgramConcurrent
    rw [hText]; dsimp only [bind, Except.bind]
    rw [hTasks]; dsimp only [bind, Except.bind]
    simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte]
    rw [hDecOps]; dsimp only [bind, Except.bind]
    rw [seqTrace_eq_flatMap_range]
    have hLenEq : tasks.size = tasks.toList.length := rfl
    rw [hLenEq, hTraceOk]; dsimp only [bind, Except.bind, pure, Except.pure]
    rw [hProgEq]

-- ============================================================================
-- 3. `TaskOpWithinFootprint` & Concrete `FootprintRespecting` Instance
-- ============================================================================

/-- Maps a `MemTarget` to its `BarResource` under a surface-resolution function `surfRes`. -/
private def MemTargetRes (info : HwxInfo) (surfRes : ValidatedSurface → BarResource)
    (tgt : MemTarget) (res : BarResource) : Prop :=
  match tgt with
  | .l2 => False
  | .scratch _ => res = .scratch
  | .inputSurf addr _ =>
    ∃ s, info.surfaces.find? (fun x => x.sect.addr == addr) = some s ∧ res = surfRes s
  | .outputSurf addr _ =>
    ∃ s, info.surfaces.find? (fun x => x.sect.addr == addr) = some s ∧ res = surfRes s

private theorem memTargetRes_eq_of_same_output {info : HwxInfo}
    {surfRes : ValidatedSurface → BarResource} {addr : UInt64} {sp1 sp2 : Nat} {r1 r2 : BarResource}
    (h1 : MemTargetRes info surfRes (.outputSurf addr sp1) r1)
    (h2 : MemTargetRes info surfRes (.outputSurf addr sp2) r2) : r1 = r2 := by
  rcases h1 with ⟨s1, hf1, rfl⟩
  rcases h2 with ⟨s2, hf2, rfl⟩
  rw [hf1] at hf2; cases hf2; rfl

/-- Helper: an L2 range `[lo, hi)` is contained in a verified L2 access of `fp` matching
    `role` (with `isWrite` if `needWrite`), touched by micro-op `m`. -/
private def L2Covered (fp : VerifiedTaskFootprint) (m : MicroOp) (needWrite : Bool) (lo hi : Nat) : Prop :=
  ∃ a ∈ fp.l2Accesses.toList,
    l2OpTouches m a ∧ (needWrite = false ∨ a.isWrite = true) ∧ a.lo ≤ lo ∧ hi ≤ a.hi

/-- Helper: a DRAM range `[lo, hi)` on `tgt` is contained in a verified DRAM access of `fp`
    performed by micro-op `m`. -/
private def DramCovered (info : HwxInfo) (surfRes : ValidatedSurface → BarResource)
    (fp : VerifiedTaskFootprint) (t : Nat) (m : MicroOp) (needWrite : Bool)
    (tgt : MemTarget) (lo hi : Nat) : Prop :=
  ∃ a ∈ fp.dramAccesses.toList,
    m = dramAccessOp t a ∧ MemTargetRes info surfRes tgt a.resource ∧
    (needWrite = false ∨ a.isWrite = true) ∧ a.lo ≤ lo ∧ hi ≤ a.hi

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

private theorem l2_disjoint_of_not_conflict
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {w1 w2 : Bool} {lo1 hi1 lo2 hi2 : Nat}
    (hW : w1 = true ∨ w2 = true)
    (hc1 : L2Covered fps[m1.task]! m1 w1 lo1 hi1)
    (hc2 : L2Covered fps[m2.task]! m2 w2 lo2 hi2) :
    hi1 ≤ lo2 ∨ hi2 ≤ lo1 := by
  rcases hc1 with ⟨a, haMem, haT, haW, haLo, haHi⟩
  rcases hc2 with ⟨b, hbMem, hbT, hbW, hbLo, hbHi⟩
  by_cases hDisj : hi1 ≤ lo2 ∨ hi2 ≤ lo1
  · exact hDisj
  · exfalso
    have hOv : vIntervalsOverlap a.lo a.hi b.lo b.hi = true := by
      unfold vIntervalsOverlap
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    have hWrite : a.isWrite = true ∨ b.isWrite = true := by
      rcases hW with rfl | rfl
      · exact Or.inl (by rcases haW with h | h; exact absurd h (by decide); exact h)
      · exact Or.inr (by rcases hbW with h | h; exact absurd h (by decide); exact h)
    exact hNoConf (Or.inr ⟨hne, Or.inl ⟨ht1, ht2, a, haMem, b, hbMem, haT, hbT, hWrite, hOv⟩⟩)

private theorem dram_disjoint_of_not_conflict
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {w1 w2 : Bool} {tgt1 tgt2 : MemTarget} {lo1 hi1 lo2 hi2 : Nat}
    (hW : w1 = true ∨ w2 = true)
    (hSame : (∃ s1 s2, tgt1 = .scratch s1 ∧ tgt2 = .scratch s2) ∨
             (∃ addr s1 s2, tgt1 = .outputSurf addr s1 ∧ tgt2 = .outputSurf addr s2))
    (hc1 : DramCovered info surfRes fps[m1.task]! m1.task m1 w1 tgt1 lo1 hi1)
    (hc2 : DramCovered info surfRes fps[m2.task]! m2.task m2 w2 tgt2 lo2 hi2) :
    hi1 ≤ lo2 ∨ hi2 ≤ lo1 := by
  rcases hc1 with ⟨a, haMem, haOp, haRes, haW, haLo, haHi⟩
  rcases hc2 with ⟨b, hbMem, hbOp, hbRes, hbW, hbLo, hbHi⟩
  have hResEq : a.resource = b.resource := by
    rcases hSame with ⟨s1, s2, rfl, rfl⟩ | ⟨addr, s1, s2, rfl, rfl⟩
    · simp [MemTargetRes] at haRes hbRes; rw [haRes, hbRes]
    · exact memTargetRes_eq_of_same_output haRes hbRes
  by_cases hDisj : hi1 ≤ lo2 ∨ hi2 ≤ lo1
  · exact hDisj
  · exfalso
    have hOv : vIntervalsOverlap a.lo a.hi b.lo b.hi = true := by
      unfold vIntervalsOverlap
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    have hWrite : a.isWrite = true ∨ b.isWrite = true := by
      rcases hW with rfl | rfl
      · exact Or.inl (by rcases haW with h | h; exact absurd h (by decide); exact h)
      · exact Or.inr (by rcases hbW with h | h; exact absurd h (by decide); exact h)
    exact hNoConf (Or.inr ⟨hne, Or.inr ⟨ht1, ht2, a, haMem, b, hbMem, haOp, hbOp, hResEq, hWrite, hOv⟩⟩)

/-- Helper action descriptors to factor the 4×4 distinct-task commutativity proof cleanly!
    Every `machineMicroStep ops m` reduces to one of 4 primitive micro-actions:
    - `noop`: returns `.ok s`
    - `load bufKind c h w src stage? readFn`: reads `src`, checks `allCoords`, writes `src1Buf`/`src2Buf`, poisons `stage?`
    - `computeL2 t c h w dst need2 valFn`: reads `src1Buf`/`src2Buf`, writes `dst` in L2
    - `computeDma t dstStage? need2 valFn`: reads `src1Buf`/`src2Buf`, poisons `dstStage?` in L2, writes `resBuf t`
    - `drainDma t c h w dst`: reads `resBuf t`, calls `writeBuf dst.target` (with `dst.target ≠ .l2`) -/
private inductive MicroAction where
  | noop
  | load (isSrc2 : Bool) (t : Nat) (c h w sc sh sw : Nat)
      (src : MemRegion) (stage? : Option L2Range)
      (coordMap : Nat → Nat → Nat → Nat × Nat × Nat)
  | computeL2 (t : Nat) (c h w : Nat) (dst : MemRegion) (need2 : Bool)
      (makeOut : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
                 (Nat → Nat → Nat → Option UInt16))
  | computeDma (t : Nat) (dstStage? : Option L2Range) (need2 : Bool)
      (makeOut : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
                 (Nat → Nat → Nat → Option UInt16))
  | drainDma (t : Nat) (c h w : Nat) (dst : MemRegion)

private def readLoad (st : ProgState) (c h w : Nat) (src : MemRegion)
    (coordMap : Nat → Nat → Nat → Nat × Nat × Nat) :
    Except String (Nat → Nat → Nat → Option UInt16) :=
  match st.readBuf src.target with
  | .error _ => .error microOpErr
  | .ok srcBuf =>
    let read (ch y x : Nat) : Option UInt16 :=
      if ch < c ∧ y < h ∧ x < w then
        srcBuf.getD (src.port.offset (coordMap ch y x).1 (coordMap ch y x).2.1 (coordMap ch y x).2.2 / 2) none
      else none
    if !allCoords c h w (fun ch y x => (read ch y x).isSome) then .error microOpErr
    else .ok read

private def fetchSrcs (s : MicroProgState) (t : Nat) (need2 : Bool)
    (mk : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
          (Nat → Nat → Nat → Option UInt16)) :
    Option (Nat → Nat → Nat → Option UInt16) :=
  if need2 then
    match s.src1Buf t, s.src2Buf t with
    | some r1, some r2 => some (mk r1 r2)
    | _, _ => none
  else
    match s.src1Buf t with
    | some r1 => some (mk r1 (fun _ _ _ => none))
    | none => none

private def execAction (act : MicroAction) (s : MicroProgState) : Except String MicroProgState :=
  match act with
  | .noop => .ok s
  | .load isSrc2 t c h w _ _ _ src stage? coordMap =>
    match readLoad s.prog c h w src coordMap with
    | .error e => .error e
    | .ok read =>
      if isSrc2 then
        .ok { s with
          prog := { s.prog with l2 := poisonRanges s.prog.l2 stage?.toList }
          src2Buf := fun k => if k == t then some read else s.src2Buf k }
      else
        .ok { s with
          prog := { s.prog with l2 := poisonRanges s.prog.l2 stage?.toList }
          src1Buf := fun k => if k == t then some read else s.src1Buf k }
  | .computeL2 t c h w dst need2 makeOut =>
    match fetchSrcs s t need2 makeOut with
    | none => .error microOpErr
    | some outVal =>
      .ok { s with
        prog := { s.prog with l2 := writeRegion s.prog.l2 dst.port c h w (dst.port.extent c h w) outVal } }
  | .computeDma t dstStage? need2 makeOut =>
    match fetchSrcs s t need2 makeOut with
    | none => .error microOpErr
    | some outVal =>
      .ok { s with
        prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }
        resBuf := fun k => if k == t then some outVal else s.resBuf k }
  | .drainDma t c h w dst =>
    match s.resBuf t with
    | none => .error microOpErr
    | some outVal =>
      match s.prog.writeBuf dst.target dst.port c h w outVal with
      | .error _ => .error microOpErr
      | .ok prog' => .ok { s with prog := prog' }

private def MicroAction.task? : MicroAction → Option Nat
  | .noop => none
  | .load _ t _ _ _ _ _ _ _ _ _ => some t
  | .computeL2 t _ _ _ _ _ _ => some t
  | .computeDma t _ _ _ => some t
  | .drainDma t _ _ _ _ => some t

private def ActionWf (info : HwxInfo) (surfRes : ValidatedSurface → BarResource)
    (fp : VerifiedTaskFootprint) (m : MicroOp) : MicroAction → Prop
  | .noop => True
  | .load _ t c h w sc sh sw src stage? coordMap =>
    t = m.task ∧ 0 < sc ∧ 0 < sh ∧ 0 < sw ∧ mfPortStridesOk src.port sc sh sw ∧
    (∀ ch < c, ∀ y < h, ∀ x < w,
      let (a, b, d) := coordMap ch y x; a < sc ∧ b < sh ∧ d < sw) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (src.target = .l2 → L2Covered fp m false src.port.base (src.port.base + src.port.extent sc sh sw)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t m false src.target src.port.base (src.port.base + src.port.extent sc sh sw)) ∧
    (∀ r, stage? = some r → L2Covered fp m true r.lo r.hi)
  | .computeL2 t c h w dst _ _ =>
    t = m.task ∧ 0 < c ∧ 0 < h ∧ 0 < w ∧ mfPortStridesOk dst.port c h w ∧ dst.target = .l2 ∧
    L2Covered fp m true dst.port.base (dst.port.base + dst.port.extent c h w)
  | .computeDma t dstStage? _ _ =>
    t = m.task ∧ ∀ r, dstStage? = some r → L2Covered fp m true r.lo r.hi
  | .drainDma t c h w dst =>
    t = m.task ∧ 0 < c ∧ 0 < h ∧ 0 < w ∧ mfPortStridesOk dst.port c h w ∧
    dst.target ≠ .l2 ∧ (∀ a s, dst.target ≠ .inputSurf a s) ∧
    DramCovered info surfRes fp t m true dst.target dst.port.base (dst.port.base + dst.port.extent c h w)

private theorem action_of_microStep
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {ops : Array DecodedTaskOp} {fps : Array VerifiedTaskFootprint}
    (hSz : ops.size = fps.size)
    (hWf : ∀ i (hi : i < ops.size), DecodedTaskOpWf ops[i])
    (hFp : ∀ i (hi : i < ops.size), TaskOpWithinFootprint info surfRes i ops[i] (fps[i]'(by omega)))
    (m : MicroOp) (hm : m.task < ops.size) :
    ∃ act : MicroAction,
      (∀ s, machineMicroStep ops m s = execAction act s) ∧
      ActionWf info surfRes fps[m.task]! m act := by
  have hAt : ops[m.task]? = some ops[m.task] := by simp [hm]
  have hW := hWf m.task hm
  have hF := hFp m.task hm
  have hFpEq : fps[m.task]! = fps[m.task]'(by omega) := getElem!_pos fps m.task (by omega)
  rw [hFpEq]
  cases hOp : ops[m.task] with
  | oneSrc c h w src dst srcStage? dstStage? f =>
    rw [hOp] at hAt hW hF
    rcases hW with ⟨hc0, hh0, hw0, hsSrc, hsDst, _, _, _, _, _, _, hSrcNoOut, hDstNoIn, _⟩
    rcases hF with ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩
    cases m with
    | s1 t =>
      dsimp only [MicroOp.task] at hAt hF1 hF2 hF3 ⊢
      refine ⟨.load false t c h w c h w src srcStage? (fun a b d => (a, b, d)), ?_, ?_⟩
      · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction, readLoad]
        cases s.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf => dsimp only; split <;> simp
      · exact ⟨rfl, hc0, hh0, hw0, hsSrc, fun a ha b hb d hd => ⟨ha, hb, hd⟩, hSrcNoOut, hF1, hF2, hF3⟩
    | s2 t =>
      dsimp only [MicroOp.task] at hAt
      exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, execAction], trivial⟩
    | c t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      cases hDt : dst.target with
      | l2 =>
        refine ⟨.computeL2 t c h w dst false (fun r1 _ ch y x => if ch < c ∧ y < h ∧ x < w then (r1 ch y x).map f else none), ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, hc0, hh0, hw0, hsDst, hDt, hF4 hDt⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        refine ⟨.computeDma t dstStage? false (fun r1 _ ch y x => if ch < c ∧ y < h ∧ x < w then (r1 ch y x).map f else none), ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, hF6⟩
    | r t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      cases hDt : dst.target with
      | l2 =>
        exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, hDt, execAction], trivial⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
        refine ⟨.drainDma t c h w dst, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction]; rw [hDt]
          cases s.resBuf t with | none => rfl | some v => rw [← hDt]; cases s.prog.writeBuf dst.target dst.port c h w v <;> rfl
        · exact ⟨rfl, hc0, hh0, hw0, hsDst, hNeL2, hDstNoIn, hF5 hNeL2⟩
  | twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? bop =>
    rw [hOp] at hAt hW hF
    rcases hW with ⟨hc0, hh0, hw0, hc1, hh1, hw1, hc2, hh2, hw2, hsSrc1, hsSrc2, hsDst,
      _, _, _, _, _, _, hS1NoOut, hS2NoOut, hDstNoIn, _⟩
    rcases hF with ⟨hF1, hF2, hF3, hF4, hF5, hF6, hF7, hF8, hF9⟩
    have hc1p : 0 < c1 := by rcases hc1 with rfl | rfl <;> omega
    have hh1p : 0 < h1 := by rcases hh1 with rfl | rfl <;> omega
    have hw1p : 0 < w1 := by rcases hw1 with rfl | rfl <;> omega
    have hc2p : 0 < c2 := by rcases hc2 with rfl | rfl <;> omega
    have hh2p : 0 < h2 := by rcases hh2 with rfl | rfl <;> omega
    have hw2p : 0 < w2 := by rcases hw2 with rfl | rfl <;> omega
    cases m with
    | s1 t =>
      dsimp only [MicroOp.task] at hAt hF1 hF2 hF3 ⊢
      refine ⟨.load false t c h w c1 h1 w1 src1 src1Stage? (fun a b d => (bcastIdx c1 a, bcastIdx h1 b, bcastIdx w1 d)), ?_, ?_⟩
      · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction, readLoad]
        cases s.prog.readBuf src1.target with
        | error _ => rfl
        | ok srcBuf => dsimp only; split <;> simp
      · exact ⟨rfl, hc1p, hh1p, hw1p, hsSrc1,
          fun a ha b hb d hd => ⟨bcastIdx_lt hc0 hc1 ha, bcastIdx_lt hh0 hh1 hb, bcastIdx_lt hw0 hw1 hd⟩,
          hS1NoOut, hF1, hF2, hF3⟩
    | s2 t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      refine ⟨.load true t c h w c2 h2 w2 src2 src2Stage? (fun a b d => (bcastIdx c2 a, bcastIdx h2 b, bcastIdx w2 d)), ?_, ?_⟩
      · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction, readLoad]
        cases s.prog.readBuf src2.target with
        | error _ => rfl
        | ok srcBuf => dsimp only; split <;> simp
      · exact ⟨rfl, hc2p, hh2p, hw2p, hsSrc2,
          fun a ha b hb d hd => ⟨bcastIdx_lt hc0 hc2 ha, bcastIdx_lt hh0 hh2 hb, bcastIdx_lt hw0 hw2 hd⟩,
          hS2NoOut, hF4, hF5, hF6⟩
    | c t =>
      dsimp only [MicroOp.task] at hAt hF7 hF8 hF9 ⊢
      cases hDt : dst.target with
      | l2 =>
        refine ⟨.computeL2 t c h w dst true (fun r1 r2 ch y x =>
            if ch < c ∧ y < h ∧ x < w then (r1 ch y x).bind fun a => (r2 ch y x).map fun b => peF16Binary bop a b else none), ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs]; cases s.src1Buf t <;> cases s.src2Buf t <;> simp
        · exact ⟨rfl, hc0, hh0, hw0, hsDst, hDt, hF7 hDt⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        refine ⟨.computeDma t dstStage? true (fun r1 r2 ch y x =>
            if ch < c ∧ y < h ∧ x < w then (r1 ch y x).bind fun a => (r2 ch y x).map fun b => peF16Binary bop a b else none), ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs]; cases s.src1Buf t <;> cases s.src2Buf t <;> simp
        · exact ⟨rfl, hF9⟩
    | r t =>
      dsimp only [MicroOp.task] at hAt hF7 hF8 hF9 ⊢
      cases hDt : dst.target with
      | l2 =>
        exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, hDt, execAction], trivial⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
        refine ⟨.drainDma t c h w dst, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction]; rw [hDt]
          cases s.resBuf t with | none => rfl | some v => rw [← hDt]; cases s.prog.writeBuf dst.target dst.port c h w v <;> rfl
        · exact ⟨rfl, hc0, hh0, hw0, hsDst, hNeL2, hDstNoIn, hF8 hNeL2⟩
  | neConv cin hin win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage? =>
    rw [hOp] at hAt hW hF
    rcases hW with ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, _, hsSrc, hsDst, _, _, _, _, hSrcNoOut, hDstNoIn, _⟩
    rcases hF with ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩
    cases m with
    | s1 t =>
      dsimp only [MicroOp.task] at hAt hF1 hF2 hF3 ⊢
      refine ⟨.load false t cin hin win cin hin win src srcStage? (fun a b d => (a, b, d)), ?_, ?_⟩
      · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction, readLoad]
        cases s.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf => dsimp only; split <;> simp
      · exact ⟨rfl, hcin0, hhin0, hwin0, hsSrc, fun a ha b hb d hd => ⟨ha, hb, hd⟩, hSrcNoOut, hF1, hF2, hF3⟩
    | s2 t =>
      dsimp only [MicroOp.task] at hAt
      exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, execAction], trivial⟩
    | c t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      let mkOut := fun (readOpt : Nat → Nat → Nat → Option UInt16) (_ : Nat → Nat → Nat → Option UInt16) (oc oy ox : Nat) =>
        let cinW := if isDw then 1 else cin
        let taps := kh * kw
        let readIn (ch y x : Nat) : UInt16 := (readOpt ch y x).getD 0x0000
        let weightAt (oc ci tp : Nat) : UInt16 := kern.weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
        let biasAt (oc : Nat) : UInt16 := kern.bias.getD oc 0x0000
        if oc < cout ∧ oy < hout ∧ ox < wout then
          some (neConvPostOp kern.relu kern.pwl?
            (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw readIn weightAt biasAt oc oy ox))
        else none
      cases hDt : dst.target with
      | l2 =>
        refine ⟨.computeL2 t cout hout wout dst false mkOut, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs, mkOut]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, hcout0, hhout0, hwout0, hsDst, hDt, hF4 hDt⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        refine ⟨.computeDma t dstStage? false mkOut, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs, mkOut]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, hF6⟩
    | r t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      cases hDt : dst.target with
      | l2 =>
        exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, hDt, execAction], trivial⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
        refine ⟨.drainDma t cout hout wout dst, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction]; rw [hDt]
          cases s.resBuf t with | none => rfl | some v => rw [← hDt]; cases s.prog.writeBuf dst.target dst.port cout hout wout v <;> rfl
        · exact ⟨rfl, hcout0, hhout0, hwout0, hsDst, hNeL2, hDstNoIn, hF5 hNeL2⟩

private theorem fun_update_comm {α : Type} {t1 t2 : Nat} (hne : t1 ≠ t2) (v1 v2 : α) (f : Nat → α) :
    (fun k => if k = t2 then v2 else if k = t1 then v1 else f k) =
    (fun k => if k = t1 then v1 else if k = t2 then v2 else f k) := by
  funext k
  by_cases h1 : k = t1 <;> by_cases h2 : k = t2
  · exact absurd (h1.symm.trans h2) hne
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp [h1, h2]

private theorem load_read_invariant_under_l2
    {c h w sc sh sw : Nat} {src : MemRegion} {coordMap : Nat → Nat → Nat → Nat × Nat × Nat}
    {st : ProgState} {l2' : Surface UInt16}
    (hs : mfPortStridesOk src.port sc sh sw)
    (hMap : ∀ ch < c, ∀ y < h, ∀ x < w, let (a, b, d) := coordMap ch y x; a < sc ∧ b < sh ∧ d < sw)
    (hL2Eq : src.target = .l2 → ∀ i, src.port.base ≤ 2 * i → 2 * i < src.port.base + src.port.extent sc sh sw →
      l2'.getD i none = st.l2.getD i none) :
    match st.readBuf src.target, ({ st with l2 := l2' }).readBuf src.target with
    | .ok b1, .ok b2 =>
      (fun ch y x => if ch < c ∧ y < h ∧ x < w then
          b1.getD (src.port.offset (coordMap ch y x).1 (coordMap ch y x).2.1 (coordMap ch y x).2.2 / 2) none else none) =
      (fun ch y x => if ch < c ∧ y < h ∧ x < w then
          b2.getD (src.port.offset (coordMap ch y x).1 (coordMap ch y x).2.1 (coordMap ch y x).2.2 / 2) none else none)
    | .error _, .error _ => True
    | _, _ => False := by
  cases ht : src.target with
  | l2 =>
    simp only [ProgState.readBuf]
    funext ch y x
    split
    · rename_i hB
      have hM := hMap ch hB.1 y hB.2.1 x hB.2.2
      rcases hcm : coordMap ch y x with ⟨a, b, d⟩
      rw [hcm] at hM
      dsimp only at hM ⊢
      have hev := mf_port_offset_even hs a b d
      have ⟨hlo, hhi⟩ := mf_port_offset_in_extent hs hM.1 hM.2.1 hM.2.2
      exact (hL2Eq ht (src.port.offset a b d / 2) (by omega) (by omega)).symm
    · rfl
  | inputSurf a sp | outputSurf a sp | scratch sp =>
    have hEq := readBuf_with_l2 st l2' (tgt := src.target) (by rw [ht]; intro hc; cases hc)
    rw [ht] at hEq
    rw [hEq]
    cases st.readBuf _ <;> simp

private theorem writeBuf_readBuf_invariant
    {st st' : ProgState} {dst src : MemRegion} {dc dh dw c h w sc sh sw : Nat}
    {coordMap : Nat → Nat → Nat → Nat × Nat × Nat} {outVal : Nat → Nat → Nat → Option UInt16}
    (hsSrc : mfPortStridesOk src.port sc sh sw)
    (hsDst : mfPortStridesOk dst.port dc dh dw) (hdc : 0 < dc) (hdh : 0 < dh) (hdw : 0 < dw)
    (hMap : ∀ ch < c, ∀ y < h, ∀ x < w, let (a, b, d) := coordMap ch y x; a < sc ∧ b < sh ∧ d < sw)
    (hDstNeL2 : dst.target ≠ .l2) (hDstNoIn : ∀ a s, dst.target ≠ .inputSurf a s)
    (hSrcNoOut : ∀ a s, src.target ≠ .outputSurf a s)
    (hScrDisj : ∀ s1 s2, dst.target = .scratch s1 → src.target = .scratch s2 →
      dst.port.base + dst.port.extent dc dh dw ≤ src.port.base ∨
      src.port.base + src.port.extent sc sh sw ≤ dst.port.base)
    (hWr : st.writeBuf dst.target dst.port dc dh dw outVal = .ok st') :
    match st.readBuf src.target, st'.readBuf src.target with
    | .ok b1, .ok b2 =>
      (fun ch y x => if ch < c ∧ y < h ∧ x < w then
          b1.getD (src.port.offset (coordMap ch y x).1 (coordMap ch y x).2.1 (coordMap ch y x).2.2 / 2) none else none) =
      (fun ch y x => if ch < c ∧ y < h ∧ x < w then
          b2.getD (src.port.offset (coordMap ch y x).1 (coordMap ch y x).2.1 (coordMap ch y x).2.2 / 2) none else none)
    | .error _, .error _ => True
    | _, _ => False := by
  cases hdt : dst.target with
  | l2 => exact absurd hdt hDstNeL2
  | inputSurf a sp => exact absurd hdt (hDstNoIn a sp)
  | outputSurf a sp =>
    rw [hdt] at hWr; simp only [ProgState.writeBuf] at hWr
    split at hWr
    · cases hWr
      cases hst : src.target with
      | outputSurf a2 sp2 => exact absurd hst (hSrcNoOut a2 sp2)
      | inputSurf _ _ => simp only [ProgState.readBuf]; cases st.inputs.find? _ <;> simp
      | l2 => simp [ProgState.readBuf]
      | scratch _ => simp [ProgState.readBuf]
    · cases hWr
  | scratch sp1 =>
    rw [hdt] at hWr; simp only [ProgState.writeBuf, Except.ok.injEq] at hWr; subst hWr
    cases hst : src.target with
    | outputSurf a2 sp2 => exact absurd hst (hSrcNoOut a2 sp2)
    | inputSurf _ _ =>
      simp only [ProgState.readBuf]; cases st.inputs.find? _ <;> simp
    | l2 => simp [ProgState.readBuf]
    | scratch sp2 =>
      simp only [ProgState.readBuf]
      funext ch y x
      split
      · rename_i hB
        have hM := hMap ch hB.1 y hB.2.1 x hB.2.2
        rcases hcm : coordMap ch y x with ⟨a, b, d⟩
        rw [hcm] at hM
        dsimp only at hM ⊢
        have hev := mf_port_offset_even hsSrc a b d
        have ⟨hlo, hhi⟩ := mf_port_offset_in_extent hsSrc hM.1 hM.2.1 hM.2.2
        have hDisj := hScrDisj sp1 sp2 hdt hst
        exact (writeRegion_getD_outside st.scratch hsDst hdc hdh hdw (by omega) outVal).symm
      · rfl

private def MicroAction.rank : MicroAction → Nat
  | .noop => 0
  | .load _ _ _ _ _ _ _ _ _ _ _ => 1
  | .computeL2 _ _ _ _ _ _ _ => 2
  | .computeDma _ _ _ _ => 3
  | .drainDma _ _ _ _ _ => 4

private theorem microOpsConflict_symm {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (h : MicroOpsConflict fps m1 m2) : MicroOpsConflict fps m2 m1 := by
  rcases h with ⟨heq, hph⟩ | ⟨hne, hcd⟩
  · exact Or.inl ⟨heq.symm, fun hp => hph (Or.elim hp (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩))⟩
  · refine Or.inr ⟨hne.symm, ?_⟩
    rcases hcd with ⟨h1, h2, a, ha, b, hb, hta, htb, hw, hov⟩ | ⟨h1, h2, a, ha, b, hb, hoa, hob, hres, hw, hov⟩
    · exact Or.inl ⟨h2, h1, b, hb, a, ha, htb, hta, Or.elim hw Or.inr Or.inl, by rw [vIntervalsOverlap_symm]; exact hov⟩
    · exact Or.inr ⟨h2, h1, b, hb, a, ha, hob, hoa, hres.symm, Or.elim hw Or.inr Or.inl, by rw [vIntervalsOverlap_symm]; exact hov⟩

private theorem readLoad_error_eq {st : ProgState} {c h w : Nat} {src : MemRegion}
    {coordMap : Nat → Nat → Nat → Nat × Nat × Nat} {e : String}
    (h : readLoad st c h w src coordMap = .error e) : e = microOpErr := by
  unfold readLoad at h
  cases hR : st.readBuf src.target with
  | error _ => rw [hR] at h; cases h; rfl
  | ok _ => rw [hR] at h; dsimp only at h; split at h <;> cases h; rfl

private theorem readLoad_with_l2
    {c h w sc sh sw : Nat} {src : MemRegion} {coordMap : Nat → Nat → Nat → Nat × Nat × Nat}
    {st : ProgState} {l2' : Surface UInt16}
    (hs : mfPortStridesOk src.port sc sh sw)
    (hMap : ∀ ch < c, ∀ y < h, ∀ x < w, let (a, b, d) := coordMap ch y x; a < sc ∧ b < sh ∧ d < sw)
    (hL2Eq : src.target = .l2 → ∀ i, src.port.base ≤ 2 * i → 2 * i < src.port.base + src.port.extent sc sh sw →
      l2'.getD i none = st.l2.getD i none) :
    readLoad { st with l2 := l2' } c h w src coordMap = readLoad st c h w src coordMap := by
  have hInv := load_read_invariant_under_l2 hs hMap hL2Eq
  unfold readLoad
  cases h1 : st.readBuf src.target <;> cases h2 : ({ st with l2 := l2' }).readBuf src.target
  · rfl
  · rw [h1, h2] at hInv; exact False.elim hInv
  · rw [h1, h2] at hInv; exact False.elim hInv
  · rw [h1, h2] at hInv; dsimp only at hInv ⊢
    exact congrArg (fun rd : Nat → Nat → Nat → Option UInt16 =>
      if !allCoords c h w (fun ch y x => (rd ch y x).isSome) then Except.error microOpErr else Except.ok rd) hInv.symm

private theorem readLoad_writeBuf
    {st st' : ProgState} {dst src : MemRegion} {dc dh dw c h w sc sh sw : Nat}
    {coordMap : Nat → Nat → Nat → Nat × Nat × Nat} {outVal : Nat → Nat → Nat → Option UInt16}
    (hsSrc : mfPortStridesOk src.port sc sh sw)
    (hsDst : mfPortStridesOk dst.port dc dh dw) (hdc : 0 < dc) (hdh : 0 < dh) (hdw : 0 < dw)
    (hMap : ∀ ch < c, ∀ y < h, ∀ x < w, let (a, b, d) := coordMap ch y x; a < sc ∧ b < sh ∧ d < sw)
    (hDstNeL2 : dst.target ≠ .l2) (hDstNoIn : ∀ a s, dst.target ≠ .inputSurf a s)
    (hSrcNoOut : ∀ a s, src.target ≠ .outputSurf a s)
    (hScrDisj : ∀ s1 s2, dst.target = .scratch s1 → src.target = .scratch s2 →
      dst.port.base + dst.port.extent dc dh dw ≤ src.port.base ∨
      src.port.base + src.port.extent sc sh sw ≤ dst.port.base)
    (hWr : st.writeBuf dst.target dst.port dc dh dw outVal = .ok st') :
    readLoad st' c h w src coordMap = readLoad st c h w src coordMap := by
  have hInv := writeBuf_readBuf_invariant hsSrc hsDst hdc hdh hdw hMap hDstNeL2 hDstNoIn hSrcNoOut hScrDisj hWr
  unfold readLoad
  cases h1 : st.readBuf src.target <;> cases h2 : st'.readBuf src.target
  · rfl
  · rw [h1, h2] at hInv; exact False.elim hInv
  · rw [h1, h2] at hInv; exact False.elim hInv
  · rw [h1, h2] at hInv; dsimp only at hInv ⊢
    exact congrArg (fun rd : Nat → Nat → Nat → Option UInt16 =>
      if !allCoords c h w (fun ch y x => (rd ch y x).isSome) then Except.error microOpErr else Except.ok rd) hInv.symm

private theorem fetchSrcs_with_prog (s : MicroProgState) (p : ProgState) (t : Nat) (need2 : Bool)
    (mk : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
          (Nat → Nat → Nat → Option UInt16)) :
    fetchSrcs { s with prog := p } t need2 mk = fetchSrcs s t need2 mk := rfl

private theorem fetchSrcs_with_res (s : MicroProgState) (p : ProgState)
    (rb : Nat → Option (Nat → Nat → Nat → Option UInt16)) (t : Nat) (need2 : Bool)
    (mk : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
          (Nat → Nat → Nat → Option UInt16)) :
    fetchSrcs { s with prog := p, resBuf := rb } t need2 mk = fetchSrcs s t need2 mk := rfl

private theorem fetchSrcs_with_src1 (s : MicroProgState) (p : ProgState) {t1 t2 : Nat} (hne : t1 ≠ t2)
    (v : Option (Nat → Nat → Nat → Option UInt16)) (need2 : Bool)
    (mk : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
          (Nat → Nat → Nat → Option UInt16)) :
    fetchSrcs { s with prog := p, src1Buf := fun k => if k = t1 then v else s.src1Buf k } t2 need2 mk =
    fetchSrcs s t2 need2 mk := by
  simp [fetchSrcs, hne.symm]

private theorem fetchSrcs_with_src2 (s : MicroProgState) (p : ProgState) {t1 t2 : Nat} (hne : t1 ≠ t2)
    (v : Option (Nat → Nat → Nat → Option UInt16)) (need2 : Bool)
    (mk : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
          (Nat → Nat → Nat → Option UInt16)) :
    fetchSrcs { s with prog := p, src2Buf := fun k => if k = t1 then v else s.src2Buf k } t2 need2 mk =
    fetchSrcs s t2 need2 mk := by
  simp [fetchSrcs, hne.symm]

private theorem execAction_comm_distinct_le
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp} {a1 a2 : MicroAction}
    (hrank : a1.rank ≤ a2.rank)
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    (hw1 : ActionWf info surfRes fps[m1.task]! m1 a1)
    (hw2 : ActionWf info surfRes fps[m2.task]! m2 a2)
    (s : MicroProgState) :
    (execAction a1 s >>= execAction a2) = (execAction a2 s >>= execAction a1) := by
  cases a1 with
  | noop =>
    rw [show execAction .noop s = .ok s from rfl]
    dsimp only [bind, Except.bind]
    cases execAction a2 s <;> rfl
  | load is2_1 t1 c1 h1 w1 sc1 sh1 sw1 src1 stg1 map1 =>
    rcases hw1 with ⟨rfl, hsc1, hsh1, hsw1, hs1, hmap1, hnoOut1, hl2_1, hdram1, hstg1⟩
    cases a2 with
    | noop => simp [MicroAction.rank] at hrank
    | load is2_2 t2 c2 h2 w2 sc2 sh2 sw2 src2 stg2 map2 =>
      rcases hw2 with ⟨rfl, hsc2, hsh2, hsw2, hs2, hmap2, hnoOut2, hl2_2, hdram2, hstg2⟩
      have hRL12 := readLoad_with_l2 (st := s.prog) (l2' := poisonRanges s.prog.l2 stg1.toList)
        hs2 hmap2 (fun ht2l2 i hlo hhi => by
          apply poisonRanges_getD_outside; intro r hr
          cases hsr : stg1 with
          | none => rw [hsr] at hr; cases hr
          | some r0 =>
            rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
            have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl) (hstg1 r hsr) (hl2_2 ht2l2)
            omega)
      have hRL21 := readLoad_with_l2 (st := s.prog) (l2' := poisonRanges s.prog.l2 stg2.toList)
        hs1 hmap1 (fun ht1l2 i hlo hhi => by
          apply poisonRanges_getD_outside; intro r hr
          cases hsr : stg2 with
          | none => rw [hsr] at hr; cases hr
          | some r0 =>
            rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
            have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inr rfl) (hl2_1 ht1l2) (hstg2 r hsr)
            omega)
      simp only [execAction]
      cases hE1 : readLoad s.prog c1 h1 w1 src1 map1 <;> cases hE2 : readLoad s.prog c2 h2 w2 src2 map2
      · rw [readLoad_error_eq hE1, readLoad_error_eq hE2]; rfl
      · cases is2_2 <;> simp [execAction, bind, Except.bind, hRL21, hE1]
      · cases is2_1 <;> simp [execAction, bind, Except.bind, hRL12, hE2]
      · cases is2_1
        · cases is2_2
          · simp [execAction, bind, Except.bind, hRL12, hRL21, hE1, hE2, poisonRanges_comm, fun_update_comm hne]
          · simp [execAction, bind, Except.bind, hRL12, hRL21, hE1, hE2, poisonRanges_comm]
        · cases is2_2
          · simp [execAction, bind, Except.bind, hRL12, hRL21, hE1, hE2, poisonRanges_comm]
          · simp [execAction, bind, Except.bind, hRL12, hRL21, hE1, hE2, poisonRanges_comm, fun_update_comm hne]
    | computeL2 t2 c2 h2 w2 dst2 need2 mk2 =>
      rcases hw2 with ⟨rfl, hc2, hh2, hw2, hs2, hdt2, hl2_2⟩
      simp only [execAction]
      cases hE1 : readLoad s.prog c1 h1 w1 src1 map1 <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rw [readLoad_error_eq hE1]; rfl
      · rename_i e1 outVal
        have hRL := readLoad_with_l2 (st := s.prog)
          (l2' := writeRegion s.prog.l2 dst2.port c2 h2 w2 (dst2.port.extent c2 h2 w2) outVal)
          hs1 hmap1 (fun ht1l2 i hlo hhi => by
            have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inr rfl) (hl2_1 ht1l2) hl2_2
            exact writeRegion_getD_outside s.prog.l2 hs2 hc2 hh2 hw2 (by omega) outVal)
        simp [execAction, bind, Except.bind, hRL, hE1]
      · cases is2_1
        · simp [execAction, bind, Except.bind, fetchSrcs_with_src1 s _ hne, hE2]
        · simp [execAction, bind, Except.bind, fetchSrcs_with_src2 s _ hne, hE2]
      · rename_i r1 outVal
        have hRL := readLoad_with_l2 (st := s.prog)
          (l2' := writeRegion s.prog.l2 dst2.port c2 h2 w2 (dst2.port.extent c2 h2 w2) outVal)
          hs1 hmap1 (fun ht1l2 i hlo hhi => by
            have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inr rfl) (hl2_1 ht1l2) hl2_2
            exact writeRegion_getD_outside s.prog.l2 hs2 hc2 hh2 hw2 (by omega) outVal)
        have hPW : poisonRanges (writeRegion s.prog.l2 dst2.port c2 h2 w2 (dst2.port.extent c2 h2 w2) outVal) stg1.toList =
            writeRegion (poisonRanges s.prog.l2 stg1.toList) dst2.port c2 h2 w2 (dst2.port.extent c2 h2 w2) outVal := by
          apply writeRegion_poisonRanges_comm stg1.toList s.prog.l2 hs2 hc2 hh2 hw2
          intro r hr
          cases hsr : stg1 with
          | none => rw [hsr] at hr; cases hr
          | some r0 =>
            rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
            exact l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl) (hstg1 r hsr) hl2_2
        cases is2_1
        · simp [execAction, bind, Except.bind, hRL, hE1, fetchSrcs_with_src1 s _ hne, hE2, hPW]
        · simp [execAction, bind, Except.bind, hRL, hE1, fetchSrcs_with_src2 s _ hne, hE2, hPW]
    | computeDma t2 dstStg2 need2 mk2 =>
      rcases hw2 with ⟨rfl, hstg2⟩
      have hRL := readLoad_with_l2 (st := s.prog) (l2' := poisonRanges s.prog.l2 dstStg2.toList)
        hs1 hmap1 (fun ht1l2 i hlo hhi => by
          apply poisonRanges_getD_outside; intro r hr
          cases hsr : dstStg2 with
          | none => rw [hsr] at hr; cases hr
          | some r0 =>
            rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
            have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inr rfl) (hl2_1 ht1l2) (hstg2 r hsr)
            omega)
      simp only [execAction]
      cases hE1 : readLoad s.prog c1 h1 w1 src1 map1 <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rw [readLoad_error_eq hE1]; rfl
      · simp [execAction, bind, Except.bind, hRL, hE1]
      · cases is2_1
        · simp [execAction, bind, Except.bind, fetchSrcs_with_src1 s _ hne, hE2]
        · simp [execAction, bind, Except.bind, fetchSrcs_with_src2 s _ hne, hE2]
      · cases is2_1
        · simp [execAction, bind, Except.bind, hRL, hE1, fetchSrcs_with_src1 s _ hne, hE2, poisonRanges_comm]
        · simp [execAction, bind, Except.bind, hRL, hE1, fetchSrcs_with_src2 s _ hne, hE2, poisonRanges_comm]
    | drainDma t2 c2 h2 w2 dst2 =>
      rcases hw2 with ⟨rfl, hc2, hh2, hw2, hs2, hNeL2, hNoIn2, hdram2⟩
      simp only [execAction]
      cases hRes : s.resBuf m2.task with
      | none =>
        cases hE1 : readLoad s.prog c1 h1 w1 src1 map1
        · rw [readLoad_error_eq hE1]; rfl
        · cases is2_1 <;> simp [execAction, bind, Except.bind, hRes]
      | some outVal =>
        have hW2L2 := writeBuf_with_l2 s.prog (poisonRanges s.prog.l2 stg1.toList) hNeL2 dst2.port c2 h2 w2 outVal
        cases hWr : s.prog.writeBuf dst2.target dst2.port c2 h2 w2 outVal with
        | error e =>
          rw [hWr] at hW2L2; simp only [Except.map] at hW2L2
          cases hE1 : readLoad s.prog c1 h1 w1 src1 map1
          · simp [bind, Except.bind, hWr, readLoad_error_eq hE1]
          · cases is2_1 <;> simp [execAction, bind, Except.bind, hRes, hWr, hW2L2]
        | ok prog' =>
          rw [hWr] at hW2L2; simp only [Except.map] at hW2L2
          have hL2Eq := writeBuf_nonL2_l2 hNeL2 hWr
          have hRL := readLoad_writeBuf hs1 hs2 hc2 hh2 hw2 hmap1 hNeL2 hNoIn2 hnoOut1
            (fun sp1 sp2 hdt2 hst1 => by
              have hSrcNeL2 : src1.target ≠ .l2 := by rw [hst1]; intro hc; cases hc
              have hd := dram_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inr rfl)
                (Or.inl ⟨sp2, sp1, hst1, hdt2⟩) (hdram1 hSrcNeL2) hdram2
              omega) hWr
          cases hE1 : readLoad s.prog c1 h1 w1 src1 map1
          · simp [execAction, bind, Except.bind, hWr, hRL, hE1]
          · cases is2_1 <;> simp [execAction, bind, Except.bind, hRes, hWr, hW2L2, hRL, hE1, hL2Eq]
  | computeL2 t1 c1 h1 w1 dst1 need1 mk1 =>
    rcases hw1 with ⟨rfl, hc1, hh1, hw1, hs1, hdt1, hl2_1⟩
    cases a2 with
    | noop => simp [MicroAction.rank] at hrank
    | load _ _ _ _ _ _ _ _ _ _ _ => simp [MicroAction.rank] at hrank
    | computeL2 t2 c2 h2 w2 dst2 need2 mk2 =>
      rcases hw2 with ⟨rfl, hc2, hh2, hw2, hs2, hdt2, hl2_2⟩
      have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl) hl2_1 hl2_2
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rfl
      · simp [execAction, bind, Except.bind, fetchSrcs_with_prog, hE1]
      · simp [execAction, bind, Except.bind, fetchSrcs_with_prog, hE2]
      · simp [execAction, bind, Except.bind, fetchSrcs_with_prog, hE1, hE2,
          writeRegion_writeRegion_comm s.prog.l2 hs1 hc1 hh1 hw1 hs2 hc2 hh2 hw2 hd]
    | computeDma t2 dstStg2 need2 mk2 =>
      rcases hw2 with ⟨rfl, hstg2⟩
      have hPW : ∀ v, poisonRanges (writeRegion s.prog.l2 dst1.port c1 h1 w1 (dst1.port.extent c1 h1 w1) v) dstStg2.toList =
          writeRegion (poisonRanges s.prog.l2 dstStg2.toList) dst1.port c1 h1 w1 (dst1.port.extent c1 h1 w1) v := by
        intro v
        apply writeRegion_poisonRanges_comm dstStg2.toList s.prog.l2 hs1 hc1 hh1 hw1
        intro r hr
        cases hsr : dstStg2 with
        | none => rw [hsr] at hr; cases hr
        | some r0 =>
          rw [hsr] at hr; simp at hr; subst hr
          have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl) hl2_1 (hstg2 r hsr)
          omega
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rfl
      · simp [execAction, bind, Except.bind, fetchSrcs_with_res, hE1]
      · simp [execAction, bind, Except.bind, fetchSrcs_with_prog, hE2]
      · simp [execAction, bind, Except.bind, fetchSrcs_with_res, hE1, hE2, hPW]
    | drainDma t2 c2 h2 w2 dst2 =>
      rcases hw2 with ⟨rfl, hc2, hh2, hw2, hs2, hNeL2, hNoIn2, hdram2⟩
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hRes : s.resBuf m2.task
      · rfl
      · simp only [bind, Except.bind]
        cases s.prog.writeBuf dst2.target dst2.port c2 h2 w2 _ <;> simp [execAction, fetchSrcs_with_prog, hE1]
      · simp [execAction, bind, Except.bind, hRes]
      · rename_i v1 outVal
        cases hWr : s.prog.writeBuf dst2.target dst2.port c2 h2 w2 outVal with
        | error e =>
          have hWL2 := writeBuf_with_l2 s.prog (writeRegion s.prog.l2 dst1.port c1 h1 w1 (dst1.port.extent c1 h1 w1) v1) hNeL2 dst2.port c2 h2 w2 outVal
          rw [hWr] at hWL2; simp only [Except.map] at hWL2
          simp [execAction, bind, Except.bind, hRes, hWr, hWL2]
        | ok prog' =>
          have hL2Eq := writeBuf_nonL2_l2 hNeL2 hWr
          have hWL2 := writeBuf_with_l2 s.prog (writeRegion s.prog.l2 dst1.port c1 h1 w1 (dst1.port.extent c1 h1 w1) v1) hNeL2 dst2.port c2 h2 w2 outVal
          rw [hWr] at hWL2; simp only [Except.map] at hWL2
          simp [execAction, bind, Except.bind, hRes, hWr, hWL2, fetchSrcs_with_prog, hE1, hL2Eq]
  | computeDma t1 dstStg1 need1 mk1 =>
    rcases hw1 with ⟨rfl, hstg1⟩
    cases a2 with
    | noop => simp [MicroAction.rank] at hrank
    | load _ _ _ _ _ _ _ _ _ _ _ => simp [MicroAction.rank] at hrank
    | computeL2 _ _ _ _ _ _ _ => simp [MicroAction.rank] at hrank
    | computeDma t2 dstStg2 need2 mk2 =>
      rcases hw2 with ⟨rfl, hstg2⟩
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rfl
      · simp [execAction, bind, Except.bind, fetchSrcs_with_res, hE1]
      · simp [execAction, bind, Except.bind, fetchSrcs_with_res, hE2]
      · simp [execAction, bind, Except.bind, fetchSrcs_with_res, hE1, hE2, poisonRanges_comm, fun_update_comm hne]
    | drainDma t2 c2 h2 w2 dst2 =>
      rcases hw2 with ⟨rfl, hc2, hh2, hw2, hs2, hNeL2, hNoIn2, hdram2⟩
      have hneB : (m2.task == m1.task) = false := beq_false_of_ne hne.symm
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hRes : s.resBuf m2.task
      · rfl
      · simp only [bind, Except.bind]
        cases s.prog.writeBuf dst2.target dst2.port c2 h2 w2 _ <;> simp [execAction, fetchSrcs_with_prog, hE1]
      · simp [execAction, bind, Except.bind, hneB, hRes]
      · rename_i v1 outVal
        have hWL2 := writeBuf_with_l2 s.prog (poisonRanges s.prog.l2 dstStg1.toList) hNeL2 dst2.port c2 h2 w2 outVal
        cases hWr : s.prog.writeBuf dst2.target dst2.port c2 h2 w2 outVal with
        | error e =>
          rw [hWr] at hWL2; simp only [Except.map] at hWL2
          simp [execAction, bind, Except.bind, hneB, hRes, hWr, hWL2]
        | ok prog' =>
          have hL2Eq := writeBuf_nonL2_l2 hNeL2 hWr
          rw [hWr] at hWL2; simp only [Except.map] at hWL2
          simp [execAction, bind, Except.bind, hneB, hRes, hWr, hWL2, fetchSrcs_with_prog, hE1, hL2Eq]
  | drainDma t1 c1 h1 w1 dst1 =>
    rcases hw1 with ⟨rfl, hc1, hh1, hw1, hs1, hNeL2_1, hNoIn1, hdram1⟩
    cases a2 with
    | noop => simp [MicroAction.rank] at hrank
    | load _ _ _ _ _ _ _ _ _ _ _ => simp [MicroAction.rank] at hrank
    | computeL2 _ _ _ _ _ _ _ => simp [MicroAction.rank] at hrank
    | computeDma _ _ _ _ => simp [MicroAction.rank] at hrank
    | drainDma t2 c2 h2 w2 dst2 =>
      rcases hw2 with ⟨rfl, hc2, hh2, hw2, hs2, hNeL2_2, hNoIn2, hdram2⟩
      simp only [execAction]
      cases hR1 : s.resBuf m1.task <;> cases hR2 : s.resBuf m2.task
      · rfl
      · simp only [bind, Except.bind]
        cases s.prog.writeBuf dst2.target dst2.port c2 h2 w2 _ <;> simp [execAction, hR1]
      · simp only [bind, Except.bind]
        cases s.prog.writeBuf dst1.target dst1.port c1 h1 w1 _ <;> simp [execAction, hR2]
      · rename_i v1 v2
        simp only [bind, Except.bind]
        cases hdt1 : dst1.target with
        | l2 => exact absurd hdt1 hNeL2_1
        | inputSurf a sp => exact absurd hdt1 (hNoIn1 a sp)
        | scratch sp1 =>
          cases hdt2 : dst2.target with
          | l2 => exact absurd hdt2 hNeL2_2
          | inputSurf a sp => exact absurd hdt2 (hNoIn2 a sp)
          | scratch sp2 =>
            have hd := dram_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl)
              (Or.inl ⟨sp1, sp2, hdt1, hdt2⟩) hdram1 hdram2
            simp [execAction, hR1, hR2, ProgState.writeBuf, hdt1, hdt2,
              writeRegion_writeRegion_comm s.prog.scratch hs1 hc1 hh1 hw1 hs2 hc2 hh2 hw2 hd]
          | outputSurf a2 sp2 =>
            simp only [ProgState.writeBuf]
            cases hA2 : s.prog.outputs.any (fun q => q.1.sect.addr == a2) <;>
              simp [execAction, hR1, hR2, ProgState.writeBuf, hdt1, hdt2, hA2]
        | outputSurf a1 sp1 =>
          cases hdt2 : dst2.target with
          | l2 => exact absurd hdt2 hNeL2_2
          | inputSurf a sp => exact absurd hdt2 (hNoIn2 a sp)
          | scratch sp2 =>
            simp only [ProgState.writeBuf]
            cases hA1 : s.prog.outputs.any (fun q => q.1.sect.addr == a1) <;>
              simp [execAction, hR1, hR2, ProgState.writeBuf, hdt1, hdt2, hA1]
          | outputSurf a2 sp2 =>
            simp only [ProgState.writeBuf]
            have hAny1 : (s.prog.outputs.map fun q => if q.1.sect.addr == a2 then (q.1, writeRegion q.2 dst2.port c2 h2 w2 (dst2.port.extent c2 h2 w2) v2) else q).any (fun q => q.1.sect.addr == a1) =
                s.prog.outputs.any (fun q => q.1.sect.addr == a1) := by
              apply Bool.eq_iff_iff.mpr
              rw [Array.any_iff_exists, Array.any_iff_exists]
              simp only [Array.size_map, Array.getElem_map]
              constructor
              · rintro ⟨i, hi, hq⟩; refine ⟨i, hi, ?_⟩
                by_cases h : (s.prog.outputs[i].1.sect.addr == a2) = true <;> simpa [h] using hq
              · rintro ⟨i, hi, hq⟩; refine ⟨i, hi, ?_⟩
                by_cases h : (s.prog.outputs[i].1.sect.addr == a2) = true <;> simpa [h] using hq
            have hAny2 : (s.prog.outputs.map fun q => if q.1.sect.addr == a1 then (q.1, writeRegion q.2 dst1.port c1 h1 w1 (dst1.port.extent c1 h1 w1) v1) else q).any (fun q => q.1.sect.addr == a2) =
                s.prog.outputs.any (fun q => q.1.sect.addr == a2) := by
              apply Bool.eq_iff_iff.mpr
              rw [Array.any_iff_exists, Array.any_iff_exists]
              simp only [Array.size_map, Array.getElem_map]
              constructor
              · rintro ⟨i, hi, hq⟩; refine ⟨i, hi, ?_⟩
                by_cases h : (s.prog.outputs[i].1.sect.addr == a1) = true <;> simpa [h] using hq
              · rintro ⟨i, hi, hq⟩; refine ⟨i, hi, ?_⟩
                by_cases h : (s.prog.outputs[i].1.sect.addr == a1) = true <;> simpa [h] using hq
            cases hA1 : s.prog.outputs.any (fun q => q.1.sect.addr == a1) <;>
            cases hA2 : s.prog.outputs.any (fun q => q.1.sect.addr == a2)
            · simp
            · simp only [execAction, hR1, ProgState.writeBuf, hdt1, hA1, hAny1,
                Bool.false_eq_true, ↓reduceIte]
            · simp only [execAction, hR2, ProgState.writeBuf, hdt2, hA2, hAny2,
                Bool.false_eq_true, ↓reduceIte]
            · simp only [execAction, hR1, hR2, ProgState.writeBuf, hdt1, hdt2, hA1, hA2, hAny1, hAny2, ↓reduceIte,
                Except.ok.injEq, MicroProgState.mk.injEq, ProgState.mk.injEq, true_and, and_true]
              rw [Array.map_map, Array.map_map]
              apply Array.map_congr_left
              intro q _
              dsimp only [Function.comp]
              by_cases ha : a1 = a2
              · subst ha
                have hd := dram_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl)
                  (Or.inr ⟨a1, sp1, sp2, hdt1, hdt2⟩) hdram1 hdram2
                by_cases hq : q.1.sect.addr = a1
                · simp [hq, writeRegion_writeRegion_comm q.2 hs1 hc1 hh1 hw1 hs2 hc2 hh2 hw2 hd]
                · simp [hq]
              · by_cases hq1 : q.1.sect.addr = a1
                · simp only [hq1, BEq.refl, ↓reduceIte, beq_false_of_ne ha, Bool.false_eq_true]
                · by_cases hq2 : q.1.sect.addr = a2
                  · simp only [hq2, BEq.refl, ↓reduceIte, beq_false_of_ne (Ne.symm ha), Bool.false_eq_true]
                  · simp only [beq_false_of_ne hq1, beq_false_of_ne hq2, Bool.false_eq_true, ↓reduceIte]

private theorem execAction_comm_distinct
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp} {a1 a2 : MicroAction}
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    (hw1 : ActionWf info surfRes fps[m1.task]! m1 a1)
    (hw2 : ActionWf info surfRes fps[m2.task]! m2 a2)
    (s : MicroProgState) :
    (execAction a1 s >>= execAction a2) = (execAction a2 s >>= execAction a1) := by
  by_cases hle : a1.rank ≤ a2.rank
  · exact execAction_comm_distinct_le hle ht1 ht2 hne hNoConf hw1 hw2 s
  · exact (execAction_comm_distinct_le (by omega) ht2 ht1 hne.symm
      (fun hc => hNoConf (microOpsConflict_symm hc)) hw2 hw1 s).symm

private theorem machineMicroStep_comm_s1_s2
    {ops : Array DecodedTaskOp} {t : Nat} (ht : t < ops.size)
    (hWf : DecodedTaskOpWf ops[t]) (s : MicroProgState) :
    (machineMicroStep ops (.s1 t) s >>= machineMicroStep ops (.s2 t)) =
    (machineMicroStep ops (.s2 t) s >>= machineMicroStep ops (.s1 t)) := by
  have hAt : ops[t]? = some ops[t] := by simp [ht]
  cases hOp : ops[t] with
  | oneSrc _ _ _ _ _ _ _ _ =>
    have h2 : ∀ st, machineMicroStep ops (.s2 t) st = .ok st := fun st => by
      simp [machineMicroStep, MicroOp.task, hAt, hOp]
    rw [h2 s]; cases h1 : machineMicroStep ops (.s1 t) s <;> simp [bind, Except.bind, h2, h1]
  | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have h2 : ∀ st, machineMicroStep ops (.s2 t) st = .ok st := fun st => by
      simp [machineMicroStep, MicroOp.task, hAt, hOp]
    rw [h2 s]; cases h1 : machineMicroStep ops (.s1 t) s <;> simp [bind, Except.bind, h2, h1]
  | twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst stg1 stg2 dstStg bop =>
    rw [hOp] at hWf
    rcases hWf with ⟨hc0, hh0, hw0, hc1, hh1, hw1, hc2, hh2, hw2, hs1, hs2, _,
      _, _, _, _, _, _, _, _, _, hL2⟩
    have hRL12 := readLoad_with_l2 (c := c) (h := h) (w := w) (st := s.prog)
      (l2' := poisonRanges s.prog.l2 stg1.toList)
      (coordMap := fun a b d => (bcastIdx c2 a, bcastIdx h2 b, bcastIdx w2 d))
      hs2 (fun a ha b hb d hd => ⟨bcastIdx_lt hc0 hc2 ha, bcastIdx_lt hh0 hh2 hb, bcastIdx_lt hw0 hw2 hd⟩)
      (fun ht2l2 i hlo hhi => by
        apply poisonRanges_getD_outside; intro r hr
        cases hsr : stg1 with
        | none => rw [hsr] at hr; cases hr
        | some r0 =>
          rw [hsr] at hr; simp at hr; subst hr
          have hd := checkIntraTaskL2_pairs hL2 (l1 := (l2AccessOfRegion src1 c1 h1 w1 false).toList)
            (l2 := { range := { lo := src2.port.base, hi := src2.port.base + src2.port.extent c2 h2 w2 }, isWrite := false } ::
                   ((stg2.map fun r => { range := r, isWrite := true : L2Access }).toList ++
                    (l2AccessOfRegion dst c h w true).toList ++
                    (dstStg.map fun r => { range := r, isWrite := true : L2Access }).toList))
            (a := { range := r, isWrite := true })
            (b := { range := { lo := src2.port.base, hi := src2.port.base + src2.port.extent c2 h2 w2 }, isWrite := false })
            (by simp [twoSrcL2Accesses, hsr, l2AccessOfRegion, ht2l2, List.append_assoc])
            (List.mem_cons_self ..) (Or.inl rfl)
          dsimp only at hd hlo hhi
          unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
          omega)
    have hRL21 := readLoad_with_l2 (c := c) (h := h) (w := w) (st := s.prog)
      (l2' := poisonRanges s.prog.l2 stg2.toList)
      (coordMap := fun a b d => (bcastIdx c1 a, bcastIdx h1 b, bcastIdx w1 d))
      hs1 (fun a ha b hb d hd => ⟨bcastIdx_lt hc0 hc1 ha, bcastIdx_lt hh0 hh1 hb, bcastIdx_lt hw0 hw1 hd⟩)
      (fun ht1l2 i hlo hhi => by
        apply poisonRanges_getD_outside; intro r hr
        cases hsr : stg2 with
        | none => rw [hsr] at hr; cases hr
        | some r0 =>
          rw [hsr] at hr; simp at hr; subst hr
          have hd := checkIntraTaskL2_pairs hL2 (l1 := [])
            (l2 := (stg1.map fun r => { range := r, isWrite := true : L2Access }).toList ++
                   (l2AccessOfRegion src2 c2 h2 w2 false).toList ++
                   ({ range := r, isWrite := true } ::
                    ((l2AccessOfRegion dst c h w true).toList ++
                     (dstStg.map fun r => { range := r, isWrite := true : L2Access }).toList)))
            (a := { range := { lo := src1.port.base, hi := src1.port.base + src1.port.extent c1 h1 w1 }, isWrite := false })
            (b := { range := r, isWrite := true })
            (by simp [twoSrcL2Accesses, hsr, l2AccessOfRegion, ht1l2, List.append_assoc])
            (by simp) (Or.inr rfl)
          dsimp only at hd hlo hhi
          unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
          omega)
    have hStep1 : ∀ st, machineMicroStep ops (.s1 t) st =
        match readLoad st.prog c h w src1 (fun a b d => (bcastIdx c1 a, bcastIdx h1 b, bcastIdx w1 d)) with
        | .error e => .error e
        | .ok rd => .ok { st with
            prog := { st.prog with l2 := poisonRanges st.prog.l2 stg1.toList }
            src1Buf := fun k => if k == t then some rd else st.src1Buf k } := by
      intro st; simp only [machineMicroStep, MicroOp.task, hAt, hOp, readLoad]
      cases st.prog.readBuf src1.target with
      | error _ => rfl
      | ok srcBuf => dsimp only; split <;> rfl
    have hStep2 : ∀ st, machineMicroStep ops (.s2 t) st =
        match readLoad st.prog c h w src2 (fun a b d => (bcastIdx c2 a, bcastIdx h2 b, bcastIdx w2 d)) with
        | .error e => .error e
        | .ok rd => .ok { st with
            prog := { st.prog with l2 := poisonRanges st.prog.l2 stg2.toList }
            src2Buf := fun k => if k == t then some rd else st.src2Buf k } := by
      intro st; simp only [machineMicroStep, MicroOp.task, hAt, hOp, readLoad]
      cases st.prog.readBuf src2.target with
      | error _ => rfl
      | ok srcBuf => dsimp only; split <;> rfl
    rw [hStep1 s, hStep2 s]
    cases hE1 : readLoad s.prog c h w src1 (fun a b d => (bcastIdx c1 a, bcastIdx h1 b, bcastIdx w1 d)) <;>
    cases hE2 : readLoad s.prog c h w src2 (fun a b d => (bcastIdx c2 a, bcastIdx h2 b, bcastIdx w2 d))
    · rw [readLoad_error_eq hE1, readLoad_error_eq hE2]; rfl
    · simp [bind, Except.bind, hStep1, hRL21, hE1]
    · simp [bind, Except.bind, hStep2, hRL12, hE2]
    · simp [bind, Except.bind, hStep1, hStep2, hRL12, hRL21, hE1, hE2, poisonRanges_comm]

/-- Concrete `FootprintRespecting` instance for `machineMicroStep ops` over all `MicroProgState`s. -/
theorem machineMicroStep_footprintRespecting
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {ops : Array DecodedTaskOp} {fps : Array VerifiedTaskFootprint}
    (hSz : ops.size = fps.size)
    (hWf : ∀ i (hi : i < ops.size), DecodedTaskOpWf ops[i])
    (hFp : ∀ i (hi : i < ops.size), TaskOpWithinFootprint info surfRes i ops[i] (fps[i]'(by omega))) :
    FootprintRespecting fps (machineMicroStep ops) := by
  intro m1 m2 hNoConf s
  by_cases h1 : m1.task < ops.size
  · by_cases h2 : m2.task < ops.size
    · by_cases heq : m1.task = m2.task
      · have hPh : (m1.phase = 0 ∧ m2.phase = 1) ∨ (m1.phase = 1 ∧ m2.phase = 0) := by
          by_cases hP : (m1.phase = 0 ∧ m2.phase = 1) ∨ (m1.phase = 1 ∧ m2.phase = 0)
          · exact hP
          · exfalso; exact hNoConf (Or.inl ⟨heq, hP⟩)
        rcases hPh with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · cases m1 <;> cases m2 <;> simp [MicroOp.phase, MicroOp.task] at hp1 hp2 heq
          subst heq
          exact machineMicroStep_comm_s1_s2 h1 (hWf _ h1) s
        · cases m1 <;> cases m2 <;> simp [MicroOp.phase, MicroOp.task] at hp1 hp2 heq
          subst heq
          exact (machineMicroStep_comm_s1_s2 h1 (hWf _ h1) s).symm
      · obtain ⟨a1, hEq1, hAw1⟩ := action_of_microStep hSz hWf hFp m1 h1
        obtain ⟨a2, hEq2, hAw2⟩ := action_of_microStep hSz hWf hFp m2 h2
        have hL : (machineMicroStep ops m1 s >>= machineMicroStep ops m2) =
            (execAction a1 s >>= execAction a2) := by
          rw [hEq1 s]; cases execAction a1 s <;> simp [bind, Except.bind, hEq2]
        have hR : (machineMicroStep ops m2 s >>= machineMicroStep ops m1) =
            (execAction a2 s >>= execAction a1) := by
          rw [hEq2 s]; cases execAction a2 s <;> simp [bind, Except.bind, hEq1]
        rw [hL, hR]
        exact execAction_comm_distinct (by omega) (by omega) heq hNoConf hAw1 hAw2 s
    · have hNone : ops[m2.task]? = none := by simp [Nat.not_lt.mp h2]
      have hStep2 : ∀ st, machineMicroStep ops m2 st = .ok st := fun st => by
        simp [machineMicroStep, hNone]
      rw [hStep2 s]; cases hM1 : machineMicroStep ops m1 s <;> simp [bind, Except.bind, hStep2, hM1]
  · have hNone : ops[m1.task]? = none := by simp [Nat.not_lt.mp h1]
    have hStep1 : ∀ st, machineMicroStep ops m1 st = .ok st := fun st => by
      simp [machineMicroStep, hNone]
    rw [hStep1 s]; cases hM2 : machineMicroStep ops m2 s <;> simp [bind, Except.bind, hStep1, hM2]

-- ============================================================================
-- 4. Verifier Extraction Helpers (Matching `Vane.Verify` by Definitional Equality)
-- ============================================================================

/-- Definitional mirror of `Vane.Verify`'s private `findSurfaceIndex`. -/
private def myFindSurfaceIndex (info : HwxInfo) (surf : ValidatedSurface) : Nat := Id.run do
  for i in [:info.surfaces.size] do
    if info.surfaces[i]!.sect.addr == surf.sect.addr then
      return i
  return 0

/-- Surface-to-`BarResource` map definitionally matching `Vane.Verify`. -/
private def mySurfRes (info : HwxInfo) (s : ValidatedSurface) : BarResource :=
  BarResource.surface (myFindSurfaceIndex info s) s.shortName

private theorem ex_throw_ite {α : Type} {c : Bool} {msg : String} {k : Unit → Except String α} {r : α}
    (h : (if c = true then (throw msg >>= k) else k ()) = .ok r) :
    c = false ∧ k () = .ok r := by
  cases c with
  | true => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  | false => exact ⟨rfl, h⟩

private theorem ex_throw_prop_ite {α : Type} {P : Prop} [Decidable P] {msg : String}
    {k : Unit → Except String α} {r : α}
    (h : (if P then (throw msg >>= k) else k ()) = .ok r) :
    ¬ P ∧ k () = .ok r := by
  by_cases hP : P
  · simp [hP, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hP, ↓reduceIte] at h; exact ⟨hP, h⟩

private theorem reg_eq_find {ws : Array DecodedWrite} {addr : Nat} {name : String} {v : UInt32}
    (h : reg ws addr name = .ok v) :
    ∃ w, ws.find? (fun w => w.byteAddr == addr) = some w ∧ w.value = v := by
  unfold reg at h
  cases hf : ws.find? (fun w => w.byteAddr == addr) with
  | none => simp [hf] at h
  | some w => simp [hf] at h; exact ⟨w, rfl, h⟩

private theorem myRequireDecodedWrite_ok {ws : Array DecodedWrite} {addr : Nat} {lbl : String}
    {w : DecodedWrite}
    (h : (match ws.find? (fun w => w.byteAddr == addr) with
          | some w => pure w
          | none => (throw s!"missing required register {lbl} ({toHex addr})" : Except String DecodedWrite)) = .ok w) :
    ws.find? (fun w => w.byteAddr == addr) = some w := by
  cases hf : ws.find? (fun w => w.byteAddr == addr) with
  | none => simp [hf, throw, throwThe, MonadExceptOf.throw] at h
  | some w0 => simp [hf, pure, Except.pure] at h; subst h; rfl

private theorem find_eq_none_of_known_regs {ws : Array DecodedWrite} {known : List Nat} {addr : Nat}
    (hAll : ws.find? (fun w => !known.contains w.byteAddr) = none)
    (hNotIn : known.contains addr = false) :
    ws.find? (fun w => w.byteAddr == addr) = none := by
  cases hf : ws.find? (fun w => w.byteAddr == addr) with
  | none => rfl
  | some w =>
    have hMem : w ∈ ws := Array.mem_of_find?_eq_some hf
    have hAddr : w.byteAddr = addr := by
      have hp := Array.find?_some hf; simpa using hp
    have hNone := Array.find?_eq_none.mp hAll w hMem
    rw [hAddr, hNotIn] at hNone
    exact False.elim (hNone rfl)

private theorem array_find?_eq_some_of_mem_addr {arr : Array ValidatedSurface} {vm : UInt64} {s : ValidatedSurface}
    (hf : arr.find? (fun x => x.sect.addr == vm) = some s) :
    arr.find? (fun x => x.sect.addr == s.sect.addr) = some s := by
  have hp := Array.find?_some hf
  have heq : s.sect.addr = vm := by simpa using hp
  rw [heq]; exact hf

private theorem resolveBarTarget_surface_find {info : HwxInfo} {slot : UInt8} {s : ValidatedSurface}
    (h : resolveBarTarget info slot = .ok (.surface s)) :
    info.surfaces.find? (fun x => x.sect.addr == s.sect.addr) = some s := by
  unfold resolveBarTarget at h
  obtain ⟨vm, _, h⟩ := ex_bind_mf h
  cases h0 : (vm == 0) with
  | true => simp [h0, pure, Except.pure] at h
  | false =>
    simp only [h0, Bool.false_eq_true, ↓reduceIte] at h
    cases hf : info.surfaces.find? (fun x => x.sect.addr == vm) with
    | some surf =>
      simp only [hf, pure, Except.pure] at h
      cases h
      exact array_find?_eq_some_of_mem_addr hf
    | none =>
      simp only [hf] at h
      cases hk : info.kernelSection with
      | some kSec =>
        cases hkEq : (kSec.addr == vm) <;> cases hs : info.scratchSection with
        | none => simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
        | some sSec =>
          cases hsEq : (sSec.addr == vm) <;>
            simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      | none =>
        cases hs : info.scratchSection with
        | none => simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
        | some sSec =>
          cases hsEq : (sSec.addr == vm) <;>
            simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

private def myRequireDecodedWrite (writes : Array DecodedWrite) (addr : Nat) (label : String) :
    Except String DecodedWrite :=
  match writes.find? (fun w => w.byteAddr == addr) with
  | some w => pure w
  | none => throw s!"missing required register {label} ({toHex addr})"

private def myResolveBasePair (info : HwxInfo) (writes : Array DecodedWrite)
    (loAddr hiAddr : Nat) (loName hiName prefixMsg : String) :
    Except String (UInt8 × BarTarget × Nat × Nat) := do
  let wLo ← myRequireDecodedWrite writes loAddr loName
  let wHi ← myRequireDecodedWrite writes hiAddr hiName
  let some loSlot := wLo.barSlot
    | throw s!"{prefixMsg}: {loName} ({toHex loAddr}) must carry a BAR slot"
  let some hiSlot := wHi.barSlot
    | throw s!"{prefixMsg}: {hiName} ({toHex hiAddr}) must carry a BAR slot"
  if loSlot != hiSlot then
    throw s!"{prefixMsg}: {loName}/{hiName} BAR slot mismatch ({loSlot} != {hiSlot})"
  let target ← resolveBarTarget info loSlot
  let fullOff : Nat := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
  pure (loSlot, target, fullOff, wLo.payloadOffset)

private theorem myResolveBasePair_ok {info : HwxInfo} {ws : Array DecodedWrite}
    {loAddr hiAddr : Nat} {loName hiName prefixMsg : String}
    {slot : UInt8} {tgt : BarTarget} {off pOff : Nat}
    (h : myResolveBasePair info ws loAddr hiAddr loName hiName prefixMsg = .ok (slot, tgt, off, pOff)) :
    ∃ wLo wHi,
      ws.find? (fun w => w.byteAddr == loAddr) = some wLo ∧
      ws.find? (fun w => w.byteAddr == hiAddr) = some wHi ∧
      wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
      resolveBarTarget info slot = .ok tgt ∧
      off = (wHi.value.toNat <<< 32) ||| wLo.value.toNat := by
  unfold myResolveBasePair at h
  obtain ⟨wLo, hLo, h⟩ := ex_bind_mf h
  obtain ⟨wHi, hHi, h⟩ := ex_bind_mf h
  have hfLo := myRequireDecodedWrite_ok hLo
  have hfHi := myRequireDecodedWrite_ok hHi
  cases hSLo : wLo.barSlot with
  | none => simp [hSLo, throw, throwThe, MonadExceptOf.throw] at h
  | some loS =>
    simp only [hSLo] at h
    cases hSHi : wHi.barSlot with
    | none => simp [hSHi, throw, throwThe, MonadExceptOf.throw] at h
    | some hiS =>
      simp only [hSHi] at h
      have ⟨hNe, h⟩ := ex_throw_ite h
      have hSEq : loS = hiS := by simpa using hNe
      obtain ⟨tgt0, hRes, hPure⟩ := ex_bind_mf h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
      rcases hPure with ⟨rfl, rfl, rfl, _⟩
      exact ⟨wLo, wHi, hfLo, hfHi, hSLo, by rw [hSHi, ← hSEq], hRes, rfl⟩

private def myDecodeResPortCfg (word : UInt32) (isFirst isLast : Bool) (prefixMsg : String) :
    Except String (Bool × Bool) := do
  let mode ← decodeFieldChecked resCfgMultiLayout word "mode"
  let direct ← decodeFieldChecked resCfgMultiLayout word "direct"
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
  if isLast && isL2 then
    throw s!"{prefixMsg}: final task resCfg must use DMA mode=2 (cannot leave output L2-resident)"
  if isL2 && direct != 0 then
    throw s!"{prefixMsg}: resCfg in L2-resident mode=0 must have direct=0"
  if isFirst then
    if waitNe4 != 1 || waitNe5 != 1 || waitPe20 != 1 || waitPe22 != 1 then
      throw s!"{prefixMsg}: first-task resCfg {toHex word.toNat} missing first-task mask bits"
  else
    if waitNe4 != 0 || waitNe5 != 0 || waitPe20 != 0 || waitPe22 != 0 then
      throw s!"{prefixMsg}: resCfg on taskId > 0 must clear wait bits ({toHex word.toNat})"
  pure (isL2, direct == 1)

private theorem myDecodeResPortCfg_ok {word : UInt32} {isFirst isLast : Bool} {prefixMsg : String}
    {resIsL2 direct : Bool}
    (h : myDecodeResPortCfg word isFirst isLast prefixMsg = .ok (resIsL2, direct)) :
    ∃ mode directU,
      decodeFieldChecked resCfgMultiLayout word "mode" = .ok mode ∧
      decodeFieldChecked resCfgMultiLayout word "direct" = .ok directU ∧
      resIsL2 = (mode == portModeL2) ∧ direct = (directU == 1) := by
  unfold myDecodeResPortCfg at h
  obtain ⟨mode, hMode, h⟩ := ex_bind_mf h
  obtain ⟨directU, hDir, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  have ⟨_, h⟩ := ex_throw_ite h
  have ⟨_, h⟩ := ex_throw_ite h
  have ⟨_, h⟩ := ex_throw_ite h
  have ⟨_, h⟩ := ex_throw_ite h
  have ⟨_, h⟩ := ex_throw_ite h
  cases isFirst with
  | true =>
    simp only [↓reduceIte] at h
    have ⟨_, h⟩ := ex_throw_ite h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨mode, directU, hMode, hDir, h.1.symm, h.2.symm⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have ⟨_, h⟩ := ex_throw_ite h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨mode, directU, hMode, hDir, h.1.symm, h.2.symm⟩

private def myVerifyDmaStridesAndBounds
    (writes : Array DecodedWrite) (c h w baseOff cap : Nat) (isSurface : Bool)
    (rowAddr planeAddr : Nat) (rowName planeName dirLabel targetLabel prefixMsg : String) :
    Except String (Nat × WriteCoverage) := do
  if baseOff % 64 != 0 then
    throw s!"{prefixMsg}: {dirLabel} {targetLabel} base offset {toHex baseOff} is not {64}-byte aligned"
  let rowStride ← match writes.find? (fun w => w.byteAddr == rowAddr) with
    | some wr =>
      let rs := wr.value.toNat
      if rs < 2 * w || rs % 64 != 0 then
        throw s!"{prefixMsg}: {dirLabel} row stride {rowName} ({rs}) must be >= {2 * w} and {64}-byte aligned"
      pure rs
    | none =>
      if h == 1 then pure (alignUp (2 * w) 64)
      else throw s!"{prefixMsg}: missing required register {rowName} ({toHex rowAddr}) for H={h} > 1"
  let planeStride ← match writes.find? (fun w => w.byteAddr == planeAddr) with
    | some wp =>
      let ps := wp.value.toNat
      if ps < h * rowStride then
        throw s!"{prefixMsg}: {dirLabel} plane stride ({planeName}={ps}) < H * rowStride ({h * rowStride})"
      pure ps
    | none =>
      if c == 1 then pure (h * rowStride)
      else throw s!"{prefixMsg}: missing required register {planeName} ({toHex planeAddr}) for C={c} > 1"
  let extent := if c == 0 || h == 0 then 0 else (c - 1) * planeStride + h * rowStride
  if extent == 0 || baseOff + extent > cap then
    throw s!"{prefixMsg}: {dirLabel} range [{toHex baseOff}, {toHex (baseOff + extent)}) exceeds {targetLabel} capacity {cap}"
  if isSurface && c > 1 && planeStride > 0 && (baseOff % planeStride) + h * rowStride > planeStride then
    throw s!"{prefixMsg}: {dirLabel} {targetLabel} plane bleed: (baseOff % planeStride) ({toHex (baseOff % planeStride)}) + H * rowStride ({h * rowStride}) > planeStride ({planeStride})"
  let cov := classifyStridedWriteCoverage 1 1 c h w baseOff 0 0 planeStride rowStride
  pure (extent, cov)

private theorem ex_throw_ite_prop {α : Type} {p : Prop} [Decidable p]
    {e : String} {k : Unit → Except String α} {r : α}
    (h : (if p then throw e >>= k else k ()) = .ok r) :
    ¬ p ∧ k () = .ok r := by
  by_cases hp : p
  · simp [hp, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · exact ⟨hp, by simpa [hp] using h⟩

private theorem myVerifyDmaStridesAndBounds_extent_ge
    {ws : Array DecodedWrite} {c h w cV hV wV baseOff cap : Nat} {isSurface : Bool}
    {rowAddr planeAddr : Nat} {rowName planeName dirLabel targetLabel prefixMsg : String}
    {ext : Nat} {cov : WriteCoverage} {p : MemPort} {wr wp : DecodedWrite}
    (hVer : myVerifyDmaStridesAndBounds ws cV hV wV baseOff cap isSurface
      rowAddr planeAddr rowName planeName dirLabel targetLabel prefixMsg = .ok (ext, cov))
    (hRow : ws.find? (fun w => w.byteAddr == rowAddr) = some wr)
    (hPlane : ws.find? (fun w => w.byteAddr == planeAddr) = some wp)
    (hLay : p.layout = .chw)
    (hRowEq : p.rowStride = wr.value.toNat)
    (hPlaneEq : p.chanStride = wp.value.toNat)
    (hStr : mfPortStridesOk p c h w)
    (hc0 : 0 < c) (hh0 : 0 < h)
    (hcLe : c ≤ cV) (hhLe : h ≤ hV) (_hwLe : w ≤ wV) :
    p.extent c h w ≤ ext := by
  unfold myVerifyDmaStridesAndBounds at hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer
  dsimp -zeta only at hVer
  extract_lets -underBinder +onlyGivenNames jpRow at hVer
  rw [hRow] at hVer
  have ⟨hRowOk, hVer1⟩ := ex_throw_ite hVer
  obtain ⟨rs, hRsEq, hVer1⟩ := ex_bind_mf hVer1
  cases hRsEq
  dsimp -zeta only [jpRow] at hVer1
  extract_lets -underBinder +onlyGivenNames jpPlane at hVer1
  rw [hPlane] at hVer1
  have hVer2 : jpPlane wp.value.toNat = .ok (ext, cov) := by
    by_cases hPsLt : wp.value.toNat < hV * wr.value.toNat
    · simp [hPsLt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer1
    · simp only [hPsLt, ↓reduceIte] at hVer1
      obtain ⟨ps, hPsEq, hVer1⟩ := ex_bind_mf hVer1
      cases hPsEq; exact hVer1
  dsimp -zeta only [jpPlane] at hVer2
  have ⟨_, hVer2⟩ := ex_throw_ite hVer2
  have ⟨_, hVer2⟩ := ex_throw_ite hVer2
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hVer2
  have hExtEq : ext = (cV - 1) * wp.value.toNat + hV * wr.value.toNat := by
    have h0 : (cV == 0 || hV == 0) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; constructor <;> omega
    rw [h0] at hVer2; exact hVer2.1.symm
  unfold mfPortStridesOk at hStr
  rw [hLay] at hStr
  rcases hStr with ⟨_, hRowDvd, hPlaneDvd, hRowGe, _⟩
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq] at hRowOk
  have hRowGeW : 2 * w ≤ wr.value.toNat := by omega
  have hRawLe : 2 * w + (h - 1) * wr.value.toNat + (c - 1) * wp.value.toNat ≤
      (cV - 1) * wp.value.toNat + hV * wr.value.toNat := by
    have h1 : 2 * w + (h - 1) * wr.value.toNat ≤ h * wr.value.toNat := by
      have : h * wr.value.toNat = wr.value.toNat + (h - 1) * wr.value.toNat := by
        cases h with
        | zero => omega
        | succ h' => simp [Nat.succ_mul, Nat.add_comm]
      omega
    have h2 : h * wr.value.toNat ≤ hV * wr.value.toNat := Nat.mul_le_mul_right _ hhLe
    have h3 : (c - 1) * wp.value.toNat ≤ (cV - 1) * wp.value.toNat := Nat.mul_le_mul_right _ (by omega)
    omega
  have hDvd : ((cV - 1) * wp.value.toNat + hV * wr.value.toNat) % 64 = 0 := by
    rw [← hRowEq, ← hPlaneEq]
    have h1 : (cV - 1) * p.chanStride % 64 = 0 := by rw [Nat.mul_mod, hPlaneDvd]; simp
    have h2 : hV * p.rowStride % 64 = 0 := by rw [Nat.mul_mod, hRowDvd]; simp
    omega
  rw [MemPort.extent, hLay, hRowEq, hPlaneEq, hExtEq]
  exact alignUp64_le_of_le_dvd hRawLe hDvd

private def myVerifyConvGeometry
    (fullH fullW kh kw sy sx hout wout pt pl : Nat) : Except String (Nat × Nat) := do
  if hout == 0 || wout == 0 then
    throw s!"{kh}x{kw} spatial geometry mismatch: Hout={hout}, Wout={wout} must be >= 1"
  if pt >= kh || pl >= kw then
    throw s!"{kh}x{kw} spatial geometry mismatch: pad (pt={pt}, pl={pl}) must satisfy pt < {kh}, pl < {kw}"
  if kh == 2 && pt == 0 && (hout - 1) * sy + 2 > fullH then
    throw s!"{kh}x{kw} spatial geometry mismatch: kh=2 with pt=0 and bottom overhang ((Hout-1)*sy+2={(hout - 1) * sy + 2} > H={fullH}) is forbidden"
  if kw == 2 && pl == 0 && (wout - 1) * sx + 2 > fullW then
    throw s!"{kh}x{kw} spatial geometry mismatch: kw=2 with pl=0 and right overhang ((Wout-1)*sx+2={(wout - 1) * sx + 2} > W={fullW}) is forbidden"
  let mut hOk := false
  for pb in [:kh] do
    if fullH + pt + pb >= kh && (fullH + pt + pb - kh) / sy + 1 == hout then
      hOk := true
  let mut wOk := false
  for pr in [:kw] do
    if fullW + pl + pr >= kw && (fullW + pl + pr - kw) / sx + 1 == wout then
      wOk := true
  if !hOk || !wOk then
    throw s!"{kh}x{kw} spatial geometry mismatch: input=({fullH}x{fullW}), stride=({sy}x{sx}), output=({hout}x{wout}), pad=(pt={pt}, pl={pl}) has no valid pb < {kh}, pr < {kw}"
  let rkW := alignUp kw sx
  let rkH := alignUp kh sy
  let expWin := if sx == 1 then fullW else min fullW ((wout - 1) * sx + rkW - pl)
  let expHin := if sy == 1 then fullH else min fullH ((hout - 1) * sy + rkH - pt)
  pure (expWin, expHin)

private theorem myVerifyConvGeometry_le
    {fullH fullW kh kw sy sx hout wout pt pl expWin expHin : Nat}
    (h : myVerifyConvGeometry fullH fullW kh kw sy sx hout wout pt pl = .ok (expWin, expHin)) :
    expWin ≤ fullW ∧ expHin ≤ fullH := by
  unfold myVerifyConvGeometry at h
  have ⟨_, h⟩ := ex_throw_ite h
  have ⟨_, h⟩ := ex_throw_ite h
  have ⟨_, h⟩ := ex_throw_ite h
  have ⟨_, h⟩ := ex_throw_ite h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  obtain ⟨_, _, h⟩ := ex_bind_mf h
  have ⟨_, h⟩ := ex_throw_ite h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨hW, hH⟩
  constructor
  · rw [← hW]; split <;> omega
  · rw [← hH]; split <;> omega

private theorem forIn_list_mono_max {α : Type} (f1 f2 : α → Nat)
    (hf : ∀ x, f1 x ≤ f2 x) :
    ∀ (l : List α) (b1 b2 : Nat), b1 ≤ b2 →
      (Id.run (forIn l b1 (fun x b => pure (ForInStep.yield (if f1 x > b then f1 x else b))))) ≤
      (Id.run (forIn l b2 (fun x b => pure (ForInStep.yield (if f2 x > b then f2 x else b)))))
  | [], b1, b2, hle => by simpa [Id.run, pure] using hle
  | x :: xs, b1, b2, hle => by
    simp only [Id.run, List.forIn_cons, pure, bind]
    have hx := hf x
    apply forIn_list_mono_max f1 f2 hf xs
    split <;> split <;> omega

private theorem convInRows_mono {kh kw h1 h2 sy sx pt hout th : Nat} (hle : h1 ≤ h2) :
    convInRows kh kw h1 sy sx pt hout th ≤ convInRows kh kw h2 sy sx pt hout th := by
  unfold convInRows
  simp only [Id.run]
  cases h0 : (th == 0 || hout == 0) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases h11 : (kh == 1 && kw == 1 && sx == 1 && sy == 1) with
    | true => simp only [↓reduceIte, pure]; omega
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hStepEq : ∀ h,
          forIn [:convCeilDiv hout th] (0 : Nat)
            (fun i r =>
              let y0 := i * th
              let y1 := min hout (y0 + th)
              if y1 > y0 then
                let hi := min h ((y1 - 1) * sy + alignUp kh sy - pt)
                let lo := y0 * sy - pt
                let rows := hi - lo
                if rows > r then (pure (ForInStep.yield rows) : Id _) else pure (ForInStep.yield r)
              else pure (ForInStep.yield r)) =
          forIn (List.range' 0 (convCeilDiv hout th) 1) (0 : Nat)
            (fun i b =>
              let v := if min hout (i * th + th) > i * th then
                  min h ((min hout (i * th + th) - 1) * sy + alignUp kh sy - pt) - (i * th * sy - pt)
                else 0
              pure (ForInStep.yield (if v > b then v else b))) := by
        intro h
        rw [Std.Legacy.Range.forIn_eq_forIn_range']
        have hSz : [:convCeilDiv hout th].size = convCeilDiv hout th := by
          simp [Std.Legacy.Range.size]
        rw [hSz]
        congr 1; funext i b
        dsimp only
        by_cases hgt : min hout (i * th + th) > i * th
        · simp only [hgt, ↓reduceIte]; split <;> rfl
        · simp only [hgt, ↓reduceIte, show ¬(0 > b) by omega]
      change (Id.run (forIn [:convCeilDiv hout th] (0 : Nat) _)) ≤
             (Id.run (forIn [:convCeilDiv hout th] (0 : Nat) _))
      rw [hStepEq h1, hStepEq h2]
      exact forIn_list_mono_max
        (fun i => if min hout (i * th + th) > i * th then
          min h1 ((min hout (i * th + th) - 1) * sy + alignUp kh sy - pt) - (i * th * sy - pt) else 0)
        (fun i => if min hout (i * th + th) > i * th then
          min h2 ((min hout (i * th + th) - 1) * sy + alignUp kh sy - pt) - (i * th * sy - pt) else 0)
        (fun i => by split <;> omega)
        _ 0 0 (Nat.le_refl 0)

private theorem neCommonLayout_implies_neViewCommon {w : UInt32} {f : UInt32}
    (hF : decodeFieldChecked neCommonLayout w "F" = .ok f)
    (hWide : decodeFieldChecked neCommonLayout w "wide3x3" = .ok 0) :
    decodeFieldChecked neViewCommonLayout w "transposeOut" = .ok 0 ∧
    decodeFieldChecked neViewCommonLayout w "F" = .ok f := by
  have hValC : validateWordLayout neCommonLayout = .ok 0x083f77ff := rfl
  have hValV : validateWordLayout neViewCommonLayout = .ok 0x303f77ff := rfl
  unfold decodeFieldChecked at hF hWide ⊢
  obtain ⟨⟨⟩, hVC, hF⟩ := ex_bind_mf hF
  obtain ⟨⟨⟩, _, hWide⟩ := ex_bind_mf hWide
  unfold validateWordBits at hVC ⊢
  rw [hValC] at hVC
  rw [hValV]
  dsimp only [bind, Except.bind] at hVC ⊢
  have hUnused : ((w &&& ~~~(0x083f77ff : UInt32)) != 0) = false := by
    split at hVC
    · cases hVC
    · split at hVC
      · cases hVC
      · rename_i hU; simpa using hU
  have hNotC : (~~~(0x083f77ff : UInt32)) = 0xf7c08800 := by decide
  have hNotV : (~~~(0x303f77ff : UInt32)) = 0xcfc08800 := by decide
  rw [hNotC] at hUnused
  rw [hNotV]
  simp only [bne_eq_false_iff_eq] at hUnused
  have hBit27 : ((w >>> 27) &&& 1) = 0 := by
    have hff : findBitField? neCommonLayout.fields.toList "wide3x3" =
        some { name := "wide3x3", lo := 27, width := 1 } := by decide
    rw [hff] at hWide
    simpa [decodeField] using hWide
  have hUnusedV : (w &&& (0xcfc08800 : UInt32)) = 0 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (w &&& (0xcfc08800 : UInt32)).toNat = (0 : UInt32).toNat
    apply Nat.eq_of_testBit_eq
    intro i
    have hu := congrArg (fun x : UInt32 => x.toNat.testBit i) hUnused
    have h27 := congrArg (fun x : UInt32 => x.toNat.testBit 0) hBit27
    simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight] at hu h27 ⊢
    by_cases hlt : i < 32
    · by_cases h27eq : i = 27
      · subst h27eq
        have h1 : (1 : Nat).testBit 0 = true := by decide
        have h27z : (27 : Nat) % 32 = 27 := by decide
        rw [show (27 : UInt32).toNat = 27 from rfl, h27z, Nat.add_zero,
          show (1 : UInt32).toNat = 1 from rfl, show (0 : UInt32).toNat = 0 from rfl,
          h1, Bool.and_true, Nat.zero_testBit] at h27
        rw [show (0 : UInt32).toNat = 0 from rfl, Nat.zero_testBit, h27, Bool.false_and]
      · have hMaskImp : (0xcfc08800 : Nat).testBit i = true → (0xf7c08800 : Nat).testBit i = true := by
          have : ∀ (j : Fin 32), j.val ≠ 27 → (0xcfc08800 : Nat).testBit j.val = true →
              (0xf7c08800 : Nat).testBit j.val = true := by decide
          exact this ⟨i, hlt⟩ h27eq
        cases hm : (0xcfc08800 : Nat).testBit i
        · simp [show (0xcfc08800 : UInt32).toNat = 0xcfc08800 from rfl, show (0 : UInt32).toNat = 0 from rfl, hm]
        · have hm2 := hMaskImp hm
          rw [show (0xf7c08800 : UInt32).toNat = 0xf7c08800 from rfl, show (0 : UInt32).toNat = 0 from rfl,
            hm2, Bool.and_true, Nat.zero_testBit] at hu
          simp [show (0xcfc08800 : UInt32).toNat = 0xcfc08800 from rfl, show (0 : UInt32).toNat = 0 from rfl, hu]
    · have hGe : (0xcfc08800 : Nat).testBit i = false := Nat.testBit_lt_two_pow (by
        have h32 : 2 ^ 32 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      simp [show (0xcfc08800 : UInt32).toNat = 0xcfc08800 from rfl, show (0 : UInt32).toNat = 0 from rfl, hGe]
  have hBit28 : ((w >>> 28) &&& 1) = 0 := by
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change ((w >>> 28) &&& (1 : UInt32)).toNat = (0 : UInt32).toNat
    apply Nat.eq_of_testBit_eq
    intro i
    have hu28 := congrArg (fun x : UInt32 => x.toNat.testBit 28) hUnused
    simp only [UInt32.toNat_and, UInt32.toNat_shiftRight, Nat.testBit_and, Nat.testBit_shiftRight] at hu28 ⊢
    have hM28 : (0xf7c08800 : Nat).testBit 28 = true := by decide
    rw [show (0xf7c08800 : UInt32).toNat = 0xf7c08800 from rfl, show (0 : UInt32).toNat = 0 from rfl,
      hM28, Bool.and_true, Nat.zero_testBit] at hu28
    cases i with
    | zero =>
      have h28z : (28 : Nat) % 32 = 28 := by decide
      rw [show (28 : UInt32).toNat = 28 from rfl, h28z, Nat.add_zero, hu28, Bool.false_and,
        show (0 : UInt32).toNat = 0 from rfl, Nat.zero_testBit]
    | succ k =>
      have h1z : (1 : Nat).testBit (k + 1) = false := Nat.testBit_lt_two_pow (by
        have : 2 ^ 1 ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      rw [show (1 : UInt32).toNat = 1 from rfl, show (0 : UInt32).toNat = 0 from rfl, h1z, Bool.and_false, Nat.zero_testBit]
  have hFixV : ((w &&& neViewCommonLayout.fixedMask) != neViewCommonLayout.fixedValue) = false := by
    change ((w &&& 0) != 0) = false
    simp
  have hUnV : ((w &&& 0xcfc08800) != 0) = false := by simp [hUnusedV]
  have hffF1 : findBitField? neCommonLayout.fields.toList "F" =
      some { name := "F", lo := 19, width := 3 } := by decide
  have hffF2 : findBitField? neViewCommonLayout.fields.toList "F" =
      some { name := "F", lo := 19, width := 3 } := by decide
  have hffT : findBitField? neViewCommonLayout.fields.toList "transposeOut" =
      some { name := "transposeOut", lo := 28, width := 1 } := by decide
  rw [hffF1] at hF
  simp only [hFixV, hUnV, Bool.false_eq_true, ↓reduceIte, hffT, hffF2]
  exact ⟨by simpa [decodeField] using hBit28, hF⟩

private theorem decodeSrcMemPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {cfgAddr : Nat} {cfgName : String}
    {l2BaseAddr l2ChanAddr l2RowAddr fmtAddr loAddr hiAddr dmaRowAddr dmaPlaneAddr : Nat}
    {c h w : Nat} {label : String} {r : MemRegion}
    (hOk : decodeSrcMemPort info ws cfgAddr cfgName l2BaseAddr l2ChanAddr l2RowAddr
      fmtAddr loAddr hiAddr dmaRowAddr dmaPlaneAddr c h w label = .ok r) :
    ∃ cfgW mode,
      ws.find? (fun w => w.byteAddr == cfgAddr) = some cfgW ∧
      decodeFieldChecked (portCfgMultiLayout cfgName) cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        r.target = .l2 ∧ r.port.layout = .hcw ∧
        ∃ wB wC wR,
          ws.find? (fun w => w.byteAddr == l2BaseAddr) = some wB ∧
          ws.find? (fun w => w.byteAddr == l2ChanAddr) = some wC ∧
          ws.find? (fun w => w.byteAddr == l2RowAddr) = some wR ∧
          r.port.base = wB.value.toNat ∧
          r.port.chanStride = wC.value.toNat ∧
          r.port.rowStride = wR.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ r.target ≠ .l2 ∧ r.port.layout = .chw ∧
        ∃ wLo wHi wR wP slot tgt,
          ws.find? (fun w => w.byteAddr == loAddr) = some wLo ∧
          ws.find? (fun w => w.byteAddr == hiAddr) = some wHi ∧
          ws.find? (fun w => w.byteAddr == dmaRowAddr) = some wR ∧
          ws.find? (fun w => w.byteAddr == dmaPlaneAddr) = some wP ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          r.port.base = (wHi.value.toNat <<< 32) ||| wLo.value.toNat ∧
          r.port.rowStride = wR.value.toNat ∧
          r.port.chanStride = wP.value.toNat ∧
          match tgt with
          | .surface s => r.target = .inputSurf s.sect.addr s.span.toNat
          | .scratch sc => r.target = .scratch sc.size.toNat
          | _ => False) := by
  unfold decodeSrcMemPort at hOk
  obtain ⟨cfgVal, hCfg, hOk⟩ := ex_bind_mf hOk
  obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
  obtain ⟨mode, hMode, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2
    subst hL2
    simp only [BEq.refl, ↓reduceIte] at hOk
    obtain ⟨bV, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨cV, hC, hOk⟩ := ex_bind_mf hOk
    obtain ⟨rV, hR, hOk⟩ := ex_bind_mf hOk
    obtain ⟨⟨⟩, _, hOk⟩ := ex_bind_mf hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err hOk
    simp only [pure, Except.pure, Except.ok.injEq] at hOk
    subst hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    obtain ⟨wC, hfC, rfl⟩ := reg_eq_find hC
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    exact ⟨rfl, rfl, wB, wC, wR, hfB, hfC, hfR, rfl, rfl, rfl⟩
  · intro hNe
    have hL2F : (mode == portModeL2) = false := beq_eq_false_iff_ne.mpr hNe
    simp only [hL2F, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hDma : mode = portModeDma
    · subst hDma
      simp only [BEq.refl, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      unfold decodeDmaMemPort at hOk
      cases hfLo : ws.find? (fun w => w.byteAddr == loAddr) with
      | none => simp [hfLo] at hOk
      | some wLo =>
        simp only [hfLo] at hOk
        cases hfHi : ws.find? (fun w => w.byteAddr == hiAddr) with
        | none => simp [hfHi] at hOk
        | some wHi =>
          simp only [hfHi] at hOk
          cases hSLo : wLo.barSlot with
          | none => simp [hSLo] at hOk
          | some slot =>
            simp only [hSLo] at hOk
            have ⟨hSHiNe, hOk⟩ := ex_ite_err hOk
            have hSHi : wHi.barSlot = some slot := by simpa using hSHiNe
            obtain ⟨rV, hR, hOk⟩ := ex_bind_mf hOk
            obtain ⟨pV, hP, hOk⟩ := ex_bind_mf hOk
            obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
            obtain ⟨wP, hfP, rfl⟩ := reg_eq_find hP
            obtain ⟨⟨⟩, _, hOk⟩ := ex_bind_mf hOk
            obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
            cases tgt with
            | surface s =>
              simp only at hOk
              have ⟨_, hOk⟩ := ex_ite_err hOk
              have ⟨_, hOk⟩ := ex_ite_prop_err hOk
              simp only [pure, Except.pure, Except.ok.injEq] at hOk
              subst hOk
              exact ⟨rfl, (fun hc => by cases hc), rfl, wLo, wHi, wR, wP, slot, .surface s,
                rfl, rfl, hfR, hfP, hSLo, hSHi, hRes, rfl, rfl, rfl, rfl⟩
            | scratch sc =>
              simp only at hOk
              have ⟨_, hOk⟩ := ex_ite_err hOk
              have ⟨_, hOk⟩ := ex_ite_prop_err hOk
              simp only [pure, Except.pure, Except.ok.injEq] at hOk
              subst hOk
              exact ⟨rfl, (fun hc => by cases hc), rfl, wLo, wHi, wR, wP, slot, .scratch sc,
                rfl, rfl, hfR, hfP, hSLo, hSHi, hRes, rfl, rfl, rfl, rfl⟩
            | kernel _ => cases hOk
            | configZero => cases hOk
    · have hDmaF : (mode == portModeDma) = false := beq_eq_false_iff_ne.mpr hDma
      simp [hDmaF, unsupported] at hOk

private theorem decodeResMemPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {c h w : Nat} {label : String} {r : MemRegion}
    (hOk : decodeResMemPort info ws c h w label = .ok r) :
    ∃ cfgW mode,
      ws.find? (fun w => w.byteAddr == regResCfg) = some cfgW ∧
      decodeFieldChecked resCfgMultiLayout cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        r.target = .l2 ∧ r.port.layout = .hcw ∧
        ∃ wB wC wR,
          ws.find? (fun w => w.byteAddr == regResBase) = some wB ∧
          ws.find? (fun w => w.byteAddr == regResChanStride) = some wC ∧
          ws.find? (fun w => w.byteAddr == regResRowStride) = some wR ∧
          r.port.base = wB.value.toNat ∧
          r.port.chanStride = wC.value.toNat ∧
          r.port.rowStride = wR.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ r.target ≠ .l2 ∧ r.port.layout = .chw ∧
        ∃ wLo wHi wR wP slot tgt,
          ws.find? (fun w => w.byteAddr == regResBaseLo) = some wLo ∧
          ws.find? (fun w => w.byteAddr == regResBaseHi) = some wHi ∧
          ws.find? (fun w => w.byteAddr == regResDmaRowStride) = some wR ∧
          ws.find? (fun w => w.byteAddr == regResDmaPlaneStride) = some wP ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          r.port.base = (wHi.value.toNat <<< 32) ||| wLo.value.toNat ∧
          r.port.rowStride = wR.value.toNat ∧
          r.port.chanStride = wP.value.toNat ∧
          match tgt with
          | .surface s => r.target = .outputSurf s.sect.addr s.span.toNat
          | .scratch sc => r.target = .scratch sc.size.toNat
          | _ => False) := by
  unfold decodeResMemPort at hOk
  obtain ⟨cfgVal, hCfg, hOk⟩ := ex_bind_mf hOk
  obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
  obtain ⟨mode, hMode, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2
    subst hL2
    simp only [BEq.refl, ↓reduceIte] at hOk
    obtain ⟨bV, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨cV, hC, hOk⟩ := ex_bind_mf hOk
    obtain ⟨rV, hR, hOk⟩ := ex_bind_mf hOk
    obtain ⟨⟨⟩, _, hOk⟩ := ex_bind_mf hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err hOk
    simp only [pure, Except.pure, Except.ok.injEq] at hOk
    subst hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    obtain ⟨wC, hfC, rfl⟩ := reg_eq_find hC
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    exact ⟨rfl, rfl, wB, wC, wR, hfB, hfC, hfR, rfl, rfl, rfl⟩
  · intro hNe
    have hL2F : (mode == portModeL2) = false := beq_eq_false_iff_ne.mpr hNe
    simp only [hL2F, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hDma : mode = portModeDma
    · subst hDma
      simp only [BEq.refl, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      unfold decodeDmaMemPort at hOk
      cases hfLo : ws.find? (fun w => w.byteAddr == regResBaseLo) with
      | none => simp [hfLo] at hOk
      | some wLo =>
        simp only [hfLo] at hOk
        cases hfHi : ws.find? (fun w => w.byteAddr == regResBaseHi) with
        | none => simp [hfHi] at hOk
        | some wHi =>
          simp only [hfHi] at hOk
          cases hSLo : wLo.barSlot with
          | none => simp [hSLo] at hOk
          | some slot =>
            simp only [hSLo] at hOk
            have ⟨hSHiNe, hOk⟩ := ex_ite_err hOk
            have hSHi : wHi.barSlot = some slot := by simpa using hSHiNe
            obtain ⟨rV, hR, hOk⟩ := ex_bind_mf hOk
            obtain ⟨pV, hP, hOk⟩ := ex_bind_mf hOk
            obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
            obtain ⟨wP, hfP, rfl⟩ := reg_eq_find hP
            obtain ⟨⟨⟩, _, hOk⟩ := ex_bind_mf hOk
            obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
            cases tgt with
            | surface s =>
              simp only at hOk
              have ⟨_, hOk⟩ := ex_ite_err hOk
              have ⟨_, hOk⟩ := ex_ite_prop_err hOk
              simp only [pure, Except.pure, Except.ok.injEq] at hOk
              subst hOk
              exact ⟨rfl, (fun hc => by cases hc), rfl, wLo, wHi, wR, wP, slot, .surface s,
                rfl, rfl, hfR, hfP, hSLo, hSHi, hRes, rfl, rfl, rfl, rfl⟩
            | scratch sc =>
              simp only at hOk
              have ⟨_, hOk⟩ := ex_ite_err hOk
              have ⟨_, hOk⟩ := ex_ite_prop_err hOk
              simp only [pure, Except.pure, Except.ok.injEq] at hOk
              subst hOk
              exact ⟨rfl, (fun hc => by cases hc), rfl, wLo, wHi, wR, wP, slot, .scratch sc,
                rfl, rfl, hfR, hfP, hSLo, hSHi, hRes, rfl, rfl, rfl, rfl⟩
            | kernel _ => cases hOk
            | configZero => cases hOk
    · have hDmaF : (mode == portModeDma) = false := beq_eq_false_iff_ne.mpr hDma
      simp [hDmaF, unsupported] at hOk

private theorem checkStageRange_ok {lo size : Nat} {label : String} {r : L2Range}
    (h : checkStageRange lo size label = .ok r) : r = { lo := lo, hi := lo + size } := by
  unfold checkStageRange at h
  have ⟨_, h⟩ := ex_ite_err h
  have ⟨_, h⟩ := ex_ite_err h
  have ⟨_, h⟩ := ex_ite_prop_err h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  exact h.symm

private theorem decodeSrcStage_some_extract {ws : Array DecodedWrite} {isNeAct : Bool}
    {src : MemRegion} {sh th l2BaseAddr l2RowAddr : Nat} {label : String} {r : L2Range}
    (hOk : decodeSrcStage ws isNeAct src sh th l2BaseAddr l2RowAddr label = .ok (some r)) :
    src.target ≠ .l2 ∧
    ∃ wB wR,
      ws.find? (fun w => w.byteAddr == l2BaseAddr) = some wB ∧
      ws.find? (fun w => w.byteAddr == l2RowAddr) = some wR ∧
      r.lo = wB.value.toNat ∧
      r.hi = wB.value.toNat + (if isNeAct then th else if sh > 1 then th else 1) * wR.value.toNat := by
  unfold decodeSrcStage at hOk
  cases ht : src.target with
  | l2 => simp [ht, pure, Except.pure] at hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    simp only [ht] at hOk
    obtain ⟨bV, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨rV, hR, hOk⟩ := ex_bind_mf hOk
    obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
    cases hEq
    have hR0 := checkStageRange_ok hChk; subst hR0
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    exact ⟨(by intro hc; cases hc), wB, wR, hfB, hfR, rfl, rfl⟩

private theorem decodeResStage_some_extract {ws : Array DecodedWrite} {isNeAct : Bool}
    {dst : MemRegion} {c w th : Nat} {label : String} {r : L2Range}
    (hOk : decodeResStage ws isNeAct dst c w th label = .ok (some r)) :
    dst.target ≠ .l2 ∧
    ∃ wCfg directU wB,
      ws.find? (fun w => w.byteAddr == regResCfg) = some wCfg ∧
      decodeFieldChecked resCfgMultiLayout wCfg.value "direct" = .ok directU ∧
      ws.find? (fun w => w.byteAddr == regResBase) = some wB ∧
      r.lo = wB.value.toNat ∧
      (directU = 1 →
        if isNeAct then
          ∃ wNC fU wNT fatU,
            ws.find? (fun w => w.byteAddr == regNeCommon) = some wNC ∧
            decodeFieldChecked neCommonLayout wNC.value "F" = .ok fU ∧
            ws.find? (fun w => w.byteAddr == regNeTile) = some wNT ∧
            decodeFieldChecked neTileLayout wNT.value "fat" = .ok fatU ∧
            r.hi = wB.value.toNat + ((1 : Nat) <<< (fU.toNat + fatU.toNat)) * 512
        else
          ∃ wPT kU,
            ws.find? (fun w => w.byteAddr == regPeTile) = some wPT ∧
            decodeFieldChecked peTileLayout wPT.value "k" = .ok kU ∧
            let stripW := (1 : Nat) <<< kU.toNat
            let expDrow := 2 * min (alignUp w 8) (max stripW 32)
            r.hi = wB.value.toNat + alignUp (max 2048 (min (c * expDrow * th) (4 * expDrow * th))) 64) ∧
      (directU ≠ 1 →
        ∃ wR, ws.find? (fun w => w.byteAddr == regResRowStride) = some wR ∧
          r.hi = wB.value.toNat + th * wR.value.toNat) := by
  unfold decodeResStage at hOk
  cases ht : dst.target with
  | l2 => simp [ht, pure, Except.pure] at hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    simp only [ht] at hOk
    obtain ⟨cfgV, hCfg, hOk⟩ := ex_bind_mf hOk
    obtain ⟨dirU, hDir, hOk⟩ := ex_bind_mf hOk
    obtain ⟨bV, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wCfg, hfCfg, rfl⟩ := reg_eq_find hCfg
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    cases hD : (dirU == 1) with
    | true =>
      have hD1 : dirU = 1 := by simpa using hD
      simp only [hD, ↓reduceIte] at hOk
      cases isNeAct with
      | true =>
        simp only [↓reduceIte] at hOk
        obtain ⟨ncV, hNC, hOk⟩ := ex_bind_mf hOk
        obtain ⟨fU, hF, hOk⟩ := ex_bind_mf hOk
        obtain ⟨ntV, hNT, hOk⟩ := ex_bind_mf hOk
        obtain ⟨fatU, hFat, hOk⟩ := ex_bind_mf hOk
        obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
        cases hEq
        have hR0 := checkStageRange_ok hChk; subst hR0
        obtain ⟨wNC, hfNC, rfl⟩ := reg_eq_find hNC
        obtain ⟨wNT, hfNT, rfl⟩ := reg_eq_find hNT
        exact ⟨(by intro hc; cases hc), wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
          fun _ => ⟨wNC, fU, wNT, fatU, hfNC, hF, hfNT, hFat, rfl⟩, fun hNe => absurd hD1 hNe⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hOk
        obtain ⟨ptV, hPT, hOk⟩ := ex_bind_mf hOk
        obtain ⟨kU, hK, hOk⟩ := ex_bind_mf hOk
        obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
        cases hEq
        have hR0 := checkStageRange_ok hChk; subst hR0
        obtain ⟨wPT, hfPT, rfl⟩ := reg_eq_find hPT
        exact ⟨(by intro hc; cases hc), wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
          fun _ => ⟨wPT, kU, hfPT, hK, rfl⟩, fun hNe => absurd hD1 hNe⟩
    | false =>
      have hDNe : dirU ≠ 1 := by simpa using hD
      simp only [hD, Bool.false_eq_true, ↓reduceIte] at hOk
      obtain ⟨rV, hR, hOk⟩ := ex_bind_mf hOk
      obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
      cases hEq
      have hR0 := checkStageRange_ok hChk; subst hR0
      obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
      exact ⟨(by intro hc; cases hc), wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
        fun hEq1 => absurd hEq1 hDNe, fun _ => ⟨wR, hfR, rfl⟩⟩

private theorem decodeNeConvSrcStage_some_extract {ws : Array DecodedWrite} {src : MemRegion}
    {kh kw hin sy sx pt hout th : Nat} {label : String} {r : L2Range}
    (hOk : decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th label = .ok (some r)) :
    src.target ≠ .l2 ∧
    ∃ wB wR,
      ws.find? (fun w => w.byteAddr == regSrc1Base) = some wB ∧
      ws.find? (fun w => w.byteAddr == regSrc1RowStride) = some wR ∧
      r.lo = wB.value.toNat ∧
      r.hi = wB.value.toNat + convInRows kh kw hin sy sx pt hout th * wR.value.toNat := by
  unfold decodeNeConvSrcStage at hOk
  cases ht : src.target with
  | l2 => simp [ht, pure, Except.pure] at hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    simp only [ht] at hOk
    obtain ⟨bV, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨rV, hR, hOk⟩ := ex_bind_mf hOk
    obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
    cases hEq
    have hR0 := checkStageRange_ok hChk; subst hR0
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    exact ⟨(by intro hc; cases hc), wB, wR, hfB, hfR, rfl, rfl⟩

private theorem decodeNeConvResStage_some_extract {ws : Array DecodedWrite} {dst : MemRegion}
    {f effOcg fat th : Nat} {label : String} {r : L2Range}
    (hOk : decodeNeConvResStage ws dst f effOcg fat th label = .ok (some r)) :
    dst.target ≠ .l2 ∧
    ∃ wCfg directU wB,
      ws.find? (fun w => w.byteAddr == regResCfg) = some wCfg ∧
      decodeFieldChecked resCfgMultiLayout wCfg.value "direct" = .ok directU ∧
      ws.find? (fun w => w.byteAddr == regResBase) = some wB ∧
      r.lo = wB.value.toNat ∧
      (directU = 1 → r.hi = wB.value.toNat + ((1 : Nat) <<< (f + effOcg + fat)) * 512) ∧
      (directU ≠ 1 → ∃ wR, ws.find? (fun w => w.byteAddr == regResRowStride) = some wR ∧
        r.hi = wB.value.toNat + th * wR.value.toNat) := by
  unfold decodeNeConvResStage at hOk
  cases ht : dst.target with
  | l2 => simp [ht, pure, Except.pure] at hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    simp only [ht] at hOk
    obtain ⟨cfgV, hCfg, hOk⟩ := ex_bind_mf hOk
    obtain ⟨dirU, hDir, hOk⟩ := ex_bind_mf hOk
    obtain ⟨bV, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wCfg, hfCfg, rfl⟩ := reg_eq_find hCfg
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    cases hD : (dirU == 1) with
    | true =>
      have hD1 : dirU = 1 := by simpa using hD
      simp only [hD, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hOk
      obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
      cases hEq
      have hR0 := checkStageRange_ok hChk; subst hR0
      exact ⟨(by intro hc; cases hc), wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
        fun _ => rfl, fun hNe => absurd hD1 hNe⟩
    | false =>
      have hDNe : dirU ≠ 1 := by simpa using hD
      simp only [hD, Bool.false_eq_true, ↓reduceIte] at hOk
      obtain ⟨rV, hR, hOk⟩ := ex_bind_mf hOk
      obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
      cases hEq
      have hR0 := checkStageRange_ok hChk; subst hR0
      obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
      exact ⟨(by intro hc; cases hc), wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
        fun hEq1 => absurd hEq1 hDNe, fun _ => ⟨wR, hfR, rfl⟩⟩

private theorem decodeDims_extract {ws : Array DecodedWrite} {c h w : Nat}
    (hOk : decodeDims ws = .ok (c, h, w)) :
    ∃ wWin winU wHin hinU wCin,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧
      w = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHin) = some wHin ∧
      decodeFieldChecked (dim16Layout "Hin") wHin.value "val" = .ok hinU ∧
      h = hinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧
      c = wCin.value.toNat ∧
      (∀ wb, ws.find? (fun x => x.byteAddr == regBatchN) = some wb → wb.value = 1) := by
  unfold decodeDims at hOk
  obtain ⟨wW, hW, hOk⟩ := ex_bind_mf hOk
  obtain ⟨winU, hWin, hOk⟩ := ex_bind_mf hOk
  obtain ⟨wH, hH, hOk⟩ := ex_bind_mf hOk
  obtain ⟨hinU, hHin, hOk⟩ := ex_bind_mf hOk
  obtain ⟨cV, hC, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW
  obtain ⟨wHin, hfHin, rfl⟩ := reg_eq_find hH
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC
  cases hb : ws.find? (fun x => x.byteAddr == regBatchN) with
  | none =>
    simp only [hb, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl⟩
    exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl,
      fun _ hEq => by cases hEq⟩
  | some wb =>
    simp only [hb] at hOk
    have ⟨hB1, hOk⟩ := ex_ite_err hOk
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl⟩
    have hVal1 : wb.value = 1 := by simpa using hB1
    exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl,
      fun wb' hEq => by cases hEq; exact hVal1⟩

private theorem decodeTh_extract {ws : Array DecodedWrite} {h th : Nat}
    (hOk : decodeTh ws h = .ok th) :
    ∃ wTh thU,
      ws.find? (fun x => x.byteAddr == regTH) = some wTh ∧
      decodeFieldChecked (dim16Layout "TH") wTh.value "val" = .ok thU ∧
      th = thU.toNat := by
  unfold decodeTh at hOk
  obtain ⟨tV, hT, hOk1⟩ := ex_bind_mf hOk
  obtain ⟨thU, hTh, hOk2⟩ := ex_bind_mf hOk1
  obtain ⟨wTh, hfTh, rfl⟩ := reg_eq_find hT
  have hEq : th = thU.toNat := by
    cases hCond : (thU.toNat == 0 || decide (thU.toNat > h)) with
    | true => simp [hCond, bind, Except.bind] at hOk2
    | false =>
      simp only [hCond, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hOk2
      exact hOk2.symm
  exact ⟨wTh, thU, hfTh, hTh, hEq⟩

private theorem decodeNeConvDims_extract {ws : Array DecodedWrite}
    {cin hin win cout hout wout : Nat}
    (hOk : decodeNeConvDims ws = .ok (cin, hin, win, cout, hout, wout)) :
    ∃ wWin winU wHin hinU wCin wWout woutU wHout houtU wCout,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧ win = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHin) = some wHin ∧
      decodeFieldChecked (dim16Layout "Hin") wHin.value "val" = .ok hinU ∧ hin = hinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧ cin = wCin.value.toNat ∧
      ws.find? (fun x => x.byteAddr == regWout) = some wWout ∧
      decodeFieldChecked (dim16Layout "Wout") wWout.value "val" = .ok woutU ∧ wout = woutU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHout) = some wHout ∧
      decodeFieldChecked (dim16Layout "Hout") wHout.value "val" = .ok houtU ∧ hout = houtU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCout) = some wCout ∧ cout = wCout.value.toNat := by
  unfold decodeNeConvDims at hOk
  obtain ⟨vW, hW, hOk⟩ := ex_bind_mf hOk
  obtain ⟨winU, hWin, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vH, hH, hOk⟩ := ex_bind_mf hOk
  obtain ⟨hinU, hHin, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vC, hC, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vWo, hWo, hOk⟩ := ex_bind_mf hOk
  obtain ⟨woutU, hWout, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vHo, hHo, hOk⟩ := ex_bind_mf hOk
  obtain ⟨houtU, hHout, hOk⟩ := ex_bind_mf hOk
  obtain ⟨vCo, hCo, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW
  obtain ⟨wHin, hfHin, rfl⟩ := reg_eq_find hH
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC
  obtain ⟨wWout, hfWout, rfl⟩ := reg_eq_find hWo
  obtain ⟨wHout, hfHout, rfl⟩ := reg_eq_find hHo
  obtain ⟨wCout, hfCout, rfl⟩ := reg_eq_find hCo
  cases hb : ws.find? (fun x => x.byteAddr == regBatchN) with
  | none =>
    simp only [hb, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨wWin, winU, wHin, hinU, wCin, wWout, woutU, wHout, houtU, wCout,
      hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl, hfWout, hWout, rfl, hfHout, hHout, rfl, hfCout, rfl⟩
  | some wb =>
    simp only [hb] at hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨wWin, winU, wHin, hinU, wCin, wWout, woutU, wHout, houtU, wCout,
      hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl, hfWout, hWout, rfl, hfHout, hHout, rfl, hfCout, rfl⟩

private theorem decodeNeConvCfg_extract {ws : Array DecodedWrite}
    {hin win hout wout kh kw sy sx pt pl : Nat}
    (hOk : decodeNeConvCfg ws hin win hout wout = .ok (kh, kw, sy, sx, pt, pl)) :
    ∃ wCfg kwU khU sxU syU plU ptU,
      ws.find? (fun x => x.byteAddr == regConvCfg) = some wCfg ∧
      decodeFieldChecked convCfgLayout wCfg.value "kw" = .ok kwU ∧ kw = kwU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "kh" = .ok khU ∧ kh = khU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "sx" = .ok sxU ∧ sx = sxU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "sy" = .ok syU ∧ sy = syU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "pl" = .ok plU ∧ pl = plU.toNat ∧
      decodeFieldChecked convCfgLayout wCfg.value "pt" = .ok ptU ∧ pt = ptU.toNat := by
  unfold decodeNeConvCfg at hOk
  obtain ⟨vCfg, hCfg, hOk⟩ := ex_bind_mf hOk
  obtain ⟨kwU, hKw, hOk⟩ := ex_bind_mf hOk
  obtain ⟨khU, hKh, hOk⟩ := ex_bind_mf hOk
  obtain ⟨sxU, hSx, hOk⟩ := ex_bind_mf hOk
  obtain ⟨syU, hSy, hOk⟩ := ex_bind_mf hOk
  obtain ⟨plU, hPl, hOk⟩ := ex_bind_mf hOk
  obtain ⟨ptU, hPt, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
  rcases hOk with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨wCfg, hfCfg, rfl⟩ := reg_eq_find hCfg
  exact ⟨wCfg, kwU, khU, sxU, syU, plU, ptU, hfCfg, hKw, rfl, hKh, rfl, hSx, rfl, hSy, rfl, hPl, rfl, hPt, rfl⟩

private theorem decodeOneSrcOp_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {known : List Nat} {isNeAct : Bool} {f : UInt16 → UInt16} {op : DecodedTaskOp}
    (hOk : decodeOneSrcOp info ws known isNeAct f = .ok op) :
    ws.find? (fun w => !known.contains w.byteAddr) = none ∧
    ∃ c h w th src dst srcStage? dstStage?,
      decodeDims ws = .ok (c, h, w) ∧
      decodeTh ws h = .ok th ∧
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        c h w "source port" = .ok src ∧
      decodeResMemPort info ws c h w "result port" = .ok dst ∧
      decodeSrcStage ws isNeAct src h th regSrc1Base regSrc1RowStride "source port" = .ok srcStage? ∧
      decodeResStage ws isNeAct dst c w th "result port" = .ok dstStage? ∧
      op = .oneSrc c h w src dst srcStage? dstStage? f := by
  unfold decodeOneSrcOp at hOk
  extract_lets -underBinder +onlyGivenNames jpKn at hOk
  have hKnNone : ws.find? (fun w => !known.contains w.byteAddr) = none ∧ jpKn () = .ok op := by
    cases hkn : ws.find? (fun w => !known.contains w.byteAddr) with
    | some w => rw [hkn] at hOk; simp [unsupported, bind, Except.bind] at hOk
    | none => rw [hkn] at hOk; exact ⟨rfl, hOk⟩
  obtain ⟨hKn, hOk⟩ := hKnNone
  dsimp -zeta only [jpKn] at hOk
  obtain ⟨⟨c, h, w⟩, hDims, hOk⟩ := ex_bind_mf hOk
  obtain ⟨th, hTh, hOk⟩ := ex_bind_mf hOk
  have hAfterS2 :
      (do
        let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
          regSrc1Base regSrc1ChanStride regSrc1RowStride
          regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
          c h w "source port"
        let dst ← decodeResMemPort info ws c h w "result port"
        checkSrcDstDisjoint src c h w dst c h w "one-source task"
        let srcStage? ← decodeSrcStage ws isNeAct src h th regSrc1Base regSrc1RowStride "source port"
        let dstStage? ← decodeResStage ws isNeAct dst c w th "result port"
        checkIntraTaskL2 (oneSrcL2Accesses src dst c h w srcStage? dstStage?)
        pure (DecodedTaskOp.oneSrc c h w src dst srcStage? dstStage? f)) = .ok op := by
    cases hs2 : ws.find? (fun x => x.byteAddr == regSrc2Cfg) with
    | none => simpa [hs2] using hOk
    | some s2 =>
      simp only [hs2] at hOk
      cases hne : (s2.value != src2CfgValue) with
      | true => simp [hne, unsupported, bind, Except.bind] at hOk
      | false => simpa [hne] using hOk
  obtain ⟨src, hSrc, hAfterS2⟩ := ex_bind_mf hAfterS2
  obtain ⟨dst, hDst, hAfterS2⟩ := ex_bind_mf hAfterS2
  obtain ⟨⟨⟩, _, hAfterS2⟩ := ex_bind_mf hAfterS2
  obtain ⟨srcStage?, hSS, hAfterS2⟩ := ex_bind_mf hAfterS2
  obtain ⟨dstStage?, hDS, hAfterS2⟩ := ex_bind_mf hAfterS2
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hAfterS2
  simp only [pure, Except.pure, Except.ok.injEq] at hPure
  exact ⟨hKn, c, h, w, th, src, dst, srcStage?, dstStage?, hDims, hTh, hSrc, hDst, hSS, hDS, hPure.symm⟩

private theorem decodeTwoSrcOp_extract {info : HwxInfo} {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodeTwoSrcOp info ws = .ok op) :
    ws.find? (fun w => !binaryRegs.contains w.byteAddr) = none ∧
    ∃ bop c h w th bcast c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage?,
      decodeDims ws = .ok (c, h, w) ∧
      decodeTh ws h = .ok th ∧
      reg ws regPeBcast "peBcast" = .ok bcast ∧
      srcDims bcast "src1" c h w = .ok (c1, h1, w1) ∧
      srcDims bcast "src2" c h w = .ok (c2, h2, w2) ∧
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        c1 h1 w1 "source 1 port" = .ok src1 ∧
      decodeSrcMemPort info ws regSrc2Cfg "src2Cfg"
        regSrc2Base regSrc2ChanStride regSrc2RowStride
        regSrc2Fmt regSrc2BaseLo regSrc2BaseHi regSrc2DmaRowStride regSrc2DmaPlaneStride
        c2 h2 w2 "source 2 port" = .ok src2 ∧
      decodeResMemPort info ws c h w "result port" = .ok dst ∧
      decodeSrcStage ws false src1 h1 th regSrc1Base regSrc1RowStride "source 1 port" = .ok src1Stage? ∧
      decodeSrcStage ws false src2 h2 th regSrc2Base regSrc2RowStride "source 2 port" = .ok src2Stage? ∧
      decodeResStage ws false dst c w th "result port" = .ok dstStage? ∧
      op = .twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? bop := by
  unfold decodeTwoSrcOp at hOk
  extract_lets -underBinder +onlyGivenNames jpOp at hOk
  have hOpEx : ∃ bop, jpOp bop = .ok op := by
    cases hf : ws.find? (fun x => x.byteAddr == regPeOp) with
    | none => simp [hf, bind, Except.bind] at hOk
    | some w =>
      simp only [hf] at hOk
      cases hb : BinaryOp.ofWord? w.value with
      | none => simp [hb, unsupported, bind, Except.bind] at hOk
      | some bop =>
        simp only [hb] at hOk
        obtain ⟨b, hbEq, hOk⟩ := ex_bind_mf hOk
        cases hbEq; exact ⟨bop, hOk⟩
  obtain ⟨bop, hOk⟩ := hOpEx
  dsimp -zeta only [jpOp] at hOk
  extract_lets -underBinder +onlyGivenNames jpKn at hOk
  have hKnEx : ws.find? (fun w => !binaryRegs.contains w.byteAddr) = none ∧ jpKn () = .ok op := by
    cases hkn : ws.find? (fun w => !binaryRegs.contains w.byteAddr) with
    | some w => rw [hkn] at hOk; simp [unsupported, bind, Except.bind] at hOk
    | none => rw [hkn] at hOk; exact ⟨rfl, hOk⟩
  obtain ⟨hKn, hOk⟩ := hKnEx
  dsimp -zeta only [jpKn] at hOk
  obtain ⟨⟨c, h, w⟩, hDims, hOk⟩ := ex_bind_mf hOk
  obtain ⟨th, hTh, hOk⟩ := ex_bind_mf hOk
  obtain ⟨bcast, hBcast, hOk⟩ := ex_bind_mf hOk
  obtain ⟨⟨c1, h1, w1⟩, hD1, hOk⟩ := ex_bind_mf hOk
  obtain ⟨⟨c2, h2, w2⟩, hD2, hOk⟩ := ex_bind_mf hOk
  obtain ⟨src1, hSrc1, hOk⟩ := ex_bind_mf hOk
  obtain ⟨src2, hSrc2, hOk⟩ := ex_bind_mf hOk
  obtain ⟨dst, hDst, hOk⟩ := ex_bind_mf hOk
  obtain ⟨⟨⟩, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨⟨⟩, _, hOk⟩ := ex_bind_mf hOk
  obtain ⟨src1Stage?, hSS1, hOk⟩ := ex_bind_mf hOk
  obtain ⟨src2Stage?, hSS2, hOk⟩ := ex_bind_mf hOk
  obtain ⟨dstStage?, hDS, hOk⟩ := ex_bind_mf hOk
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hOk
  simp only [pure, Except.pure, Except.ok.injEq] at hPure
  exact ⟨hKn, bop, c, h, w, th, bcast, c1, h1, w1, c2, h2, w2, src1, src2, dst, src1Stage?, src2Stage?, dstStage?,
    hDims, hTh, hBcast, hD1, hD2, hSrc1, hSrc2, hDst, hSS1, hSS2, hDS, hPure.symm⟩

private theorem decodeNeConvOp_extract {hwx : ByteArray} {info : HwxInfo}
    {totalTasks taskId : Nat} {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodeNeConvOp hwx info totalTasks taskId ws = .ok op) :
    ws.find? (fun w => !neConvRegs.contains w.byteAddr) = none ∧
    ∃ cin hin win cout hout wout kh kw sy sx pt pl th neCom fU neTile ocgU fatU isDw kern src dst srcStage? dstStage?,
      decodeNeConvDims ws = .ok (cin, hin, win, cout, hout, wout) ∧
      decodeNeConvCfg ws hin win hout wout = .ok (kh, kw, sy, sx, pt, pl) ∧
      decodeTh ws hout = .ok th ∧
      reg ws regNeCommon "neCommon" = .ok neCom ∧
      decodeFieldChecked neCommonLayout neCom "F" = .ok fU ∧
      reg ws regNeTile "neTile" = .ok neTile ∧
      decodeFieldChecked neTileLayout neTile "ocg" = .ok ocgU ∧
      decodeFieldChecked neTileLayout neTile "fat" = .ok fatU ∧
      (isDw = true ↔ (ws.find? (fun w => w.byteAddr == regDwGroups)).isSome = true) ∧
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        cin hin win "source port" = .ok src ∧
      decodeResMemPort info ws cout hout wout "result port" = .ok dst ∧
      decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th "source port" = .ok srcStage? ∧
      decodeNeConvResStage ws dst fU.toNat (if isDw then 0 else ocgU.toNat) fatU.toNat th "result port" = .ok dstStage? ∧
      op = .neConv cin hin win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage? := by
  unfold decodeNeConvOp at hOk
  extract_lets -underBinder +onlyGivenNames jpKn at hOk
  have hKnEx : ws.find? (fun w => !neConvRegs.contains w.byteAddr) = none ∧ jpKn () = .ok op := by
    cases hkn : ws.find? (fun w => !neConvRegs.contains w.byteAddr) with
    | some w => rw [hkn] at hOk; simp [unsupported, bind, Except.bind] at hOk
    | none => rw [hkn] at hOk; exact ⟨rfl, hOk⟩
  obtain ⟨hKn, hOk⟩ := hKnEx
  dsimp -zeta only [jpKn] at hOk
  obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, hDims, hOk⟩ := ex_bind_mf hOk
  obtain ⟨⟨kh, kw, sy, sx, pt, pl⟩, hCfg, hOk⟩ := ex_bind_mf hOk
  obtain ⟨th, hTh, hOk⟩ := ex_bind_mf hOk
  extract_lets -underBinder +onlyGivenNames jpS2 at hOk
  have hOk1 : jpS2 () = .ok op := by
    cases hs2 : ws.find? (fun x => x.byteAddr == regSrc2Cfg) with
    | none => simpa [hs2] using hOk
    | some s2 =>
      simp only [hs2] at hOk
      cases hne : (s2.value != src2CfgValue) with
      | true => simp [hne, unsupported, bind, Except.bind] at hOk
      | false => simpa [hne] using hOk
  dsimp -zeta only [jpS2] at hOk1
  obtain ⟨neCom, hNeCom, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨_, _, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨_, _, hOk1⟩ := ex_bind_mf hOk1
  have ⟨_, hOk1⟩ := ex_ite_err hOk1
  obtain ⟨fU, hFU, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨neTile, hNeTile, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨ocgU, hOcgU, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨fatU, hFatU, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨wuU, _, hOk1⟩ := ex_bind_mf hOk1
  extract_lets -underBinder +onlyGivenNames wuV jpDw at hOk1
  have hDwEx : ∃ isDw, (isDw = true ↔ (ws.find? (fun w => w.byteAddr == regDwGroups)).isSome = true) ∧ jpDw isDw = .ok op := by
    cases hdw : ws.find? (fun w => w.byteAddr == regDwGroups) with
    | none =>
      simp only [hdw] at hOk1
      obtain ⟨b, hb, hOk1⟩ := ex_bind_mf hOk1
      cases hb
      exact ⟨false, by simp, hOk1⟩
    | some wDw =>
      simp only [hdw] at hOk1
      obtain ⟨_, _, hOk1⟩ := ex_bind_mf hOk1
      have ⟨_, hOk1⟩ := ex_ite_err hOk1
      have ⟨_, hOk1⟩ := ex_ite_err hOk1
      have ⟨_, hOk1⟩ := ex_ite_err hOk1
      have ⟨_, hOk1⟩ := ex_ite_err hOk1
      obtain ⟨b, hb, hOk1⟩ := ex_bind_mf hOk1
      cases hb
      exact ⟨true, by simp, hOk1⟩
  obtain ⟨isDw, hDwIff, hOk1⟩ := hDwEx
  dsimp -zeta only [jpDw] at hOk1
  obtain ⟨kern, _, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨src, hSrc, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨dst, hDst, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨⟨⟩, _, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨srcStage?, hSS, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨dstStage?, hDS, hOk1⟩ := ex_bind_mf hOk1
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hOk1
  simp only [pure, Except.pure, Except.ok.injEq] at hPure
  exact ⟨hKn, cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, th, neCom, fU, neTile, ocgU, fatU,
    isDw, kern, src, dst, srcStage?, dstStage?, hDims, hCfg, hTh, hNeCom, hFU, hNeTile, hOcgU, hFatU,
    hDwIff, hSrc, hDst, hSS, hDS, hPure.symm⟩

-- ============================================================================
-- 5. Per-Task Footprint Containment (`decodeTaskOp_footprint_sound`)
-- ============================================================================

private theorem mem_toList_push_right {α : Type} (arr : Array α) (x : α) :
    x ∈ (arr.push x).toList := by
  simp [Array.toList_push]

private theorem mem_toList_push_left {α : Type} {arr : Array α} {x y : α}
    (h : x ∈ arr.toList) : x ∈ (arr.push y).toList := by
  simp [Array.toList_push, h]

private theorem ex_ite_throw_skip {α : Type} {c : Bool} {a : Except String Unit} {k : Unit → Except String α} {r : α}
    (h : (if c = true then (a >>= k) else k ()) = .ok r) :
    k () = .ok r := by
  cases c with
  | false => exact h
  | true =>
    obtain ⟨⟨⟩, _, h⟩ := ex_bind_mf h
    exact h

private theorem ex_opt_some_skip {α β : Type} {o : Option β} {f : β → Except String Unit}
    {k : Unit → Except String α} {r : α}
    (h : ((match o with | some x => f x | none => pure ()) >>= k) = .ok r) :
    k () = .ok r := by
  cases o with
  | none => exact h
  | some x =>
    obtain ⟨⟨⟩, _, h⟩ := ex_bind_mf h
    exact h

private theorem ex_opt_some_skip_direct {α β : Type} {o : Option β} {f : β → Except String Unit}
    {k : Unit → Except String α} {r : α}
    (h : (match o with | some x => f x >>= k | none => k ()) = .ok r) :
    k () = .ok r := by
  cases o with
  | none => exact h
  | some x =>
    obtain ⟨⟨⟩, _, h⟩ := ex_bind_mf h
    exact h

private theorem ex_letFun_apply {α β : Type} {v : α} {f : α → Except String β} {r : β}
    {Q : α → Prop}
    (h : (have x := v; f x) = .ok r)
    (hStep : ∀ (jp : α), f jp = .ok r → Q jp) : Q v :=
  hStep v h

private theorem ex_letFun_unit_skip {α : Type} {v : Unit → Except String α}
    {f : (Unit → Except String α) → Except String α} {r : α}
    (h : (have jp := v; f jp) = .ok r)
    (hStep : ∀ (jp : Unit → Except String α), f jp = .ok r → jp () = .ok r) :
    v () = .ok r :=
  hStep v h

private theorem ex_ite_infer_cond {α : Type} {c b : Bool} {t e : Except String α} {r : α}
    (h : (if c = true then t else e) = .ok r)
    (hc : c = b) :
    c = b ∧ (if b = true then t else e) = .ok r :=
  ⟨hc, by rw [← hc]; exact h⟩

private theorem ex_letFun_ite_infer_cond {α β : Type} {c b : Bool} {v : α}
    {t e : α → Except String β} {r : β}
    (h : (have jp := v; if c = true then t jp else e jp) = .ok r)
    (hc : c = b) :
    c = b ∧ (have jp := v; if b = true then t jp else e jp) = .ok r :=
  ⟨hc, by rw [← hc]; exact h⟩

private theorem dram_covered_surface {info : HwxInfo} {fp : VerifiedTaskFootprint}
    {t : Nat} {m : MicroOp} {isW : Bool} {p : DramAccessPort} {s : ValidatedSurface}
    {slot : UInt8} {off ext lo hi : Nat} {cov : WriteCoverage} {tgt : MemTarget}
    (hMem : { resource := BarResource.surface (myFindSurfaceIndex info s) s.shortName
              lo := off, hi := off + ext, isWrite := isW, port := p, coverage := cov } ∈ fp.dramAccesses.toList)
    (hOp : m = dramAccessOp t { resource := BarResource.surface (myFindSurfaceIndex info s) s.shortName
                                lo := off, hi := off + ext, isWrite := isW, port := p, coverage := cov })
    (hRes : resolveBarTarget info slot = .ok (.surface s))
    (hTgt : tgt = .inputSurf s.sect.addr s.span.toNat ∨ tgt = .outputSurf s.sect.addr s.span.toNat)
    (hLo : off ≤ lo) (hHi : hi ≤ off + ext) :
    DramCovered info (mySurfRes info) fp t m isW tgt lo hi := by
  refine ⟨_, hMem, hOp, ?_, ?_, hLo, hHi⟩
  · have hf := resolveBarTarget_surface_find hRes
    rcases hTgt with rfl | rfl <;> exact ⟨s, hf, rfl⟩
  · cases isW <;> simp

private theorem dram_covered_scratch {info : HwxInfo} {fp : VerifiedTaskFootprint}
    {t : Nat} {m : MicroOp} {isW : Bool} {p : DramAccessPort} {sz : Nat}
    {off ext lo hi : Nat} {cov : WriteCoverage}
    (hMem : { resource := BarResource.scratch
              lo := off, hi := off + ext, isWrite := isW, port := p, coverage := cov } ∈ fp.dramAccesses.toList)
    (hOp : m = dramAccessOp t { resource := BarResource.scratch
                                lo := off, hi := off + ext, isWrite := isW, port := p, coverage := cov })
    (hLo : off ≤ lo) (hHi : hi ≤ off + ext) :
    DramCovered info (mySurfRes info) fp t m isW (.scratch sz) lo hi := by
  refine ⟨_, hMem, hOp, rfl, ?_, hLo, hHi⟩
  cases isW <;> simp

private theorem l2_covered_of_mem {fp : VerifiedTaskFootprint} {m : MicroOp} {isW : Bool}
    {role : L2AccessRole} {lo0 hi0 lo hi : Nat}
    (hMem : { lo := lo0, hi := hi0, isWrite := isW, role := role } ∈ fp.l2Accesses.toList)
    (hTouch : l2OpTouches m { lo := lo0, hi := hi0, isWrite := isW, role := role })
    (hLo : lo0 ≤ lo) (hHi : hi ≤ hi0) :
    L2Covered fp m isW lo hi := by
  refine ⟨_, hMem, hTouch, ?_, hLo, hHi⟩
  cases isW <;> simp

set_option maxHeartbeats 2000000 in
private theorem verifyPeTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyPeTaskMulti n hpNe hpPe info task = .ok fp)
    (hPe : (do
      let mode ← decodeFieldChecked peCommonLayout (← reg task.writes regPeCommon "peCommon") "mode"
      if mode == peCommonTwoSrcValue then
        decodeTwoSrcOp info task.writes
      else if mode != peCommonOneSrcValue then
        unsupported s!"PE mode {toHex mode.toNat}"
      else
        match task.writes.find? (fun (w : DecodedWrite) => w.byteAddr == regPeOp) with
        | none =>
          let inScale ← chainConst (α := F16Exact) task.writes regPeInScale "peInScale"
          let bias    ← chainConst (α := F16Exact) task.writes regPeBias "peBias"
          let scale   ← chainConst (α := F16Exact) task.writes regPeScale "peScale"
          if inScale.isNone && bias.isNone && scale.isNone then
            .error "PE chain task without a constant"
          decodeOneSrcOp info task.writes chainRegs false (peF16Chain inScale bias scale)
        | some w =>
          if w.value == peOpAbsValue then decodeOneSrcOp info task.writes knownRegs false (peF16Unary .abs)
          else if w.value == peOpSquareValue then decodeOneSrcOp info task.writes knownRegs false (peF16Unary .square)
          else unsupported s!"peOp {toHex w.value.toNat}") = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  -- Peel `verifyPeTaskMulti` step by step without expanding nested join points.
  unfold verifyPeTaskMulti at hVer
  obtain ⟨⟨taskId, _, h7⟩, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoDuplicateWrites
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoUnmodelledDmaRegs
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckOmitted
  obtain ⟨wWin, hWinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHin, hHinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCin, hCinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wWout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTH, hThW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wPeCommon, hPcW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wPeTile, hPtW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTargetCfg, _, hVer⟩ := ex_bind_mf hVer
  have hfWin := myRequireDecodedWrite_ok hWinW
  have hfHin := myRequireDecodedWrite_ok hHinW
  have hfCin := myRequireDecodedWrite_ok hCinW
  have hfTh := myRequireDecodedWrite_ok hThW
  have hfPc := myRequireDecodedWrite_ok hPcW
  have hfPt := myRequireDecodedWrite_ok hPtW
  extract_lets -underBinder +onlyGivenNames jpBatch at hVer
  have hVer1 : jpBatch () = Except.ok fp := by
    split at hVer
    · exact (ex_throw_ite hVer).2
    · exact hVer
  clear hVer; dsimp -zeta only [jpBatch] at hVer1; clear jpBatch
  obtain ⟨outWU, hOutW, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨outHU, hOutH, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨woutU, _, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨houtU, _, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨thU, hThU, hVer1⟩ := ex_bind_mf hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- dims pos
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- out == in
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- targetCfg == 0
  obtain ⟨peMode, hPeMode, hVer1⟩ := ex_bind_mf hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- peMode 0x20 or 0x30
  obtain ⟨kU, hKU, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨mU, _, hVer1⟩ := ex_bind_mf hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- k range
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- th range
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- m == expM
  obtain ⟨wSrc1Cfg, hS1CfgW, hVer1⟩ := ex_bind_mf hVer1
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW
  obtain ⟨src1Cfg, hS1Cfg, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨m1V, hm1V⟩ : ∃ m1, decodeFieldChecked (portCfgMultiLayout "src1Cfg") wSrc1Cfg.value "mode" = .ok m1 := by
    obtain ⟨m1, hm1, _⟩ := ex_bind_mf hS1Cfg; exact ⟨m1, hm1⟩
  -- Match `hPe`'s `peCommon` mode with `peMode`
  obtain ⟨pcV, hPcReg, hPe⟩ := ex_bind_mf hPe
  obtain ⟨wPc', hfPc', rfl⟩ := reg_eq_find hPcReg
  rw [hfPc] at hfPc'; cases hfPc'
  obtain ⟨peMode', hPeMode', hPe⟩ := ex_bind_mf hPe
  rw [hPeMode] at hPeMode'; cases hPeMode'
  -- Split on `twoSource := peMode == peCommonTwoSrcValue`
  cases hTwo : (peMode == peCommonTwoSrcValue) with
  | true =>
    simp only [hTwo, ↓reduceIte] at hPe
    -- Peel `src2Cfg?` (twoSource = true)
    extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer1
    simp only [hTwo, ↓reduceIte] at hVer1
    obtain ⟨wSrc2Cfg, hS2CfgW, hVer1⟩ := ex_bind_mf hVer1
    have hfS2Cfg := myRequireDecodedWrite_ok hS2CfgW
    obtain ⟨s2Opt, hS2Opt, hVer1⟩ := ex_bind_mf hVer1
    obtain ⟨s2Cfg, hS2Cfg, rfl⟩ := ex_map_ok hS2Opt
    obtain ⟨m2V, hm2V⟩ : ∃ m2, decodeFieldChecked (portCfgMultiLayout "src2Cfg") wSrc2Cfg.value "mode" = .ok m2 := by
      obtain ⟨m2, hm2, _⟩ := ex_bind_mf hS2Cfg; exact ⟨m2, hm2⟩
    dsimp -zeta only [jpS2Cfg] at hVer1
    -- Peel `resCfg`
    obtain ⟨wResCfg, hResCfgW, hVer1⟩ := ex_bind_mf hVer1
    have hfResCfg := myRequireDecodedWrite_ok hResCfgW
    obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer1⟩ := ex_bind_mf hVer1
    obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
    -- Decode `hPe : decodeTwoSrcOp info task.writes = .ok op`
    obtain ⟨_, bop, c, h, w, th, bcast, c1, h1, w1, c2, h2, w2, src1, src2, dst, src1Stage?, src2Stage?, dstStage?,
      hDims, hTh, hBcast, hD1, hD2, hSrc1, hSrc2, hDst, hSS1, hSS2, hDS, rfl⟩ := decodeTwoSrcOp_extract hPe
    · have ⟨hc0, hh0, hw0⟩ := decodeDims_pos hDims
      have ⟨hc1c, hh1c, hw1c⟩ := srcDims_cases hD1
      have ⟨hc2c, hh2c, hw2c⟩ := srcDims_cases hD2
      have hc1p : 0 < c1 := by rcases hc1c with rfl | rfl <;> omega
      have hh1p : 0 < h1 := by rcases hh1c with rfl | rfl <;> omega
      have hc2p : 0 < c2 := by rcases hc2c with rfl | rfl <;> omega
      have hh2p : 0 < h2 := by rcases hh2c with rfl | rfl <;> omega
      have ⟨hsSrc1, _⟩ := decodeSrcMemPort_props hSrc1
      have ⟨hsSrc2, _⟩ := decodeSrcMemPort_props hSrc2
      have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
      obtain ⟨wW', winU', wH', hinU', wC', hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, _⟩ :=
        decodeDims_extract hDims
      rw [hfWin] at hfW'; cases hfW'; rw [hOutW] at hWin'; cases hWin'
      rw [hfHin] at hfH'; cases hfH'; rw [hOutH] at hHin'; cases hHin'
      rw [hfCin] at hfC'; cases hfC'
      obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
      rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
      obtain ⟨wBc, hfBc, rfl⟩ := reg_eq_find hBcast
      -- Step 5 (broadcast) via `extract_lets`
      extract_lets -underBinder +onlyGivenNames jpBcast at hVer1
      simp -zeta only [hTwo, ↓reduceIte] at hVer1
      have hBcFind : task.writes.find? (fun w => w.byteAddr == regPeBcast) = some wBc := hfBc
      -- Reduce `bcastWord` via `hBcFind`
      extract_lets -underBinder +onlyGivenNames bcastWord at hVer1
      have hBcastEq : bcastWord = wBc.value := by
        change (match task.writes.find? (fun w => w.byteAddr == regPeBcast) with | some wb => wb.value | none => 0) = wBc.value
        rw [hBcFind]
      rw [hBcastEq] at hVer1; clear bcastWord hBcastEq
      obtain ⟨b1W, hB1W, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨b1H, hB1H, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨b1C, hB1C, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨b2W, hB2W, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨b2H, hB2H, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨b2C, hB2C, hVer1⟩ := ex_bind_mf hVer1
      have ⟨_, hVer1⟩ := ex_throw_ite hVer1
      have ⟨_, hVer1⟩ := ex_throw_ite hVer1
      dsimp -zeta only at hVer1
      extract_lets -underBinder +onlyGivenNames c1v h1v w1v c2v h2v w2v jpBc1 at hVer1
      have hVerBc1 : jpBc1 () = Except.ok fp := by
        split at hVer1
        · have ⟨_, hVer1⟩ := ex_throw_ite hVer1
          exact (ex_throw_ite hVer1).2
        · exact hVer1
      clear hVer1; dsimp -zeta only [jpBc1] at hVerBc1; clear jpBc1
      extract_lets -underBinder +onlyGivenNames jpBc2 at hVerBc1
      have hVerBc2 : jpBc2 () = Except.ok fp := by
        split at hVerBc1
        · have ⟨_, hVerBc1⟩ := ex_throw_ite hVerBc1
          exact (ex_throw_ite hVerBc1).2
        · exact hVerBc1
      clear hVerBc1; dsimp -zeta only [jpBc2] at hVerBc2
      obtain ⟨_, hEqBc, hVerBc2⟩ := ex_bind_mf hVerBc2; cases hEqBc
      dsimp -zeta only [jpBcast, c1v, h1v, w1v, c2v, h2v, w2v] at hVerBc2
      -- Match `(c1, h1, w1)` and `(c2, h2, w2)`
      unfold srcDims at hD1 hD2
      obtain ⟨fc1, hFc1, hD1⟩ := ex_bind_mf hD1
      obtain ⟨fh1, hFh1, hD1⟩ := ex_bind_mf hD1
      obtain ⟨fw1, hFw1, hD1⟩ := ex_bind_mf hD1
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hD1
      rw [show ("src1" ++ "C") = "src1C" from rfl, hB1C] at hFc1; cases hFc1
      rw [show ("src1" ++ "H") = "src1H" from rfl, hB1H] at hFh1; cases hFh1
      rw [show ("src1" ++ "W") = "src1W" from rfl, hB1W] at hFw1; cases hFw1
      rcases hD1 with ⟨rfl, rfl, rfl⟩
      obtain ⟨fc2, hFc2, hD2⟩ := ex_bind_mf hD2
      obtain ⟨fh2, hFh2, hD2⟩ := ex_bind_mf hD2
      obtain ⟨fw2, hFw2, hD2⟩ := ex_bind_mf hD2
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hD2
      rw [show ("src2" ++ "C") = "src2C" from rfl, hB2C] at hFc2; cases hFc2
      rw [show ("src2" ++ "H") = "src2H" from rfl, hB2H] at hFh2; cases hFh2
      rw [show ("src2" ++ "W") = "src2W" from rfl, hB2W] at hFw2; cases hFw2
      rcases hD2 with ⟨rfl, rfl, rfl⟩
      -- Extract ports from `decodeSrcMemPort` / `decodeResMemPort`
      obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc1
      rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
      obtain ⟨cfgW2', m2', hfC2', hm2', hS2L2Ex, hS2DmaEx⟩ := decodeSrcMemPort_extract hSrc2
      rw [hfS2Cfg] at hfC2'; cases hfC2'; rw [hm2V] at hm2'; cases hm2'
      obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
      rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
      -- Step 6: resolve `src1DmaTarget?`, `src2DmaTarget?`, `resDmaTarget?`
      extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 jpS1Tgt at hVerBc2
      obtain ⟨hS1IsL2, hVerBc2⟩ := ex_ite_infer_cond hVerBc2 (b := (m1V == portModeL2)) (by
        obtain ⟨m1, hm1, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        rw [hm1V] at hm1; cases hm1
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        cases hFirst : (task.taskIndex == 0) with
        | true =>
          simp only [hFirst, ↓reduceIte] at hS1Cfg
          have ⟨hNotL2, hS1Cfg⟩ := ex_throw_ite hS1Cfg
          have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
          cases hS1Cfg; exact hNotL2.symm
        | false =>
          simp only [hFirst, Bool.false_eq_true, ↓reduceIte] at hS1Cfg
          have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
          cases hm : (m1V == portModeL2) with
          | true =>
            simp only [hm, ↓reduceIte] at hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            cases hS1Cfg; exact rfl
          | false =>
            simp only [hm, Bool.false_eq_true, ↓reduceIte] at hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            cases hS1Cfg; exact rfl)
      have hS1TgtEx : ∃ s1Tgt,
          (m1V = portModeL2 → s1Tgt = none) ∧
          (m1V ≠ portModeL2 → ∃ slot tgt off, s1Tgt = some (slot, tgt, off) ∧
            resolveBarTarget info slot = .ok tgt ∧
            src1.port.base = off ∧
            (∃ wR wP, task.writes.find? (fun w => w.byteAddr == regSrc1DmaRowStride) = some wR ∧
              task.writes.find? (fun w => w.byteAddr == regSrc1DmaPlaneStride) = some wP ∧
              src1.port.layout = .chw ∧ src1.port.rowStride = wR.value.toNat ∧ src1.port.chanStride = wP.value.toNat) ∧
            match tgt with
            | .surface s => src1.target = .inputSurf s.sect.addr s.span.toNat
            | .scratch sc => src1.target = .scratch sc.size.toNat
            | _ => False) ∧
          jpS1Tgt s1Tgt = Except.ok fp := by
        cases hL2 : (m1V == portModeL2) with
        | true =>
          simp -zeta only [hL2, ↓reduceIte] at hVerBc2
          obtain ⟨⟨⟩, _, hVerBc2⟩ := ex_bind_mf hVerBc2
          obtain ⟨_, hP, hVerBc2⟩ := ex_bind_mf hVerBc2; cases hP
          have hEq := beq_iff_eq.mp hL2
          exact ⟨none, fun _ => rfl, fun hne => absurd hEq hne, hVerBc2⟩
        | false =>
          simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVerBc2
          obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVerBc2⟩ := ex_bind_mf hVerBc2
          obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
          have hNe := beq_eq_false_iff_ne.mp hL2
          obtain ⟨_, _, hLay1, wLo', wHi', wR', wP', slot', tgt', hfLo', hfHi', hfR', hfP',
            hSLo', hSHi', hResT', hB1, hR1, hP1, hTgtMatch⟩ := hS1DmaEx hNe
          rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
          rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
          cases tgt with
          | surface s =>
            dsimp -zeta only at hVerBc2
            have ⟨_, hVerBc2⟩ := ex_throw_ite hVerBc2
            have ⟨_, hVerBc2⟩ := ex_throw_ite hVerBc2
            have ⟨_, hVerBc2⟩ := ex_throw_ite hVerBc2
            obtain ⟨_, hP, hVerBc2⟩ := ex_bind_mf hVerBc2; cases hP
            exact ⟨some (slot, .surface s, off), fun heq => absurd heq hNe,
              fun _ => ⟨slot, .surface s, off, rfl, hResT, hB1.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLay1, hR1, hP1⟩, hTgtMatch⟩,
              hVerBc2⟩
          | scratch sc =>
            dsimp -zeta only at hVerBc2
            have ⟨_, hVerBc2⟩ := ex_throw_ite hVerBc2
            have ⟨_, hVerBc2⟩ := ex_throw_ite hVerBc2
            obtain ⟨_, hP, hVerBc2⟩ := ex_bind_mf hVerBc2; cases hP
            exact ⟨some (slot, .scratch sc, off), fun heq => absurd heq hNe,
              fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB1.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLay1, hR1, hP1⟩, hTgtMatch⟩,
              hVerBc2⟩
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer2⟩ := hS1TgtEx
      dsimp -zeta only [jpS1Tgt] at hVer2
      -- Resolve `src2DmaTarget?`
      extract_lets -underBinder +onlyGivenNames jpS2Tgt at hVer2
      obtain ⟨hS2IsL2, hVer2⟩ := ex_ite_infer_cond hVer2 (b := (m2V == portModeL2)) (by
        obtain ⟨m2, hm2, hS2Cfg⟩ := ex_bind_mf hS2Cfg
        rw [hm2V] at hm2; cases hm2
        obtain ⟨_, _, hS2Cfg⟩ := ex_bind_mf hS2Cfg
        obtain ⟨_, _, hS2Cfg⟩ := ex_bind_mf hS2Cfg
        obtain ⟨_, _, hS2Cfg⟩ := ex_bind_mf hS2Cfg
        obtain ⟨_, _, hS2Cfg⟩ := ex_bind_mf hS2Cfg
        obtain ⟨_, _, hS2Cfg⟩ := ex_bind_mf hS2Cfg
        obtain ⟨_, _, hS2Cfg⟩ := ex_bind_mf hS2Cfg
        obtain ⟨_, _, hS2Cfg⟩ := ex_bind_mf hS2Cfg
        obtain ⟨_, _, hS2Cfg⟩ := ex_bind_mf hS2Cfg
        have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
        have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
        cases hFirst : (task.taskIndex == 0) with
        | true =>
          simp only [hFirst, ↓reduceIte] at hS2Cfg
          have ⟨hNotL2, hS2Cfg⟩ := ex_throw_ite hS2Cfg
          have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
          cases hS2Cfg; exact hNotL2.symm
        | false =>
          simp only [hFirst, Bool.false_eq_true, ↓reduceIte] at hS2Cfg
          have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
          cases hm : (m2V == portModeL2) with
          | true =>
            simp only [hm, ↓reduceIte] at hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            cases hS2Cfg; exact rfl
          | false =>
            simp only [hm, Bool.false_eq_true, ↓reduceIte] at hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            cases hS2Cfg; exact rfl)
      have hS2TgtEx : ∃ s2Tgt,
          (m2V = portModeL2 → s2Tgt = none) ∧
          (m2V ≠ portModeL2 → ∃ slot tgt off, s2Tgt = some (slot, tgt, off) ∧
            resolveBarTarget info slot = .ok tgt ∧
            src2.port.base = off ∧
            (∃ wR wP, task.writes.find? (fun w => w.byteAddr == regSrc2DmaRowStride) = some wR ∧
              task.writes.find? (fun w => w.byteAddr == regSrc2DmaPlaneStride) = some wP ∧
              src2.port.layout = .chw ∧ src2.port.rowStride = wR.value.toNat ∧ src2.port.chanStride = wP.value.toNat) ∧
            match tgt with
            | .surface s => src2.target = .inputSurf s.sect.addr s.span.toNat
            | .scratch sc => src2.target = .scratch sc.size.toNat
            | _ => False) ∧
          jpS2Tgt s2Tgt = Except.ok fp := by
        cases hL2 : (m2V == portModeL2) with
        | true =>
          simp -zeta only [hL2, ↓reduceIte] at hVer2
          obtain ⟨⟨⟩, _, hVer2⟩ := ex_bind_mf hVer2
          obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
          have hEq := beq_iff_eq.mp hL2
          exact ⟨none, fun _ => rfl, fun hne => absurd hEq hne, hVer2⟩
        | false =>
          simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer2
          obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer2⟩ := ex_bind_mf hVer2
          obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
          have hNe := beq_eq_false_iff_ne.mp hL2
          obtain ⟨_, _, hLay2, wLo', wHi', wR', wP', slot', tgt', hfLo', hfHi', hfR', hfP',
            hSLo', hSHi', hResT', hB2, hR2, hP2, hTgtMatch⟩ := hS2DmaEx hNe
          rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
          rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
          cases tgt with
          | surface s =>
            dsimp -zeta only at hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
            exact ⟨some (slot, .surface s, off), fun heq => absurd heq hNe,
              fun _ => ⟨slot, .surface s, off, rfl, hResT, hB2.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLay2, hR2, hP2⟩, hTgtMatch⟩,
              hVer2⟩
          | scratch sc =>
            dsimp -zeta only at hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
            exact ⟨some (slot, .scratch sc, off), fun heq => absurd heq hNe,
              fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB2.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLay2, hR2, hP2⟩, hTgtMatch⟩,
              hVer2⟩
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨src2DmaTgt?, hS2TgtL2, hS2TgtDma, hVer3⟩ := hS2TgtEx
      dsimp -zeta only [jpS2Tgt] at hVer3
      -- Resolve `resDmaTarget?`
      extract_lets -underBinder +onlyGivenNames jpResTgt at hVer3
      have hResTgtEx : ∃ rTgt,
          (resIsL2 = true → rTgt = none) ∧
          (resIsL2 = false → ∃ slot tgt off, rTgt = some (slot, tgt, off) ∧
            resolveBarTarget info slot = .ok tgt ∧
            dst.port.base = off ∧
            (∃ wR wP, task.writes.find? (fun w => w.byteAddr == regResDmaRowStride) = some wR ∧
              task.writes.find? (fun w => w.byteAddr == regResDmaPlaneStride) = some wP ∧
              dst.port.layout = .chw ∧ dst.port.rowStride = wR.value.toNat ∧ dst.port.chanStride = wP.value.toNat) ∧
            match tgt with
            | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
            | .scratch sc => dst.target = .scratch sc.size.toNat
            | _ => False) ∧
          jpResTgt rTgt = Except.ok fp := by
        cases hRL2 : resIsL2 with
        | true =>
          simp -zeta only [hRL2, ↓reduceIte] at hVer3
          obtain ⟨⟨⟩, _, hVer3⟩ := ex_bind_mf hVer3
          obtain ⟨_, hP, hVer3⟩ := ex_bind_mf hVer3; cases hP
          exact ⟨none, fun _ => rfl, (fun hc => by cases hc), hVer3⟩
        | false =>
          simp -zeta only [hRL2, Bool.false_eq_true, ↓reduceIte] at hVer3
          obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer3⟩ := ex_bind_mf hVer3
          obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
          have hNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
          obtain ⟨_, _, hLayR, wLo', wHi', wR', wP', slot', tgt', hfLo', hfHi', hfR', hfP',
            hSLo', hSHi', hResT', hBR, hRR, hPR, hTgtMatch⟩ := hResDmaEx hNe
          rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
          rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
          cases tgt with
          | surface s =>
            dsimp -zeta only at hVer3
            have ⟨_, hVer3⟩ := ex_throw_ite hVer3
            have ⟨_, hVer3⟩ := ex_throw_ite hVer3
            have ⟨_, hVer3⟩ := ex_throw_ite hVer3
            dsimp -zeta only at hVer3
            extract_lets -underBinder +onlyGivenNames jpA1 at hVer3
            have hVer3a : jpA1 () = Except.ok fp := by
              split at hVer3
              · exact (ex_throw_ite hVer3).2
              · exact hVer3
            dsimp -zeta only [jpA1] at hVer3a
            extract_lets -underBinder +onlyGivenNames jpA2 at hVer3a
            have hVer3b : jpA2 () = Except.ok fp := by
              split at hVer3a
              · exact (ex_throw_ite hVer3a).2
              · exact hVer3a
            dsimp -zeta only [jpA2] at hVer3b
            obtain ⟨_, hP, hVer3b⟩ := ex_bind_mf hVer3b; cases hP
            exact ⟨some (slot, .surface s, off), (fun hc => by cases hc),
              fun _ => ⟨slot, .surface s, off, rfl, hResT, hBR.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLayR, hRR, hPR⟩, hTgtMatch⟩,
              hVer3b⟩
          | scratch sc =>
            dsimp -zeta only at hVer3
            have ⟨_, hVer3⟩ := ex_throw_ite hVer3
            have ⟨_, hVer3⟩ := ex_throw_ite hVer3
            obtain ⟨_, hP, hVer3⟩ := ex_bind_mf hVer3; cases hP
            exact ⟨some (slot, .scratch sc, off), (fun hc => by cases hc),
              fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hBR.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLayR, hRR, hPR⟩, hTgtMatch⟩,
              hVer3⟩
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨resDmaTgt?, hResTgtL2, hResTgtDma, hVer4⟩ := hResTgtEx
      dsimp -zeta only [jpResTgt] at hVer4
      -- Step 7: skip PE arithmetic block
      extract_lets -underBinder +onlyGivenNames peOpW peBiasW peScaleW peInScaleW jpS7 at hVer4
      simp -zeta only [hTwo, ↓reduceIte] at hVer4
      have hVer5 : jpS7 () = Except.ok fp := by
        cases hOp : peOpW with
        | some szw =>
          simp -zeta only [hOp] at hVer4
          have ⟨_, hVer4⟩ := ex_throw_ite hVer4
          exact (ex_throw_ite hVer4).2
        | none =>
          simp -zeta only [hOp] at hVer4
          simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer4
      dsimp -zeta only [jpS7] at hVer5
      -- Step 8: L2 accesses (`src1`, `src2`, `res`)
      extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer5
      obtain ⟨wSrc1Base, hS1BW, hVer5⟩ := ex_bind_mf hVer5
      obtain ⟨wSrc1Chs, hS1CW, hVer5⟩ := ex_bind_mf hVer5
      obtain ⟨wSrc1Row, hS1RW, hVer5⟩ := ex_bind_mf hVer5
      have hfS1B := myRequireDecodedWrite_ok hS1BW
      have hfS1C := myRequireDecodedWrite_ok hS1CW
      have hfS1R := myRequireDecodedWrite_ok hS1RW
      extract_lets -underBinder +onlyGivenNames s1L2B s1Chs s1Row jpL2_1 at hVer5
      have hVer5 := (ex_ite_infer_cond hVer5 hS1IsL2).2
      have hL2_1 : ∃ (l2_1 : Array VerifiedL2Access),
          (src1.target = .l2 →
            ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.lo ≤ src1.port.base ∧
              src1.port.base + src1.port.extent
                (if b1C == 1 then 1 else wCin.value.toNat)
                (if b1H == 1 then 1 else outHU.toNat)
                (if b1W == 1 then 1 else outWU.toNat) ≤ a.hi) ∧
          (∀ r, src1Stage? = some r →
            ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
          jpL2_1 () l2_1 = Except.ok fp := by
        cases hL2 : (m1V == portModeL2) with
        | true =>
          simp -zeta only [hL2, ↓reduceIte] at hVer5
          obtain ⟨⟨⟩, _, hVer5⟩ := ex_bind_mf hVer5
          have ⟨_, hVer5⟩ := ex_throw_ite hVer5
          have ⟨hRowEq, hVer5⟩ := ex_throw_ite hVer5
          have hModeL2 : m1V = portModeL2 := beq_iff_eq.mp hL2
          obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hS1L2Ex hModeL2
          rw [hfS1B] at hfB'; cases hfB'; rw [hfS1C] at hfC'; cases hfC'; rw [hfS1R] at hfR'; cases hfR'
          have hRowVal : wSrc1Row.value.toNat = (if b1C == 1 then 1 else wCin.value.toNat) * (2 * alignUp (if b1W == 1 then 1 else outWU.toNat) 8) :=
            bne_eq_false_iff_eq.mp hRowEq
          refine ⟨l2Accs0.push
            { lo := s1L2B
              hi := s1L2B + alignUp ((if b1H == 1 then 1 else outHU.toNat) * ((if b1C == 1 then 1 else wCin.value.toNat) * (2 * alignUp (if b1W == 1 then 1 else outWU.toNat) 8))) 64
              isWrite := false, role := .src1L2 }, ?_, ?_, hVer5⟩
          · intro _
            refine ⟨_, mem_toList_push_right _ _, trivial, by simp [s1L2B, hB], ?_⟩
            rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [s1L2B]
          · intro r hr
            have hNone := (decodeSrcStage_props hSS1).1 hTgtL2
            rw [hNone] at hr; cases hr
        | false =>
          simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer5
          obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
          obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
          have ⟨_, hVer5⟩ := ex_throw_ite_prop hVer5; dsimp -zeta only at hVer5
          have ⟨_, hVer5⟩ := ex_throw_ite hVer5
          have ⟨_, hVer5⟩ := ex_throw_ite hVer5
          have ⟨_, hVer5⟩ := ex_throw_ite hVer5
          have hModeNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
          obtain ⟨_, hTgtNe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hS1DmaEx hModeNe
          refine ⟨l2Accs0.push
            { lo := s1L2B
              hi := s1L2B + (if (if b1H == 1 then 1 else outHU.toNat) > 1 then thU.toNat else 1) * s1Row
              isWrite := true, role := .src1Stage }, ?_, ?_, hVer5⟩
          · intro hEq; exact absurd hEq hTgtNe
          · intro r hr
            obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeSrcStage_some_extract (hSS1.trans (congrArg Except.ok hr))
            rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
            refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [s1L2B, hLo], ?_⟩
            rw [hHi]; simp [s1L2B, s1Row]
      obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer6⟩ := hL2_1
      dsimp -zeta only [jpL2_1] at hVer6
      -- src2 L2 access
      extract_lets -underBinder +onlyGivenNames jpL2_2 at hVer6
      obtain ⟨wSrc2Base, hS2BW, hVer6⟩ := ex_bind_mf hVer6
      obtain ⟨wSrc2Chs, hS2CW, hVer6⟩ := ex_bind_mf hVer6
      obtain ⟨wSrc2Row, hS2RW, hVer6⟩ := ex_bind_mf hVer6
      have hfS2B := myRequireDecodedWrite_ok hS2BW
      have hfS2C := myRequireDecodedWrite_ok hS2CW
      have hfS2R := myRequireDecodedWrite_ok hS2RW
      extract_lets -underBinder +onlyGivenNames s2L2B s2Chs s2Row at hVer6
      have hVer6 := (ex_ite_infer_cond hVer6 hS2IsL2).2
      have hL2_2 : ∃ (l2_2 : Array VerifiedL2Access),
          (∀ x ∈ l2_1.toList, x ∈ l2_2.toList) ∧
          (src2.target = .l2 →
            ∃ a ∈ l2_2.toList, l2OpTouches (.s2 t) a ∧ a.lo ≤ src2.port.base ∧
              src2.port.base + src2.port.extent
                (if b2C == 1 then 1 else wCin.value.toNat)
                (if b2H == 1 then 1 else outHU.toNat)
                (if b2W == 1 then 1 else outWU.toNat) ≤ a.hi) ∧
          (∀ r, src2Stage? = some r →
            ∃ a ∈ l2_2.toList, l2OpTouches (.s2 t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
          jpL2_2 () l2_2 = Except.ok fp := by
        cases hL2 : (m2V == portModeL2) with
        | true =>
          simp -zeta only [hL2, ↓reduceIte] at hVer6
          obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6
          have ⟨_, hVer6⟩ := ex_throw_ite hVer6
          have ⟨hRowEq, hVer6⟩ := ex_throw_ite hVer6
          have hModeL2 : m2V = portModeL2 := beq_iff_eq.mp hL2
          obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hS2L2Ex hModeL2
          rw [hfS2B] at hfB'; cases hfB'; rw [hfS2C] at hfC'; cases hfC'; rw [hfS2R] at hfR'; cases hfR'
          have hRowVal : wSrc2Row.value.toNat = (if b2C == 1 then 1 else wCin.value.toNat) * (2 * alignUp (if b2W == 1 then 1 else outWU.toNat) 8) :=
            bne_eq_false_iff_eq.mp hRowEq
          refine ⟨l2_1.push { lo := s2L2B,
                              hi := s2L2B + alignUp ((if b2H == 1 then 1 else outHU.toNat) * ((if b2C == 1 then 1 else wCin.value.toNat) * (2 * alignUp (if b2W == 1 then 1 else outWU.toNat) 8))) 64,
                              isWrite := false, role := .src2L2 },
            fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer6⟩
          · intro _
            refine ⟨_, mem_toList_push_right _ _, trivial, by simp [s2L2B, hB], ?_⟩
            rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [s2L2B]
          · intro r hr
            have hNone := (decodeSrcStage_props hSS2).1 hTgtL2
            rw [hNone] at hr; cases hr
        | false =>
          simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer6
          obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
          obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
          have ⟨_, hVer6⟩ := ex_throw_ite_prop hVer6; dsimp -zeta only at hVer6
          have ⟨_, hVer6⟩ := ex_throw_ite hVer6
          have ⟨_, hVer6⟩ := ex_throw_ite hVer6
          have ⟨_, hVer6⟩ := ex_throw_ite hVer6
          have hModeNe : m2V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
          obtain ⟨_, hTgtNe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hS2DmaEx hModeNe
          refine ⟨l2_1.push { lo := s2L2B,
                              hi := s2L2B + (if (if b2H == 1 then 1 else outHU.toNat) > 1 then thU.toNat else 1) * s2Row,
                              isWrite := true, role := .src2Stage },
            fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer6⟩
          · intro hEq; exact absurd hEq hTgtNe
          · intro r hr
            obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeSrcStage_some_extract (hSS2.trans (congrArg Except.ok hr))
            rw [hfS2B] at hfB'; cases hfB'; rw [hfS2R] at hfR'; cases hfR'
            refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [s2L2B, hLo], ?_⟩
            rw [hHi]; simp [s2L2B, s2Row]
      obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer7⟩ := hL2_2
      dsimp -zeta only [jpL2_2] at hVer7
      -- res L2 access
      obtain ⟨wResBase, hResBW, hVer7⟩ := ex_bind_mf hVer7
      have hfResB := myRequireDecodedWrite_ok hResBW
      extract_lets -underBinder +onlyGivenNames resL2B jpL2_3 at hVer7
      have hL2_3 : ∃ (l2_3 : Array VerifiedL2Access),
          (∀ x ∈ l2_2.toList, x ∈ l2_3.toList) ∧
          (dst.target = .l2 →
            ∃ a ∈ l2_3.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
              dst.port.base + dst.port.extent wCin.value.toNat outHU.toNat outWU.toNat ≤ a.hi) ∧
          (∀ r, dstStage? = some r →
            ∃ a ∈ l2_3.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
          jpL2_3 () l2_3 = Except.ok fp := by
        cases hL2 : resIsL2 with
        | true =>
          simp -zeta only [hL2, ↓reduceIte] at hVer7
          obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer7
          obtain ⟨wResChs, hRCW, hVer7⟩ := ex_bind_mf hVer7
          obtain ⟨wResRow, hRRW, hVer7⟩ := ex_bind_mf hVer7
          have hfRC := myRequireDecodedWrite_ok hRCW
          have hfRR := myRequireDecodedWrite_ok hRRW
          have ⟨_, hVer7⟩ := ex_throw_ite hVer7
          have ⟨hRowEq, hVer7⟩ := ex_throw_ite hVer7
          have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hL2)
          obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hResL2Ex hModeL2
          rw [hfResB] at hfB'; cases hfB'; rw [hfRC] at hfC'; cases hfC'; rw [hfRR] at hfR'; cases hfR'
          have hRowVal : wResRow.value.toNat = wCin.value.toNat * (2 * alignUp outWU.toNat 8) :=
            bne_eq_false_iff_eq.mp hRowEq
          refine ⟨l2_2.push { lo := resL2B,
                              hi := resL2B + alignUp (outHU.toNat * (wCin.value.toNat * (2 * alignUp outWU.toNat 8))) 64,
                              isWrite := true, role := .resL2 },
            fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer7⟩
          · intro _
            refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hB], ?_⟩
            rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [resL2B]
          · intro r hr
            have hNone := (decodeResStage_props hDS).1 hTgtL2
            rw [hNone] at hr; cases hr
        | false =>
          simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer7
          have ⟨_, hVer7⟩ := ex_throw_ite hVer7
          have ⟨_, hVer7⟩ := ex_throw_ite hVer7
          have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2)
          obtain ⟨_, hTgtNe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hResDmaEx hModeNe
          cases hDir : direct with
          | true =>
            simp -zeta only [hDir, ↓reduceIte] at hVer7
            obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer7
            have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
            let expDrow := 2 * min (alignUp outWU.toNat 8) (max ((1 : Nat) <<< kU.toNat) 32)
            refine ⟨l2_2.push { lo := resL2B,
                                hi := resL2B + alignUp (max 2048 (min (wCin.value.toNat * expDrow * thU.toNat) (4 * expDrow * thU.toNat))) 64,
                                isWrite := true, role := .resStage },
              fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer7⟩
            · intro hEq; exact absurd hEq hTgtNe
            · intro r hr
              obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
                decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
              rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
              rw [hfResB] at hfB'; cases hfB'
              obtain ⟨wPT', kU', hfPT', hK', hHi⟩ := hD1 hDir1
              rw [hfPt] at hfPT'; cases hfPT'; rw [hKU] at hK'; cases hK'
              refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
              rw [hHi]; simp [resL2B, expDrow]
          | false =>
            simp -zeta only [hDir, Bool.false_eq_true, ↓reduceIte] at hVer7
            obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
            obtain ⟨wResRow, hRRW, hVer7⟩ := ex_bind_mf hVer7
            obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
            obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
            have hfRR := myRequireDecodedWrite_ok hRRW
            have ⟨_, hVer7⟩ := ex_throw_ite_prop hVer7; dsimp -zeta only at hVer7
            have ⟨_, hVer7⟩ := ex_throw_ite hVer7
            have ⟨_, hVer7⟩ := ex_throw_ite hVer7
            have ⟨_, hVer7⟩ := ex_throw_ite hVer7
            have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hDir)
            refine ⟨l2_2.push { lo := resL2B,
                                hi := resL2B + thU.toNat * wResRow.value.toNat,
                                isWrite := true, role := .resStage },
              fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer7⟩
            · intro hEq; exact absurd hEq hTgtNe
            · intro r hr
              obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩ :=
                decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
              rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
              rw [hfResB] at hfB'; cases hfB'
              obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
              rw [hfRR] at hfR'; cases hfR'
              refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
              rw [hHi]; simp [resL2B]
      obtain ⟨l2_3, hL2_23, hL2_3_res, hL2_3_stg, hVer8⟩ := hL2_3
      dsimp -zeta only [jpL2_3] at hVer8
      obtain ⟨⟨⟩, _, hVer8⟩ := ex_bind_mf hVer8 -- vCheckTaskL2Accesses
      -- Step 9: DRAM accesses (`src1Dma`, `src2Dma`, `resDma`)
      extract_lets -underBinder +onlyGivenNames jpD1 at hVer8
      have hDram1 : ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
          (src1.target ≠ .l2 →
            ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src1.target a.resource ∧
              a.lo ≤ src1.port.base ∧
              src1.port.base + src1.port.extent
                (if b1C == 1 then 1 else wCin.value.toNat)
                (if b1H == 1 then 1 else outHU.toNat)
                (if b1W == 1 then 1 else outWU.toNat) ≤ a.hi) ∧
          jpD1 () d1 sy1 = Except.ok fp := by
        by_cases hMode : m1V = portModeL2
        · have hNone := hS1TgtL2 hMode; rw [hNone] at hVer8
          exact ⟨dramAccs0, sync0, fun hne => absurd (hS1L2Ex hMode).1 hne, hVer8⟩
        · obtain ⟨slot, tgt, off, hSome, hResT, hB1, ⟨wR', wP', hfR', hfP', hLay1, hR1, hP1⟩, hTgtMatch⟩ := hS1TgtDma hMode
          rw [hSome] at hVer8; dsimp -zeta only at hVer8
          obtain ⟨⟨_, _⟩, _, hVer8⟩ := ex_bind_mf hVer8
          obtain ⟨_, _, hVer8⟩ := ex_bind_mf hVer8
          have ⟨_, hVer8⟩ := ex_throw_ite hVer8
          obtain ⟨⟨ext, _⟩, hExt, hVer8⟩ := ex_bind_mf hVer8
          cases tgt with
          | surface s =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hfR' hfP' hLay1 hR1 hP1 hsSrc1
              hc1p hh1p (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨dramAccs0.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := false, port := .src1Dma },
              _, ?_, hVer8⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, ?_, ?_⟩
            · dsimp only; rw [hB1]; exact Nat.le_refl _
            · dsimp only; rw [hB1]; omega
          | scratch sc =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hfR' hfP' hLay1 hR1 hP1 hsSrc1
              hc1p hh1p (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨dramAccs0.push { resource := .scratch, lo := off, hi := off + ext, isWrite := false, port := .src1Dma },
              _, ?_, hVer8⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, ?_, ?_⟩
            · dsimp only; rw [hB1]; exact Nat.le_refl _
            · dsimp only; rw [hB1]; omega
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨d1, sy1, hD1Cov, hVer9⟩ := hDram1
      dsimp -zeta only [jpD1] at hVer9
      extract_lets -underBinder +onlyGivenNames jpD2 at hVer9
      have hDram2 : ∃ (d2 : Array VerifiedDramAccess) (sy2 : TaskSyncInfo),
          (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
          (src2.target ≠ .l2 →
            ∃ a ∈ d2.toList, (.s2 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src2.target a.resource ∧
              a.lo ≤ src2.port.base ∧
              src2.port.base + src2.port.extent
                (if b2C == 1 then 1 else wCin.value.toNat)
                (if b2H == 1 then 1 else outHU.toNat)
                (if b2W == 1 then 1 else outWU.toNat) ≤ a.hi) ∧
          jpD2 () d2 sy2 = Except.ok fp := by
        by_cases hMode : m2V = portModeL2
        · have hNone := hS2TgtL2 hMode; rw [hNone] at hVer9
          exact ⟨d1, sy1, fun _ hx => hx, fun hne => absurd (hS2L2Ex hMode).1 hne, hVer9⟩
        · obtain ⟨slot, tgt, off, hSome, hResT, hB2, ⟨wR', wP', hfR', hfP', hLay2, hR2, hP2⟩, hTgtMatch⟩ := hS2TgtDma hMode
          rw [hSome] at hVer9; dsimp -zeta only at hVer9
          obtain ⟨⟨_, _⟩, _, hVer9⟩ := ex_bind_mf hVer9
          obtain ⟨_, _, hVer9⟩ := ex_bind_mf hVer9
          have ⟨_, hVer9⟩ := ex_throw_ite hVer9
          obtain ⟨⟨ext, _⟩, hExt, hVer9⟩ := ex_bind_mf hVer9
          cases tgt with
          | surface s =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hfR' hfP' hLay2 hR2 hP2 hsSrc2
              hc2p hh2p (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨d1.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := false, port := .src2Dma },
              _, fun _ hx => mem_toList_push_left hx, ?_, hVer9⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, ?_, ?_⟩
            · dsimp only; rw [hB2]; exact Nat.le_refl _
            · dsimp only; rw [hB2]; omega
          | scratch sc =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hfR' hfP' hLay2 hR2 hP2 hsSrc2
              hc2p hh2p (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨d1.push { resource := .scratch, lo := off, hi := off + ext, isWrite := false, port := .src2Dma },
              _, fun _ hx => mem_toList_push_left hx, ?_, hVer9⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, ?_, ?_⟩
            · dsimp only; rw [hB2]; exact Nat.le_refl _
            · dsimp only; rw [hB2]; omega
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨d2, sy2, hD12, hD2Cov, hVer10⟩ := hDram2
      dsimp -zeta only [jpD2] at hVer10
      extract_lets -underBinder +onlyGivenNames jpD3 at hVer10
      have hDram3 : ∃ (d3 : Array VerifiedDramAccess),
          (∀ x ∈ d2.toList, x ∈ d3.toList) ∧
          (dst.target ≠ .l2 →
            ∃ a ∈ d3.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
              a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
              dst.port.base + dst.port.extent wCin.value.toNat outHU.toNat outWU.toNat ≤ a.hi) ∧
          jpD3 () d3 = Except.ok fp := by
        cases hRL2 : resIsL2 with
        | true =>
          have hNone := hResTgtL2 hRL2; rw [hNone] at hVer10
          have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hRL2)
          exact ⟨d2, fun _ hx => hx, fun hne => absurd (hResL2Ex hModeL2).1 hne, hVer10⟩
        | false =>
          obtain ⟨slot, tgt, off, hSome, hResT, hBR, ⟨wR', wP', hfR', hfP', hLayR, hRR, hPR⟩, hTgtMatch⟩ := hResTgtDma hRL2
          rw [hSome] at hVer10; dsimp -zeta only at hVer10
          obtain ⟨czTgt, _, hVer10⟩ := ex_bind_mf hVer10
          extract_lets -underBinder +onlyGivenNames jpCz at hVer10
          have hVer10cz : jpCz () = Except.ok fp := by
            cases czTgt <;> first | exact hVer10 | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer10
          dsimp -zeta only [jpCz] at hVer10cz
          obtain ⟨_, _, hVer10⟩ := ex_bind_mf hVer10cz
          have ⟨_, hVer10⟩ := ex_throw_ite hVer10
          obtain ⟨_, _, hVer10⟩ := ex_bind_mf hVer10
          have ⟨_, hVer10⟩ := ex_throw_ite hVer10
          obtain ⟨_, _, hVer10⟩ := ex_bind_mf hVer10
          have ⟨_, hVer10⟩ := ex_throw_ite hVer10
          obtain ⟨_, _, hVer10⟩ := ex_bind_mf hVer10
          have ⟨_, hVer10⟩ := ex_throw_ite hVer10
          obtain ⟨_, _, hVer10⟩ := ex_bind_mf hVer10
          have ⟨_, hVer10⟩ := ex_throw_ite hVer10
          obtain ⟨⟨ext, cov⟩, hExt, hVer10⟩ := ex_bind_mf hVer10
          cases tgt with
          | surface s =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hfR' hfP' hLayR hRR hPR hsDst
              hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨d2.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov },
              fun _ hx => mem_toList_push_left hx, ?_, hVer10⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
            · dsimp only; rw [hBR]; exact Nat.le_refl _
            · dsimp only; rw [hBR]; omega
          | scratch sc =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hfR' hfP' hLayR hRR hPR hsDst
              hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨d2.push { resource := .scratch, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov },
              fun _ hx => mem_toList_push_left hx, ?_, hVer10⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
            · dsimp only; rw [hBR]; exact Nat.le_refl _
            · dsimp only; rw [hBR]; omega
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨d3, hD23, hD3Cov, hVer11⟩ := hDram3
      dsimp -zeta only [jpD3] at hVer11
      -- Step 10: kernel stage, output stage, allowlist, pure fp
      obtain ⟨⟨⟩, _, hVer11⟩ := ex_bind_mf hVer11
      obtain ⟨⟨⟩, _, hVer11⟩ := ex_bind_mf hVer11
      -- Skip allowedPeRegs construction (let mut allowedPeRegs + ifs + vCheckAllowedRegs + pure)
      have hFpEq : fp.l2Accesses = l2_3 ∧ fp.dramAccesses = d3 := by
        extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer11
        have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by
          split at hVer11 <;> exact ⟨_, hVer11⟩
        obtain ⟨a1, hVer11⟩ := hAl1; dsimp -zeta only [jpAl1] at hVer11
        extract_lets -underBinder +onlyGivenNames jpAl2 at hVer11
        have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by
          split at hVer11
          · exact ⟨_, hVer11⟩
          · split at hVer11 <;> exact ⟨_, hVer11⟩
        obtain ⟨a2, hVer11⟩ := hAl2; dsimp -zeta only [jpAl2] at hVer11
        extract_lets -underBinder +onlyGivenNames jpAl3 at hVer11
        have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by
          split at hVer11 <;> exact ⟨_, hVer11⟩
        obtain ⟨a3, hVer11⟩ := hAl3; dsimp -zeta only [jpAl3] at hVer11
        extract_lets -underBinder +onlyGivenNames jpAl4 at hVer11
        have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by
          simp -zeta only [hTwo, ↓reduceIte] at hVer11
          split at hVer11 <;> exact ⟨_, hVer11⟩
        obtain ⟨a4, hVer11⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer11
        obtain ⟨⟨⟩, _, hPureFp⟩ := ex_bind_mf hVer11
        simp only [pure, Except.pure, Except.ok.injEq] at hPureFp
        subst hPureFp; exact ⟨rfl, rfl⟩
      rcases hFpEq with ⟨hFpL2, hFpD⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hEq; obtain ⟨a, ha, ht, hlo, hhi⟩ := hL2_1_res hEq
        exact ⟨a, hFpL2 ▸ hL2_23 _ (hL2_12 _ ha), ht, Or.inl rfl, hlo, hhi⟩
      · intro hNe; obtain ⟨a, ha, hop, hres, hlo, hhi⟩ := hD1Cov hNe
        exact ⟨a, hFpD ▸ hD23 _ (hD12 _ ha), hop, hres, Or.inl rfl, hlo, hhi⟩
      · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_1_stg r hr
        exact ⟨a, hFpL2 ▸ hL2_23 _ (hL2_12 _ ha), ht, Or.inr hw, hlo, hhi⟩
      · intro hEq; obtain ⟨a, ha, ht, hlo, hhi⟩ := hL2_2_res hEq
        exact ⟨a, hFpL2 ▸ hL2_23 _ ha, ht, Or.inl rfl, hlo, hhi⟩
      · intro hNe; obtain ⟨a, ha, hop, hres, hlo, hhi⟩ := hD2Cov hNe
        exact ⟨a, hFpD ▸ hD23 _ ha, hop, hres, Or.inl rfl, hlo, hhi⟩
      · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_2_stg r hr
        exact ⟨a, hFpL2 ▸ hL2_23 _ ha, ht, Or.inr hw, hlo, hhi⟩
      · intro hEq; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_3_res hEq
        exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩
      · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD3Cov hNe
        exact ⟨a, hFpD ▸ ha, hop, hres, Or.inr hw, hlo, hhi⟩
      · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_3_stg r hr
        exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩
  | false =>
    simp only [hTwo, Bool.false_eq_true, ↓reduceIte] at hPe
    -- Peel `src2Cfg?` (twoSource = false → none)
    extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer1
    simp -zeta only [hTwo, Bool.false_eq_true, ↓reduceIte] at hVer1
    have hVer1' : jpS2Cfg none = Except.ok fp := by
      cases hFirst : (task.taskIndex == 0) with
      | true =>
        simp -zeta only [hFirst, ↓reduceIte] at hVer1
        obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
        exact hVer1
      | false =>
        simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVer1
        obtain ⟨⟨⟩, _, hVer1⟩ := ex_bind_mf hVer1
        obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
        exact hVer1
    dsimp -zeta only [jpS2Cfg] at hVer1'
    -- Peel `resCfg`
    obtain ⟨wResCfg, hResCfgW, hVer1'⟩ := ex_bind_mf hVer1'
    have hfResCfg := myRequireDecodedWrite_ok hResCfgW
    obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer1'⟩ := ex_bind_mf hVer1'
    obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
    -- Extract `decodeOneSrcOp` from `hPe`
    have hOneSrc : ∃ known f, decodeOneSrcOp info task.writes known false f = .ok op := by
      split at hPe
      · simp [unsupported] at hPe
      · cases hpo : task.writes.find? (fun w => w.byteAddr == regPeOp) with
        | none =>
          simp only [hpo] at hPe
          obtain ⟨inS, _, hPe⟩ := ex_bind_mf hPe
          obtain ⟨bi, _, hPe⟩ := ex_bind_mf hPe
          obtain ⟨sc, _, hPe⟩ := ex_bind_mf hPe
          have ⟨_, hPe⟩ := ex_ite_err hPe
          exact ⟨chainRegs, peF16Chain inS bi sc, hPe⟩
        | some w =>
          simp only [hpo] at hPe
          split at hPe
          · exact ⟨knownRegs, peF16Unary .abs, hPe⟩
          · split at hPe
            · exact ⟨knownRegs, peF16Unary .square, hPe⟩
            · simp [unsupported] at hPe
    obtain ⟨known, fFn, hOne⟩ := hOneSrc
    obtain ⟨_, c, h, w, th, src, dst, srcStage?, dstStage?, hDims, hTh, hSrc, hDst, hSS, hDS, rfl⟩ :=
      decodeOneSrcOp_extract hOne
    · have ⟨hc0, hh0, hw0⟩ := decodeDims_pos hDims
      have ⟨hsSrc, _⟩ := decodeSrcMemPort_props hSrc
      have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
      obtain ⟨wW', winU', wH', hinU', wC', hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, _⟩ :=
        decodeDims_extract hDims
      rw [hfWin] at hfW'; cases hfW'; rw [hOutW] at hWin'; cases hWin'
      rw [hfHin] at hfH'; cases hfH'; rw [hOutH] at hHin'; cases hHin'
      rw [hfCin] at hfC'; cases hfC'
      obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
      rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
      obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
      rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
      obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
      rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
      -- Step 5 (1-source broadcast skip)
      extract_lets -underBinder +onlyGivenNames jpBcast at hVer1'
      simp -zeta only [hTwo, Bool.false_eq_true, ↓reduceIte] at hVer1'
      extract_lets -underBinder +onlyGivenNames jpBcOpt at hVer1'
      have hVerBc : jpBcOpt () = Except.ok fp := by
        split at hVer1'
        · exact (ex_throw_ite hVer1').2
        · exact hVer1'
      clear hVer1'; dsimp -zeta only [jpBcOpt] at hVerBc; clear jpBcOpt
      obtain ⟨⟨⟩, _, hVerBc⟩ := ex_bind_mf hVerBc
      obtain ⟨_, hEqBc, hVerBc⟩ := ex_bind_mf hVerBc; cases hEqBc
      dsimp -zeta only [jpBcast] at hVerBc
      -- Step 6: resolve `src1DmaTarget?`, `src2DmaTarget?` (none), `resDmaTarget?`
      extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 jpS1Tgt at hVerBc
      obtain ⟨hS1IsL2, hVerBc⟩ := ex_ite_infer_cond hVerBc (b := (m1V == portModeL2)) (by
        obtain ⟨m1, hm1, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        rw [hm1V] at hm1; cases hm1
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        cases hFirst : (task.taskIndex == 0) with
        | true =>
          simp only [hFirst, ↓reduceIte] at hS1Cfg
          have ⟨hNotL2, hS1Cfg⟩ := ex_throw_ite hS1Cfg
          have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
          cases hS1Cfg; exact hNotL2.symm
        | false =>
          simp only [hFirst, Bool.false_eq_true, ↓reduceIte] at hS1Cfg
          have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
          cases hm : (m1V == portModeL2) with
          | true =>
            simp only [hm, ↓reduceIte] at hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            cases hS1Cfg; exact rfl
          | false =>
            simp only [hm, Bool.false_eq_true, ↓reduceIte] at hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            cases hS1Cfg; exact rfl)
      have hS1TgtEx : ∃ s1Tgt,
          (m1V = portModeL2 → s1Tgt = none) ∧
          (m1V ≠ portModeL2 → ∃ slot tgt off, s1Tgt = some (slot, tgt, off) ∧
            resolveBarTarget info slot = .ok tgt ∧
            src.port.base = off ∧
            (∃ wR wP, task.writes.find? (fun w => w.byteAddr == regSrc1DmaRowStride) = some wR ∧
              task.writes.find? (fun w => w.byteAddr == regSrc1DmaPlaneStride) = some wP ∧
              src.port.layout = .chw ∧ src.port.rowStride = wR.value.toNat ∧ src.port.chanStride = wP.value.toNat) ∧
            match tgt with
            | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
            | .scratch sc => src.target = .scratch sc.size.toNat
            | _ => False) ∧
          jpS1Tgt s1Tgt = Except.ok fp := by
        cases hL2 : (m1V == portModeL2) with
        | true =>
          simp -zeta only [hL2, ↓reduceIte] at hVerBc
          obtain ⟨⟨⟩, _, hVerBc⟩ := ex_bind_mf hVerBc
          obtain ⟨_, hP, hVerBc⟩ := ex_bind_mf hVerBc; cases hP
          have hEq := beq_iff_eq.mp hL2
          exact ⟨none, fun _ => rfl, fun hne => absurd hEq hne, hVerBc⟩
        | false =>
          simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVerBc
          obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVerBc⟩ := ex_bind_mf hVerBc
          obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
          have hNe := beq_eq_false_iff_ne.mp hL2
          obtain ⟨_, _, hLay1, wLo', wHi', wR', wP', slot', tgt', hfLo', hfHi', hfR', hfP',
            hSLo', hSHi', hResT', hB1, hR1, hP1, hTgtMatch⟩ := hS1DmaEx hNe
          rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
          rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
          cases tgt with
          | surface s =>
            dsimp -zeta only at hVerBc
            have ⟨_, hVerBc⟩ := ex_throw_ite hVerBc
            have ⟨_, hVerBc⟩ := ex_throw_ite hVerBc
            have ⟨_, hVerBc⟩ := ex_throw_ite hVerBc
            obtain ⟨_, hP, hVerBc⟩ := ex_bind_mf hVerBc; cases hP
            exact ⟨some (slot, .surface s, off), fun heq => absurd heq hNe,
              fun _ => ⟨slot, .surface s, off, rfl, hResT, hB1.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLay1, hR1, hP1⟩, hTgtMatch⟩,
              hVerBc⟩
          | scratch sc =>
            dsimp -zeta only at hVerBc
            have ⟨_, hVerBc⟩ := ex_throw_ite hVerBc
            have ⟨_, hVerBc⟩ := ex_throw_ite hVerBc
            obtain ⟨_, hP, hVerBc⟩ := ex_bind_mf hVerBc; cases hP
            exact ⟨some (slot, .scratch sc, off), fun heq => absurd heq hNe,
              fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB1.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLay1, hR1, hP1⟩, hTgtMatch⟩,
              hVerBc⟩
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer2⟩ := hS1TgtEx
      dsimp -zeta only [jpS1Tgt] at hVer2
      -- `src2DmaTarget?` is `none` (match none, none)
      extract_lets -underBinder +onlyGivenNames jpS2Tgt at hVer2
      obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
      dsimp -zeta only [jpS2Tgt] at hVer2
      -- `resDmaTarget?`
      extract_lets -underBinder +onlyGivenNames jpResTgt at hVer2
      have hResTgtEx : ∃ rTgt,
          (resIsL2 = true → rTgt = none) ∧
          (resIsL2 = false → ∃ slot tgt off, rTgt = some (slot, tgt, off) ∧
            resolveBarTarget info slot = .ok tgt ∧
            dst.port.base = off ∧
            (∃ wR wP, task.writes.find? (fun w => w.byteAddr == regResDmaRowStride) = some wR ∧
              task.writes.find? (fun w => w.byteAddr == regResDmaPlaneStride) = some wP ∧
              dst.port.layout = .chw ∧ dst.port.rowStride = wR.value.toNat ∧ dst.port.chanStride = wP.value.toNat) ∧
            match tgt with
            | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
            | .scratch sc => dst.target = .scratch sc.size.toNat
            | _ => False) ∧
          jpResTgt rTgt = Except.ok fp := by
        cases hRL2 : resIsL2 with
        | true =>
          simp -zeta only [hRL2, ↓reduceIte] at hVer2
          obtain ⟨⟨⟩, _, hVer2⟩ := ex_bind_mf hVer2
          obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
          exact ⟨none, fun _ => rfl, (fun hc => by cases hc), hVer2⟩
        | false =>
          simp -zeta only [hRL2, Bool.false_eq_true, ↓reduceIte] at hVer2
          obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer2⟩ := ex_bind_mf hVer2
          obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
          have hNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
          obtain ⟨_, _, hLayR, wLo', wHi', wR', wP', slot', tgt', hfLo', hfHi', hfR', hfP',
            hSLo', hSHi', hResT', hBR, hRR, hPR, hTgtMatch⟩ := hResDmaEx hNe
          rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
          rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
          cases tgt with
          | surface s =>
            dsimp -zeta only at hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            dsimp -zeta only at hVer2
            extract_lets -underBinder +onlyGivenNames jpA1 at hVer2
            have hVer2a : jpA1 () = Except.ok fp := by
              split at hVer2
              · exact (ex_throw_ite hVer2).2
              · exact hVer2
            dsimp -zeta only [jpA1] at hVer2a
            extract_lets -underBinder +onlyGivenNames jpA2 at hVer2a
            dsimp -zeta only [jpA2] at hVer2a
            obtain ⟨_, hP, hVer2a⟩ := ex_bind_mf hVer2a; cases hP
            exact ⟨some (slot, .surface s, off), (fun hc => by cases hc),
              fun _ => ⟨slot, .surface s, off, rfl, hResT, hBR.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLayR, hRR, hPR⟩, hTgtMatch⟩,
              hVer2a⟩
          | scratch sc =>
            dsimp -zeta only at hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
            exact ⟨some (slot, .scratch sc, off), (fun hc => by cases hc),
              fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hBR.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLayR, hRR, hPR⟩, hTgtMatch⟩,
              hVer2⟩
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨resDmaTgt?, hResTgtL2, hResTgtDma, hVer3⟩ := hResTgtEx
      dsimp -zeta only [jpResTgt] at hVer3
      -- Step 7: skip PE arithmetic block
      extract_lets -underBinder +onlyGivenNames peOpW peBiasW peScaleW peInScaleW jpS7 at hVer3
      simp -zeta only [hTwo, Bool.false_eq_true, ↓reduceIte] at hVer3
      have hVer4 : jpS7 () = Except.ok fp := by
        cases hOp : peOpW with
        | some szw =>
          simp -zeta only [hOp] at hVer3
          have ⟨_, hVer3⟩ := ex_throw_ite hVer3
          exact (ex_throw_ite hVer3).2
        | none =>
          simp -zeta only [hOp] at hVer3
          exact (ex_throw_ite hVer3).2
      dsimp -zeta only [jpS7] at hVer4
      -- Step 8: L2 accesses (`src1`, `res`)
      extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer4
      obtain ⟨wSrc1Base, hS1BW, hVer4⟩ := ex_bind_mf hVer4
      obtain ⟨wSrc1Chs, hS1CW, hVer4⟩ := ex_bind_mf hVer4
      obtain ⟨wSrc1Row, hS1RW, hVer4⟩ := ex_bind_mf hVer4
      have hfS1B := myRequireDecodedWrite_ok hS1BW
      have hfS1C := myRequireDecodedWrite_ok hS1CW
      have hfS1R := myRequireDecodedWrite_ok hS1RW
      extract_lets -underBinder +onlyGivenNames s1L2B s1Chs s1Row jpL2_1 at hVer4
      have hVer4 := (ex_ite_infer_cond hVer4 hS1IsL2).2
      have hL2_1 : ∃ (l2_1 : Array VerifiedL2Access),
          (src.target = .l2 →
            ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.lo ≤ src.port.base ∧
              src.port.base + src.port.extent wCin.value.toNat outHU.toNat outWU.toNat ≤ a.hi) ∧
          (∀ r, srcStage? = some r →
            ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
          jpL2_1 () l2_1 = Except.ok fp := by
        cases hL2 : (m1V == portModeL2) with
        | true =>
          simp -zeta only [hL2, ↓reduceIte] at hVer4
          obtain ⟨⟨⟩, _, hVer4⟩ := ex_bind_mf hVer4
          have ⟨_, hVer4⟩ := ex_throw_ite hVer4
          have ⟨hRowEq, hVer4⟩ := ex_throw_ite hVer4
          have hModeL2 : m1V = portModeL2 := beq_iff_eq.mp hL2
          obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hS1L2Ex hModeL2
          rw [hfS1B] at hfB'; cases hfB'; rw [hfS1C] at hfC'; cases hfC'; rw [hfS1R] at hfR'; cases hfR'
          have hRowVal : wSrc1Row.value.toNat = wCin.value.toNat * (2 * alignUp outWU.toNat 8) :=
            bne_eq_false_iff_eq.mp hRowEq
          refine ⟨l2Accs0.push
            { lo := s1L2B
              hi := s1L2B + alignUp (outHU.toNat * (wCin.value.toNat * (2 * alignUp outWU.toNat 8))) 64
              isWrite := false, role := .src1L2 }, ?_, ?_, hVer4⟩
          · intro _
            refine ⟨_, mem_toList_push_right _ _, trivial, by simp [s1L2B, hB], ?_⟩
            rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [s1L2B]
          · intro r hr
            have hNone := (decodeSrcStage_props hSS).1 hTgtL2
            rw [hNone] at hr; cases hr
        | false =>
          simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer4
          obtain ⟨_, _, hVer4⟩ := ex_bind_mf hVer4
          obtain ⟨_, _, hVer4⟩ := ex_bind_mf hVer4
          have ⟨_, hVer4⟩ := ex_throw_ite_prop hVer4; dsimp -zeta only at hVer4
          have ⟨_, hVer4⟩ := ex_throw_ite hVer4
          have ⟨_, hVer4⟩ := ex_throw_ite hVer4
          have ⟨_, hVer4⟩ := ex_throw_ite hVer4
          have hModeNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
          obtain ⟨_, hTgtNe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hS1DmaEx hModeNe
          refine ⟨l2Accs0.push
            { lo := s1L2B
              hi := s1L2B + (if outHU.toNat > 1 then thU.toNat else 1) * s1Row
              isWrite := true, role := .src1Stage }, ?_, ?_, hVer4⟩
          · intro hEq; exact absurd hEq hTgtNe
          · intro r hr
            obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
            rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
            refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [s1L2B, hLo], ?_⟩
            rw [hHi]; simp [s1L2B, s1Row]
      obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer5⟩ := hL2_1
      dsimp -zeta only [jpL2_1] at hVer5
      -- Skip src2 L2 (`none, none`)
      extract_lets -underBinder +onlyGivenNames jpL2_2 at hVer5
      dsimp -zeta only [jpL2_2] at hVer5
      -- res L2 access
      obtain ⟨wResBase, hResBW, hVer5⟩ := ex_bind_mf hVer5
      have hfResB := myRequireDecodedWrite_ok hResBW
      extract_lets -underBinder +onlyGivenNames resL2B jpL2_3 at hVer5
      have hL2_2 : ∃ (l2_2 : Array VerifiedL2Access),
          (∀ x ∈ l2_1.toList, x ∈ l2_2.toList) ∧
          (dst.target = .l2 →
            ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
              dst.port.base + dst.port.extent wCin.value.toNat outHU.toNat outWU.toNat ≤ a.hi) ∧
          (∀ r, dstStage? = some r →
            ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
          jpL2_3 () l2_2 = Except.ok fp := by
        cases hL2 : resIsL2 with
        | true =>
          simp -zeta only [hL2, ↓reduceIte] at hVer5
          obtain ⟨⟨⟩, _, hVer5⟩ := ex_bind_mf hVer5
          obtain ⟨wResChs, hRCW, hVer5⟩ := ex_bind_mf hVer5
          obtain ⟨wResRow, hRRW, hVer5⟩ := ex_bind_mf hVer5
          have hfRC := myRequireDecodedWrite_ok hRCW
          have hfRR := myRequireDecodedWrite_ok hRRW
          have ⟨_, hVer5⟩ := ex_throw_ite hVer5
          have ⟨hRowEq, hVer5⟩ := ex_throw_ite hVer5
          have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hL2)
          obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hResL2Ex hModeL2
          rw [hfResB] at hfB'; cases hfB'; rw [hfRC] at hfC'; cases hfC'; rw [hfRR] at hfR'; cases hfR'
          have hRowVal : wResRow.value.toNat = wCin.value.toNat * (2 * alignUp outWU.toNat 8) :=
            bne_eq_false_iff_eq.mp hRowEq
          refine ⟨l2_1.push { lo := resL2B,
                              hi := resL2B + alignUp (outHU.toNat * (wCin.value.toNat * (2 * alignUp outWU.toNat 8))) 64,
                              isWrite := true, role := .resL2 },
            fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
          · intro _
            refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hB], ?_⟩
            rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [resL2B]
          · intro r hr
            have hNone := (decodeResStage_props hDS).1 hTgtL2
            rw [hNone] at hr; cases hr
        | false =>
          simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer5
          have ⟨_, hVer5⟩ := ex_throw_ite hVer5
          have ⟨_, hVer5⟩ := ex_throw_ite hVer5
          have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2)
          obtain ⟨_, hTgtNe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hResDmaEx hModeNe
          cases hDir : direct with
          | true =>
            simp -zeta only [hDir, ↓reduceIte] at hVer5
            obtain ⟨⟨⟩, _, hVer5⟩ := ex_bind_mf hVer5
            have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
            let expDrow := 2 * min (alignUp outWU.toNat 8) (max ((1 : Nat) <<< kU.toNat) 32)
            refine ⟨l2_1.push { lo := resL2B,
                                hi := resL2B + alignUp (max 2048 (min (wCin.value.toNat * expDrow * thU.toNat) (4 * expDrow * thU.toNat))) 64,
                                isWrite := true, role := .resStage },
              fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
            · intro hEq; exact absurd hEq hTgtNe
            · intro r hr
              obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
                decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
              rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
              rw [hfResB] at hfB'; cases hfB'
              obtain ⟨wPT', kU', hfPT', hK', hHi⟩ := hD1 hDir1
              rw [hfPt] at hfPT'; cases hfPT'; rw [hKU] at hK'; cases hK'
              refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
              rw [hHi]; simp [resL2B, expDrow]
          | false =>
            simp -zeta only [hDir, Bool.false_eq_true, ↓reduceIte] at hVer5
            obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
            obtain ⟨wResRow, hRRW, hVer5⟩ := ex_bind_mf hVer5
            obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
            obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
            have hfRR := myRequireDecodedWrite_ok hRRW
            have ⟨_, hVer5⟩ := ex_throw_ite_prop hVer5; dsimp -zeta only at hVer5
            have ⟨_, hVer5⟩ := ex_throw_ite hVer5
            have ⟨_, hVer5⟩ := ex_throw_ite hVer5
            have ⟨_, hVer5⟩ := ex_throw_ite hVer5
            have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hDir)
            refine ⟨l2_1.push { lo := resL2B,
                                hi := resL2B + thU.toNat * wResRow.value.toNat,
                                isWrite := true, role := .resStage },
              fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
            · intro hEq; exact absurd hEq hTgtNe
            · intro r hr
              obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩ :=
                decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
              rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
              rw [hfResB] at hfB'; cases hfB'
              obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
              rw [hfRR] at hfR'; cases hfR'
              refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
              rw [hHi]; simp [resL2B]
      obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer6⟩ := hL2_2
      dsimp -zeta only [jpL2_3] at hVer6
      obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6 -- vCheckTaskL2Accesses
      -- Step 9: DRAM accesses (`src1Dma`, `resDma`)
      extract_lets -underBinder +onlyGivenNames jpD1 at hVer6
      have hDram1 : ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
          (src.target ≠ .l2 →
            ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
              a.lo ≤ src.port.base ∧ src.port.base + src.port.extent wCin.value.toNat outHU.toNat outWU.toNat ≤ a.hi) ∧
          jpD1 () d1 sy1 = Except.ok fp := by
        by_cases hMode : m1V = portModeL2
        · have hNone := hS1TgtL2 hMode; rw [hNone] at hVer6
          exact ⟨dramAccs0, sync0, fun hne => absurd (hS1L2Ex hMode).1 hne, hVer6⟩
        · obtain ⟨slot, tgt, off, hSome, hResT, hB1, ⟨wR', wP', hfR', hfP', hLay1, hR1, hP1⟩, hTgtMatch⟩ := hS1TgtDma hMode
          rw [hSome] at hVer6; dsimp -zeta only at hVer6
          obtain ⟨⟨_, _⟩, _, hVer6⟩ := ex_bind_mf hVer6
          obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
          have ⟨_, hVer6⟩ := ex_throw_ite hVer6
          obtain ⟨⟨ext, _⟩, hExt, hVer6⟩ := ex_bind_mf hVer6
          cases tgt with
          | surface s =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hfR' hfP' hLay1 hR1 hP1 hsSrc
              hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨dramAccs0.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := false, port := .src1Dma },
              _, ?_, hVer6⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, ?_, ?_⟩
            · dsimp only; rw [hB1]; exact Nat.le_refl _
            · dsimp only; rw [hB1]; omega
          | scratch sc =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hfR' hfP' hLay1 hR1 hP1 hsSrc
              hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨dramAccs0.push { resource := .scratch, lo := off, hi := off + ext, isWrite := false, port := .src1Dma },
              _, ?_, hVer6⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, ?_, ?_⟩
            · dsimp only; rw [hB1]; exact Nat.le_refl _
            · dsimp only; rw [hB1]; omega
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨d1, sy1, hD1Cov, hVer7⟩ := hDram1
      dsimp -zeta only [jpD1] at hVer7
      -- Skip src2Dma (`none, none`)
      extract_lets -underBinder +onlyGivenNames jpD2 at hVer7
      dsimp -zeta only [jpD2] at hVer7
      -- resDma
      extract_lets -underBinder +onlyGivenNames jpD3 at hVer7
      have hDram2 : ∃ (d2 : Array VerifiedDramAccess),
          (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
          (dst.target ≠ .l2 →
            ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
              a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
              dst.port.base + dst.port.extent wCin.value.toNat outHU.toNat outWU.toNat ≤ a.hi) ∧
          jpD3 () d2 = Except.ok fp := by
        cases hRL2 : resIsL2 with
        | true =>
          have hNone := hResTgtL2 hRL2; rw [hNone] at hVer7
          have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hRL2)
          exact ⟨d1, fun _ hx => hx, fun hne => absurd (hResL2Ex hModeL2).1 hne, hVer7⟩
        | false =>
          obtain ⟨slot, tgt, off, hSome, hResT, hBR, ⟨wR', wP', hfR', hfP', hLayR, hRR, hPR⟩, hTgtMatch⟩ := hResTgtDma hRL2
          rw [hSome] at hVer7; dsimp -zeta only at hVer7
          obtain ⟨czTgt, _, hVer7⟩ := ex_bind_mf hVer7
          extract_lets -underBinder +onlyGivenNames jpCz at hVer7
          have hVer7cz : jpCz () = Except.ok fp := by
            cases czTgt <;> first | exact hVer7 | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer7
          dsimp -zeta only [jpCz] at hVer7cz
          obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7cz
          have ⟨_, hVer7⟩ := ex_throw_ite hVer7
          obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
          have ⟨_, hVer7⟩ := ex_throw_ite hVer7
          obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
          have ⟨_, hVer7⟩ := ex_throw_ite hVer7
          obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
          have ⟨_, hVer7⟩ := ex_throw_ite hVer7
          obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
          have ⟨_, hVer7⟩ := ex_throw_ite hVer7
          obtain ⟨⟨ext, cov⟩, hExt, hVer7⟩ := ex_bind_mf hVer7
          cases tgt with
          | surface s =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hfR' hfP' hLayR hRR hPR hsDst
              hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨d1.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov },
              fun _ hx => mem_toList_push_left hx, ?_, hVer7⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
            · dsimp only; rw [hBR]; exact Nat.le_refl _
            · dsimp only; rw [hBR]; omega
          | scratch sc =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hfR' hfP' hLayR hRR hPR hsDst
              hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨d1.push { resource := .scratch, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov },
              fun _ hx => mem_toList_push_left hx, ?_, hVer7⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
            · dsimp only; rw [hBR]; exact Nat.le_refl _
            · dsimp only; rw [hBR]; omega
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨d2, hD12, hD2Cov, hVer8⟩ := hDram2
      dsimp -zeta only [jpD3] at hVer8
      obtain ⟨⟨⟩, _, hVer8⟩ := ex_bind_mf hVer8
      obtain ⟨⟨⟩, _, hVer8⟩ := ex_bind_mf hVer8
      have hFpEq : fp.l2Accesses = l2_2 ∧ fp.dramAccesses = d2 := by
        extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer8
        have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by
          split at hVer8 <;> exact ⟨_, hVer8⟩
        obtain ⟨a1, hVer8⟩ := hAl1; dsimp -zeta only [jpAl1] at hVer8
        extract_lets -underBinder +onlyGivenNames jpAl2 at hVer8
        have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by
          split at hVer8
          · exact ⟨_, hVer8⟩
          · split at hVer8 <;> exact ⟨_, hVer8⟩
        obtain ⟨a2, hVer8⟩ := hAl2; dsimp -zeta only [jpAl2] at hVer8
        extract_lets -underBinder +onlyGivenNames jpAl3 at hVer8
        have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by
          split at hVer8 <;> exact ⟨_, hVer8⟩
        obtain ⟨a3, hVer8⟩ := hAl3; dsimp -zeta only [jpAl3] at hVer8
        extract_lets -underBinder +onlyGivenNames jpAl4 at hVer8
        have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by
          simp -zeta only [hTwo, Bool.false_eq_true, ↓reduceIte] at hVer8
          extract_lets -underBinder +onlyGivenNames jpAl4a at hVer8
          have hAl4a : ∃ a, jpAl4a () a = Except.ok fp := by
            split at hVer8 <;> exact ⟨_, hVer8⟩
          obtain ⟨_, hVer8⟩ := hAl4a; dsimp -zeta only [jpAl4a] at hVer8
          cases hOp : peOpW with
          | some _ => simp -zeta only [hOp] at hVer8; exact ⟨_, hVer8⟩
          | none => simp -zeta only [hOp] at hVer8; exact ⟨_, hVer8⟩
        obtain ⟨a4, hVer8⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer8
        obtain ⟨⟨⟩, _, hPureFp⟩ := ex_bind_mf hVer8
        simp only [pure, Except.pure, Except.ok.injEq] at hPureFp
        subst hPureFp; exact ⟨rfl, rfl⟩
      rcases hFpEq with ⟨hFpL2, hFpD⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hEq; obtain ⟨a, ha, ht, hlo, hhi⟩ := hL2_1_res hEq
        exact ⟨a, hFpL2 ▸ hL2_12 _ ha, ht, Or.inl rfl, hlo, hhi⟩
      · intro hNe; obtain ⟨a, ha, hop, hres, hlo, hhi⟩ := hD1Cov hNe
        exact ⟨a, hFpD ▸ hD12 _ ha, hop, hres, Or.inl rfl, hlo, hhi⟩
      · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_1_stg r hr
        exact ⟨a, hFpL2 ▸ hL2_12 _ ha, ht, Or.inr hw, hlo, hhi⟩
      · intro hEq; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_2_res hEq
        exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩
      · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD2Cov hNe
        exact ⟨a, hFpD ▸ ha, hop, hres, Or.inr hw, hlo, hhi⟩
      · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_2_stg r hr
        exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩

set_option maxHeartbeats 600000 in
private theorem verifyNeActTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {kBytes? : Option ByteArray} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    {known : List Nat} {fFn : UInt16 → UInt16}
    (hVer : verifyNeActTaskMulti n hpNe hpPe info task kBytes? = .ok fp)
    (hOne : decodeOneSrcOp info task.writes known true fFn = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨_, c, h, w, th, src, dst, srcStage?, dstStage?, hDims, hTh, hSrc, hDst, hSS, hDS, rfl⟩ :=
    decodeOneSrcOp_extract hOne
  have ⟨hc0, hh0, _⟩ := decodeDims_pos hDims
  have ⟨hsSrc, _⟩ := decodeSrcMemPort_props hSrc
  have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
  unfold verifyNeActTaskMulti at hVer
  obtain ⟨⟨taskId, _, h7⟩, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoDuplicateWrites
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- convCfg omitted
  obtain ⟨wDw, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- perGroupIn
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- perGroupIn == 1
  obtain ⟨wWin, hWinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHin, hHinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCin, hCinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wWout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTH, hThW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wNeCommon, hNCW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wNeTile, hNTW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTargetCfg, _, hVer⟩ := ex_bind_mf hVer
  have hfWin := myRequireDecodedWrite_ok hWinW
  have hfHin := myRequireDecodedWrite_ok hHinW
  have hfCin := myRequireDecodedWrite_ok hCinW
  have hfTh := myRequireDecodedWrite_ok hThW
  have hfNC := myRequireDecodedWrite_ok hNCW
  have hfNT := myRequireDecodedWrite_ok hNTW
  extract_lets -underBinder +onlyGivenNames jpBatch at hVer
  have hVer1 : jpBatch () = Except.ok fp := by
    split at hVer
    · exact (ex_throw_ite hVer).2
    · exact hVer
  dsimp -zeta only [jpBatch] at hVer1
  obtain ⟨wU, hWU, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨hU, hHU, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨woutU, _, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨houtU, _, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨thU, hThU, hVer1⟩ := ex_bind_mf hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- dims pos
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- out == in
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- th range
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- targetCfg
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- kind
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- shPref
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- shMin
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- shMax
  obtain ⟨fU, hFU, hVer1⟩ := ex_bind_mf hVer1 -- F
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- wide3x3
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- kind/wide3x3
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- shifts
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- ocg
  obtain ⟨fatU, hFatU, hVer1⟩ := ex_bind_mf hVer1 -- fat
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- wu
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- ocg == 0
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- fat/wu
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- stripW
  obtain ⟨wSrc1Cfg, hS1CfgW, hVer1⟩ := ex_bind_mf hVer1
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW
  obtain ⟨src1Cfg, hS1Cfg, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨m1V, hm1V⟩ : ∃ m1, decodeFieldChecked (portCfgMultiLayout "src1Cfg") wSrc1Cfg.value "mode" = .ok m1 := by
    obtain ⟨m1, hm1, _⟩ := ex_bind_mf hS1Cfg; exact ⟨m1, hm1⟩
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer1
  have hVer1b : jpS2Cfg () = Except.ok fp := by
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp -zeta only [hFirst, ↓reduceIte] at hVer1
      obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1
      exact (ex_throw_ite hVer1).2
    | false =>
      simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVer1
      obtain ⟨⟨⟩, _, hVer1⟩ := ex_bind_mf hVer1
      exact hVer1
  dsimp -zeta only [jpS2Cfg] at hVer1b
  obtain ⟨wResCfg, hResCfgW, hVer1b⟩ := ex_bind_mf hVer1b
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW
  obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer1b⟩ := ex_bind_mf hVer1b
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
  -- Match dims, th, ports
  obtain ⟨wW', winU', wH', hinU', wC', hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, _⟩ :=
    decodeDims_extract hDims
  rw [hfWin] at hfW'; cases hfW'; rw [hWU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  -- Step 5: resolve `src1DmaTarget?`, `resDmaTarget?`
  extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 jpS1Tgt at hVer1b
  obtain ⟨hS1IsL2, hVer1b⟩ := ex_ite_infer_cond hVer1b (b := (m1V == portModeL2)) (by
    obtain ⟨m1, hm1, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    rw [hm1V] at hm1; cases hm1
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
    have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp only [hFirst, ↓reduceIte] at hS1Cfg
      have ⟨hNotL2, hS1Cfg⟩ := ex_throw_ite hS1Cfg
      have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
      cases hS1Cfg; exact hNotL2.symm
    | false =>
      simp only [hFirst, Bool.false_eq_true, ↓reduceIte] at hS1Cfg
      have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
      cases hm : (m1V == portModeL2) with
      | true =>
        simp only [hm, ↓reduceIte] at hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        cases hS1Cfg; exact rfl
      | false =>
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        cases hS1Cfg; exact rfl)
  have hS1TgtEx : ∃ s1Tgt,
      (m1V = portModeL2 → s1Tgt = none) ∧
      (m1V ≠ portModeL2 → ∃ slot tgt off, s1Tgt = some (slot, tgt, off) ∧
        resolveBarTarget info slot = .ok tgt ∧
        src.port.base = off ∧
        (∃ wR wP, task.writes.find? (fun w => w.byteAddr == regSrc1DmaRowStride) = some wR ∧
          task.writes.find? (fun w => w.byteAddr == regSrc1DmaPlaneStride) = some wP ∧
          src.port.layout = .chw ∧ src.port.rowStride = wR.value.toNat ∧ src.port.chanStride = wP.value.toNat) ∧
        match tgt with
        | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
        | .scratch sc => src.target = .scratch sc.size.toNat
        | _ => False) ∧
      jpS1Tgt s1Tgt = Except.ok fp := by
    cases hL2 : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer1b
      obtain ⟨⟨⟩, _, hVer1b⟩ := ex_bind_mf hVer1b
      obtain ⟨_, hP, hVer1b⟩ := ex_bind_mf hVer1b; cases hP
      have hEq := beq_iff_eq.mp hL2
      exact ⟨none, fun _ => rfl, fun hne => absurd hEq hne, hVer1b⟩
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer1b
      obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer1b⟩ := ex_bind_mf hVer1b
      obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
      have hNe := beq_eq_false_iff_ne.mp hL2
      obtain ⟨_, _, hLay1, wLo', wHi', wR', wP', slot', tgt', hfLo', hfHi', hfR', hfP',
        hSLo', hSHi', hResT', hB1, hR1, hP1, hTgtMatch⟩ := hS1DmaEx hNe
      rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
      rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer1b
        have ⟨_, hVer1b⟩ := ex_throw_ite hVer1b
        have ⟨_, hVer1b⟩ := ex_throw_ite hVer1b
        have ⟨_, hVer1b⟩ := ex_throw_ite hVer1b
        obtain ⟨_, hP, hVer1b⟩ := ex_bind_mf hVer1b; cases hP
        exact ⟨some (slot, .surface s, off), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .surface s, off, rfl, hResT, hB1.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLay1, hR1, hP1⟩, hTgtMatch⟩,
          hVer1b⟩
      | scratch sc =>
        dsimp -zeta only at hVer1b
        have ⟨_, hVer1b⟩ := ex_throw_ite hVer1b
        have ⟨_, hVer1b⟩ := ex_throw_ite hVer1b
        obtain ⟨_, hP, hVer1b⟩ := ex_bind_mf hVer1b; cases hP
        exact ⟨some (slot, .scratch sc, off), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB1.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLay1, hR1, hP1⟩, hTgtMatch⟩,
          hVer1b⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer2⟩ := hS1TgtEx
  dsimp -zeta only [jpS1Tgt] at hVer2
  extract_lets -underBinder +onlyGivenNames jpResTgt at hVer2
  have hResTgtEx : ∃ rTgt,
      (resIsL2 = true → rTgt = none) ∧
      (resIsL2 = false → ∃ slot tgt off, rTgt = some (slot, tgt, off) ∧
        resolveBarTarget info slot = .ok tgt ∧
        dst.port.base = off ∧
        (∃ wR wP, task.writes.find? (fun w => w.byteAddr == regResDmaRowStride) = some wR ∧
          task.writes.find? (fun w => w.byteAddr == regResDmaPlaneStride) = some wP ∧
          dst.port.layout = .chw ∧ dst.port.rowStride = wR.value.toNat ∧ dst.port.chanStride = wP.value.toNat) ∧
        match tgt with
        | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
        | .scratch sc => dst.target = .scratch sc.size.toNat
        | _ => False) ∧
      jpResTgt rTgt = Except.ok fp := by
    cases hRL2 : resIsL2 with
    | true =>
      simp -zeta only [hRL2, ↓reduceIte] at hVer2
      obtain ⟨⟨⟩, _, hVer2⟩ := ex_bind_mf hVer2
      obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
      exact ⟨none, fun _ => rfl, (fun hc => by cases hc), hVer2⟩
    | false =>
      simp -zeta only [hRL2, Bool.false_eq_true, ↓reduceIte] at hVer2
      obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer2⟩ := ex_bind_mf hVer2
      obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
      have hNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
      obtain ⟨_, _, hLayR, wLo', wHi', wR', wP', slot', tgt', hfLo', hfHi', hfR', hfP',
        hSLo', hSHi', hResT', hBR, hRR, hPR, hTgtMatch⟩ := hResDmaEx hNe
      rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
      rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer2
        have ⟨_, hVer2⟩ := ex_throw_ite hVer2
        have ⟨_, hVer2⟩ := ex_throw_ite hVer2
        have ⟨_, hVer2⟩ := ex_throw_ite hVer2
        obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
        exact ⟨some (slot, .surface s, off), (fun hc => by cases hc),
          fun _ => ⟨slot, .surface s, off, rfl, hResT, hBR.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLayR, hRR, hPR⟩, hTgtMatch⟩,
          hVer2⟩
      | scratch sc =>
        dsimp -zeta only at hVer2
        have ⟨_, hVer2⟩ := ex_throw_ite hVer2
        have ⟨_, hVer2⟩ := ex_throw_ite hVer2
        obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
        exact ⟨some (slot, .scratch sc, off), (fun hc => by cases hc),
          fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hBR.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLayR, hRR, hPR⟩, hTgtMatch⟩,
          hVer2⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨resDmaTgt?, hResTgtL2, hResTgtDma, hVer3⟩ := hResTgtEx
  dsimp -zeta only [jpResTgt] at hVer3
  -- Step 6: skip NE act mode, input shift, kernelStage, standalone LUT (yielding `d0`)
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- wNeOp
  obtain ⟨noShiftBit, _, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- reluBit
  obtain ⟨lutBit, _, hVer3⟩ := ex_bind_mf hVer3
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- relu && lut
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- wNeScale
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- neScaleVal
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- !hasLut && neScaleVal != 1.0
  dsimp -zeta only at hVer3
  extract_lets -underBinder +onlyGivenNames jpShift at hVer3
  have hVer3s : jpShift () = Except.ok fp := by
    cases hNS : (noShiftBit == 0) with
    | true =>
      simp -zeta only [hNS, ↓reduceIte] at hVer3
      have ⟨_, hVer3⟩ := ex_throw_ite hVer3
      obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3
      obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3
      have ⟨_, hVer3⟩ := ex_throw_ite hVer3
      obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3
      obtain ⟨⟨⟩, _, hVer3⟩ := ex_bind_mf hVer3
      exact hVer3
    | false =>
      simp -zeta only [hNS, Bool.false_eq_true, ↓reduceIte] at hVer3
      obtain ⟨⟨⟩, _, hVer3⟩ := ex_bind_mf hVer3
      exact hVer3
  dsimp -zeta only [jpShift] at hVer3s
  obtain ⟨⟨⟩, _, hVer3s⟩ := ex_bind_mf hVer3s -- vVerifyKernelStageMulti
  extract_lets -underBinder +onlyGivenNames jpLut at hVer3s
  have hLutEx : ∃ d0 : Array VerifiedDramAccess, jpLut () d0 = Except.ok fp := by
    cases hL : (lutBit == 1) with
    | true =>
      simp -zeta only [hL, ↓reduceIte] at hVer3s
      obtain ⟨_, _, hVer3s⟩ := ex_bind_mf hVer3s -- wNeCfg
      have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
      obtain ⟨_, _, hVer3s⟩ := ex_bind_mf hVer3s -- wLutCfg
      obtain ⟨_, _, hVer3s⟩ := ex_bind_mf hVer3s -- lEn
      obtain ⟨_, _, hVer3s⟩ := ex_bind_mf hVer3s -- lOn20
      obtain ⟨_, _, hVer3s⟩ := ex_bind_mf hVer3s -- lTask
      have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
      obtain ⟨_, _, hVer3s⟩ := ex_bind_mf hVer3s -- wLutSize
      have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
      obtain ⟨⟨_, lutTgt, _, _⟩, _, hVer3s⟩ := ex_bind_mf hVer3s -- resolveBasePair
      extract_lets -underBinder +onlyGivenNames jpKSec at hVer3s
      have hKSec : ∃ kSec, jpKSec kSec = Except.ok fp := by
        cases lutTgt with
        | kernel ks =>
          dsimp -zeta only at hVer3s
          obtain ⟨_, hP, hVer3s⟩ := ex_bind_mf hVer3s; cases hP
          exact ⟨ks, hVer3s⟩
        | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer3s
      obtain ⟨kSec, hVer3s⟩ := hKSec
      dsimp -zeta only [jpKSec] at hVer3s
      have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s -- reloc
      dsimp -zeta only at hVer3s
      have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s -- % 64
      dsimp -zeta only at hVer3s
      have ⟨_, hVer3s⟩ := ex_throw_ite_prop hVer3s -- <= kSec.size
      dsimp -zeta only at hVer3s
      extract_lets -underBinder +onlyGivenNames jpKb at hVer3s
      have hKb : jpKb () = Except.ok fp := by
        cases kBytes? with
        | none => exact hVer3s
        | some kb =>
          dsimp -zeta only at hVer3s
          obtain ⟨⟨⟩, _, hVer3s⟩ := ex_bind_mf hVer3s
          exact hVer3s
      dsimp -zeta only [jpKb] at hKb
      exact ⟨_, hKb⟩
    | false =>
      simp -zeta only [hL, Bool.false_eq_true, ↓reduceIte] at hVer3s
      obtain ⟨⟨⟩, _, hVer3s⟩ := ex_bind_mf hVer3s
      exact ⟨dramAccs0, hVer3s⟩
  obtain ⟨d0, hVer4⟩ := hLutEx
  dsimp -zeta only [jpLut] at hVer4
  -- Step 7: L2 accesses (`src1`, `res`)
  extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer4
  obtain ⟨wSrc1Base, hS1BW, hVer4⟩ := ex_bind_mf hVer4
  obtain ⟨wSrc1Chs, hS1CW, hVer4⟩ := ex_bind_mf hVer4
  obtain ⟨wSrc1Row, hS1RW, hVer4⟩ := ex_bind_mf hVer4
  have hfS1B := myRequireDecodedWrite_ok hS1BW
  have hfS1C := myRequireDecodedWrite_ok hS1CW
  have hfS1R := myRequireDecodedWrite_ok hS1RW
  extract_lets -underBinder +onlyGivenNames s1L2B jpL2_1 at hVer4
  have hVer4 := (ex_ite_infer_cond hVer4 hS1IsL2).2
  have hL2_1 : ∃ (l2_1 : Array VerifiedL2Access),
      (src.target = .l2 →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.lo ≤ src.port.base ∧
          src.port.base + src.port.extent wCin.value.toNat hU.toNat wU.toNat ≤ a.hi) ∧
      (∀ r, srcStage? = some r →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      jpL2_1 () l2_1 = Except.ok fp := by
    cases hL2 : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer4
      obtain ⟨⟨⟩, _, hVer4⟩ := ex_bind_mf hVer4
      have ⟨_, hVer4⟩ := ex_throw_ite hVer4
      have ⟨hRowEq, hVer4⟩ := ex_throw_ite hVer4
      have hModeL2 : m1V = portModeL2 := beq_iff_eq.mp hL2
      obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hS1L2Ex hModeL2
      rw [hfS1B] at hfB'; cases hfB'; rw [hfS1C] at hfC'; cases hfC'; rw [hfS1R] at hfR'; cases hfR'
      have hRowVal : wSrc1Row.value.toNat = wCin.value.toNat * (2 * alignUp wU.toNat 8) :=
        bne_eq_false_iff_eq.mp hRowEq
      refine ⟨l2Accs0.push
        { lo := s1L2B
          hi := s1L2B + alignUp (hU.toNat * (wCin.value.toNat * (2 * alignUp wU.toNat 8))) 64
          isWrite := false, role := .src1L2 }, ?_, ?_, hVer4⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, by simp [s1L2B, hB], ?_⟩
        rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [s1L2B]
      · intro r hr
        have hNone := (decodeSrcStage_props hSS).1 hTgtL2
        rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer4
      obtain ⟨_, _, hVer4⟩ := ex_bind_mf hVer4
      obtain ⟨_, _, hVer4⟩ := ex_bind_mf hVer4
      have ⟨_, hVer4⟩ := ex_throw_ite hVer4
      have ⟨_, hVer4⟩ := ex_throw_ite hVer4
      have ⟨_, hVer4⟩ := ex_throw_ite hVer4
      have hModeNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
      obtain ⟨_, hTgtNe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hS1DmaEx hModeNe
      refine ⟨l2Accs0.push
        { lo := s1L2B
          hi := s1L2B + thU.toNat * wSrc1Row.value.toNat
          isWrite := true, role := .src1Stage }, ?_, ?_, hVer4⟩
      · intro hEq; exact absurd hEq hTgtNe
      · intro r hr
        obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
        rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [s1L2B, hLo], ?_⟩
        rw [hHi]; simp [s1L2B]
  obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer5⟩ := hL2_1
  dsimp -zeta only [jpL2_1] at hVer5
  obtain ⟨wResBase, hResBW, hVer5⟩ := ex_bind_mf hVer5
  have hfResB := myRequireDecodedWrite_ok hResBW
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_2 at hVer5
  have hL2_2 : ∃ (l2_2 : Array VerifiedL2Access),
      (∀ x ∈ l2_1.toList, x ∈ l2_2.toList) ∧
      (dst.target = .l2 →
        ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
          dst.port.base + dst.port.extent wCin.value.toNat hU.toNat wU.toNat ≤ a.hi) ∧
      (∀ r, dstStage? = some r →
        ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      jpL2_2 () l2_2 = Except.ok fp := by
    cases hL2 : resIsL2 with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer5
      obtain ⟨⟨⟩, _, hVer5⟩ := ex_bind_mf hVer5
      obtain ⟨wResChs, hRCW, hVer5⟩ := ex_bind_mf hVer5
      obtain ⟨wResRow, hRRW, hVer5⟩ := ex_bind_mf hVer5
      have hfRC := myRequireDecodedWrite_ok hRCW
      have hfRR := myRequireDecodedWrite_ok hRRW
      have ⟨_, hVer5⟩ := ex_throw_ite hVer5
      have ⟨hRowEq, hVer5⟩ := ex_throw_ite hVer5
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hL2)
      obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hResL2Ex hModeL2
      rw [hfResB] at hfB'; cases hfB'; rw [hfRC] at hfC'; cases hfC'; rw [hfRR] at hfR'; cases hfR'
      have hRowVal : wResRow.value.toNat = wCin.value.toNat * (2 * alignUp wU.toNat 8) :=
        bne_eq_false_iff_eq.mp hRowEq
      refine ⟨l2_1.push
        { lo := resL2B
          hi := resL2B + alignUp (hU.toNat * (wCin.value.toNat * (2 * alignUp wU.toNat 8))) 64
          isWrite := true, role := .resL2 },
        fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hB], ?_⟩
        rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [resL2B]
      · intro r hr
        have hNone := (decodeResStage_props hDS).1 hTgtL2
        rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer5
      have ⟨_, hVer5⟩ := ex_throw_ite hVer5
      have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2)
      obtain ⟨_, hTgtNe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hResDmaEx hModeNe
      cases hDir : direct with
      | true =>
        simp -zeta only [hDir, ↓reduceIte] at hVer5
        obtain ⟨⟨⟩, _, hVer5⟩ := ex_bind_mf hVer5
        have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
        refine ⟨l2_1.push
          { lo := resL2B
            hi := resL2B + ((1 : Nat) <<< (fU.toNat + fatU.toNat)) * 512
            isWrite := true, role := .resStage },
          fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
        · intro hEq; exact absurd hEq hTgtNe
        · intro r hr
          obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
            decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
          rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
          rw [hfResB] at hfB'; cases hfB'
          obtain ⟨wNC', fU', wNT', fatU', hfNC', hF', hfNT', hFat', hHi⟩ := hD1 hDir1
          rw [hfNC] at hfNC'; cases hfNC'; rw [hFU] at hF'; cases hF'
          rw [hfNT] at hfNT'; cases hfNT'; rw [hFatU] at hFat'; cases hFat'
          refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
          rw [hHi]; simp [resL2B]
      | false =>
        simp -zeta only [hDir, Bool.false_eq_true, ↓reduceIte] at hVer5
        obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
        obtain ⟨wResRow, hRRW, hVer5⟩ := ex_bind_mf hVer5
        obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
        obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
        have hfRR := myRequireDecodedWrite_ok hRRW
        have ⟨_, hVer5⟩ := ex_throw_ite hVer5
        have ⟨_, hVer5⟩ := ex_throw_ite hVer5
        have ⟨_, hVer5⟩ := ex_throw_ite hVer5
        have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hDir)
        refine ⟨l2_1.push
          { lo := resL2B
            hi := resL2B + thU.toNat * wResRow.value.toNat
            isWrite := true, role := .resStage },
          fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
        · intro hEq; exact absurd hEq hTgtNe
        · intro r hr
          obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩ :=
            decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
          rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
          rw [hfResB] at hfB'; cases hfB'
          obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
          rw [hfRR] at hfR'; cases hfR'
          refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
          rw [hHi]; simp [resL2B]
  obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer6⟩ := hL2_2
  dsimp -zeta only [jpL2_2] at hVer6
  obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6 -- vCheckTaskL2Accesses
  -- Step 8: DMA accesses (`src1Dma`, `resDma`)
  extract_lets -underBinder +onlyGivenNames jpD1 at hVer6
  have hDram1 : ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
      (src.target ≠ .l2 →
        ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
          a.lo ≤ src.port.base ∧ src.port.base + src.port.extent wCin.value.toNat hU.toNat wU.toNat ≤ a.hi) ∧
      jpD1 () d1 sy1 = Except.ok fp := by
    by_cases hMode : m1V = portModeL2
    · have hNone := hS1TgtL2 hMode; rw [hNone] at hVer6
      exact ⟨d0, sync0, fun hne => absurd (hS1L2Ex hMode).1 hne, hVer6⟩
    · obtain ⟨slot, tgt, off, hSome, hResT, hB1, ⟨wR', wP', hfR', hfP', hLay1, hR1, hP1⟩, hTgtMatch⟩ := hS1TgtDma hMode
      rw [hSome] at hVer6; dsimp -zeta only at hVer6
      obtain ⟨⟨_, _⟩, _, hVer6⟩ := ex_bind_mf hVer6
      obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
      have ⟨_, hVer6⟩ := ex_throw_ite hVer6
      obtain ⟨⟨ext, _⟩, hExt, hVer6⟩ := ex_bind_mf hVer6
      cases tgt with
      | surface s =>
        have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hfR' hfP' hLay1 hR1 hP1 hsSrc
          hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        refine ⟨d0.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := false, port := .src1Dma },
          _, ?_, hVer6⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, ?_, ?_⟩
        · dsimp only; rw [hB1]; exact Nat.le_refl _
        · dsimp only; rw [hB1]; omega
      | scratch sc =>
        have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hfR' hfP' hLay1 hR1 hP1 hsSrc
          hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        refine ⟨d0.push { resource := .scratch, lo := off, hi := off + ext, isWrite := false, port := .src1Dma },
          _, ?_, hVer6⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, ?_, ?_⟩
        · dsimp only; rw [hB1]; exact Nat.le_refl _
        · dsimp only; rw [hB1]; omega
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨d1, _, hD1Cov, hVer7⟩ := hDram1
  dsimp -zeta only [jpD1] at hVer7
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer7
  have hDram2 : ∃ (d2 : Array VerifiedDramAccess),
      (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
      (dst.target ≠ .l2 →
        ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
          a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
          dst.port.base + dst.port.extent wCin.value.toNat hU.toNat wU.toNat ≤ a.hi) ∧
      jpD2 () d2 = Except.ok fp := by
    cases hRL2 : resIsL2 with
    | true =>
      have hNone := hResTgtL2 hRL2; rw [hNone] at hVer7
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hRL2)
      exact ⟨d1, fun _ hx => hx, fun hne => absurd (hResL2Ex hModeL2).1 hne, hVer7⟩
    | false =>
      obtain ⟨slot, tgt, off, hSome, hResT, hBR, ⟨wR', wP', hfR', hfP', hLayR, hRR, hPR⟩, hTgtMatch⟩ := hResTgtDma hRL2
      rw [hSome] at hVer7; dsimp -zeta only at hVer7
      obtain ⟨czTgt, _, hVer7⟩ := ex_bind_mf hVer7
      extract_lets -underBinder +onlyGivenNames jpCz at hVer7
      have hVer7cz : jpCz () = Except.ok fp := by
        cases czTgt <;> first | exact hVer7 | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer7
      dsimp -zeta only [jpCz] at hVer7cz
      obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7cz
      have ⟨_, hVer7⟩ := ex_throw_ite hVer7
      obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
      have ⟨_, hVer7⟩ := ex_throw_ite hVer7
      obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
      have ⟨_, hVer7⟩ := ex_throw_ite hVer7
      obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
      have ⟨_, hVer7⟩ := ex_throw_ite hVer7
      obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
      have ⟨_, hVer7⟩ := ex_throw_ite hVer7
      obtain ⟨⟨ext, cov⟩, hExt, hVer7⟩ := ex_bind_mf hVer7
      cases tgt with
      | surface s =>
        have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hfR' hfP' hLayR hRR hPR hsDst
          hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        refine ⟨d1.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov },
          fun _ hx => mem_toList_push_left hx, ?_, hVer7⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
        · dsimp only; rw [hBR]; exact Nat.le_refl _
        · dsimp only; rw [hBR]; omega
      | scratch sc =>
        have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hfR' hfP' hLayR hRR hPR hsDst
          hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        refine ⟨d1.push { resource := .scratch, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov },
          fun _ hx => mem_toList_push_left hx, ?_, hVer7⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
        · dsimp only; rw [hBR]; exact Nat.le_refl _
        · dsimp only; rw [hBR]; omega
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨d2, hD12, hD2Cov, hVer8⟩ := hDram2
  dsimp -zeta only [jpD2] at hVer8
  obtain ⟨⟨⟩, _, hVer8⟩ := ex_bind_mf hVer8 -- vVerifyOutputStageMulti
  have hFpEq : fp.l2Accesses = l2_2 ∧ fp.dramAccesses = d2 := by
    extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer8
    have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by split at hVer8 <;> exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl1; dsimp -zeta only [jpAl1] at hVer8
    extract_lets -underBinder +onlyGivenNames jpAl2 at hVer8
    have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by split at hVer8 <;> exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl2; dsimp -zeta only [jpAl2] at hVer8
    extract_lets -underBinder +onlyGivenNames jpAl3 at hVer8
    have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by
      split at hVer8
      · exact ⟨_, hVer8⟩
      · split at hVer8 <;> exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl3; dsimp -zeta only [jpAl3] at hVer8
    extract_lets -underBinder +onlyGivenNames jpAl4 at hVer8
    have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by
      split at hVer8
      · exact ⟨_, hVer8⟩
      · split at hVer8 <;> exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer8
    extract_lets -underBinder +onlyGivenNames jpAl5 at hVer8
    have hAl5 : ∃ a, jpAl5 () a = Except.ok fp := by split at hVer8 <;> exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl5; dsimp -zeta only [jpAl5] at hVer8
    extract_lets -underBinder +onlyGivenNames jpAl6 at hVer8
    have hAl6 : ∃ a, jpAl6 () a = Except.ok fp := by split at hVer8 <;> exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl6; dsimp -zeta only [jpAl6] at hVer8
    obtain ⟨⟨⟩, _, hPureFp⟩ := ex_bind_mf hVer8
    simp only [pure, Except.pure, Except.ok.injEq] at hPureFp
    subst hPureFp; exact ⟨rfl, rfl⟩
  rcases hFpEq with ⟨hFpL2, hFpD⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq; obtain ⟨a, ha, ht, hlo, hhi⟩ := hL2_1_res hEq
    exact ⟨a, hFpL2 ▸ hL2_12 _ ha, ht, Or.inl rfl, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hlo, hhi⟩ := hD1Cov hNe
    exact ⟨a, hFpD ▸ hD12 _ ha, hop, hres, Or.inl rfl, hlo, hhi⟩
  · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_1_stg r hr
    exact ⟨a, hFpL2 ▸ hL2_12 _ ha, ht, Or.inr hw, hlo, hhi⟩
  · intro hEq; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_2_res hEq
    exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD2Cov hNe
    exact ⟨a, hFpD ▸ ha, hop, hres, Or.inr hw, hlo, hhi⟩
  · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_2_stg r hr
    exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩

set_option maxHeartbeats 1200000 in
private theorem verifyNeViewTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    {known : List Nat} {fFn : UInt16 → UInt16}
    (hVer : verifyNeViewTaskMulti n hpNe hpPe info task = .ok fp)
    (hOne : decodeOneSrcOp info task.writes known true fFn = .ok op)
    (hKnown : known = neActRegs ∨ known = neActLutRegs)
    (hNeCom : ∀ wNC, task.writes.find? (fun w => w.byteAddr == regNeCommon) = some wNC →
      ∃ fU, decodeFieldChecked neCommonLayout wNC.value "F" = .ok fU ∧
        decodeFieldChecked neCommonLayout wNC.value "wide3x3" = .ok 0) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨hKn, c, h, w, th, src, dst, srcStage?, dstStage?, hDims, hTh, hSrc, hDst, hSS, hDS, rfl⟩ :=
    decodeOneSrcOp_extract hOne
  have hDinNone : task.writes.find? (fun x => x.byteAddr == regDin) = none :=
    find_eq_none_of_known_regs hKn (by rcases hKnown with rfl | rfl <;> decide)
  have hDoutNone : task.writes.find? (fun x => x.byteAddr == regDout) = none :=
    find_eq_none_of_known_regs hKn (by rcases hKnown with rfl | rfl <;> decide)
  have hS1DNone : task.writes.find? (fun x => x.byteAddr == regSrc1DmaDStride) = none :=
    find_eq_none_of_known_regs hKn (by rcases hKnown with rfl | rfl <;> decide)
  have hS1NNone : task.writes.find? (fun x => x.byteAddr == regSrc1DmaNStride) = none :=
    find_eq_none_of_known_regs hKn (by rcases hKnown with rfl | rfl <;> decide)
  have hResDNone : task.writes.find? (fun x => x.byteAddr == regResDmaDStride) = none :=
    find_eq_none_of_known_regs hKn (by rcases hKnown with rfl | rfl <;> decide)
  have hResNNone : task.writes.find? (fun x => x.byteAddr == regResDmaNStride) = none :=
    find_eq_none_of_known_regs hKn (by rcases hKnown with rfl | rfl <;> decide)
  unfold verifyNeViewTaskMulti at hVer
  obtain ⟨⟨taskId, _, h7⟩, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoDuplicateWrites
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoUnmodelledDmaRegs
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckOmitted
  obtain ⟨wWin, hWinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHin, hHinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCin, hCinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wWout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wDw, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTH, hThW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wNeCommon, hNCW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wNeTile, hNTW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTargetCfg, _, hVer⟩ := ex_bind_mf hVer
  have hfWin := myRequireDecodedWrite_ok hWinW
  have hfHin := myRequireDecodedWrite_ok hHinW
  have hfCin := myRequireDecodedWrite_ok hCinW
  have hfTh := myRequireDecodedWrite_ok hThW
  have hfNC := myRequireDecodedWrite_ok hNCW
  have hfNT := myRequireDecodedWrite_ok hNTW
  obtain ⟨wU, hWU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨hU, hHU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨woutU, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨houtU, _, hVer⟩ := ex_bind_mf hVer
  -- `dIn` = 1, `dOut` = 1, `batchN` = 1
  extract_lets -underBinder +onlyGivenNames houtV coutV jpDin at hVer
  have hVer1 : jpDin 1 = Except.ok fp := by
    change (match task.writes.find? (fun x => x.byteAddr == regDin) with | some wd => _ | none => pure 1 >>= jpDin) = Except.ok fp at hVer
    rw [hDinNone] at hVer
    obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP; exact hVer
  dsimp -zeta only [jpDin] at hVer1
  extract_lets -underBinder +onlyGivenNames jpDout at hVer1
  have hVer2 : jpDout 1 = Except.ok fp := by
    change (match task.writes.find? (fun x => x.byteAddr == regDout) with | some wd => _ | none => pure 1 >>= jpDout) = Except.ok fp at hVer1
    rw [hDoutNone] at hVer1
    obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP; exact hVer1
  dsimp -zeta only [jpDout] at hVer2
  extract_lets -underBinder +onlyGivenNames jpBN at hVer2
  have hVer3 : jpBN 1 = Except.ok fp := by
    change (match task.writes.find? (fun x => x.byteAddr == regBatchN) with | some wn => _ | none => pure 1 >>= jpBN) = Except.ok fp at hVer2
    cases hbn : task.writes.find? (fun x => x.byteAddr == regBatchN) with
    | none =>
      rw [hbn] at hVer2
      obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP; exact hVer2
    | some wn =>
      rw [hbn] at hVer2; dsimp -zeta only at hVer2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hBatchOne⟩ := decodeDims_extract hDims
      have hVal1 := hBatchOne wn hbn
      rw [hVal1] at hVer2
      obtain ⟨u, hu, hVer2⟩ := ex_bind_mf hVer2
      have hu1 : u = 1 := by
        have h1 : decodeFieldChecked (dim16Layout "BatchN") 1 "val" = .ok 1 := rfl
        rw [h1] at hu; cases hu; rfl
      subst hu1
      simp only [pure, Except.pure, bind, Except.bind, show (1 : UInt32).toNat = 1 from rfl] at hVer2
      exact hVer2
  dsimp -zeta only [jpBN] at hVer3
  obtain ⟨thU, hThU, hVer3⟩ := ex_bind_mf hVer3
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- dims pos
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- out == in
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- th range
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- targetCfg
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- kind
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- shPref
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- shMin
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- shMax
  obtain ⟨fU, hFU, hVer3⟩ := ex_bind_mf hVer3 -- F
  obtain ⟨tOutU, hTOutU, hVer3⟩ := ex_bind_mf hVer3 -- transposeOut
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- transposeWideGroup
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- kind
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- shifts
  -- Prove `tOutU = 0` and `fU = fU_nc` via `neCommonLayout_implies_neViewCommon`
  obtain ⟨fUNc, hFUNc, hWide0⟩ := hNeCom wNeCommon hfNC
  obtain ⟨hTOut0, hFViewEq⟩ := neCommonLayout_implies_neViewCommon hFUNc hWide0
  rw [hTOut0] at hTOutU; cases hTOutU
  rw [hFViewEq] at hFU; cases hFU
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- gotCode
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- gotCode
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- tWideBit
  obtain ⟨ocgU, hOcgU, hVer3⟩ := ex_bind_mf hVer3 -- ocg
  obtain ⟨fatU, hFatU, hVer3⟩ := ex_bind_mf hVer3 -- fat
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- wu
  have ⟨hOcgEq0, hVer3⟩ := ex_throw_ite hVer3 -- ocg != expOcg
  have hOcg0 : ocgU.toNat = 0 := by simpa using hOcgEq0
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- fat/wu
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- stripW
  dsimp -zeta only at hVer3
  extract_lets -underBinder +onlyGivenNames jpTCW at hVer3
  have hVer3t : jpTCW () = Except.ok fp := by simpa using hVer3
  dsimp -zeta only [jpTCW] at hVer3t
  obtain ⟨_, _, hVer3t⟩ := ex_bind_mf hVer3t -- wNeOp
  have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t
  obtain ⟨_, _, hVer3t⟩ := ex_bind_mf hVer3t -- wNeScale
  have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t
  obtain ⟨wSrc1Cfg, hS1CfgW, hVer3t⟩ := ex_bind_mf hVer3t
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW
  obtain ⟨src1Cfg, hS1Cfg, hVer3t⟩ := ex_bind_mf hVer3t
  obtain ⟨m1V, hm1V⟩ : ∃ m1, decodeFieldChecked (portCfgMultiLayout "src1Cfg") wSrc1Cfg.value "mode" = .ok m1 := by
    obtain ⟨m1, hm1, _⟩ := ex_bind_mf hS1Cfg; exact ⟨m1, hm1⟩
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer3t
  have hVer3s : jpS2Cfg () = Except.ok fp := by
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp -zeta only [hFirst, ↓reduceIte] at hVer3t
      obtain ⟨_, _, hVer3t⟩ := ex_bind_mf hVer3t
      exact (ex_throw_ite hVer3t).2
    | false =>
      simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVer3t
      obtain ⟨⟨⟩, _, hVer3t⟩ := ex_bind_mf hVer3t
      exact hVer3t
  dsimp -zeta only [jpS2Cfg] at hVer3s
  obtain ⟨wResCfg, hResCfgW, hVer3s⟩ := ex_bind_mf hVer3s
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW
  obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer3s⟩ := ex_bind_mf hVer3s
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
  -- Match dims/th/ports
  obtain ⟨wW', winU', wH', hinU', wC', hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, _⟩ :=
    decodeDims_extract hDims
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  rw [hfWin] at hfW'; cases hfW'; rw [hWU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'
  rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  -- Step 5: resolve `src1DmaTarget?`, `resDmaTarget?`
  extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 jpS1Tgt at hVer3s
  obtain ⟨hS1IsL2, hVer3s⟩ := ex_ite_infer_cond hVer3s (b := (m1V == portModeL2)) (by
    obtain ⟨m1, hm1, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    rw [hm1V] at hm1; cases hm1
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
    have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp only [hFirst, ↓reduceIte] at hS1Cfg
      have ⟨hNotL2, hS1Cfg⟩ := ex_throw_ite hS1Cfg
      have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
      cases hS1Cfg; exact hNotL2.symm
    | false =>
      simp only [hFirst, Bool.false_eq_true, ↓reduceIte] at hS1Cfg
      have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
      cases hm : (m1V == portModeL2) with
      | true =>
        simp only [hm, ↓reduceIte] at hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        cases hS1Cfg; exact rfl
      | false =>
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        cases hS1Cfg; exact rfl)
  have hS1TgtEx : ∃ s1Tgt,
      (m1V = portModeL2 → s1Tgt = none) ∧
      (m1V ≠ portModeL2 → ∃ slot tgt off, s1Tgt = some (slot, tgt, off) ∧
        resolveBarTarget info slot = .ok tgt ∧
        src.port.base = off ∧
        (∃ wR wP, task.writes.find? (fun w => w.byteAddr == regSrc1DmaRowStride) = some wR ∧
          task.writes.find? (fun w => w.byteAddr == regSrc1DmaPlaneStride) = some wP ∧
          src.port.layout = .chw ∧ src.port.rowStride = wR.value.toNat ∧ src.port.chanStride = wP.value.toNat) ∧
        match tgt with
        | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
        | .scratch sc => src.target = .scratch sc.size.toNat
        | _ => False) ∧
      jpS1Tgt s1Tgt = Except.ok fp := by
    cases hL2 : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer3s
      have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
      obtain ⟨⟨⟩, _, hVer3s⟩ := ex_bind_mf hVer3s
      obtain ⟨_, hP, hVer3s⟩ := ex_bind_mf hVer3s; cases hP
      have hEq := beq_iff_eq.mp hL2
      exact ⟨none, fun _ => rfl, fun hne => absurd hEq hne, hVer3s⟩
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer3s
      obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer3s⟩ := ex_bind_mf hVer3s
      obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
      have hNe := beq_eq_false_iff_ne.mp hL2
      obtain ⟨_, _, hLay1, wLo', wHi', wR', wP', slot', tgt', hfLo', hfHi', hfR', hfP',
        hSLo', hSHi', hResT', hB1, hR1, hP1, hTgtMatch⟩ := hS1DmaEx hNe
      rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
      rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer3s
        have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
        obtain ⟨_, hP, hVer3s⟩ := ex_bind_mf hVer3s; cases hP
        exact ⟨some (slot, .surface s, off), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .surface s, off, rfl, hResT, hB1.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLay1, hR1, hP1⟩, hTgtMatch⟩,
          hVer3s⟩
      | scratch sc =>
        dsimp -zeta only at hVer3s
        have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
        have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
        obtain ⟨_, hP, hVer3s⟩ := ex_bind_mf hVer3s; cases hP
        exact ⟨some (slot, .scratch sc, off), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB1.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLay1, hR1, hP1⟩, hTgtMatch⟩,
          hVer3s⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer4⟩ := hS1TgtEx
  dsimp -zeta only [jpS1Tgt] at hVer4
  extract_lets -underBinder +onlyGivenNames jpResTgt at hVer4
  have hResTgtEx : ∃ rTgt,
      (resIsL2 = true → rTgt = none) ∧
      (resIsL2 = false → ∃ slot tgt off, rTgt = some (slot, tgt, off) ∧
        resolveBarTarget info slot = .ok tgt ∧
        dst.port.base = off ∧
        (∃ wR wP, task.writes.find? (fun w => w.byteAddr == regResDmaRowStride) = some wR ∧
          task.writes.find? (fun w => w.byteAddr == regResDmaPlaneStride) = some wP ∧
          dst.port.layout = .chw ∧ dst.port.rowStride = wR.value.toNat ∧ dst.port.chanStride = wP.value.toNat) ∧
        match tgt with
        | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
        | .scratch sc => dst.target = .scratch sc.size.toNat
        | _ => False) ∧
      jpResTgt rTgt = Except.ok fp := by
    cases hRL2 : resIsL2 with
    | true =>
      simp -zeta only [hRL2, ↓reduceIte] at hVer4
      have ⟨_, hVer4⟩ := ex_throw_ite hVer4
      obtain ⟨⟨⟩, _, hVer4⟩ := ex_bind_mf hVer4
      obtain ⟨_, hP, hVer4⟩ := ex_bind_mf hVer4; cases hP
      exact ⟨none, fun _ => rfl, (fun hc => by cases hc), hVer4⟩
    | false =>
      simp -zeta only [hRL2, Bool.false_eq_true, ↓reduceIte] at hVer4
      obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer4⟩ := ex_bind_mf hVer4
      obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
      have hNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
      obtain ⟨_, _, hLayR, wLo', wHi', wR', wP', slot', tgt', hfLo', hfHi', hfR', hfP',
        hSLo', hSHi', hResT', hBR, hRR, hPR, hTgtMatch⟩ := hResDmaEx hNe
      rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
      rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer4
        have ⟨_, hVer4⟩ := ex_throw_ite hVer4
        dsimp -zeta only at hVer4
        extract_lets -underBinder +onlyGivenNames jpA1 at hVer4
        have hVer4a : jpA1 () = Except.ok fp := by
          split at hVer4
          · exact (ex_throw_ite hVer4).2
          · exact hVer4
        dsimp -zeta only [jpA1] at hVer4a
        obtain ⟨_, hP, hVer4a⟩ := ex_bind_mf hVer4a; cases hP
        exact ⟨some (slot, .surface s, off), (fun hc => by cases hc),
          fun _ => ⟨slot, .surface s, off, rfl, hResT, hBR.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLayR, hRR, hPR⟩, hTgtMatch⟩,
          hVer4a⟩
      | scratch sc =>
        dsimp -zeta only at hVer4
        have ⟨_, hVer4⟩ := ex_throw_ite hVer4
        have ⟨_, hVer4⟩ := ex_throw_ite hVer4
        obtain ⟨_, hP, hVer4⟩ := ex_bind_mf hVer4; cases hP
        exact ⟨some (slot, .scratch sc, off), (fun hc => by cases hc),
          fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hBR.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLayR, hRR, hPR⟩, hTgtMatch⟩,
          hVer4⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨resDmaTgt?, hResTgtL2, hResTgtDma, hVer5⟩ := hResTgtEx
  dsimp -zeta only [jpResTgt] at hVer5
  -- Step 6: L2 accesses (`src1`, `res`)
  extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer5
  obtain ⟨wSrc1Base, hS1BW, hVer5⟩ := ex_bind_mf hVer5
  obtain ⟨wSrc1Chs, hS1CW, hVer5⟩ := ex_bind_mf hVer5
  obtain ⟨wSrc1Row, hS1RW, hVer5⟩ := ex_bind_mf hVer5
  have hfS1B := myRequireDecodedWrite_ok hS1BW
  have hfS1C := myRequireDecodedWrite_ok hS1CW
  have hfS1R := myRequireDecodedWrite_ok hS1RW
  extract_lets -underBinder +onlyGivenNames s1L2B jpL2_1 at hVer5
  have hVer5 := (ex_ite_infer_cond hVer5 hS1IsL2).2
  have hL2_1 : ∃ (l2_1 : Array VerifiedL2Access),
      (src.target = .l2 →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.lo ≤ src.port.base ∧
          src.port.base + src.port.extent wCin.value.toNat hU.toNat wU.toNat ≤ a.hi) ∧
      (∀ r, srcStage? = some r →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      jpL2_1 () l2_1 = Except.ok fp := by
    cases hL2 : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer5
      obtain ⟨⟨⟩, _, hVer5⟩ := ex_bind_mf hVer5
      have ⟨_, hVer5⟩ := ex_throw_ite hVer5
      have ⟨hRowEq, hVer5⟩ := ex_throw_ite hVer5
      have hModeL2 : m1V = portModeL2 := beq_iff_eq.mp hL2
      obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hS1L2Ex hModeL2
      rw [hfS1B] at hfB'; cases hfB'; rw [hfS1C] at hfC'; cases hfC'; rw [hfS1R] at hfR'; cases hfR'
      have hRowVal : wSrc1Row.value.toNat = wCin.value.toNat * (2 * alignUp wU.toNat 8) :=
        bne_eq_false_iff_eq.mp hRowEq
      refine ⟨l2Accs0.push
        { lo := s1L2B
          hi := s1L2B + alignUp (hU.toNat * (wCin.value.toNat * (2 * alignUp wU.toNat 8))) 64
          isWrite := false, role := .src1L2 }, ?_, ?_, hVer5⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, by simp [s1L2B, hB], ?_⟩
        rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [s1L2B]
      · intro r hr
        have hNone := (decodeSrcStage_props hSS).1 hTgtL2
        rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer5
      obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
      obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
      have ⟨_, hVer5⟩ := ex_throw_ite hVer5
      have ⟨_, hVer5⟩ := ex_throw_ite hVer5
      have ⟨_, hVer5⟩ := ex_throw_ite hVer5
      have hModeNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
      obtain ⟨_, hTgtNe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hS1DmaEx hModeNe
      refine ⟨l2Accs0.push
        { lo := s1L2B
          hi := s1L2B + thU.toNat * wSrc1Row.value.toNat
          isWrite := true, role := .src1Stage }, ?_, ?_, hVer5⟩
      · intro hEq; exact absurd hEq hTgtNe
      · intro r hr
        obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
        rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [s1L2B, hLo], ?_⟩
        rw [hHi]; simp [s1L2B]
  obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer6⟩ := hL2_1
  dsimp -zeta only [jpL2_1] at hVer6
  obtain ⟨wResBase, hResBW, hVer6⟩ := ex_bind_mf hVer6
  have hfResB := myRequireDecodedWrite_ok hResBW
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_2 at hVer6
  have hL2_2 : ∃ (l2_2 : Array VerifiedL2Access),
      (∀ x ∈ l2_1.toList, x ∈ l2_2.toList) ∧
      (dst.target = .l2 →
        ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
          dst.port.base + dst.port.extent wCin.value.toNat hU.toNat wU.toNat ≤ a.hi) ∧
      (∀ r, dstStage? = some r →
        ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      jpL2_2 () l2_2 = Except.ok fp := by
    cases hL2 : resIsL2 with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer6
      obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6
      obtain ⟨wResChs, hRCW, hVer6⟩ := ex_bind_mf hVer6
      obtain ⟨wResRow, hRRW, hVer6⟩ := ex_bind_mf hVer6
      have hfRC := myRequireDecodedWrite_ok hRCW
      have hfRR := myRequireDecodedWrite_ok hRRW
      have ⟨_, hVer6⟩ := ex_throw_ite hVer6
      have ⟨hRowEq, hVer6⟩ := ex_throw_ite hVer6
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hL2)
      obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hResL2Ex hModeL2
      rw [hfResB] at hfB'; cases hfB'; rw [hfRC] at hfC'; cases hfC'; rw [hfRR] at hfR'; cases hfR'
      have hRowVal : wResRow.value.toNat = wCin.value.toNat * (2 * alignUp wU.toNat 8) :=
        bne_eq_false_iff_eq.mp hRowEq
      refine ⟨l2_1.push
        { lo := resL2B
          hi := resL2B + alignUp (hU.toNat * (wCin.value.toNat * (2 * alignUp wU.toNat 8))) 64
          isWrite := true, role := .resL2 },
        fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer6⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hB], ?_⟩
        rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [resL2B]
      · intro r hr
        have hNone := (decodeResStage_props hDS).1 hTgtL2
        rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer6
      have ⟨_, hVer6⟩ := ex_throw_ite hVer6
      have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2)
      obtain ⟨_, hTgtNe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hResDmaEx hModeNe
      cases hDir : direct with
      | true =>
        simp -zeta only [hDir, ↓reduceIte] at hVer6
        obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6
        have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
        refine ⟨l2_1.push
          { lo := resL2B
            hi := resL2B + ((1 : Nat) <<< (fU.toNat + ocgU.toNat + fatU.toNat)) * 512
            isWrite := true, role := .resStage },
          fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer6⟩
        · intro hEq; exact absurd hEq hTgtNe
        · intro r hr
          obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
            decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
          rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
          rw [hfResB] at hfB'; cases hfB'
          obtain ⟨wNC', fU', wNT', fatU', hfNC', hF', hfNT', hFat', hHi⟩ := hD1 hDir1
          rw [hfNC] at hfNC'; cases hfNC'; rw [hFUNc] at hF'; cases hF'
          rw [hfNT] at hfNT'; cases hfNT'; rw [hFatU] at hFat'; cases hFat'
          refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
          rw [hHi, hOcg0]; simp [resL2B]
      | false =>
        simp -zeta only [hDir, Bool.false_eq_true, ↓reduceIte] at hVer6
        have ⟨_, hVer6⟩ := ex_throw_ite_prop hVer6 -- dOut > 1
        dsimp -zeta only at hVer6
        obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
        obtain ⟨wResRow, hRRW, hVer6⟩ := ex_bind_mf hVer6
        obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
        obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
        have hfRR := myRequireDecodedWrite_ok hRRW
        have ⟨_, hVer6⟩ := ex_throw_ite hVer6
        have ⟨_, hVer6⟩ := ex_throw_ite hVer6
        have ⟨_, hVer6⟩ := ex_throw_ite hVer6
        have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hDir)
        refine ⟨l2_1.push
          { lo := resL2B
            hi := resL2B + thU.toNat * wResRow.value.toNat
            isWrite := true, role := .resStage },
          fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer6⟩
        · intro hEq; exact absurd hEq hTgtNe
        · intro r hr
          obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩ :=
            decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
          rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
          rw [hfResB] at hfB'; cases hfB'
          obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
          rw [hfRR] at hfR'; cases hfR'
          refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
          rw [hHi]; simp [resL2B]
  obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer7⟩ := hL2_2
  dsimp -zeta only [jpL2_2] at hVer7
  obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer7 -- vCheckTaskL2Accesses
  -- Step 7: DMA accesses (`src1Dma`, `resDma`) with exact `ane_hx_dma_tile` bounds
  extract_lets -underBinder +onlyGivenNames chkStride jpD1 at hVer7
  have hChkSome : ∀ (dim addr : Nat) (nm dirLbl : String) (wr : DecodedWrite) (sv : Nat),
      task.writes.find? (fun x => x.byteAddr == addr) = some wr →
      chkStride dim addr nm dirLbl = .ok sv → sv = wr.value.toNat := by
    intro dim addr nm dirLbl wr sv hfind hchk
    change (match task.writes.find? (fun x => x.byteAddr == addr) with
      | some wr =>
        if wr.value.toNat % 64 != 0 then throw _
        else if dim > 1 && wr.value.toNat == 0 then throw _
        else pure wr.value.toNat
      | none => _) = Except.ok sv at hchk
    rw [hfind] at hchk; dsimp only at hchk
    split at hchk
    · simp [throw, throwThe, MonadExceptOf.throw] at hchk
    · split at hchk
      · simp [throw, throwThe, MonadExceptOf.throw] at hchk
      · simp only [pure, Except.pure, Except.ok.injEq] at hchk; exact hchk.symm
  have hChkNone1 : ∀ (addr : Nat) (nm dirLbl : String) (sv : Nat),
      task.writes.find? (fun x => x.byteAddr == addr) = none →
      chkStride 1 addr nm dirLbl = .ok sv → sv = 0 := by
    intro addr nm dirLbl sv hfind hchk
    change (match task.writes.find? (fun x => x.byteAddr == addr) with
      | some _ => _
      | none => _) = Except.ok sv at hchk
    rw [hfind] at hchk; dsimp only at hchk
    simp only [show ¬(1 > 1) by omega, ↓reduceIte,
      pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hchk
    exact hchk.symm
  have hDram1 : ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
      (src.target ≠ .l2 →
        ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
          a.lo ≤ src.port.base ∧ src.port.base + src.port.extent wCin.value.toNat hU.toNat wU.toNat ≤ a.hi) ∧
      jpD1 () d1 sy1 = Except.ok fp := by
    by_cases hMode : m1V = portModeL2
    · have hNone := hS1TgtL2 hMode; rw [hNone] at hVer7
      exact ⟨dramAccs0, sync0, fun hne => absurd (hS1L2Ex hMode).1 hne, hVer7⟩
    · obtain ⟨slot, tgt, off, hSome, hResT, hB1, ⟨wR', wP', hfR', hfP', hLay1, hR1, hP1⟩, hTgtMatch⟩ := hS1TgtDma hMode
      rw [hSome] at hVer7; dsimp -zeta only at hVer7
      obtain ⟨⟨_, _⟩, _, hVer7⟩ := ex_bind_mf hVer7
      obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
      have ⟨_, hVer7⟩ := ex_throw_ite hVer7
      have ⟨hOffMod, hVer7⟩ := ex_throw_ite hVer7
      have hOff64 : off % 64 = 0 := bne_eq_false_iff_eq.mp hOffMod
      obtain ⟨inR, hInR, hVer7⟩ := ex_bind_mf hVer7
      obtain ⟨inP, hInP, hVer7⟩ := ex_bind_mf hVer7
      obtain ⟨inD, hInD, hVer7⟩ := ex_bind_mf hVer7
      obtain ⟨inN, hInN, hVer7⟩ := ex_bind_mf hVer7
      have hInREq := hChkSome _ _ _ _ wR' inR hfR' hInR
      have hInPEq := hChkSome _ _ _ _ wP' inP hfP' hInP
      have hInDEq := hChkNone1 _ _ _ inD hS1DNone hInD
      have hInNEq := hChkNone1 _ _ _ inN hS1NNone hInN
      extract_lets -underBinder +onlyGivenNames rawInExt alignedInEnd jpInBnd at hVer7
      have ⟨_, hVer7⟩ := ex_throw_ite_prop hVer7
      dsimp -zeta only [jpInBnd] at hVer7
      have hEndEq : alignedInEnd =
          off + src.port.extent wCin.value.toNat hU.toNat wU.toNat := by
        change alignUp (off + (2 * wU.toNat + (hU.toNat - 1) * inR + (wCin.value.toNat - 1) * inP + (1 - 1) * inD + (1 - 1) * inN)) 64 = _
        rw [hInREq, hInPEq, hInDEq, hInNEq, alignUp64_add_left hOff64, MemPort.extent, hLay1, hR1, hP1]
        simp
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer7
        refine ⟨dramAccs0.push
          { resource := mySurfRes info s, lo := off
            hi := alignedInEnd
            isWrite := false, port := .src1Dma }, _, ?_, hVer7⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, ?_, ?_⟩
        · rw [hB1]; exact Nat.le_refl _
        · rw [hB1, hEndEq]; exact Nat.le_refl _
      | scratch sc =>
        dsimp -zeta only at hVer7
        refine ⟨dramAccs0.push
          { resource := .scratch, lo := off
            hi := alignedInEnd
            isWrite := false, port := .src1Dma }, _, ?_, hVer7⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, ?_, ?_⟩
        · rw [hB1]; exact Nat.le_refl _
        · rw [hB1, hEndEq]; exact Nat.le_refl _
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨d1, _, hD1Cov, hVer8⟩ := hDram1
  dsimp -zeta only [jpD1] at hVer8
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer8
  have hDram2 : ∃ (d2 : Array VerifiedDramAccess),
      (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
      (dst.target ≠ .l2 →
        ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
          a.isWrite = true ∧ a.lo ≤ dst.port.base ∧ dst.port.base + dst.port.extent wCin.value.toNat hU.toNat wU.toNat ≤ a.hi) ∧
      jpD2 () d2 = Except.ok fp := by
    cases hRL2 : resIsL2 with
    | true =>
      have hNone := hResTgtL2 hRL2; rw [hNone] at hVer8
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hRL2)
      exact ⟨d1, fun _ hx => hx, fun hne => absurd (hResL2Ex hModeL2).1 hne, hVer8⟩
    | false =>
      obtain ⟨slot, tgt, off, hSome, hResT, hBR, ⟨wR', wP', hfR', hfP', hLayR, hRR, hPR⟩, hTgtMatch⟩ := hResTgtDma hRL2
      rw [hSome] at hVer8; dsimp -zeta only at hVer8
      obtain ⟨czTgt, _, hVer8⟩ := ex_bind_mf hVer8
      extract_lets -underBinder +onlyGivenNames jpCz at hVer8
      have hVer8cz : jpCz () = Except.ok fp := by
        cases czTgt <;> first | exact hVer8 | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer8
      dsimp -zeta only [jpCz] at hVer8cz
      obtain ⟨_, _, hVer8⟩ := ex_bind_mf hVer8cz
      have ⟨_, hVer8⟩ := ex_throw_ite hVer8
      obtain ⟨_, _, hVer8⟩ := ex_bind_mf hVer8
      have ⟨_, hVer8⟩ := ex_throw_ite hVer8
      obtain ⟨_, _, hVer8⟩ := ex_bind_mf hVer8
      have ⟨_, hVer8⟩ := ex_throw_ite hVer8
      obtain ⟨_, _, hVer8⟩ := ex_bind_mf hVer8
      have ⟨_, hVer8⟩ := ex_throw_ite hVer8
      obtain ⟨_, _, hVer8⟩ := ex_bind_mf hVer8
      have ⟨_, hVer8⟩ := ex_throw_ite hVer8
      have ⟨hOffMod, hVer8⟩ := ex_throw_ite hVer8
      have hOff64 : off % 64 = 0 := bne_eq_false_iff_eq.mp hOffMod
      obtain ⟨outR, hOutR, hVer8⟩ := ex_bind_mf hVer8
      obtain ⟨outP, hOutP, hVer8⟩ := ex_bind_mf hVer8
      obtain ⟨outD, hOutD, hVer8⟩ := ex_bind_mf hVer8
      obtain ⟨outN, hOutN, hVer8⟩ := ex_bind_mf hVer8
      have hOutREq := hChkSome _ _ _ _ wR' outR hfR' hOutR
      have hOutPEq := hChkSome _ _ _ _ wP' outP hfP' hOutP
      have hOutDEq := hChkNone1 _ _ _ outD hResDNone hOutD
      have hOutNEq := hChkNone1 _ _ _ outN hResNNone hOutN
      extract_lets -underBinder +onlyGivenNames rawK alK jpK at hVer8
      have ⟨_, hVer8⟩ := ex_throw_ite_prop hVer8 -- kernel bound
      dsimp -zeta only [jpK] at hVer8
      extract_lets -underBinder +onlyGivenNames rawA alA jpA at hVer8
      have ⟨_, hVer8⟩ := ex_throw_ite_prop hVer8 -- actual bound
      dsimp -zeta only [jpA] at hVer8
      extract_lets -underBinder +onlyGivenNames outCov at hVer8
      have hEndEq : alA =
          off + dst.port.extent wCin.value.toNat hU.toNat wU.toNat := by
        change alignUp (off + (2 * wU.toNat + (hU.toNat - 1) * outR + (wCin.value.toNat - 1) * outP + (1 - 1) * outD + (1 - 1) * outN)) 64 = _
        rw [hOutREq, hOutPEq, hOutDEq, hOutNEq, alignUp64_add_left hOff64, MemPort.extent, hLayR, hRR, hPR]
        simp
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer8
        refine ⟨d1.push
          { resource := mySurfRes info s, lo := off
            hi := alA
            isWrite := true, port := .resDma
            coverage := outCov },
          fun _ hx => mem_toList_push_left hx, ?_, hVer8⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
        · rw [hBR]; exact Nat.le_refl _
        · rw [hBR, hEndEq]; exact Nat.le_refl _
      | scratch sc =>
        dsimp -zeta only at hVer8
        refine ⟨d1.push
          { resource := .scratch, lo := off
            hi := alA
            isWrite := true, port := .resDma
            coverage := outCov },
          fun _ hx => mem_toList_push_left hx, ?_, hVer8⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
        · rw [hBR]; exact Nat.le_refl _
        · rw [hBR, hEndEq]; exact Nat.le_refl _
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨d2, hD12, hD2Cov, hVer9⟩ := hDram2
  dsimp -zeta only [jpD2] at hVer9
  obtain ⟨⟨⟩, _, hVer9⟩ := ex_bind_mf hVer9 -- vVerifyKernelStageMulti
  obtain ⟨⟨⟩, _, hVer9⟩ := ex_bind_mf hVer9 -- vVerifyOutputStageMulti
  have hFpEq : fp.l2Accesses = l2_2 ∧ fp.dramAccesses = d2 := by
    extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer9
    have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hAl1; dsimp -zeta only [jpAl1] at hVer9
    extract_lets -underBinder +onlyGivenNames jpAl2 at hVer9
    have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hAl2; dsimp -zeta only [jpAl2] at hVer9
    extract_lets -underBinder +onlyGivenNames jpAl3 at hVer9
    have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by
      split at hVer9
      · exact ⟨_, hVer9⟩
      · split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hAl3; dsimp -zeta only [jpAl3] at hVer9
    extract_lets -underBinder +onlyGivenNames jpAl4 at hVer9
    have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer9
    obtain ⟨⟨⟩, _, hPureFp⟩ := ex_bind_mf hVer9
    simp only [pure, Except.pure, Except.ok.injEq] at hPureFp
    subst hPureFp; exact ⟨rfl, rfl⟩
  rcases hFpEq with ⟨hFpL2, hFpD⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq; obtain ⟨a, ha, ht, hlo, hhi⟩ := hL2_1_res hEq
    exact ⟨a, hFpL2 ▸ hL2_12 _ ha, ht, Or.inl rfl, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hlo, hhi⟩ := hD1Cov hNe
    exact ⟨a, hFpD ▸ hD12 _ ha, hop, hres, Or.inl rfl, hlo, hhi⟩
  · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_1_stg r hr
    exact ⟨a, hFpL2 ▸ hL2_12 _ ha, ht, Or.inr hw, hlo, hhi⟩
  · intro hEq; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_2_res hEq
    exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD2Cov hNe
    exact ⟨a, hFpD ▸ ha, hop, hres, Or.inr hw, hlo, hhi⟩
  · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_2_stg r hr
    exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩

set_option maxHeartbeats 2000000 in
private theorem verifyConvTaskMulti_footprint
    {n t totalTasks taskId : Nat} {hpNe hpPe : Bool} {hwx : ByteArray} {info : HwxInfo}
    {task : DecodedTask} {kBytes? : Option ByteArray} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyConvTaskMulti n hpNe hpPe info task kBytes? = .ok fp)
    (hConv : decodeNeConvOp hwx info totalTasks taskId task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨_, cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, th, neCom, fU0, neTile, ocgU0, fatU0,
    isDw, kern, src, dst, srcStage?, dstStage?, hDims, hCfg, hTh, hNeCom, hFU0, hNeTile, hOcgU0, hFatU0,
    hDwIff, hSrc, hDst, hSS, hDS, rfl⟩ := decodeNeConvOp_extract hConv
  have ⟨hcin0, hhin0, _, hcout0, hhout0, _⟩ := decodeNeConvDims_pos hDims
  have ⟨hsSrc, _⟩ := decodeSrcMemPort_props hSrc
  have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
  unfold verifyConvTaskMulti at hVer
  obtain ⟨⟨vTaskId, _, h7⟩, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoDuplicateWrites
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoUnmodelledDmaRegs
  obtain ⟨wWin, hWinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHin, hHinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCin, hCinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wWout, hWoutW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHout, hHoutW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCout, hCoutW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wConvCfg, hConvCfgW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTH, hThW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wNeCommon, hNCW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wNeTile, hNTW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTargetCfg, _, hVer⟩ := ex_bind_mf hVer
  have hfWin := myRequireDecodedWrite_ok hWinW
  have hfHin := myRequireDecodedWrite_ok hHinW
  have hfCin := myRequireDecodedWrite_ok hCinW
  have hfWout := myRequireDecodedWrite_ok hWoutW
  have hfHout := myRequireDecodedWrite_ok hHoutW
  have hfCout := myRequireDecodedWrite_ok hCoutW
  have hfCC := myRequireDecodedWrite_ok hConvCfgW
  have hfTh := myRequireDecodedWrite_ok hThW
  have hfNC := myRequireDecodedWrite_ok hNCW
  have hfNT := myRequireDecodedWrite_ok hNTW
  obtain ⟨winU, hWinU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨hinU, hHinU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨woutU, hWoutU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨houtU, hHoutU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨thU, hThU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨kwU, hKwU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨khU, hKhU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨sxU, hSxU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨syU, hSyU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨plU, hPlU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨ptU, hPtU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- hx
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- vy
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- targetCfg
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- kind
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- shPref
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- shMin
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- shMax
  obtain ⟨fU, hFU, hVer⟩ := ex_bind_mf hVer -- F
  obtain ⟨wideU, _, hVer⟩ := ex_bind_mf hVer -- wide3x3
  have ⟨_, hVer⟩ := ex_throw_ite hVer; dsimp -zeta only at hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer; dsimp -zeta only at hVer
  have ⟨_, hVer⟩ := ex_throw_ite_prop hVer; dsimp -zeta only at hVer
  have ⟨_, hVer⟩ := ex_throw_ite_prop hVer; dsimp -zeta only at hVer
  obtain ⟨ocgU, hOcgU, hVer⟩ := ex_bind_mf hVer -- ocg
  obtain ⟨fatU, hFatU, hVer⟩ := ex_bind_mf hVer -- fat
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- wu
  have ⟨_, hVer⟩ := ex_throw_ite_prop hVer; dsimp -zeta only at hVer
  have ⟨_, hVer⟩ := ex_throw_ite_prop hVer; dsimp -zeta only at hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer; dsimp -zeta only at hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer; dsimp -zeta only at hVer -- stripW
  have ⟨_, hVer⟩ := ex_throw_ite hVer; dsimp -zeta only at hVer -- dims pos
  obtain ⟨wSrc1Cfg, hS1CfgW, hVer⟩ := ex_bind_mf hVer
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW
  obtain ⟨src1Cfg, hS1Cfg, hVer⟩ := ex_bind_mf hVer
  obtain ⟨m1V, hm1V⟩ : ∃ m1, decodeFieldChecked (portCfgMultiLayout "src1Cfg") wSrc1Cfg.value "mode" = .ok m1 := by
    obtain ⟨m1, hm1, _⟩ := ex_bind_mf hS1Cfg; exact ⟨m1, hm1⟩
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer
  have hVer1 : jpS2Cfg () = Except.ok fp := by
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp -zeta only [hFirst, ↓reduceIte] at hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      exact (ex_throw_ite hVer).2
    | false =>
      simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVer
      obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer
      exact hVer
  dsimp -zeta only [jpS2Cfg] at hVer1
  obtain ⟨wResCfg, hResCfgW, hVer1⟩ := ex_bind_mf hVer1
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW
  obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
  -- Match all decoded dims/cfg/th/neCommon/neTile/ports
  obtain ⟨wW', winU', wH', hinU', wC', wWo', woutU', wHo', houtU', wCo',
    hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, hfWo', hWout', rfl, hfHo', hHout', rfl, hfCo', rfl⟩ :=
    decodeNeConvDims_extract hDims
  obtain ⟨wCfg', kwU', khU', sxU', syU', plU', ptU',
    hfCfg', hKw', rfl, hKh', rfl, hSx', rfl, hSy', rfl, hPl', rfl, hPt', rfl⟩ :=
    decodeNeConvCfg_extract hCfg
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  obtain ⟨wNC', hfNC', rfl⟩ := reg_eq_find hNeCom
  obtain ⟨wNT', hfNT', rfl⟩ := reg_eq_find hNeTile
  rw [hfWin] at hfW'; cases hfW'; rw [hWinU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHinU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'
  rw [hfWout] at hfWo'; cases hfWo'; rw [hWoutU] at hWout'; cases hWout'
  rw [hfHout] at hfHo'; cases hfHo'; rw [hHoutU] at hHout'; cases hHout'
  rw [hfCout] at hfCo'; cases hfCo'
  rw [hfCC] at hfCfg'; cases hfCfg'
  rw [hKwU] at hKw'; cases hKw'; rw [hKhU] at hKh'; cases hKh'
  rw [hSxU] at hSx'; cases hSx'; rw [hSyU] at hSy'; cases hSy'
  rw [hPlU] at hPl'; cases hPl'; rw [hPtU] at hPt'; cases hPt'
  rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  rw [hfNC] at hfNC'; cases hfNC'; rw [hFU] at hFU0; cases hFU0
  rw [hfNT] at hfNT'; cases hfNT'; rw [hOcgU] at hOcgU0; cases hOcgU0; rw [hFatU] at hFatU0; cases hFatU0
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  -- Step 5: resolve `(fullH, fullW, src1DmaTarget?)` and `resDmaTarget?`
  extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 jpS1Tgt at hVer1
  obtain ⟨hS1IsL2, hVer1⟩ := ex_ite_infer_cond hVer1 (b := (m1V == portModeL2)) (by
    obtain ⟨m1, hm1, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    rw [hm1V] at hm1; cases hm1
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
    have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
    have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp only [hFirst, ↓reduceIte] at hS1Cfg
      have ⟨hNotL2, hS1Cfg⟩ := ex_throw_ite hS1Cfg
      have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
      cases hS1Cfg; exact hNotL2.symm
    | false =>
      simp only [hFirst, Bool.false_eq_true, ↓reduceIte] at hS1Cfg
      have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
      cases hm : (m1V == portModeL2) with
      | true =>
        simp only [hm, ↓reduceIte] at hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        cases hS1Cfg; exact rfl
      | false =>
        simp only [hm, Bool.false_eq_true, ↓reduceIte] at hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        cases hS1Cfg; exact rfl)
  have hS1TgtEx : ∃ fullH fullW s1Tgt,
      (m1V = portModeL2 → s1Tgt = none) ∧
      (m1V ≠ portModeL2 → ∃ slot tgt off, s1Tgt = some (slot, tgt, off) ∧
        resolveBarTarget info slot = .ok tgt ∧
        src.port.base = off ∧
        (∃ wR wP, task.writes.find? (fun w => w.byteAddr == regSrc1DmaRowStride) = some wR ∧
          task.writes.find? (fun w => w.byteAddr == regSrc1DmaPlaneStride) = some wP ∧
          src.port.layout = .chw ∧ src.port.rowStride = wR.value.toNat ∧ src.port.chanStride = wP.value.toNat) ∧
        match tgt with
        | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
        | .scratch sc => src.target = .scratch sc.size.toNat
        | _ => False) ∧
      jpS1Tgt (fullH, fullW, s1Tgt) = Except.ok fp := by
    cases hL2 : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer1
      obtain ⟨⟨⟩, _, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
      have hEq := beq_iff_eq.mp hL2
      exact ⟨hinU.toNat, winU.toNat, none, fun _ => rfl, fun hne => absurd hEq hne, hVer1⟩
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer1
      obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
      have hNe := beq_eq_false_iff_ne.mp hL2
      obtain ⟨_, _, hLay1, wLo', wHi', wR', wP', slot', tgt', hfLo', hfHi', hfR', hfP',
        hSLo', hSHi', hResT', hB1, hR1, hP1, hTgtMatch⟩ := hS1DmaEx hNe
      rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
      rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        dsimp -zeta only at hVer1
        extract_lets -underBinder +onlyGivenNames jpFh at hVer1
        have hFhEx : ∃ fh, jpFh fh = Except.ok fp := by
          split at hVer1
          · have ⟨_, hVer1⟩ := ex_throw_ite_prop hVer1; dsimp -zeta only at hVer1
            obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
            exact ⟨_, hVer1⟩
          · obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
            exact ⟨_, hVer1⟩
        obtain ⟨fh, hVer1⟩ := hFhEx
        dsimp -zeta only [jpFh] at hVer1
        obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
        exact ⟨fh, s.width.toNat, some (slot, .surface s, off), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .surface s, off, rfl, hResT, hB1.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLay1, hR1, hP1⟩, hTgtMatch⟩,
          hVer1⟩
      | scratch sc =>
        dsimp -zeta only at hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
        exact ⟨hinU.toNat, winU.toNat, some (slot, .scratch sc, off), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB1.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLay1, hR1, hP1⟩, hTgtMatch⟩,
          hVer1⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨fullH, fullW, src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer2⟩ := hS1TgtEx
  dsimp -zeta only [jpS1Tgt] at hVer2
  extract_lets -underBinder +onlyGivenNames jpResTgt at hVer2
  have hResTgtEx : ∃ rTgt,
      (resIsL2 = true → rTgt = none) ∧
      (resIsL2 = false → ∃ slot tgt off, rTgt = some (slot, tgt, off) ∧
        resolveBarTarget info slot = .ok tgt ∧
        dst.port.base = off ∧
        (∃ wR wP, task.writes.find? (fun w => w.byteAddr == regResDmaRowStride) = some wR ∧
          task.writes.find? (fun w => w.byteAddr == regResDmaPlaneStride) = some wP ∧
          dst.port.layout = .chw ∧ dst.port.rowStride = wR.value.toNat ∧ dst.port.chanStride = wP.value.toNat) ∧
        match tgt with
        | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
        | .scratch sc => dst.target = .scratch sc.size.toNat
        | _ => False) ∧
      jpResTgt rTgt = Except.ok fp := by
    cases hRL2 : resIsL2 with
    | true =>
      simp -zeta only [hRL2, ↓reduceIte] at hVer2
      obtain ⟨⟨⟩, _, hVer2⟩ := ex_bind_mf hVer2
      obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
      exact ⟨none, fun _ => rfl, (fun hc => by cases hc), hVer2⟩
    | false =>
      simp -zeta only [hRL2, Bool.false_eq_true, ↓reduceIte] at hVer2
      obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer2⟩ := ex_bind_mf hVer2
      obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
      have hNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
      obtain ⟨_, _, hLayR, wLo', wHi', wR', wP', slot', tgt', hfLo', hfHi', hfR', hfP',
        hSLo', hSHi', hResT', hBR, hRR, hPR, hTgtMatch⟩ := hResDmaEx hNe
      rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
      rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer2
        have ⟨_, hVer2⟩ := ex_throw_ite hVer2
        have ⟨_, hVer2⟩ := ex_throw_ite hVer2
        have ⟨_, hVer2⟩ := ex_throw_ite hVer2
        obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
        exact ⟨some (slot, .surface s, off), (fun hc => by cases hc),
          fun _ => ⟨slot, .surface s, off, rfl, hResT, hBR.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLayR, hRR, hPR⟩, hTgtMatch⟩,
          hVer2⟩
      | scratch sc =>
        dsimp -zeta only at hVer2
        have ⟨_, hVer2⟩ := ex_throw_ite hVer2
        have ⟨_, hVer2⟩ := ex_throw_ite hVer2
        obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
        exact ⟨some (slot, .scratch sc, off), (fun hc => by cases hc),
          fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hBR.trans hOff.symm, ⟨wR', wP', hfR', hfP', hLayR, hRR, hPR⟩, hTgtMatch⟩,
          hVer2⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨resDmaTgt?, hResTgtL2, hResTgtDma, hVer3⟩ := hResTgtEx
  dsimp -zeta only [jpResTgt] at hVer3
  -- Step 5b: skip `neCfg` checks
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- wNeCfg
  obtain ⟨wKind, _, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨wWidth, _, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨neCfgSparse, _, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- dynKern
  obtain ⟨hasZPBit, _, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- h17Flag
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3
  dsimp -zeta only at hVer3
  extract_lets -underBinder +onlyGivenNames jpTgt at hVer3
  have hVer3t : jpTgt () = Except.ok fp := by
    cases hTgt : info.target with
    | h16 =>
      simp -zeta only [hTgt] at hVer3
      exact (ex_throw_ite hVer3).2
    | h17 =>
      simp -zeta only [hTgt] at hVer3
      split at hVer3
      · exact (ex_throw_ite hVer3).2
      · extract_lets -underBinder +onlyGivenNames expH17 at hVer3
        exact (ex_throw_ite hVer3).2
  dsimp -zeta only [jpTgt] at hVer3t
  -- Step 6: geometry & `isDepthwise = isDw` & `winU.toNat ≤ fullW ∧ hinU.toNat ≤ fullH`
  have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t -- hx/vy
  have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t -- kh/kw
  have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t -- sx/sy
  dsimp -zeta only at hVer3t
  extract_lets -underBinder +onlyGivenNames is1x1 jpDw at hVer3t
  have hDwGeom : winU.toNat ≤ fullW ∧ hinU.toNat ≤ fullH ∧ jpDw isDw = Except.ok fp := by
    cases h11 : is1x1 with
    | true =>
      simp -zeta only [h11, ↓reduceIte] at hVer3t
      have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t -- pl/pt
      have ⟨hDimEq, hVer3t⟩ := ex_throw_ite hVer3t -- dims eq
      have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t -- wide3x3
      have ⟨hNoDw, hVer3t⟩ := ex_throw_ite hVer3t -- dwGroups omitted
      dsimp -zeta only at hVer3t
      have ⟨_, hVer3t⟩ := ex_throw_ite_prop hVer3t; dsimp -zeta only at hVer3t -- ocg
      have ⟨_, hVer3t⟩ := ex_throw_ite_prop hVer3t; dsimp -zeta only at hVer3t -- cout <= maxCout
      obtain ⟨_, hP, hVer3t⟩ := ex_bind_mf hVer3t; cases hP
      have hWinEq : winU.toNat = fullW := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDimEq; exact hDimEq.1.2
      have hHinEq : hinU.toNat = fullH := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDimEq; exact hDimEq.2
      have hIsDwF : isDw = false := by
        cases hdw : isDw with
        | false => rfl
        | true =>
          have hSome := hDwIff.mp hdw
          have hFalse : (task.writes.find? (fun w => w.byteAddr == regDwGroups)).isSome = false := hNoDw
          rw [hFalse] at hSome; cases hSome
      rw [hIsDwF]
      exact ⟨by omega, by omega, hVer3t⟩
    | false =>
      simp -zeta only [h11, Bool.false_eq_true, ↓reduceIte] at hVer3t
      obtain ⟨⟨expWin, expHin⟩, hGeom, hVer3t⟩ := ex_bind_mf hVer3t
      have ⟨hWLe, hHLe⟩ := myVerifyConvGeometry_le hGeom
      extract_lets -underBinder +onlyGivenNames jpDwInner at hVer3t
      have hDwIn : jpDwInner isDw = Except.ok fp := by
        change (match task.writes.find? (fun w => w.byteAddr == regDwGroups) with | none => _ | some _ => _) = Except.ok fp at hVer3t
        cases hfind : task.writes.find? (fun w => w.byteAddr == regDwGroups) with
        | none =>
          rw [hfind] at hVer3t
          obtain ⟨_, hP, hVer3t⟩ := ex_bind_mf hVer3t; cases hP
          have hIsDwF : isDw = false := by
            cases hdw : isDw with
            | false => rfl
            | true => have hS := hDwIff.mp hdw; rw [hfind] at hS; cases hS
          rw [hIsDwF]; exact hVer3t
        | some wDw =>
          rw [hfind] at hVer3t
          obtain ⟨_, _, hVer3t⟩ := ex_bind_mf hVer3t
          have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t
          have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t
          obtain ⟨_, hP, hVer3t⟩ := ex_bind_mf hVer3t; cases hP
          have hIsDwT : isDw = true := hDwIff.mpr (by simp [hfind])
          rw [hIsDwT]; exact hVer3t
      dsimp -zeta only [jpDwInner] at hDwIn
      have ⟨hWinEq, hDwIn⟩ := ex_throw_ite hDwIn
      have ⟨hHinEq, hDwIn⟩ := ex_throw_ite hDwIn
      have hWEq : winU.toNat = expWin := by simpa using hWinEq
      have hHEq : hinU.toNat = expHin := by simpa using hHinEq
      dsimp -zeta only at hDwIn
      extract_lets -underBinder +onlyGivenNames jpDwChk at hDwIn
      have hDwOut : jpDwChk () = Except.ok fp := by
        cases isDw with
        | true => exact (ex_throw_ite hDwIn).2
        | false =>
          simp -zeta only [Bool.false_eq_true, ↓reduceIte] at hDwIn
          extract_lets -underBinder +onlyGivenNames prof maxOcg jpOcg at hDwIn
          have ⟨_, hDwIn⟩ := ex_throw_ite_prop hDwIn
          dsimp -zeta only [jpOcg] at hDwIn
          extract_lets -underBinder +onlyGivenNames singleCap multiRoundOk at hDwIn
          exact (ex_throw_ite hDwIn).2
      dsimp -zeta only [jpDwChk] at hDwOut
      obtain ⟨_, hP, hDwOut⟩ := ex_bind_mf hDwOut; cases hP
      exact ⟨by omega, by omega, hDwOut⟩
  obtain ⟨hWinLe, hHinLe, hVer4⟩ := hDwGeom
  dsimp -zeta only [jpDw] at hVer4
  have ⟨_, hVer4⟩ := ex_throw_ite hVer4 -- isSparse && sx==1 && sy==1
  dsimp -zeta only at hVer4
  extract_lets -underBinder +onlyGivenNames jpQuant at hVer4
  have hVer4q : jpQuant () = Except.ok fp := by
    split at hVer4
    · have ⟨_, hVer4⟩ := ex_throw_ite hVer4
      have ⟨_, hVer4⟩ := ex_throw_ite hVer4
      have ⟨_, hVer4⟩ := ex_throw_ite hVer4
      exact (ex_throw_ite hVer4).2
    · exact hVer4
  dsimp -zeta only [jpQuant] at hVer4q
  extract_lets -underBinder +onlyGivenNames jpWide at hVer4q
  have hVer4w : jpWide () = Except.ok fp := by
    split at hVer4q
    · have ⟨_, hVer4q⟩ := ex_throw_ite hVer4q
      have ⟨_, hVer4q⟩ := ex_throw_ite hVer4q
      have ⟨_, hVer4q⟩ := ex_throw_ite hVer4q
      have ⟨_, hVer4q⟩ := ex_throw_ite hVer4q
      dsimp -zeta only at hVer4q
      exact (ex_throw_ite_prop hVer4q).2
    · exact hVer4q
  dsimp -zeta only [jpWide] at hVer4w
  have ⟨_, hVer4w⟩ := ex_throw_ite hVer4w -- th range
  -- Step 7: L2 accesses (`src1`, `res`)
  dsimp -zeta only at hVer4w
  extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer4w
  obtain ⟨wSrc1Base, hS1BW, hVer4w⟩ := ex_bind_mf hVer4w
  obtain ⟨wSrc1Chs, hS1CW, hVer4w⟩ := ex_bind_mf hVer4w
  obtain ⟨wSrc1Row, hS1RW, hVer4w⟩ := ex_bind_mf hVer4w
  have hfS1B := myRequireDecodedWrite_ok hS1BW
  have hfS1C := myRequireDecodedWrite_ok hS1CW
  have hfS1R := myRequireDecodedWrite_ok hS1RW
  extract_lets -underBinder +onlyGivenNames s1L2B jpL2_1 at hVer4w
  have hVer4w := (ex_ite_infer_cond hVer4w hS1IsL2).2
  have hL2_1 : ∃ (l2_1 : Array VerifiedL2Access),
      (src.target = .l2 →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.lo ≤ src.port.base ∧
          src.port.base + src.port.extent wCin.value.toNat hinU.toNat winU.toNat ≤ a.hi) ∧
      (∀ r, srcStage? = some r →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      jpL2_1 () l2_1 = Except.ok fp := by
    cases hL2 : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer4w
      obtain ⟨⟨⟩, _, hVer4w⟩ := ex_bind_mf hVer4w
      have ⟨_, hVer4w⟩ := ex_throw_ite hVer4w
      have ⟨hRowEq, hVer4w⟩ := ex_throw_ite hVer4w
      have hModeL2 : m1V = portModeL2 := beq_iff_eq.mp hL2
      obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hS1L2Ex hModeL2
      rw [hfS1B] at hfB'; cases hfB'; rw [hfS1C] at hfC'; cases hfC'; rw [hfS1R] at hfR'; cases hfR'
      have hRowVal : wSrc1Row.value.toNat = wCin.value.toNat * (2 * alignUp winU.toNat 8) :=
        bne_eq_false_iff_eq.mp hRowEq
      refine ⟨l2Accs0.push
        { lo := s1L2B
          hi := s1L2B + alignUp (hinU.toNat * (wCin.value.toNat * (2 * alignUp winU.toNat 8))) 64
          isWrite := false, role := .src1L2 }, ?_, ?_, hVer4w⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, by simp [s1L2B, hB], ?_⟩
        rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [s1L2B]
      · intro r hr
        have hNone := (decodeNeConvSrcStage_props hSS).1 hTgtL2
        rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer4w
      obtain ⟨_, _, hVer4w⟩ := ex_bind_mf hVer4w
      obtain ⟨_, _, hVer4w⟩ := ex_bind_mf hVer4w
      have ⟨_, hVer4w⟩ := ex_throw_ite hVer4w
      have ⟨_, hVer4w⟩ := ex_throw_ite hVer4w
      have ⟨_, hVer4w⟩ := ex_throw_ite hVer4w
      have hModeNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
      obtain ⟨_, hTgtNe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hS1DmaEx hModeNe
      refine ⟨l2Accs0.push
        { lo := s1L2B
          hi := s1L2B + convInRows khU.toNat kwU.toNat fullH syU.toNat sxU.toNat ptU.toNat houtU.toNat thU.toNat * wSrc1Row.value.toNat
          isWrite := true, role := .src1Stage }, ?_, ?_, hVer4w⟩
      · intro hEq; exact absurd hEq hTgtNe
      · intro r hr
        obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeNeConvSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
        rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
        have hMono := convInRows_mono (kh := khU.toNat) (kw := kwU.toNat) (sy := syU.toNat) (sx := sxU.toNat)
          (pt := ptU.toNat) (hout := houtU.toNat) (th := thU.toNat) hHinLe
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [s1L2B, hLo], ?_⟩
        rw [hHi]; dsimp only [s1L2B]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hMono) _
  obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer5⟩ := hL2_1
  dsimp -zeta only [jpL2_1] at hVer5
  obtain ⟨wResBase, hResBW, hVer5⟩ := ex_bind_mf hVer5
  have hfResB := myRequireDecodedWrite_ok hResBW
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_2 at hVer5
  have hL2_2 : ∃ (l2_2 : Array VerifiedL2Access),
      (∀ x ∈ l2_1.toList, x ∈ l2_2.toList) ∧
      (dst.target = .l2 →
        ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
          dst.port.base + dst.port.extent wCout.value.toNat houtU.toNat woutU.toNat ≤ a.hi) ∧
      (∀ r, dstStage? = some r →
        ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      jpL2_2 () l2_2 = Except.ok fp := by
    cases hL2 : resIsL2 with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer5
      obtain ⟨⟨⟩, _, hVer5⟩ := ex_bind_mf hVer5
      obtain ⟨wResChs, hRCW, hVer5⟩ := ex_bind_mf hVer5
      obtain ⟨wResRow, hRRW, hVer5⟩ := ex_bind_mf hVer5
      have hfRC := myRequireDecodedWrite_ok hRCW
      have hfRR := myRequireDecodedWrite_ok hRRW
      have ⟨_, hVer5⟩ := ex_throw_ite hVer5
      have ⟨hRowEq, hVer5⟩ := ex_throw_ite hVer5
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hL2)
      obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hResL2Ex hModeL2
      rw [hfResB] at hfB'; cases hfB'; rw [hfRC] at hfC'; cases hfC'; rw [hfRR] at hfR'; cases hfR'
      have hRowVal : wResRow.value.toNat = wCout.value.toNat * (2 * alignUp woutU.toNat 8) :=
        bne_eq_false_iff_eq.mp hRowEq
      refine ⟨l2_1.push
        { lo := resL2B
          hi := resL2B + alignUp (houtU.toNat * (wCout.value.toNat * (2 * alignUp woutU.toNat 8))) 64
          isWrite := true, role := .resL2 },
        fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hB], ?_⟩
        rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [resL2B]
      · intro r hr
        have hNone := (decodeNeConvResStage_props hDS).1 hTgtL2
        rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer5
      have ⟨_, hVer5⟩ := ex_throw_ite hVer5
      have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2)
      obtain ⟨_, hTgtNe, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hResDmaEx hModeNe
      cases hDir : direct with
      | true =>
        simp -zeta only [hDir, ↓reduceIte] at hVer5
        obtain ⟨⟨⟩, _, hVer5⟩ := ex_bind_mf hVer5
        have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
        refine ⟨l2_1.push
          { lo := resL2B
            hi := resL2B + ((1 : Nat) <<< (fU0.toNat + (if isDw then 0 else ocgU0.toNat) + fatU0.toNat)) * 512
            isWrite := true, role := .resStage },
          fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
        · intro hEq; exact absurd hEq hTgtNe
        · intro r hr
          obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
            decodeNeConvResStage_some_extract (hDS.trans (congrArg Except.ok hr))
          rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
          rw [hfResB] at hfB'; cases hfB'
          have hHi := hD1 hDir1
          refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
          rw [hHi]; simp [resL2B]
      | false =>
        simp -zeta only [hDir, Bool.false_eq_true, ↓reduceIte] at hVer5
        obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
        obtain ⟨wResRow, hRRW, hVer5⟩ := ex_bind_mf hVer5
        obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
        obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
        have hfRR := myRequireDecodedWrite_ok hRRW
        have ⟨_, hVer5⟩ := ex_throw_ite hVer5
        have ⟨_, hVer5⟩ := ex_throw_ite hVer5
        have ⟨_, hVer5⟩ := ex_throw_ite hVer5
        have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hDir)
        refine ⟨l2_1.push
          { lo := resL2B
            hi := resL2B + thU.toNat * wResRow.value.toNat
            isWrite := true, role := .resStage },
          fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
        · intro hEq; exact absurd hEq hTgtNe
        · intro r hr
          obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩ :=
            decodeNeConvResStage_some_extract (hDS.trans (congrArg Except.ok hr))
          rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
          rw [hfResB] at hfB'; cases hfB'
          obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
          rw [hfRR] at hfR'; cases hfR'
          refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
          rw [hHi]; simp [resL2B]
  obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer6⟩ := hL2_2
  dsimp -zeta only [jpL2_2] at hVer6
  obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6 -- vCheckTaskL2Accesses
  -- Steps 8 & 9: skip NE op/bias/scale/kernel chunk loop (yielding `dAfter9`)
  obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6 -- vVerifyKernelStageMulti
  obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6 -- wNeOp
  obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6 -- biasInKernelBit
  obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6 -- unscaledBits
  obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6 -- perLaneScaleBit
  obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6 -- reluBit
  obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6 -- lutBit
  obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6 -- base20Bit
  have ⟨_, hVer6⟩ := ex_throw_ite hVer6 -- base20
  have ⟨_, hVer6⟩ := ex_throw_ite hVer6 -- relu && lut
  have ⟨_, hVer6⟩ := ex_throw_ite hVer6 -- !isFp16 && hasLut
  dsimp -zeta only at hVer6
  extract_lets -underBinder +onlyGivenNames jpOpSc at hVer6
  have hVer6a : jpOpSc () = Except.ok fp := by
    split at hVer6
    · have ⟨_, hVer6⟩ := ex_throw_ite hVer6
      exact (ex_throw_ite hVer6).2
    · exact (ex_throw_ite hVer6).2
  dsimp -zeta only [jpOpSc] at hVer6a
  extract_lets -underBinder +onlyGivenNames sbMode jpSb at hVer6a
  have hVer6b : jpSb () = Except.ok fp := by
    split at hVer6a
    · split at hVer6a
      · obtain ⟨_, _, hVer6a⟩ := ex_bind_mf hVer6a
        obtain ⟨⟨⟩, _, hVer6a⟩ := ex_bind_mf hVer6a
        exact (ex_throw_ite hVer6a).2
      · exact (ex_throw_ite hVer6a).2
    · split at hVer6a
      · obtain ⟨_, _, hVer6a⟩ := ex_bind_mf hVer6a
        obtain ⟨_, _, hVer6a⟩ := ex_bind_mf hVer6a
        obtain ⟨_, _, hVer6a⟩ := ex_bind_mf hVer6a
        have ⟨_, hVer6a⟩ := ex_throw_ite hVer6a
        dsimp -zeta only at hVer6a
        split at hVer6a
        · have ⟨_, hVer6a⟩ := ex_throw_ite hVer6a
          exact (ex_throw_ite hVer6a).2
        · exact hVer6a
      · obtain ⟨_, _, hVer6a⟩ := ex_bind_mf hVer6a
        obtain ⟨_, _, hVer6a⟩ := ex_bind_mf hVer6a
        obtain ⟨_, _, hVer6a⟩ := ex_bind_mf hVer6a
        have ⟨_, hVer6a⟩ := ex_throw_ite_prop hVer6a; dsimp -zeta only at hVer6a
        have ⟨_, hVer6a⟩ := ex_throw_ite hVer6a
        dsimp -zeta only at hVer6a
        split at hVer6a
        · have ⟨_, hVer6a⟩ := ex_throw_ite hVer6a
          exact (ex_throw_ite hVer6a).2
        · exact hVer6a
  dsimp -zeta only [jpSb] at hVer6b
  obtain ⟨_, _, hVer6b⟩ := ex_bind_mf hVer6b -- wNeScale
  obtain ⟨_, _, hVer6b⟩ := ex_bind_mf hVer6b -- neScaleVal
  obtain ⟨_, _, hVer6b⟩ := ex_bind_mf hVer6b -- neScalePexp
  extract_lets -underBinder +onlyGivenNames jpNs at hVer6b
  have hVer6c : jpNs () = Except.ok fp := by
    split at hVer6b
    · have ⟨_, hVer6b⟩ := ex_throw_ite hVer6b
      exact (ex_throw_ite hVer6b).2
    · split at hVer6b
      · have ⟨_, hVer6b⟩ := ex_throw_ite hVer6b
        exact (ex_throw_ite hVer6b).2
      · split at hVer6b
        · have ⟨_, hVer6b⟩ := ex_throw_ite_prop hVer6b
          dsimp -zeta only at hVer6b
          split at hVer6b
          · exact (ex_throw_ite hVer6b).2
          · exact (ex_throw_ite hVer6b).2
        · exact hVer6b
  dsimp -zeta only [jpNs] at hVer6c
  -- Step 9: kernel base + expectedSlotMap loop + 16-slot chunk loop
  obtain ⟨⟨_, kTgt, _, _⟩, _, hVer6c⟩ := ex_bind_mf hVer6c
  extract_lets -underBinder +onlyGivenNames jpKSec at hVer6c
  have hKSec : ∃ kSec, jpKSec kSec = Except.ok fp := by
    cases kTgt with
    | kernel ks =>
      dsimp -zeta only at hVer6c
      obtain ⟨_, hP, hVer6c⟩ := ex_bind_mf hVer6c; cases hP
      exact ⟨ks, hVer6c⟩
    | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer6c
  obtain ⟨kSec, hVer6c⟩ := hKSec
  dsimp -zeta only [jpKSec] at hVer6c
  have ⟨_, hVer6c⟩ := ex_throw_ite hVer6c -- reloc
  have ⟨_, hVer6c⟩ := ex_throw_ite hVer6c -- groups * rep
  obtain ⟨expectedSlotMap, _, hVer6c⟩ := ex_bind_mf hVer6c -- for g in [:groups]
  obtain ⟨⟨dAfter9, activeChunks⟩, _, hVer6c⟩ := ex_bind_mf hVer6c -- for s in [:16]
  have ⟨_, hVer6c⟩ := ex_throw_ite hVer6c -- activeChunks == 0
  -- Step 10: DMA accesses (`src1Dma`, `resDma`)
  dsimp -zeta only at hVer6c
  extract_lets -underBinder +onlyGivenNames jpD1 at hVer6c
  have hDram1 : ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
      (src.target ≠ .l2 →
        ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
          a.lo ≤ src.port.base ∧ src.port.base + src.port.extent wCin.value.toNat hinU.toNat winU.toNat ≤ a.hi) ∧
      jpD1 () d1 sy1 = Except.ok fp := by
    by_cases hMode : m1V = portModeL2
    · have hNone := hS1TgtL2 hMode; rw [hNone] at hVer6c
      exact ⟨dAfter9, sync0, fun hne => absurd (hS1L2Ex hMode).1 hne, hVer6c⟩
    · obtain ⟨slot, tgt, off, hSome, hResT, hB1, ⟨wR', wP', hfR', hfP', hLay1, hR1, hP1⟩, hTgtMatch⟩ := hS1TgtDma hMode
      rw [hSome] at hVer6c; dsimp -zeta only at hVer6c
      obtain ⟨⟨_, _⟩, _, hVer6c⟩ := ex_bind_mf hVer6c
      obtain ⟨_, _, hVer6c⟩ := ex_bind_mf hVer6c
      have ⟨_, hVer6c⟩ := ex_throw_ite hVer6c
      obtain ⟨⟨ext, _⟩, hExt, hVer6c⟩ := ex_bind_mf hVer6c
      cases tgt with
      | surface s =>
        have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hfR' hfP' hLay1 hR1 hP1 hsSrc
          hcin0 hhin0 (Nat.le_refl _) hHinLe hWinLe
        refine ⟨dAfter9.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := false, port := .src1Dma },
          _, ?_, hVer6c⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, ?_, ?_⟩
        · dsimp only; rw [hB1]; exact Nat.le_refl _
        · dsimp only; rw [hB1]; omega
      | scratch sc =>
        have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hfR' hfP' hLay1 hR1 hP1 hsSrc
          hcin0 hhin0 (Nat.le_refl _) hHinLe hWinLe
        refine ⟨dAfter9.push { resource := .scratch, lo := off, hi := off + ext, isWrite := false, port := .src1Dma },
          _, ?_, hVer6c⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, ?_, ?_⟩
        · dsimp only; rw [hB1]; exact Nat.le_refl _
        · dsimp only; rw [hB1]; omega
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨d1, _, hD1Cov, hVer7⟩ := hDram1
  dsimp -zeta only [jpD1] at hVer7
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer7
  have hDram2 : ∃ (d2 : Array VerifiedDramAccess),
      (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
      (dst.target ≠ .l2 →
        ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
          a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
          dst.port.base + dst.port.extent wCout.value.toNat houtU.toNat woutU.toNat ≤ a.hi) ∧
      jpD2 () d2 = Except.ok fp := by
    cases hRL2 : resIsL2 with
    | true =>
      have hNone := hResTgtL2 hRL2; rw [hNone] at hVer7
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hRL2)
      exact ⟨d1, fun _ hx => hx, fun hne => absurd (hResL2Ex hModeL2).1 hne, hVer7⟩
    | false =>
      obtain ⟨slot, tgt, off, hSome, hResT, hBR, ⟨wR', wP', hfR', hfP', hLayR, hRR, hPR⟩, hTgtMatch⟩ := hResTgtDma hRL2
      rw [hSome] at hVer7; dsimp -zeta only at hVer7
      obtain ⟨czTgt, _, hVer7⟩ := ex_bind_mf hVer7
      extract_lets -underBinder +onlyGivenNames jpCz at hVer7
      have hVer7cz : jpCz () = Except.ok fp := by
        cases czTgt <;> first | exact hVer7 | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer7
      dsimp -zeta only [jpCz] at hVer7cz
      obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7cz
      have ⟨_, hVer7⟩ := ex_throw_ite hVer7
      obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
      obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
      obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
      have ⟨_, hVer7⟩ := ex_throw_ite hVer7
      have ⟨_, hVer7⟩ := ex_throw_ite hVer7
      have ⟨_, hVer7⟩ := ex_throw_ite hVer7
      obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
      have ⟨_, hVer7⟩ := ex_throw_ite hVer7
      obtain ⟨⟨ext, cov⟩, hExt, hVer7⟩ := ex_bind_mf hVer7
      cases tgt with
      | surface s =>
        have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hfR' hfP' hLayR hRR hPR hsDst
          hcout0 hhout0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        refine ⟨d1.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov },
          fun _ hx => mem_toList_push_left hx, ?_, hVer7⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
        · dsimp only; rw [hBR]; exact Nat.le_refl _
        · dsimp only; rw [hBR]; omega
      | scratch sc =>
        have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hfR' hfP' hLayR hRR hPR hsDst
          hcout0 hhout0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        refine ⟨d1.push { resource := .scratch, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov },
          fun _ hx => mem_toList_push_left hx, ?_, hVer7⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
        · dsimp only; rw [hBR]; exact Nat.le_refl _
        · dsimp only; rw [hBR]; omega
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨d2, hD12, hD2Cov, hVer8⟩ := hDram2
  dsimp -zeta only [jpD2] at hVer8
  obtain ⟨⟨⟩, _, hVer8⟩ := ex_bind_mf hVer8 -- vVerifyOutputStageMulti
  have hFpEq : fp.l2Accesses = l2_2 ∧ fp.dramAccesses = d2 := by
    extract_lets -underBinder +onlyGivenNames jpBatch at hVer8
    have hVer8b : jpBatch () = Except.ok fp := by
      split at hVer8
      · exact (ex_throw_ite hVer8).2
      · exact hVer8
    dsimp -zeta only [jpBatch] at hVer8b
    extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer8b
    have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by split at hVer8b <;> exact ⟨_, hVer8b⟩
    obtain ⟨_, hVer8b⟩ := hAl1; dsimp -zeta only [jpAl1] at hVer8b
    extract_lets -underBinder +onlyGivenNames jpAl2 at hVer8b
    have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by split at hVer8b <;> exact ⟨_, hVer8b⟩
    obtain ⟨_, hVer8b⟩ := hAl2; dsimp -zeta only [jpAl2] at hVer8b
    extract_lets -underBinder +onlyGivenNames jpAl3 at hVer8b
    have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by
      split at hVer8b
      · exact ⟨_, hVer8b⟩
      · split at hVer8b <;> exact ⟨_, hVer8b⟩
    obtain ⟨_, hVer8b⟩ := hAl3; dsimp -zeta only [jpAl3] at hVer8b
    extract_lets -underBinder +onlyGivenNames jpAl4 at hVer8b
    have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by split at hVer8b <;> exact ⟨_, hVer8b⟩
    obtain ⟨_, hVer8b⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer8b
    extract_lets -underBinder +onlyGivenNames jpAl5 at hVer8b
    have hAl5 : ∃ a, jpAl5 () a = Except.ok fp := by split at hVer8b <;> exact ⟨_, hVer8b⟩
    obtain ⟨_, hVer8b⟩ := hAl5; dsimp -zeta only [jpAl5] at hVer8b
    extract_lets -underBinder +onlyGivenNames jpAl6 at hVer8b
    have hAl6 : ∃ a, jpAl6 () a = Except.ok fp := by split at hVer8b <;> exact ⟨_, hVer8b⟩
    obtain ⟨_, hVer8b⟩ := hAl6; dsimp -zeta only [jpAl6] at hVer8b
    obtain ⟨_, _, hVer8b⟩ := ex_bind_mf hVer8b -- for s in [:16]
    obtain ⟨⟨⟩, _, hPureFp⟩ := ex_bind_mf hVer8b -- vCheckAllowedRegs
    simp only [pure, Except.pure, Except.ok.injEq] at hPureFp
    subst hPureFp; exact ⟨rfl, rfl⟩
  rcases hFpEq with ⟨hFpL2, hFpD⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq; obtain ⟨a, ha, ht, hlo, hhi⟩ := hL2_1_res hEq
    exact ⟨a, hFpL2 ▸ hL2_12 _ ha, ht, Or.inl rfl, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hlo, hhi⟩ := hD1Cov hNe
    exact ⟨a, hFpD ▸ hD12 _ ha, hop, hres, Or.inl rfl, hlo, hhi⟩
  · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_1_stg r hr
    exact ⟨a, hFpL2 ▸ hL2_12 _ ha, ht, Or.inr hw, hlo, hhi⟩
  · intro hEq; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_2_res hEq
    exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD2Cov hNe
    exact ⟨a, hFpD ▸ ha, hop, hres, Or.inr hw, hlo, hhi⟩
  · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_2_stg r hr
    exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩

/-- Per-task verification predicate matching the `classifyTask` dispatch in
    `verifyHwxTasksWithFootprints`. -/
private def TaskVerifiedBy (n : Nat) (info : HwxInfo) (kBytes? : Option ByteArray)
    (task : DecodedTask) (fp : VerifiedTaskFootprint) : Prop :=
  ∃ hpNe hpPe,
    match classifyTask task with
    | .neConv => verifyConvTaskMulti n hpNe hpPe info task kBytes? = .ok fp
    | .neAct => verifyNeActTaskMulti n hpNe hpPe info task kBytes? = .ok fp
    | .neView => verifyNeViewTaskMulti n hpNe hpPe info task = .ok fp
    | .peOp => verifyPeTaskMulti n hpNe hpPe info task = .ok fp
    | _ => True

/-- Per-task footprint containment: any task statically decoded by `decodeTaskOp` and verified
    by `verifyHwxTasksWithFootprints` has every L2/DRAM access covered by its `VerifiedTaskFootprint`. -/
private theorem decodeTaskOp_footprint_sound
    {hwx : ByteArray} {info : HwxInfo} {kBytes? : Option ByteArray}
    {totalTasks t : Nat} {task : DecodedTask} {op : DecodedTaskOp} {fp : VerifiedTaskFootprint}
    (hDec : decodeTaskOp hwx info totalTasks t task = .ok op)
    (hVer : TaskVerifiedBy totalTasks info kBytes? task fp) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  unfold decodeTaskOp at hDec
  have ⟨_, hDec⟩ := ex_ite_err hDec
  rcases hVer with ⟨hpNe, hpPe, hVer⟩
  cases hc : classifyTask task with
  | peOp =>
    rw [hc] at hDec hVer
    exact verifyPeTaskMulti_footprint hVer hDec
  | neAct =>
    rw [hc] at hDec hVer
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    have ⟨_, hDec⟩ := ex_ite_err hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    have ⟨_, hDec⟩ := ex_ite_err hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    have ⟨_, hDec⟩ := ex_ite_err hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    have ⟨_, hDec⟩ := ex_ite_err hDec
    obtain ⟨relu, _, hDec⟩ := ex_bind_mf hDec
    obtain ⟨lut, _, hDec⟩ := ex_bind_mf hDec
    have ⟨_, hDec⟩ := ex_ite_err hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    have ⟨_, hDec⟩ := ex_ite_err hDec
    split at hDec
    · exact verifyNeActTaskMulti_footprint hVer hDec
    · split at hDec
      · exact verifyNeActTaskMulti_footprint hVer hDec
      · split at hDec
        · obtain ⟨pwl, _, hDec⟩ := ex_bind_mf hDec
          exact verifyNeActTaskMulti_footprint hVer hDec
        · simp [unsupported] at hDec
  | neView =>
    rw [hc] at hDec hVer
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    obtain ⟨_, _, hDec⟩ := ex_bind_mf hDec
    have ⟨_, hDec⟩ := ex_ite_err hDec
    obtain ⟨neCom, hNeCom, hDec⟩ := ex_bind_mf hDec
    obtain ⟨wNC, hfNC, rfl⟩ := reg_eq_find hNeCom
    obtain ⟨kindU, _, hDec⟩ := ex_bind_mf hDec
    obtain ⟨wideU, hWideU, hDec⟩ := ex_bind_mf hDec
    have ⟨hKW, hDec1⟩ := ex_ite_err hDec
    have hWide0 : wideU = 0 := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hKW; exact hKW.2
    subst hWide0
    have hNeComProp : ∀ wNC', task.writes.find? (fun w => w.byteAddr == regNeCommon) = some wNC' →
        ∃ fU, decodeFieldChecked neCommonLayout wNC'.value "F" = .ok fU ∧
          decodeFieldChecked neCommonLayout wNC'.value "wide3x3" = .ok 0 := by
      intro wNC' hf'
      rw [hfNC] at hf'; cases hf'
      have hValid : validateWordBits neCommonLayout wNC.value = .ok () := by
        unfold decodeFieldChecked at hWideU
        exact (ex_bind_mf hWideU).choose_spec.1
      have hFF : findBitField? neCommonLayout.fields.toList "F" =
          some { name := "F", lo := 19, width := 3 } := by decide
      refine ⟨decodeField wNC.value { name := "F", lo := 19, width := 3 }, ?_, hWideU⟩
      unfold decodeFieldChecked; rw [hValid]; simp [bind, Except.bind, hFF]
    obtain ⟨_, _, hDec1⟩ := ex_bind_mf hDec1
    obtain ⟨_, _, hDec1⟩ := ex_bind_mf hDec1
    have ⟨_, hDec1⟩ := ex_ite_err hDec1
    obtain ⟨_, _, hDec1⟩ := ex_bind_mf hDec1
    obtain ⟨_, _, hDec1⟩ := ex_bind_mf hDec1
    have ⟨_, hDec1⟩ := ex_ite_err hDec1
    obtain ⟨_, _, hDec1⟩ := ex_bind_mf hDec1
    obtain ⟨_, _, hDec1⟩ := ex_bind_mf hDec1
    have ⟨_, hDec1⟩ := ex_ite_err hDec1
    obtain ⟨_, _, hDec1⟩ := ex_bind_mf hDec1
    obtain ⟨_, _, hDec1⟩ := ex_bind_mf hDec1
    have ⟨_, hDec1⟩ := ex_ite_err hDec1
    split at hDec1
    · exact verifyNeViewTaskMulti_footprint hVer hDec1 (Or.inl rfl) hNeComProp
    · split at hDec1
      · exact verifyNeViewTaskMulti_footprint hVer hDec1 (Or.inl rfl) hNeComProp
      · split at hDec1
        · obtain ⟨_, _, hDec1⟩ := ex_bind_mf hDec1
          exact verifyNeViewTaskMulti_footprint hVer hDec1 (Or.inr rfl) hNeComProp
        · simp [unsupported] at hDec1
  | neConv =>
    rw [hc] at hDec hVer
    exact verifyConvTaskMulti_footprint hVer hDec
  | neMatmul | pePool | peReduce | nePool | neChannelReduce | unknown =>
    rw [hc] at hDec; simp [unsupported] at hDec

private abbrev VerifyLoopState :=
  Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Bool × Bool × Array VerifiedTaskFootprint

private def verifyLoopFps (s : VerifyLoopState) : Array VerifiedTaskFootprint :=
  s.2.2.2.2.2.2.2.2.2.2.2

private def verifyLoopStep (taskCount : Nat) (info : HwxInfo) (kBytes? : Option ByteArray)
    (task : DecodedTask) (s : VerifyLoopState) : Except String (ForInStep VerifyLoopState) :=
  let nConv := s.1
  let nAct := s.2.1
  let nView := s.2.2.1
  let nMatmul := s.2.2.2.1
  let nPe := s.2.2.2.2.1
  let nPePool := s.2.2.2.2.2.1
  let nPeReduce := s.2.2.2.2.2.2.1
  let nNePool := s.2.2.2.2.2.2.2.1
  let nNeChanRed := s.2.2.2.2.2.2.2.2.1
  let hasPriorNe := s.2.2.2.2.2.2.2.2.2.1
  let hasPriorPe := s.2.2.2.2.2.2.2.2.2.2.1
  let footprints := s.2.2.2.2.2.2.2.2.2.2.2
  match classifyTask task with
  | .neConv => do
    let fp ← verifyConvTaskMulti taskCount hasPriorNe hasPriorPe info task kBytes?
    pure (ForInStep.yield (nConv + 1, nAct, nView, nMatmul, nPe, nPePool, nPeReduce, nNePool, nNeChanRed, true, hasPriorPe, footprints.push fp))
  | .neAct => do
    let fp ← verifyNeActTaskMulti taskCount hasPriorNe hasPriorPe info task kBytes?
    pure (ForInStep.yield (nConv, nAct + 1, nView, nMatmul, nPe, nPePool, nPeReduce, nNePool, nNeChanRed, true, hasPriorPe, footprints.push fp))
  | .neView => do
    let fp ← verifyNeViewTaskMulti taskCount hasPriorNe hasPriorPe info task
    pure (ForInStep.yield (nConv, nAct, nView + 1, nMatmul, nPe, nPePool, nPeReduce, nNePool, nNeChanRed, true, hasPriorPe, footprints.push fp))
  | .neMatmul => do
    let fp ← verifyNeMatmulTaskMulti taskCount hasPriorNe hasPriorPe info task
    pure (ForInStep.yield (nConv, nAct, nView, nMatmul + 1, nPe, nPePool, nPeReduce, nNePool, nNeChanRed, true, hasPriorPe, footprints.push fp))
  | .peOp => do
    let fp ← verifyPeTaskMulti taskCount hasPriorNe hasPriorPe info task
    pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe + 1, nPePool, nPeReduce, nNePool, nNeChanRed, hasPriorNe, true, footprints.push fp))
  | .pePool => do
    let fp ← verifyPePoolTaskMulti taskCount hasPriorNe hasPriorPe info task
    pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe, nPePool + 1, nPeReduce, nNePool, nNeChanRed, hasPriorNe, true, footprints.push fp))
  | .peReduce => do
    let fp ← verifyPeReduceTaskMulti taskCount hasPriorNe hasPriorPe info task
    pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe, nPePool, nPeReduce + 1, nNePool, nNeChanRed, hasPriorNe, true, footprints.push fp))
  | .nePool => do
    let fp ← verifyNePoolTaskMulti taskCount hasPriorNe hasPriorPe info task
    pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe, nPePool, nPeReduce, nNePool + 1, nNeChanRed, true, hasPriorPe, footprints.push fp))
  | .neChannelReduce => do
    let fp ← verifyNeChannelReduceTaskMulti taskCount hasPriorNe hasPriorPe info task
    pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe, nPePool, nPeReduce, nNePool, nNeChanRed + 1, true, hasPriorPe, footprints.push fp))
  | .unknown =>
    if true = true then do
      throw s!"task {task.taskIndex}: unrecognized task kind (missing conv, NE activation, view, matmul, pooling/reduction, and PE configuration registers)"
      pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe, nPePool, nPeReduce, nNePool, nNeChanRed, hasPriorNe, hasPriorPe, footprints))
    else
      pure (ForInStep.yield (nConv, nAct, nView, nMatmul, nPe, nPePool, nPeReduce, nNePool, nNeChanRed, hasPriorNe, hasPriorPe, footprints))

private theorem verifyLoopStep_ok {n : Nat} {info : HwxInfo} {kBytes? : Option ByteArray}
    {task : DecodedTask} {s : VerifyLoopState} {step : ForInStep VerifyLoopState}
    (h : verifyLoopStep n info kBytes? task s = .ok step) :
    ∃ s' fp, step = .yield s' ∧
      verifyLoopFps s' = (verifyLoopFps s).push fp ∧
      TaskVerifiedBy n info kBytes? task fp := by
  unfold verifyLoopStep at h
  cases hc : classifyTask task with
  | neConv =>
    rw [hc] at h; obtain ⟨fp, hV, hP⟩ := ex_bind_mf h; cases hP
    exact ⟨_, fp, rfl, rfl, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, by rw [hc]; exact hV⟩
  | neAct =>
    rw [hc] at h; obtain ⟨fp, hV, hP⟩ := ex_bind_mf h; cases hP
    exact ⟨_, fp, rfl, rfl, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, by rw [hc]; exact hV⟩
  | neView =>
    rw [hc] at h; obtain ⟨fp, hV, hP⟩ := ex_bind_mf h; cases hP
    exact ⟨_, fp, rfl, rfl, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, by rw [hc]; exact hV⟩
  | peOp =>
    rw [hc] at h; obtain ⟨fp, hV, hP⟩ := ex_bind_mf h; cases hP
    exact ⟨_, fp, rfl, rfl, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, by rw [hc]; exact hV⟩
  | neMatmul | pePool | peReduce | nePool | neChannelReduce =>
    rw [hc] at h; obtain ⟨fp, _, hP⟩ := ex_bind_mf h; cases hP
    exact ⟨_, fp, rfl, rfl, s.2.2.2.2.2.2.2.2.2.1, s.2.2.2.2.2.2.2.2.2.2.1, by rw [hc]; trivial⟩
  | unknown =>
    rw [hc] at h; simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

private theorem forIn_verifyLoop_inv {n : Nat} {info : HwxInfo} {kBytes? : Option ByteArray} :
    ∀ (l : List DecodedTask) (s0 s1 : VerifyLoopState),
      forIn l s0 (verifyLoopStep n info kBytes?) = .ok s1 →
      ∃ hSz : (verifyLoopFps s1).size = (verifyLoopFps s0).size + l.length,
        (∀ i (hi : i < (verifyLoopFps s0).size),
          (verifyLoopFps s1)[i]'(by omega) = (verifyLoopFps s0)[i]) ∧
        (∀ j (hj : j < l.length),
          TaskVerifiedBy n info kBytes? l[j] ((verifyLoopFps s1)[(verifyLoopFps s0).size + j]'(by omega)))
  | [], s0, s1, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨by simp, fun _ _ => rfl, fun _ hj => by cases hj⟩
  | t :: rest, s0, s1, h => by
    simp only [List.forIn_cons] at h
    obtain ⟨step, hStep, hRest⟩ := ex_bind_mf h
    obtain ⟨s', fp, rfl, hPush, hTask⟩ := verifyLoopStep_ok hStep
    dsimp only at hRest
    obtain ⟨hSz, hOld, hNew⟩ := forIn_verifyLoop_inv rest s' s1 hRest
    have hPushSz : (verifyLoopFps s').size = (verifyLoopFps s0).size + 1 := by
      rw [hPush, Array.size_push]
    refine ⟨by simp [hSz, hPushSz]; omega, ?_, ?_⟩
    · intro i hi
      have h1 := hOld i (by omega)
      rw [h1]
      simp only [hPush, Array.getElem_push_lt hi]
    · intro j hj
      cases j with
      | zero =>
        have h1 := hOld (verifyLoopFps s0).size (by omega)
        simp only [Nat.add_zero, List.getElem_cons_zero]
        rw [h1]
        simp only [hPush, Array.getElem_push_eq]
        exact hTask
      | succ j' =>
        have h2 := hNew j' (by simpa using hj)
        simp only [List.getElem_cons_succ]
        have hIdx : (verifyLoopFps s').size + j' = (verifyLoopFps s0).size + (j' + 1) := by omega
        simpa [hIdx] using h2

/-- Full extraction from `verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)`:
    recovers the decoded task stream, kernel section bytes, `fps.size = tasks.size`,
    `ExtProducersValid fps`, `verifyProgramHazards fps = .ok ()`, and per-task verification. -/
private theorem verifyHwxTasksWithFootprints_full
    {hwx : ByteArray} {info : HwxInfo} {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    (hOk : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)) :
    ∃ (text : ByteArray) (tasks : Array DecodedTask) (kBytes? : Option ByteArray) (hSz : fps.size = tasks.size),
      readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text ∧
      decodeTaskStream info.target text = .ok tasks ∧
      ExtProducersValid fps ∧
      verifyProgramHazards fps = .ok () ∧
      ∀ i (hi : i < tasks.size), TaskVerifiedBy tasks.size info kBytes? tasks[i] (fps[i]'(hSz ▸ hi)) := by
  obtain ⟨_, hExt, hHaz⟩ := verifyHwxTasksWithFootprints_props hwx info summary fps hOk
  unfold verifyHwxTasksWithFootprints at hOk
  obtain ⟨text, hText, hOk⟩ := ex_bind_mf hOk
  obtain ⟨tasks, hTasks, hOk⟩ := ex_bind_mf hOk
  extract_lets -underBinder +onlyGivenNames jpMax at hOk
  have ⟨_, hOk⟩ := ex_throw_ite_prop hOk
  dsimp -zeta only [jpMax] at hOk
  extract_lets -underBinder +onlyGivenNames jpK at hOk
  have hKEx : ∃ kBytes?, jpK kBytes? = Except.ok (summary, fps) := by
    cases hk : info.kernelSection with
    | none =>
      rw [hk] at hOk
      obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
      exact ⟨none, hOk⟩
    | some kSec =>
      rw [hk] at hOk
      obtain ⟨kbOpt, hKb, hOk⟩ := ex_bind_mf hOk
      exact ⟨kbOpt, hOk⟩
  obtain ⟨kBytes?, hOk⟩ := hKEx
  dsimp -zeta only [jpK] at hOk
  obtain ⟨stLoop, hLoop, hAfter⟩ := ex_bind_mf hOk
  have hLoopList : forIn tasks.toList
      (0, 0, 0, 0, 0, 0, 0, 0, 0, false, false, Array.mkEmpty tasks.size)
      (verifyLoopStep tasks.size info kBytes?) = .ok stLoop := by
    rw [← Array.forIn_toList] at hLoop
    exact hLoop
  obtain ⟨hLoopSz, _, hLoopEach⟩ := forIn_verifyLoop_inv tasks.toList _ stLoop hLoopList
  have hFpEq : fps = verifyLoopFps stLoop := by
    have ⟨_, hAfter⟩ := ex_throw_ite hAfter
    have ⟨_, hAfter⟩ := ex_throw_ite hAfter
    dsimp -zeta only at hAfter
    extract_lets -underBinder +onlyGivenNames jpHaz at hAfter
    have hAfter2 : jpHaz () = Except.ok (summary, fps) := by
      split at hAfter
      · obtain ⟨⟨⟩, _, hAfter⟩ := ex_bind_mf hAfter; exact hAfter
      · exact hAfter
    dsimp -zeta only [jpHaz] at hAfter2
    obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hAfter2
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
    exact hPure.2.symm
  have hSz : fps.size = tasks.size := by
    rw [hFpEq, hLoopSz]; simp [verifyLoopFps]
  refine ⟨text, tasks, kBytes?, hSz, hText, hTasks, hExt, hHaz, ?_⟩
  intro i hi
  have hTask := hLoopEach i (by simpa using hi)
  have h0 : (verifyLoopFps (0, 0, 0, 0, 0, 0, 0, 0, 0, false, false, Array.mkEmpty tasks.size)).size = 0 := by
    simp [verifyLoopFps]
  simp only [h0, Nat.zero_add, Array.getElem_toList] at hTask
  simpa [hFpEq] using hTask

-- ============================================================================
-- 6. Top-Level Concrete Concurrent Machine Refinement Theorems
-- ============================================================================

/-- Machine ↔ Verify Concrete Concurrent Refinement:
    For every HWX binary passing `verifyHwxTasksWithFootprints hwx info true` and
    `Machine.runProgram hwx info inputs = .ok outSurfs`, EVERY complete concurrent
    hardware trace `ConcTrace fps initConcState tr stEnd` evaluates under the concrete
    fp16 4-micro-op machine semantics `runProgramConcurrent` to the exact same `.ok outSurfs`. -/
theorem runProgramConcurrent_eq_runProgram : S_machine_footprint_concurrent := by
  intro hwx info summary fps inputs outSurfs hVer hRun tr stEnd hTr hDone
  obtain ⟨text, tasks, kBytes?, hFpsSz, hText, hTasks, hExt, hHaz, hPerTask⟩ :=
    verifyHwxTasksWithFootprints_full hVer
  obtain ⟨text', tasks', ops, hOpsSz, hText', hTasks', hDecOps, hEachOp, hSeqRun⟩ :=
    evalMicroTrace_seqTrace_eq_runProgram hRun
  rw [hText] at hText'; cases hText'
  rw [hTasks] at hTasks'; cases hTasks'
  have hOpsFpsSz : ops.size = fps.size := by omega
  have hFR : FootprintRespecting fps (machineMicroStep ops) :=
    machineMicroStep_footprintRespecting hOpsFpsSz
      (fun i hi => (hEachOp i (by omega)).2)
      (fun i hi =>
        decodeTaskOp_footprint_sound
          (hDec := (hEachOp i (by omega)).1)
          (hVer := by
            have hT := hPerTask i (by omega)
            exact hT))
  have hEvalEq :=
    (concurrent_trace_serializable fps (Or.inr hHaz) hExt tr stEnd hTr hDone).2
      (machineMicroStep ops) hFR
  -- Unfold `runProgramConcurrent` on both `tr` and `seqTrace tasks.size`
  unfold runProgramConcurrent at hSeqRun ⊢
  rw [hText] at hSeqRun ⊢
  dsimp only [bind, Except.bind] at hSeqRun ⊢
  rw [hTasks] at hSeqRun ⊢
  dsimp only [bind, Except.bind] at hSeqRun ⊢
  split at hSeqRun
  · cases hSeqRun
  · rename_i h1; simp only [h1, ↓reduceIte]
    split at hSeqRun
    · cases hSeqRun
    · rename_i h2; simp only [h2]
      split at hSeqRun
      · cases hSeqRun
      · rename_i h3; simp only [h3]
        split at hSeqRun
        · cases hSeqRun
        · rename_i h4; simp only [h4]
          split at hSeqRun
          · cases hSeqRun
          · rename_i h5; simp only [h5]
            rw [hDecOps] at hSeqRun ⊢
            dsimp only [bind, Except.bind] at hSeqRun ⊢
            rw [hEvalEq, hFpsSz]
            exact hSeqRun

/-- Unbroken end-to-end CoreIR → HWX Concrete Concurrent Machine Soundness:
    directly connects `evalGraphOutputs coreFp16Sem g0 env = some [yCore]` to
    `runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx]` over every complete
    concurrent hardware trace permitted by `verifyHwxTasksWithFootprints`. -/
theorem e2e_core_to_hwx_machine_concurrent_sound : S_e2e_core_to_hwx_machine_concurrent := by
  intro g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 g2 hCore hLower hComp hTot
  have ⟨hFunc, summary, fps, hFp, hSz, _, _, _⟩ :=
    e2e_core_to_hwx_concurrent_sound g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 hCore hLower hComp hTot
  refine ⟨summary, fps, hFp, hSz, ?_⟩
  intro env yCore hEval
  obtain ⟨inSurfs, yHwx, hIn, hRun, hMatch⟩ := hFunc env yCore hEval
  refine ⟨inSurfs, yHwx, hIn, ?_, hMatch⟩
  intro tr stEnd hTr hDone
  exact runProgramConcurrent_eq_runProgram cm.hwx cm.info summary fps inSurfs #[yHwx] hFp hRun tr stEnd hTr hDone

/-- Unfolded monomorphic form of `e2e_core_to_hwx_machine_concurrent_sound`
    (registered in `Test/Audit.lean`). -/
theorem s_e2e_core_to_hwx_machine_concurrent_unfolded :
    ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g0 →
      let g2 := fuseSiluCore (viewSimplify (dce g0) fuel)
      (hCore : CoreDagGraph g2) →
      lowerCoreToAne g2 opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
      cm.verifySummary.total = aneProg.graph.nodes.size →
      ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
          evalGraphOutputs coreFp16Sem g0 env = some [yCore] →
          ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
            coreInputSurfaces g2 hCore env = some inSurfs ∧
            (∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd →
              allDone fps.size stEnd →
              runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx]) ∧
            ∃ (hsh : yCore.shape = [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w]),
              ∀ (ch : Fin (coreDagOutDims g2 hCore).c)
                (r : Fin (coreDagOutDims g2 hCore).h)
                (col : Fin (coreDagOutDims g2 hCore).w),
                elem (coreDagOutDims g2 hCore) yHwx ch r col =
                  some (yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
                    hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩) :=
  e2e_core_to_hwx_machine_concurrent_sound

end Vane.Proofs.V2
