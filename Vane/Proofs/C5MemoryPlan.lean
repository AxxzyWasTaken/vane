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
# Sub-Milestone C5b — Section 2: Whole-Pass `planMemory` Soundness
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

private theorem le_topOf_local {ps : List PlacedBuf} {p : PlacedBuf} (h : p ∈ ps) :
    p.hi ≤ topOf ps := by
  induction ps with
  | nil => cases h
  | cons q rest ih =>
    simp only [topOf]
    rcases List.mem_cons.mp h with rfl | hrest
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hrest) (Nat.le_max_right _ _)

private theorem foldl_min_preserves_wp {P : Nat → Prop} (xs : List Nat) (init : Nat)
    (hinit : P init) (hxs : ∀ x ∈ xs, P x) : P (xs.foldl min init) := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons hd tl ih =>
    simp only [List.foldl_cons]
    apply ih
    · by_cases hle : init ≤ hd
      · rwa [Nat.min_eq_left hle]
      · rw [Nat.min_eq_right (Nat.le_of_not_le hle)]
        exact hxs hd List.mem_cons_self
    · intro x hx; exact hxs x (List.mem_cons_of_mem _ hx)

private theorem clearFor_topOf_local (conf : List PlacedBuf) (bytes : Nat) :
    clearFor conf bytes (topOf conf) = true := by
  unfold clearFor
  rw [List.all_eq_true]
  intro p hp
  simp only [decide_eq_true_eq]
  left
  exact le_topOf_local hp

private theorem pickFirstFit_clear_local (conf : List PlacedBuf) (bytes : Nat) :
    clearFor conf bytes (pickFirstFit conf bytes) = true := by
  unfold pickFirstFit
  apply foldl_min_preserves_wp (P := fun off => clearFor conf bytes off = true)
  · exact clearFor_topOf_local conf bytes
  · intro x hx
    rw [List.mem_filter] at hx
    exact hx.2

private theorem apart_symm_local {a b : Range} (h : Apart a b) : Apart b a :=
  h.symm

private theorem meets_symm_local {a1 a2 b1 b2 : Nat} (h : meets a1 a2 b1 b2) : meets b1 b2 a1 a2 :=
  ⟨h.2, h.1⟩

private theorem placeOne_apart_local (firstFit : Bool) (acc : List PlacedBuf) (b : LiveBuf) :
    ∀ p ∈ acc, (placeOne firstFit acc b).conflicts p →
      Apart (placeOne firstFit acc b).toRange p.toRange := by
  intro p hp hconf
  unfold placeOne at hconf ⊢
  dsimp only [PlacedBuf.conflicts] at hconf
  have hpConf : p ∈ acc.filter (fun q => decide (meets b.first b.last q.first q.last)) := by
    rw [List.mem_filter]
    exact ⟨hp, by simpa using hconf⟩
  cases firstFit
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply apart_symm_local; left; exact le_topOf_local hpConf
  · simp only [↓reduceIte]
    have hcl := pickFirstFit_clear_local (acc.filter (fun q => decide (meets b.first b.last q.first q.last))) b.bytes
    unfold clearFor at hcl
    rw [List.all_eq_true] at hcl
    have hpAp := hcl p hpConf
    simp only [decide_eq_true_eq] at hpAp
    exact apart_symm_local hpAp

private theorem placeAll_disjoint_local (firstFit : Bool) (bs : List LiveBuf) (acc : List PlacedBuf)
    (hacc : Disjoint acc) : Disjoint (placeAll firstFit bs acc) := by
  induction bs generalizing acc with
  | nil => exact hacc
  | cons b rest ih =>
    unfold placeAll
    exact ih _ (List.Pairwise.cons (placeOne_apart_local firstFit acc b) hacc)

private theorem allocate_disjoint_local (firstFit : Bool) (bs : List LiveBuf) :
    Disjoint (allocate firstFit bs) := by
  unfold allocate Disjoint
  rw [List.pairwise_reverse]
  exact (placeAll_disjoint_local firstFit _ [] List.Pairwise.nil).imp
    (fun {a b} hab hba => apart_symm_local (hab (meets_symm_local hba)))

private theorem liveAt_pairwise_local (ps : List PlacedBuf) (t : Nat) (hd : Disjoint ps) :
    (liveAt ps t).Pairwise Apart := by
  unfold liveAt
  rw [List.pairwise_map]
  have hfilt : (ps.filter (fun p => decide (p.live t))).Pairwise
      (fun a b => a.live t ∧ b.live t ∧ (a.conflicts b → Apart a.toRange b.toRange)) := by
    induction ps with
    | nil => exact List.Pairwise.nil
    | cons p rest ih =>
      have ⟨hp, hrest⟩ := List.pairwise_cons.mp hd
      simp only [List.filter_cons]
      split
      · rename_i hlive
        have hpl : p.live t := by simpa using hlive
        apply List.Pairwise.cons
        · intro q hq
          rw [List.mem_filter] at hq
          exact ⟨hpl, by simpa using hq.2, hp q hq.1⟩
        · exact ih hrest
      · exact ih hrest
  exact hfilt.imp fun {a b} h =>
    h.2.2 ⟨Nat.le_trans h.1.1 h.2.1.2, Nat.le_trans h.2.1.1 h.1.2⟩

private theorem bytesOf_partition_local (p : Range → Bool) (rs : List Range) :
    bytesOf rs = bytesOf (rs.filter p) + bytesOf (rs.filter (fun x => !p x)) := by
  induction rs with
  | nil => simp [bytesOf]
  | cons r rest ih =>
    simp only [bytesOf, List.filter_cons]
    cases h : p r <;> simp only [Bool.not_false, Bool.not_true, bytesOf, ↓reduceIte, Bool.false_eq_true] <;> omega

private theorem filter_length_le_local {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p x <;> simp <;> omega

private theorem sum_le_of_packed_in_local (n lo hi : Nat) (rs : List Range)
    (hlen : rs.length ≤ n) (hpw : rs.Pairwise Apart)
    (hlo : ∀ r ∈ rs, lo ≤ r.base) (hhi : ∀ r ∈ rs, r.hi ≤ hi) :
    bytesOf rs ≤ hi - lo := by
  induction n generalizing lo hi rs with
  | zero =>
    cases rs with
    | nil => simp [bytesOf]
    | cons _ _ => simp at hlen
  | succ m ih =>
    cases rs with
    | nil => simp [bytesOf]
    | cons r rest =>
      have ⟨hrAll, hrestPw⟩ := List.pairwise_cons.mp hpw
      have hrLo : lo ≤ r.base := hlo r List.mem_cons_self
      have hrHi : r.hi ≤ hi := hhi r List.mem_cons_self
      have hrestLen : rest.length ≤ m := by simp at hlen; omega
      let p : Range → Bool := fun x => decide (x.hi ≤ r.base)
      let left := rest.filter p
      let right := rest.filter (fun x => !p x)
      have hpart := bytesOf_partition_local p rest
      have hleftLen : left.length ≤ m := Nat.le_trans (filter_length_le_local p rest) hrestLen
      have hrightLen : right.length ≤ m := Nat.le_trans (filter_length_le_local _ rest) hrestLen
      have hleftPw : left.Pairwise Apart := hrestPw.filter p
      have hrightPw : right.Pairwise Apart := hrestPw.filter (fun x => !p x)
      have hleftLo : ∀ x ∈ left, lo ≤ x.base := fun x hx =>
        hlo x (List.mem_cons_of_mem _ (List.mem_filter.mp hx).1)
      have hleftHi : ∀ x ∈ left, x.hi ≤ r.base := fun x hx => by
        have hpx := (List.mem_filter.mp hx).2; simpa [p] using hpx
      have hrightLo : ∀ x ∈ right, r.hi ≤ x.base := fun x hx => by
        have ⟨hmem, hnpx⟩ := List.mem_filter.mp hx
        have hnot : ¬ (x.hi ≤ r.base) := fun hle => by
          have : p x = true := by simp [p, hle]
          simp [this] at hnpx
        cases hrAll x hmem with
        | inl hle => exact hle
        | inr hle => exact absurd hle hnot
      have hrightHi : ∀ x ∈ right, x.hi ≤ hi := fun x hx =>
        hhi x (List.mem_cons_of_mem _ (List.mem_filter.mp hx).1)
      have hSumLeft := ih lo r.base left hleftLen hleftPw hleftLo hleftHi
      have hSumRight := ih r.hi hi right hrightLen hrightPw hrightLo hrightHi
      dsimp only [left, right] at hSumLeft hSumRight
      simp only [bytesOf, Range.hi] at hrHi hSumRight ⊢
      rw [hpart]; omega

private theorem sum_le_of_packed_local (cap : Nat) (rs : List Range) (hp : Packed cap rs) :
    bytesOf rs ≤ cap := by
  have h := sum_le_of_packed_in_local rs.length 0 cap rs (Nat.le_refl _) hp.1
    (fun _ _ => Nat.zero_le _) hp.2
  omega


-- ============================================================================
-- Section 2: Whole-Pass `planMemory` Soundness (Real MemoryPlan)
-- ============================================================================

/-- Complete whole-pass buffer donation safety invariant linked directly to `mp.inputSurfaces`,
    `mp.outputSurfaces`, `mp.outputs`, `mp.buffers`, and `mp.tasks`. -/
structure ValidDonations (mp : MachineProgram) : Prop where
  noMultiOut : mp.donations.size > 0 → mp.outputs.size ≤ 1
  distinctIndices : ∀ (i j : Nat) (hi : i < mp.donations.size) (hj : j < mp.donations.size), i ≠ j →
    mp.donations[i].inputSurfIdx ≠ mp.donations[j].inputSurfIdx ∧
    mp.donations[i].outputSurfIdx ≠ mp.donations[j].outputSurfIdx
  eachValid : ∀ d ∈ mp.donations.toList,
    ∃ (hin : d.inputSurfIdx < mp.inputSurfaces.size)
      (hout : d.outputSurfIdx < mp.outputs.size)
      (hOutSurf : 0 < mp.outputSurfaces.size),
      let inS := mp.inputSurfaces[d.inputSurfIdx]
      let outSl := mp.outputs[d.outputSurfIdx]
      let hwxOut := mp.outputSurfaces[0]
      inS.channels.toNat = outSl.shape.c ∧
      inS.height.toNat = outSl.shape.h ∧
      inS.width.toNat = outSl.shape.w ∧
      inS.n.toNat = outSl.shape.n ∧
      inS.batchStride.toNat * inS.n.toNat = hwxOut.batchStride.toNat * hwxOut.n.toNat ∧
      d.lastReadTask < d.firstWriteTask ∧
      d.firstWriteTask < mp.tasks.size ∧
      (∃ slot sh win, mp.buffers[d.inputBuf]? = some (.surface d.inputSurfIdx .input slot sh win)) ∧
      (∃ slot sh win, mp.buffers[d.outputBuf]? = some (.surface mp.inputSurfaces.size .output slot sh win))

/-- Complete whole-pass soundness invariant established directly for every `mp` returned by
    `Vane.Backend.MemoryPlan.planMemory prog = .ok mp`. -/
structure MemoryPlanSound (mp : MachineProgram) : Prop where
  -- 1. L2 buffer pairwise disjointness, 2 MiB capacity, 64B alignment, and per-task live sum
  l2Disjoint : Disjoint mp.witness.l2Placed
  l2PeakBounded : mp.l2PeakBytes ≤ l2CapacityBytes ∧ topOf mp.witness.l2Placed ≤ l2CapacityBytes
  l2Aligned64 : ∀ p ∈ mp.witness.l2Placed, p.base % 64 = 0 ∧ p.hi % 64 = 0
  l2LivePacked : ∀ t, Packed l2CapacityBytes (liveAt mp.witness.l2Placed t) ∧
    bytesOf (liveAt mp.witness.l2Placed t) ≤ l2CapacityBytes
  -- 2. BAR 3 scratch pairwise disjointness, bounds, 64B alignment, and per-task live sum
  scratchDisjoint : Disjoint mp.witness.scratchPlaced
  scratchAlignedBounded : mp.scratchBytes % 64 = 0 ∧
    ∀ p ∈ mp.witness.scratchPlaced, p.base % 64 = 0 ∧ p.hi % 64 = 0 ∧ p.hi ≤ mp.scratchBytes
  scratchLivePacked : ∀ t, Packed mp.scratchBytes (liveAt mp.witness.scratchPlaced t) ∧
    bytesOf (liveAt mp.witness.scratchPlaced t) ≤ mp.scratchBytes
  -- 3. Subview containment within parent buffer bounds & 64B alignment via `resolveBufferStorage`
  subviewsContained : ∀ (bid : BufferId) (_ : bid < mp.buffers.size) (res : ResolvedStorage),
    resolveBufferStorage mp.buffers bid = .ok res →
    (match res with
     | .surface _ _ _ bOff _ rootSh => bOff % 64 = 0 ∧ bOff + storageByteSpan mp.buffers[bid] ≤ rootSh.span
     | .l2 base bytes => base % 64 = 0 ∧ bytes % 64 = 0 ∧ storageByteSpan mp.buffers[bid] ≤ bytes
     | .dramScratch off bytes =>
       off % 64 = 0 ∧ bytes % 64 = 0 ∧
       ∃ rootOff, rootOff ≤ off ∧ off + storageByteSpan mp.buffers[bid] ≤ rootOff + bytes)
  -- 4. Temp L2 staging non-overlap with live L2 buffers, pairwise disjointness, 64B alignment, ≤ 2 MiB
  tempStagingSafe : ∀ (ti : Nat) (hti : ti < mp.tasks.size),
    Packed l2CapacityBytes (mp.tasks[ti].tempL2 ++ liveAt mp.witness.l2Placed ti) ∧
    (∀ tr ∈ mp.tasks[ti].tempL2, tr.base % 64 = 0 ∧ tr.hi % 64 = 0)
  -- 5. Packed multi-output slot bounds, pairwise disjointness, and 64B alignment
  packedOutputsSafe :
    mp.outputSurfaces.size = 1 ∧
    mp.outputs.size > 0 ∧
    (∀ (k : Nat) (hk : k < mp.outputs.size),
      let sl := mp.outputs[k]
      sl.byteSize > 0 ∧ sl.byteOffset % 64 = 0 ∧ sl.byteSize % 64 = 0 ∧
      sl.rowStride % 64 = 0 ∧ sl.planeStride % 64 = 0 ∧ sl.batchStride % 64 = 0 ∧
      sl.byteOffset + sl.byteSize ≤ mp.outputSurfaces[0]!.batchStride.toNat * mp.outputSurfaces[0]!.n.toNat) ∧
    (∀ (a b : Nat) (ha : a < mp.outputs.size) (hb : b < mp.outputs.size), a < b →
      mp.outputs[a].byteOffset + mp.outputs[a].byteSize ≤ mp.outputs[b].byteOffset)
  -- 6. Buffer donation safety linked to `mp.buffers` and `mp.tasks`
  donationsValid : ValidDonations mp

private theorem memPlanAllLt_iff (p : Nat → Bool) (n : Nat) :
    memPlanAllLt p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [memPlanAllLt]
  | succ m ih =>
    simp only [memPlanAllLt, Bool.and_eq_true, ih]
    constructor
    · intro ⟨h1, h2⟩ i hi
      by_cases hEq : i = m
      · subst hEq; exact h2
      · exact h1 i (by omega)
    · intro hAll; exact ⟨fun i hi => hAll i (by omega), hAll m (Nat.lt_succ_self _)⟩

private theorem bufferByteSpan_eq_storageByteSpan (b : BufferStorage) :
    bufferByteSpan b = storageByteSpan b := by
  cases b <;> rfl

private theorem alignUp_dvd_64_wp (n : Nat) : alignUp n 64 % 64 = 0 := by
  unfold alignUp
  have h64 : ((64 : Nat) == 0) = false := rfl
  rw [h64]; simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h; simpa using h
  · have hlt : n % 64 < 64 := Nat.mod_lt n (by omega)
    have hdiv : 64 * (n / 64) + n % 64 = n := Nat.div_add_mod n 64
    have hmul : (n / 64 + 1) * 64 = 64 * (n / 64) + 64 := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    have h1 : n + (64 - n % 64) = (n / 64 + 1) * 64 := by omega
    rw [h1, Nat.mul_mod_left]

private theorem solveL2SpillLoop_sound
    (pinnedL2 firstTaskOf lastTaskOf : Array Nat) (bufShapeOf : Array Shape4D)
    (tryPlanAll : List PlacedBuf → Except (Nat × String) (Array MachineTilePlan × Nat)) :
    ∀ fuel curAutoL2 dramIds lastErr liveBufs placedL2 plans peakL2 finalDramIds,
      solveL2SpillLoop pinnedL2 firstTaskOf lastTaskOf bufShapeOf tryPlanAll
        fuel curAutoL2 dramIds lastErr = .ok (liveBufs, placedL2, plans, peakL2, finalDramIds) →
      placedL2 = allocateL2Buffers liveBufs ∧
      (∀ b ∈ liveBufs, b.bytes % 64 = 0) := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ h
    simp [solveL2SpillLoop] at h
  | succ f ih =>
    intro curAutoL2 dramIds lastErr liveBufs placedL2 plans peakL2 finalDramIds h
    unfold solveL2SpillLoop at h
    dsimp only at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, _, _, _⟩
      refine ⟨rfl, ?_⟩
      intro b hb
      rw [List.mem_map] at hb
      obtain ⟨rep, _, rfl⟩ := hb
      exact l2ResidentBytes4D_dvd_64 _
    · split at h
      · split at h <;> cases h
      · exact ih _ _ _ _ _ _ _ _ h

private theorem rangeListPairwiseApart_sound (rs : List Range)
    (h : rangeListPairwiseApart rs = true) : rs.Pairwise Apart := by
  induction rs with
  | nil => exact List.Pairwise.nil
  | cons r rest ih =>
    unfold rangeListPairwiseApart at h
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    exact List.Pairwise.cons h.1 (ih h.2)

private theorem checkBuffersWellFormed_sound (buffers : Array BufferStorage)
    (hOk : checkBuffersWellFormed buffers = true) :
    (∀ b ∈ buffers.toList, match b with
      | .subview _ off _ _ => off % 64 = 0
      | .dramScratch off bytes _ => off % 64 = 0 ∧ bytes % 64 = 0
      | .l2 base bytes _ => base % 64 = 0 ∧ bytes % 64 = 0
      | .surface _ _ _ _ _ => True) ∧
    (∀ b ∈ buffers.toList, match b with
      | .subview parent subOff sh _ =>
        ∃ p, buffers[parent]? = some p ∧ subOff + sh.span ≤ storageByteSpan p
      | _ => True) := by
  have hAll := (memPlanAllLt_iff _ _).mp hOk
  have hAt : ∀ (i : Nat) (hi : i < buffers.size),
      (match buffers[i] with
        | .subview _ off _ _ => off % 64 = 0
        | .dramScratch off bytes _ => off % 64 = 0 ∧ bytes % 64 = 0
        | .l2 base bytes _ => base % 64 = 0 ∧ bytes % 64 = 0
        | .surface _ _ _ _ _ => True) ∧
      (match buffers[i] with
        | .subview parent subOff sh _ =>
          ∃ p, buffers[parent]? = some p ∧ subOff + sh.span ≤ storageByteSpan p
        | _ => True) := by
    intro i hi
    have hI := hAll i hi
    rw [Array.getElem?_eq_getElem hi] at hI
    cases hb : buffers[i] with
    | surface _ _ _ _ _ => exact ⟨trivial, trivial⟩
    | l2 base bytes sh =>
      rw [hb] at hI
      simp only [Bool.and_eq_true, beq_iff_eq] at hI
      exact ⟨⟨hI.1, hI.2⟩, trivial⟩
    | dramScratch off bytes sh =>
      rw [hb] at hI
      simp only [Bool.and_eq_true, beq_iff_eq] at hI
      exact ⟨⟨hI.1, hI.2⟩, trivial⟩
    | subview parent subOff sh sw =>
      rw [hb] at hI
      dsimp only at hI
      cases hp : buffers[parent]? with
      | none => simp [hp] at hI
      | some p =>
        rw [hp] at hI
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hI
        exact ⟨hI.1.2, ⟨p, hp, bufferByteSpan_eq_storageByteSpan p ▸ hI.2⟩⟩
  constructor
  · intro b hb
    rw [List.mem_iff_getElem] at hb
    obtain ⟨i, hi, rfl⟩ := hb
    exact (hAt i (by simpa using hi)).1
  · intro b hb
    rw [List.mem_iff_getElem] at hb
    obtain ⟨i, hi, rfl⟩ := hb
    exact (hAt i (by simpa using hi)).2

private theorem checkTempL2NonOverlap_sound (placedL2 : List PlacedBuf) (tasks : Array MachineTask)
    (hL2Disj : Disjoint placedL2) (hL2Cap : topOf placedL2 ≤ l2CapacityBytes)
    (hOk : checkTempL2NonOverlap placedL2 tasks = true) :
    ∀ (ti : Nat) (hti : ti < tasks.size),
      Packed l2CapacityBytes (tasks[ti].tempL2 ++ liveAt placedL2 ti) ∧
      (∀ tr ∈ tasks[ti].tempL2, tr.base % 64 = 0 ∧ tr.hi % 64 = 0) := by
  have hAll := (memPlanAllLt_iff _ _).mp hOk
  intro ti hti
  have hTi := hAll ti hti
  rw [Array.getElem?_eq_getElem hti] at hTi
  dsimp only at hTi
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hTi
  have hLivePack : Packed l2CapacityBytes (liveAt placedL2 ti) := by
    refine ⟨liveAt_pairwise_local placedL2 ti hL2Disj, ?_⟩
    intro r hr
    unfold liveAt at hr
    rw [List.mem_map] at hr
    obtain ⟨p, hp, rfl⟩ := hr
    rw [List.mem_filter] at hp
    exact Nat.le_trans (le_topOf_local hp.1) hL2Cap
  refine ⟨⟨?_, ?_⟩, fun tr htr => let h := hTi.1 tr htr; ⟨h.1.1.1, h.1.1.2⟩⟩
  · rw [List.pairwise_append]
    exact ⟨rangeListPairwiseApart_sound _ hTi.2, hLivePack.1,
           fun tr htr r hr => apart_symm_local ((hTi.1 tr htr).2 r hr)⟩
  · intro r hr
    rcases List.mem_append.mp hr with h1 | h2
    · exact (hTi.1 r h1).1.2
    · exact hLivePack.2 r h2

private theorem computeDonationTaskBoundsInputs_lt
    (buffers : Array BufferStorage) (inputs : Array BufferId) (inIdx ti bound : Nat)
    (hti : ti < bound) :
    ∀ rem j lr lr', rem = inputs.size - j →
      (∀ x, lr = some x → x < bound) →
      computeDonationTaskBoundsInputs buffers inputs inIdx ti j lr = .ok lr' →
      ∀ x, lr' = some x → x < bound := by
  intro rem
  induction rem with
  | zero =>
    intro j lr lr' hrem hPre hOk x hx
    unfold computeDonationTaskBoundsInputs at hOk
    have hnot : ¬ j < inputs.size := by omega
    simp only [hnot, ↓reduceDIte, Except.ok.injEq] at hOk
    subst hOk; exact hPre x hx
  | succ r ih =>
    intro j lr lr' hrem hPre hOk x hx
    have hlt : j < inputs.size := by omega
    unfold computeDonationTaskBoundsInputs at hOk
    simp only [hlt, ↓reduceDIte, bind, Except.bind, pure, Except.pure] at hOk
    cases hRes : resolveBufferStorage buffers inputs[j] with
    | error e => rw [hRes] at hOk; cases hOk
    | ok st =>
      rw [hRes] at hOk
      cases st with
      | surface sIdx dir _ _ _ _ =>
        cases dir with
        | input =>
          dsimp only at hOk
          split at hOk
          · apply ih (j + 1) _ lr' (by omega) _ hOk x hx
            intro y hy; simp only [Option.some.injEq] at hy
            cases lr with
            | none => dsimp only at hy; subst hy; exact hti
            | some prev => dsimp only at hy; subst hy; have := hPre prev rfl; omega
          · exact ih (j + 1) lr lr' (by omega) hPre hOk x hx
        | output =>
          dsimp only at hOk
          exact ih (j + 1) lr lr' (by omega) hPre hOk x hx
      | _ =>
        dsimp only at hOk
        exact ih (j + 1) lr lr' (by omega) hPre hOk x hx

private theorem computeDonationTaskBoundsAux_lt
    (buffers : Array BufferStorage) (machineTasks : Array MachineTask)
    (taskOutSurfIdx : Array (Option Nat)) (inIdx outIdx : Nat) :
    ∀ rem ti lr0 fw0 lr fw, rem = machineTasks.size - ti →
      (∀ x, lr0 = some x → x < machineTasks.size) →
      (∀ y, fw0 = some y → y < machineTasks.size) →
      computeDonationTaskBoundsAux buffers machineTasks taskOutSurfIdx inIdx outIdx ti lr0 fw0 = .ok (lr, fw) →
      (∀ x, lr = some x → x < machineTasks.size) ∧ (∀ y, fw = some y → y < machineTasks.size) := by
  intro rem
  induction rem with
  | zero =>
    intro ti lr0 fw0 lr fw hrem hLr0 hFw0 hOk
    unfold computeDonationTaskBoundsAux at hOk
    have hnot : ¬ ti < machineTasks.size := by omega
    simp only [hnot, ↓reduceDIte, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl⟩
    exact ⟨hLr0, hFw0⟩
  | succ r ih =>
    intro ti lr0 fw0 lr fw hrem hLr0 hFw0 hOk
    have hlt : ti < machineTasks.size := by omega
    unfold computeDonationTaskBoundsAux at hOk
    simp only [hlt, ↓reduceDIte, bind, Except.bind] at hOk
    cases hIn : computeDonationTaskBoundsInputs buffers machineTasks[ti].inputs inIdx ti 0 lr0 with
    | error e => rw [hIn] at hOk; cases hOk
    | ok lr1 =>
      rw [hIn] at hOk
      dsimp only at hOk
      have hLr1 : ∀ x, lr1 = some x → x < machineTasks.size :=
        computeDonationTaskBoundsInputs_lt buffers machineTasks[ti].inputs inIdx ti machineTasks.size hlt
          machineTasks[ti].inputs.size 0 lr0 lr1 (by omega) hLr0 hIn
      have hFw1 : ∀ y, (if taskOutSurfIdx[ti]! == some outIdx then
          some (match fw0 with | some prev => min prev ti | none => ti) else fw0) = some y → y < machineTasks.size := by
        split
        · intro y hy; simp only [Option.some.injEq] at hy
          cases fw0 with
          | none => dsimp only at hy; subst hy; exact hlt
          | some prev => dsimp only at hy; subst hy; have := hFw0 prev rfl; omega
        · exact hFw0
      exact ih (ti + 1) lr1 _ lr fw (by omega) hLr1 hFw1 hOk

private theorem computeDonationTaskBounds_lt_size
    (buffers : Array BufferStorage) (machineTasks : Array MachineTask)
    (taskOutSurfIdx : Array (Option Nat)) (inIdx outIdx lr fw : Nat)
    (hOk : computeDonationTaskBounds buffers machineTasks taskOutSurfIdx inIdx outIdx = .ok (lr, fw)) :
    lr < machineTasks.size ∧ fw < machineTasks.size := by
  unfold computeDonationTaskBounds at hOk
  dsimp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hOk
  cases hAux : computeDonationTaskBoundsAux buffers machineTasks taskOutSurfIdx inIdx outIdx 0 none none with
  | error e => rw [hAux] at hOk; cases hOk
  | ok p =>
    rcases p with ⟨lr?, fw?⟩
    rw [hAux] at hOk
    dsimp only at hOk
    cases lr? with
    | none => cases hOk
    | some lrv =>
      cases fw? with
      | none => cases hOk
      | some fwv =>
        simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
        rcases hOk with ⟨rfl, rfl⟩
        have hB := computeDonationTaskBoundsAux_lt buffers machineTasks taskOutSurfIdx inIdx outIdx
          machineTasks.size 0 none none (some lrv) (some fwv) (by omega)
          (fun _ h => by cases h) (fun _ h => by cases h) hAux
        exact ⟨hB.1 lrv rfl, hB.2 fwv rfl⟩

private theorem validateDonationsAux_bufs_and_tasks
    (inputSurfs : Array SurfaceSpec) (outSlots : Array OutputSlot) (hwxOutSpanBytes : Nat)
    (inSurfBufIds : Array BufferId) (outSurfBufId : BufferId)
    (buffers : Array BufferStorage) (machineTasks : Array MachineTask)
    (taskOutSurfIdx : Array (Option Nat)) :
    ∀ raw seenIn seenOut acc ds,
      (∀ d ∈ acc.toList,
        d.firstWriteTask < machineTasks.size ∧
        d.inputBuf = inSurfBufIds[d.inputSurfIdx]! ∧
        d.outputBuf = outSurfBufId) →
      validateDonationsAux inputSurfs outSlots hwxOutSpanBytes inSurfBufIds outSurfBufId
        buffers machineTasks taskOutSurfIdx seenIn seenOut acc raw = .ok ds →
      ∀ d ∈ ds.toList,
        d.firstWriteTask < machineTasks.size ∧
        d.inputBuf = inSurfBufIds[d.inputSurfIdx]! ∧
        d.outputBuf = outSurfBufId := by
  intro raw
  induction raw with
  | nil =>
    intro _ _ acc ds hAcc hOk
    unfold validateDonationsAux at hOk
    simp only [Except.ok.injEq] at hOk; subst hOk; exact hAcc
  | cons pair rest ih =>
    rcases pair with ⟨inIdx, outIdx⟩
    intro seenIn seenOut acc ds hAcc hOk
    unfold validateDonationsAux at hOk
    dsimp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    split at hOk; · cases hOk
    cases hB : computeDonationTaskBounds buffers machineTasks taskOutSurfIdx inIdx outIdx with
    | error e => rw [hB] at hOk; cases hOk
    | ok lrFw =>
      rcases lrFw with ⟨lr, fw⟩
      rw [hB] at hOk; dsimp only at hOk
      split at hOk; · cases hOk
      have hFwLt := (computeDonationTaskBounds_lt_size buffers machineTasks taskOutSurfIdx inIdx outIdx lr fw hB).2
      apply ih (inIdx :: seenIn) (outIdx :: seenOut) _ ds _ hOk
      intro d hd
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hd
      rcases hd with hOld | rfl
      · exact hAcc d hOld
      · exact ⟨hFwLt, rfl, rfl⟩

private theorem checkDonationSurfaceBufs_sound
    (inputSurfs : Array SurfaceSpec) (inSurfBufIds : Array BufferId)
    (outSurfBufId : BufferId) (buffers : Array BufferStorage)
    (hOk : checkDonationSurfaceBufs inputSurfs inSurfBufIds outSurfBufId buffers = true) :
    inSurfBufIds.size = inputSurfs.size ∧
    (∀ ii, ii < inputSurfs.size →
      ∃ slot sh win, buffers[inSurfBufIds[ii]!]? = some (.surface ii .input slot sh win)) ∧
    (∃ slot sh win, buffers[outSurfBufId]? = some (.surface inputSurfs.size .output slot sh win)) := by
  unfold checkDonationSurfaceBufs at hOk
  simp only [Bool.and_eq_true, beq_iff_eq] at hOk
  have hSz : inSurfBufIds.size = inputSurfs.size := hOk.1.1
  have hInAll := (memPlanAllLt_iff _ _).mp hOk.1.2
  refine ⟨hSz, ?_, ?_⟩
  · intro ii hii
    have hI := hInAll ii hii
    rw [Array.getElem?_eq_getElem (hSz ▸ hii)] at hI
    dsimp only at hI
    rw [getElem!_pos inSurfBufIds ii (hSz ▸ hii)]
    cases hb : buffers[inSurfBufIds[ii]'(hSz ▸ hii)]? with
    | none => simp [hb] at hI
    | some b =>
      rw [hb] at hI
      cases b with
      | surface sIdx dir slot sh win =>
        cases dir with
        | input =>
          simp only [beq_iff_eq] at hI; subst hI
          exact ⟨slot, sh, win, rfl⟩
        | output => simp at hI
      | _ => simp at hI
  · cases hb : buffers[outSurfBufId]? with
    | none => simp [hb] at hOk
    | some b =>
      rw [hb] at hOk
      cases b with
      | surface sIdx dir slot sh win =>
        cases dir with
        | output =>
          have hEq : sIdx = inputSurfs.size := by simpa using hOk.2
          subst hEq
          exact ⟨slot, sh, win, rfl⟩
        | input => simp at hOk
      | _ => simp at hOk

/-- **Deliverable 2 Main Theorem (directly on the REAL `Vane.Backend.MemoryPlan.planMemory`)**:
    Whenever `planMemory prog = .ok mp`, the resulting `MachineProgram` satisfies ALL 6 whole-pass
    memory invariants in `MemoryPlanSound mp`:
    1. L2 buffer pairwise disjointness (`Disjoint mp.witness.l2Placed`), `l2PeakBytes ≤ 2 MiB`,
       64B alignment, and per-task live-L2 `Packed` + sum `≤ 2 MiB`.
    2. BAR 3 scratch buffer pairwise disjointness (`Disjoint mp.witness.scratchPlaced`),
       bounds `p.hi ≤ mp.scratchBytes`, 64B alignment, and per-task live-scratch `Packed` + sum.
    3. Subview containment within parent buffer bounds & 64B alignment via `resolveBufferStorage`.
    4. Temp L2 staging non-overlap with live L2 buffers, pairwise disjointness, 64B alignment, `≤ 2 MiB`.
    5. Packed multi-output slot bounds, pairwise disjointness, and 64B alignment (`packOutputSlots`).
    6. Buffer donation safety (`ValidDonations mp`) linked directly to `mp.buffers` and `mp.tasks`. -/
theorem planMemory_sound (prog : AneProgram) (mp : MachineProgram)
    (hOk : planMemory prog = .ok mp) :
    MemoryPlanSound mp := by
  unfold planMemory at hOk
  dsimp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hOk
  -- 1. Unpack `planMemoryFront`
  cases hFront : planMemoryFront prog with
  | error e => rw [hFront] at hOk; cases hOk
  | ok front =>
    rw [hFront] at hOk; dsimp only at hOk
    -- 2. `packOutputSlots` soundness
    have hPackSound := packOutputSlots_sound front.outLogicalShapes prog.outputNames
    cases hPack : packOutputSlots front.outLogicalShapes prog.outputNames with
    | mk outSlots packOffset =>
      rw [hPack] at hOk hPackSound; dsimp only at hOk hPackSound
      -- Skip the `for oi in [:outSlots.size]` check (it only returns `PUnit`)
      split at hOk
      · cases hOk
      · -- 3. `computeHwxOutShape`
        cases hHwxSh : computeHwxOutShape outSlots packOffset with
        | error e => rw [hHwxSh] at hOk; cases hOk
        | ok hwxPair =>
          rcases hwxPair with ⟨hwxOutShape, isHomog⟩
          rw [hHwxSh] at hOk; dsimp only at hOk
          -- 4. `planMemoryPrepareTasks`
          cases hPrep : planMemoryPrepareTasks prog front outSlots isHomog with
          | error e => rw [hPrep] at hOk; cases hOk
          | ok prep =>
            rw [hPrep] at hOk; dsimp only at hOk
            -- 5. `solveL2SpillLoop`
            cases hSpill : solveL2SpillLoop prep.pinnedL2 prep.firstTaskOf prep.lastTaskOf prep.bufShapeOf
                (tryPlanAllTasks prog.graph.target front prep) (prep.autoL2.size + 1)
                prep.autoL2 prep.dramIds "memory planning failed" with
            | error e => rw [hSpill] at hOk; cases hOk
            | ok spillRes =>
              rcases spillRes with ⟨l2LiveBufs, placedL2, taskPlans, peakL2, finalDramIds⟩
              rw [hSpill] at hOk; dsimp only at hOk
              obtain ⟨hL2Eq, hL2Live64⟩ := solveL2SpillLoop_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ hSpill
              -- 6. `allocateScratchBuffers`
              let dramLiveBufs : List LiveBuf := finalDramIds.toList.map fun rep => {
                id := rep
                bytes := alignUp (max (dramScratchBytes4D prep.bufShapeOf[rep]!) prep.bufMinDramOf[rep]!) dmaLineBytes
                first := prep.firstTaskOf[rep]!
                last := prep.lastTaskOf[rep]!
                priority := prep.lastTaskOf[rep]! - prep.firstTaskOf[rep]!
              }
              have hDramLive64 : ∀ b ∈ dramLiveBufs, b.bytes % 64 = 0 := by
                intro b hb
                rw [List.mem_map] at hb
                obtain ⟨rep, _, rfl⟩ := hb
                exact alignUp_dvd_64_wp _
              have hScrAlign := allocateScratchBuffers_aligned_and_bounded dramLiveBufs hDramLive64
              have hScrDisj : Disjoint (allocateScratchBuffers dramLiveBufs).1 := allocate_disjoint_local true dramLiveBufs
              cases hScr : allocateScratchBuffers dramLiveBufs with
              | mk placedScratch scratchBytes =>
                rw [hScr] at hOk hScrAlign hScrDisj; dsimp only at hOk hScrAlign hScrDisj
                -- 7. `planMemoryBuildBuffersAndTasks`
                cases hBuild : planMemoryBuildBuffersAndTasks prog front prep placedL2 placedScratch taskPlans outSlots hwxOutShape with
                | error e => rw [hBuild] at hOk; cases hOk
                | ok built =>
                  rcases built with ⟨inputSurfs, hwxOutSurf, inSurfBufIds, outSurfBufId, buffers, machineTasks⟩
                  rw [hBuild] at hOk; dsimp only at hOk
                  -- 8. `planMemoryFinalize`
                  unfold planMemoryFinalize at hOk
                  dsimp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hOk
                  split at hOk; · cases hOk
                  rename_i hSlotsFitNot
                  have hSlotsFit : checkPackedOutSlotsFit outSlots (hwxOutSurf.batchStride.toNat * hwxOutSurf.n.toNat) = true := by
                    cases h : checkPackedOutSlotsFit outSlots (hwxOutSurf.batchStride.toNat * hwxOutSurf.n.toNat) <;> simp_all
                  split at hOk; · cases hOk
                  rename_i hBufsWfNot
                  have hBufsWf : checkBuffersWellFormed buffers = true := by
                    cases h : checkBuffersWellFormed buffers <;> simp_all
                  split at hOk; · cases hOk
                  rename_i hTempNot
                  have hTempOk : checkTempL2NonOverlap placedL2 machineTasks = true := by
                    cases h : checkTempL2NonOverlap placedL2 machineTasks <;> simp_all
                  split at hOk; · cases hOk
                  rename_i hDonBufNot
                  have hDonBufOk : checkDonationSurfaceBufs inputSurfs inSurfBufIds outSurfBufId buffers = true := by
                    cases h : checkDonationSurfaceBufs inputSurfs inSurfBufIds outSurfBufId buffers <;> simp_all
                  cases hDon : validateDonations prog.donations inputSurfs outSlots
                      (hwxOutSurf.batchStride.toNat * hwxOutSurf.n.toNat)
                      inSurfBufIds outSurfBufId buffers machineTasks prep.taskOutSurfIdx with
                  | error e => rw [hDon] at hOk; cases hOk
                  | ok donations =>
                    rw [hDon] at hOk; dsimp only at hOk
                    split at hOk; · cases hOk
                    rename_i hWitNot
                    let wit : MemoryPlanWitness := {
                      l2Placed := placedL2, scratchPlaced := placedScratch,
                      l2Peak := peakL2, l2Capacity := l2CapacityBytes
                    }
                    have hWitOk : wit.l2WithinCapacity = true := by
                      cases h : wit.l2WithinCapacity <;> simp_all [wit]
                    simp only [Except.ok.injEq] at hOk
                    subst hOk
                    -- Assemble all 6 conjuncts of `MemoryPlanSound`!
                    have hL2Disj : Disjoint placedL2 := by
                      rw [hL2Eq]; unfold allocateL2Buffers; exact allocate_disjoint_local true l2LiveBufs
                    have hL2Align : ∀ p ∈ placedL2, p.base % 64 = 0 ∧ p.hi % 64 = 0 := by
                      rw [hL2Eq]; exact allocateL2Buffers_aligned_64 l2LiveBufs hL2Live64
                    have hWitSound := witness_l2WithinCapacity_sound _ hWitOk
                    have hL2LivePacked : ∀ t, Packed l2CapacityBytes (liveAt placedL2 t) ∧
                        bytesOf (liveAt placedL2 t) ≤ l2CapacityBytes := by
                      intro t
                      have hP : Packed l2CapacityBytes (liveAt placedL2 t) :=
                        ⟨liveAt_pairwise_local placedL2 t hL2Disj, hWitSound.2.2 t⟩
                      exact ⟨hP, sum_le_of_packed_local l2CapacityBytes _ hP⟩
                    have hScrLivePacked : ∀ t, Packed scratchBytes (liveAt placedScratch t) ∧
                        bytesOf (liveAt placedScratch t) ≤ scratchBytes := by
                      intro t
                      have hP : Packed scratchBytes (liveAt placedScratch t) := by
                        refine ⟨liveAt_pairwise_local placedScratch t hScrDisj, ?_⟩
                        intro r hr
                        unfold liveAt at hr; rw [List.mem_map] at hr
                        obtain ⟨p, hp, rfl⟩ := hr; rw [List.mem_filter] at hp
                        exact (hScrAlign.2 p hp.1).2.2
                      exact ⟨hP, sum_le_of_packed_local scratchBytes _ hP⟩
                    obtain ⟨hBufAlign, hBufSub⟩ := checkBuffersWellFormed_sound buffers hBufsWf
                    have hSubviews : ∀ (bid : BufferId) (hBid : bid < buffers.size) (res : ResolvedStorage),
                        resolveBufferStorage buffers bid = .ok res →
                        match res with
                        | .surface _ _ _ bOff _ rootSh => bOff % 64 = 0 ∧ bOff + storageByteSpan buffers[bid] ≤ rootSh.span
                        | .l2 base bytes => base % 64 = 0 ∧ bytes % 64 = 0 ∧ storageByteSpan buffers[bid] ≤ bytes
                        | .dramScratch off bytes =>
                          off % 64 = 0 ∧ bytes % 64 = 0 ∧
                          ∃ rootOff, rootOff ≤ off ∧ off + storageByteSpan buffers[bid] ≤ rootOff + bytes := by
                      intro bid hBid res hRes
                      have hA := resolveBufferStorageAux_aligned_64 buffers hBufAlign (buffers.size + 1) bid 0 {} res rfl hRes
                      have hC := resolveBufferStorage_within_parent buffers hBufSub bid hBid res hRes
                      cases res with
                      | surface _ _ _ _ _ _ => exact ⟨hA, hC⟩
                      | l2 _ _ => exact ⟨hA.1, hA.2, hC⟩
                      | dramScratch _ _ => exact ⟨hA.1, hA.2, hC⟩
                    have hTemp := checkTempL2NonOverlap_sound placedL2 machineTasks hL2Disj hWitSound.2.1 hTempOk
                    -- Packed outputs
                    unfold checkPackedOutSlotsFit at hSlotsFit
                    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hSlotsFit
                    have hOutNonEmpty : outSlots.size > 0 := by
                      cases outSlots with
                      | mk l => cases l with
                        | nil => simp at hSlotsFit
                        | cons _ _ => simp
                    have hOutFitAll := (memPlanAllLt_iff _ _).mp hSlotsFit.2
                    -- Donations
                    have hDonSound := validateDonations_sound prog.donations inputSurfs outSlots
                      (hwxOutSurf.batchStride.toNat * hwxOutSurf.n.toNat)
                      inSurfBufIds outSurfBufId buffers machineTasks prep.taskOutSurfIdx donations hDon
                    have hDonBT : ∀ d ∈ donations.toList,
                        d.firstWriteTask < machineTasks.size ∧
                        d.inputBuf = inSurfBufIds[d.inputSurfIdx]! ∧
                        d.outputBuf = outSurfBufId := by
                      unfold validateDonations at hDon
                      dsimp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hDon
                      split at hDon
                      · cases hDon
                      · exact validateDonationsAux_bufs_and_tasks inputSurfs outSlots _ inSurfBufIds outSurfBufId
                          buffers machineTasks prep.taskOutSurfIdx prog.donations.toList [] [] #[] donations
                          (fun _ h => by simp at h) hDon
                    obtain ⟨_, hInBufs, hOutBuf⟩ := checkDonationSurfaceBufs_sound inputSurfs inSurfBufIds outSurfBufId buffers hDonBufOk
                    refine {
                      l2Disjoint := hL2Disj
                      l2PeakBounded := ⟨hWitSound.1, hWitSound.2.1⟩
                      l2Aligned64 := hL2Align
                      l2LivePacked := hL2LivePacked
                      scratchDisjoint := hScrDisj
                      scratchAlignedBounded := hScrAlign
                      scratchLivePacked := hScrLivePacked
                      subviewsContained := hSubviews
                      tempStagingSafe := hTemp
                      packedOutputsSafe := ⟨rfl, hOutNonEmpty, ?_, hPackSound.2.2.2⟩
                      donationsValid := {
                        noMultiOut := hDonSound.2.1
                        distinctIndices := hDonSound.2.2.1
                        eachValid := ?_
                      }
                    }
                    · intro k hk
                      have hPk := hPackSound.2.2.1 k hk
                      have hFk := hOutFitAll k hk
                      rw [Array.getElem?_eq_getElem hk] at hFk
                      dsimp only at hFk
                      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hFk
                      exact ⟨hFk.1.1, hPk.1, hPk.2.1, hPk.2.2.1, hPk.2.2.2.1, hPk.2.2.2.2.1, hFk.2⟩
                    · intro d hd
                      obtain ⟨hin, hout, hC, hH, hW, hN, hSpan, hOrd⟩ := hDonSound.2.2.2 d hd
                      obtain ⟨hFwLt, hInBufEq, hOutBufEq⟩ := hDonBT d hd
                      refine ⟨hin, hout, by simp, hC, hH, hW, hN, hSpan, hOrd, hFwLt, ?_, ?_⟩
                      · rw [hInBufEq]; exact hInBufs d.inputSurfIdx hin
                      · rw [hOutBufEq]; exact hOutBuf


end Vane.Proofs.C5WholePass
