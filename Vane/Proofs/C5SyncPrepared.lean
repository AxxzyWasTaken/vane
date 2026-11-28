import Vane.Proofs.C5SyncTermination

/-!
# Sub-Milestone C5b — Compiler-prepared tasks always satisfy `SyncPreWellFormed`

`buildPreparedEmitTasks` ends with `assignKernProducers`, which sets every extended-header kernel
producer to the latest earlier task with a conflicting DRAM access. Hence every prepared task array the
compiler hands to synchronization is `SyncPreWellFormed`, the guarded entry point
`computeSynchronizationChecked` never rejects compiler output, and the schedule used by `syncAndEmit`
always satisfies `syncStateConverged`.
-/

namespace Vane.Proofs.C5WholePass

open Vane.Verify
open Vane.Machine
open Vane.Backend.SyncAndEmit

theorem anyLtB_iff (p : Nat → Bool) (n : Nat) : anyLtB p n = true ↔ ∃ i, i < n ∧ p i = true := by
  induction n with
  | zero => simp [anyLtB]
  | succ n ih =>
    simp only [anyLtB, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨i, hi, h⟩
      by_cases hin : i = n
      · subst hin; exact Or.inr h
      · exact Or.inl ⟨i, by omega, h⟩

/-- `latestKernProducerAux` returns the greatest conflicting index below `n`. -/
theorem latestKernProducerAux_spec (pre : Array PreparedEmitTask) (i : Nat) :
    ∀ n p, latestKernProducerAux pre i n = some p →
      p < n ∧ ∀ k, k < n → kernConflict pre k i = true → k ≤ p := by
  intro n
  induction n with
  | zero => intro p h; cases h
  | succ n ih =>
    intro p h
    unfold latestKernProducerAux at h
    by_cases hc : kernConflict pre n i = true
    · simp only [hc, ↓reduceIte] at h
      cases h
      exact ⟨by omega, fun k hk _ => by omega⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨hlt, hmax⟩ := ih p h
      refine ⟨by omega, fun k hk hck => ?_⟩
      by_cases hkn : k = n
      · subst hkn; exact absurd hck hc
      · exact hmax k (by omega) hck

theorem latestKernProducer_spec (pre : Array PreparedEmitTask) (i p : Nat)
    (h : latestKernProducer pre i = some p) :
    p < i ∧ ∀ k, k < i → kernConflict pre k i = true → k ≤ p :=
  latestKernProducerAux_spec pre i i p h

/-- A conflicting DRAM pair against a kernel-port read makes `kernConflict` true. -/
theorem kernConflict_of_pair (pre : Array PreparedEmitTask) (k i ia ib : Nat)
    (hia : ia < pre[k]!.dramAccesses.size) (hib : ib < pre[i]!.dramAccesses.size)
    (hRes : pre[k]!.dramAccesses[ia]!.resource = pre[i]!.dramAccesses[ib]!.resource)
    (hW : pre[k]!.dramAccesses[ia]!.isWrite = true ∨ pre[i]!.dramAccesses[ib]!.isWrite = true)
    (hOv : vIntervalsOverlap pre[k]!.dramAccesses[ia]!.lo pre[k]!.dramAccesses[ia]!.hi
      pre[i]!.dramAccesses[ib]!.lo pre[i]!.dramAccesses[ib]!.hi = true)
    (hPort : pre[i]!.dramAccesses[ib]!.port = .kernel) :
    kernConflict pre k i = true := by
  unfold kernConflict
  refine (anyLtB_iff _ _).mpr ⟨ia, hia, (anyLtB_iff _ _).mpr ⟨ib, hib, ?_⟩⟩
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨hRes, hW⟩, hOv⟩, hPort⟩

/-- **The kernel-producer post-pass establishes `SyncPreWellFormed`.** -/
theorem assignKernProducers_wf (pre out : Array PreparedEmitTask) (h : assignKernProducers pre = .ok out) :
    SyncPreWellFormed out := by
  unfold assignKernProducers at h
  split at h
  · cases h
  · cases h
    have hsz : (Array.ofFn (n := pre.size) fun i =>
        if pre[i.val]!.extProducerTask?.isSome then
          { pre[i.val]! with extProducerTask? := latestKernProducer pre i.val }
        else pre[i.val]!).size = pre.size := Array.size_ofFn
    have hAt : ∀ j, j < pre.size →
        (Array.ofFn (n := pre.size) fun i =>
          if pre[i.val]!.extProducerTask?.isSome then
            { pre[i.val]! with extProducerTask? := latestKernProducer pre i.val }
          else pre[i.val]!)[j]! =
        if pre[j]!.extProducerTask?.isSome then
          { pre[j]! with extProducerTask? := latestKernProducer pre j }
        else pre[j]! := by
      intro j hj
      rw [getElem!_pos _ j (by rw [hsz]; exact hj), Array.getElem_ofFn]
    have hDram : ∀ j, j < pre.size →
        (Array.ofFn (n := pre.size) fun i =>
          if pre[i.val]!.extProducerTask?.isSome then
            { pre[i.val]! with extProducerTask? := latestKernProducer pre i.val }
          else pre[i.val]!)[j]!.dramAccesses = pre[j]!.dramAccesses := by
      intro j hj; rw [hAt j hj]; split <;> rfl
    intro i hi k hk ia hia ib hib
    dsimp only
    intro hRes hW hOv hPort p hp
    rw [hsz] at hi
    have hkS : k < pre.size := by omega
    rw [hDram k hkS] at hia hRes hW hOv
    rw [hDram i hi] at hib hRes hW hOv hPort
    have hExt := hp
    rw [hAt i hi] at hExt
    split at hExt
    · have hspec := latestKernProducer_spec pre i p hExt
      refine ⟨hspec.2 k hk (kernConflict_of_pair pre k i ia ib hia hib hRes hW hOv hPort), ?_⟩
      rw [hsz]; omega
    · rename_i hNone
      simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hNone
      rw [hNone] at hExt; cases hExt

/-- **Every task array the compiler prepares for synchronization is `SyncPreWellFormed`.** -/
theorem buildPreparedEmitTasks_wf (mp : MachineProgram) (pre : Array PreparedEmitTask) (kb : ByteArray)
    (h : buildPreparedEmitTasks mp = .ok (pre, kb)) : SyncPreWellFormed pre := by
  unfold buildPreparedEmitTasks at h
  cases hRaw : buildPreparedEmitTasksRaw mp with
  | error e => rw [hRaw] at h; cases h
  | ok r =>
    rw [hRaw] at h
    obtain ⟨pre0, kb0⟩ := r
    cases hA : assignKernProducers pre0 with
    | error e => simp [hA, bind, Except.bind] at h
    | ok out =>
      simp only [hA, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, _⟩ := h
      exact assignKernProducers_wf pre0 out hA

/-- **Compiler output always converges, with no rejection**: for every prepared task array produced by
    `buildPreparedEmitTasks` (the input `syncAndEmit` synchronizes) and every donation set, the guarded
    entry point `computeSynchronizationChecked` succeeds with exactly `computeSynchronization pre donations`,
    which has one entry per task and satisfies `syncStateConverged`. -/
theorem compilerPrepared_sync_converges (mp : MachineProgram) (pre : Array PreparedEmitTask) (kb : ByteArray)
    (h : buildPreparedEmitTasks mp = .ok (pre, kb)) (donations : Array BufferDonation) :
    computeSynchronizationChecked pre donations = .ok (computeSynchronization pre donations) ∧
    (computeSynchronization pre donations).size = pre.size ∧
    syncStateConverged pre donations (computeSynchronization pre donations) = true := by
  have hWf := buildPreparedEmitTasks_wf mp pre kb h
  exact ⟨computeSynchronizationChecked_eq_of_wf pre donations hWf,
    computeSynchronization_terminates_and_converges pre donations hWf⟩

end Vane.Proofs.C5WholePass
