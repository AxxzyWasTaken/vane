import Vane.Proofs.C5WholePass

/-!
# Sub-Milestone C5b summary

`c5b_whole_pass_complete` conjoins the C5b deliverables proved in `Vane.Proofs.C5WholePass`.
-/

namespace Vane.Proofs

-- ============================================================================
-- C5b: Whole-Pass Compiler Glue, Fixpoint Termination & Task-Level Emission Summary
-- ============================================================================

/-- **C5b summary theorem** (conjunction of the C5b deliverables proved in `Vane.Proofs.C5WholePass`):

1. `computeSynchronization` termination & convergence, for ANY prepared tasks `pre` and donations:
   (a) unconditionally, the result is `cleanupRedundantHandoffs` applied to a genuine fixpoint of
       `syncStep` reached within the `8 * pre.size + 2` budget (fuel is never silently exhausted);
   (b) if `SyncPreWellFormed pre` (kernel-scratch producer ordering), the result has one entry per task
       and satisfies `syncStateConverged`;
   (c) the guarded entry point `computeSynchronizationChecked` used by `syncAndEmit` only ever returns
       converged schedules, and it returns exactly `computeSynchronization pre donations` whenever
       `SyncPreWellFormed pre` holds (its executable check is sound and complete);
   (d) every task array produced by `buildPreparedEmitTasks` (the input `syncAndEmit` synchronizes) is
       `SyncPreWellFormed`, so on compiler output the guarded entry never rejects and the schedule is
       always converged (stated exactly as `C5WholePass.compilerPrepared_sync_converges`).
2. Whole-pass `planMemory` soundness: `planMemory prog = .ok mp → MemoryPlanSound mp` (L2 and BAR 3
   disjointness/capacity/alignment, subview containment, temp staging non-overlap, packed multi-output
   bounds, donation safety).
3. Task-level emission → TCB verifier soundness for all five emitters (`emitPeTask`, `emitNeActTask`,
   `emitNeConvTask`, `emitDmaViewTask`, `emitNeMatmulTask`), each stated exactly as the corresponding
   `C5WholePass.*_sound` theorem (conjoined here via `type_of%`): a single first-and-last task with
   surface input/output and default sync bits, for the op/tiling configurations listed in each
   theorem's hypotheses, passes the real `Vane.Verify.verify*TaskMulti` checker.
4. HWX container round trip, stated exactly as `C5HwxRoundTrip.emitHwx_validateHwx_roundTrip`: the real
   TCB parser `Vane.Hwx.validateHwx` accepts every `Vane.Hwx.emitHwx prog` output, and the decoded
   `HwxInfo` agrees with `prog` on target, ident, note version, every surface's names / direction /
   shape / strides, scratch usable size, relocation patch offsets, kernel/scratch section presence, and
   `Vane.Verify.resolveBarTarget` of the config-zero, surface, kernel and scratch BAR slots. -/
theorem c5b_whole_pass_complete :
    (∀ (pre : Array Backend.SyncAndEmit.PreparedEmitTask) (donations : Array Machine.BufferDonation),
      (∃ solved : Array Vane.Verify.TaskSyncInfo,
        solved.size = pre.size ∧
        Backend.SyncAndEmit.computeSynchronization pre donations =
          solved.map Backend.SyncAndEmit.cleanupRedundantHandoffs ∧
        (Backend.SyncAndEmit.syncStep pre donations solved).2 = false) ∧
      (C5WholePass.SyncPreWellFormed pre →
        (Backend.SyncAndEmit.computeSynchronization pre donations).size = pre.size ∧
        Backend.SyncAndEmit.syncStateConverged pre donations
          (Backend.SyncAndEmit.computeSynchronization pre donations) = true) ∧
      (∀ syncs, Backend.SyncAndEmit.computeSynchronizationChecked pre donations = .ok syncs →
        syncs.size = pre.size ∧ Backend.SyncAndEmit.syncStateConverged pre donations syncs = true) ∧
      (C5WholePass.SyncPreWellFormed pre →
        Backend.SyncAndEmit.computeSynchronizationChecked pre donations =
          .ok (Backend.SyncAndEmit.computeSynchronization pre donations))) ∧
    (type_of% @C5WholePass.compilerPrepared_sync_converges) ∧
    (∀ (prog : Ane.AneProgram) (mp : Machine.MachineProgram),
      Backend.MemoryPlan.planMemory prog = .ok mp → C5WholePass.MemoryPlanSound mp) ∧
    (type_of% @C5WholePass.emitPeTask_verifyPeTaskMulti_sound) ∧
    (type_of% @C5WholePass.emitNeActTask_verifyNeActTaskMulti_sound) ∧
    (type_of% @C5WholePass.emitNeConvTask_verifyConvTaskMulti_sound) ∧
    (type_of% @C5WholePass.emitDmaViewTask_verifyNeViewTaskMulti_sound) ∧
    (type_of% @C5WholePass.emitNeMatmulTask_verifyNeMatmulTaskMulti_sound) ∧
    (type_of% @C5HwxRoundTrip.emitHwx_validateHwx_roundTrip) :=
  ⟨fun pre donations =>
    ⟨C5WholePass.computeSynchronization_reaches_fixpoint pre donations,
     fun hWf => C5WholePass.computeSynchronization_terminates_and_converges pre donations hWf,
     fun syncs h => C5WholePass.computeSynchronizationChecked_converges pre donations syncs h,
     fun hWf => C5WholePass.computeSynchronizationChecked_eq_of_wf pre donations hWf⟩,
   @C5WholePass.compilerPrepared_sync_converges,
   fun prog mp h => C5WholePass.planMemory_sound prog mp h,
   @C5WholePass.emitPeTask_verifyPeTaskMulti_sound,
   @C5WholePass.emitNeActTask_verifyNeActTaskMulti_sound,
   @C5WholePass.emitNeConvTask_verifyConvTaskMulti_sound,
   @C5WholePass.emitDmaViewTask_verifyNeViewTaskMulti_sound,
   @C5WholePass.emitNeMatmulTask_verifyNeMatmulTaskMulti_sound,
   @C5HwxRoundTrip.emitHwx_validateHwx_roundTrip⟩

end Vane.Proofs
