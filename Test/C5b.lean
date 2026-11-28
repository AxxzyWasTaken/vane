import Test.Harness
import Vane.Backend.SyncAndEmit

-- ============================================================================
-- Milestone C5b: Synchronization Producer-Ordering Check Tests
-- ============================================================================

namespace C5bTests

open Vane.Verify
open Vane.Backend.SyncAndEmit

/-- Three prepared tasks: task 1 writes BAR 3 scratch `[0, 64)`, task 2 reads it on the kernel port
    with extended-header producer `prod`. -/
private def kernScratchPre (prod : Nat) : Array PreparedEmitTask :=
  let w : VerifiedDramAccess := { resource := .scratch, lo := 0, hi := 64, isWrite := true, port := .resDma }
  let r : VerifiedDramAccess := { resource := .scratch, lo := 0, hi := 64, isWrite := false, port := .kernel }
  #[default,
    { (default : PreparedEmitTask) with dramAccesses := #[w] },
    { (default : PreparedEmitTask) with dramAccesses := #[r], extProducerTask? := some prod }]

def runC5bTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]
  -- Positive: producer = latest conflicting scratch writer (task 1) satisfies the convergence precondition.
  tasks := tasks.push (fun () => checkOk "c5b pos: computeSynchronizationChecked accepts producer = latest scratch writer" (do
    if !syncPreWellFormedB (kernScratchPre 1) then
      throw "syncPreWellFormedB rejected a well-ordered kernel-scratch producer"
    let syncs ← computeSynchronizationChecked (kernScratchPre 1)
    if syncs.size != 3 then throw s!"expected 3 sync entries, got {syncs.size}"
    if !syncStateConverged (kernScratchPre 1) #[] syncs then throw "schedule not converged"
    pure ()))
  -- Negative tamper: producer task 0 precedes the conflicting writer task 1 -> rejected explicitly.
  tasks := tasks.push (fun () => checkErr "c5b neg: computeSynchronizationChecked rejects producer before conflicting writer"
    (computeSynchronizationChecked (kernScratchPre 0)) "kernel-scratch producer ordering")
  tasks := tasks.push (fun () => checkOk "c5b neg: syncPreWellFormedB is false for producer before conflicting writer" (do
    if syncPreWellFormedB (kernScratchPre 0) then throw "syncPreWellFormedB accepted an ill-ordered producer"
    pure ()))
  runTasks parallel tasks

end C5bTests
