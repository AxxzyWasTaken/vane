import Vane.Proofs.C5SyncTermination
import Vane.Proofs.C5SyncPrepared
import Vane.Proofs.C5MemoryPlan
import Vane.Proofs.C5TaskEmitDefs
import Vane.Proofs.C5TaskEmitPe
import Vane.Proofs.C5TaskEmitAct
import Vane.Proofs.C5TaskEmitConv
import Vane.Proofs.C5TaskEmitView
import Vane.Proofs.C5TaskEmitMatmul
import Vane.Proofs.C5HwxRoundTrip

/-!
# Sub-Milestone C5b: Whole-Pass Compiler Glue, Fixpoint Termination & Task-Level Emission Soundness

Umbrella module re-exporting the modular C5b proof files under `Vane.Proofs.C5WholePass`:
1. `C5SyncTermination` + `C5SyncPrepared`: `computeSynchronization` termination & convergence, and every
   task array the compiler prepares is `SyncPreWellFormed` (so the guarded entry never rejects it).
2. `C5MemoryPlan`: whole-pass `planMemory` soundness across all 6 memory invariants.
3. `C5TaskEmitDefs` + `C5TaskEmit{Pe,Act,Conv,View,Matmul}`: direct task-level soundness
   connecting all 5 real emitters to all 5 real TCB verifiers (single first-and-last surface-to-surface
   task, configurations as stated in each theorem).
4. `C5Hwx*` + `C5HwxRoundTrip`: `emitHwx` → `validateHwx` container round trip
   (`C5HwxRoundTrip.emitHwx_validateHwx_roundTrip`).
-/
