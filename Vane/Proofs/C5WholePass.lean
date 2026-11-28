import Vane.Proofs.C5SyncTermination
import Vane.Proofs.C5MemoryPlan
import Vane.Proofs.C5TaskEmitDefs
import Vane.Proofs.C5TaskEmitPe
import Vane.Proofs.C5TaskEmitAct
import Vane.Proofs.C5TaskEmitConv
import Vane.Proofs.C5TaskEmitView
import Vane.Proofs.C5TaskEmitMatmul

/-!
# Sub-Milestone C5b: Whole-Pass Compiler Glue, Fixpoint Termination & Task-Level Emission Soundness

Umbrella module re-exporting the modular C5b proof files under `Vane.Proofs.C5WholePass`:
1. `C5SyncTermination`: `computeSynchronization` finite-lattice termination & convergence.
2. `C5MemoryPlan`: whole-pass `planMemory` soundness across all 6 memory invariants.
3. `C5TaskEmitDefs` + `C5TaskEmit{Pe,Act,Conv,View,Matmul}`: direct task-level soundness
   connecting all 5 real emitters to all 5 real TCB verifiers.
-/
