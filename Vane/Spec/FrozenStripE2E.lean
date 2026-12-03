import Vane.Spec.DagAneDesc
import Vane.Spec.FrozenCoreToHwx
import Vane.Spec.MachineMicroOp

/-!
# Frozen End-to-End Spatial H-Strip Splitting Specification

States:
1. `S_c2_strip_dag`: C2 backend soundness for `compileAneProgram` with Spatial H-Strip Splitting
   (`StripMode.off`, `StripMode.fixed hOut`, `StripMode.auto`), lifting
   `cm.verifySummary.total = aneIn.graph.nodes.size` to
   `cm.verifySummary.total = aneOut.stripCount * aneIn.graph.nodes.size`
   (`aneOut.stripAxis = 2`, `aneOut.stripCount ≥ 1`).
2. `S_e2e_core_to_hwx_strip_concurrent`: unbroken end-to-end CoreIR → CoreFuse → LayoutSelect →
   compileAneProgram (with Spatial H-Strip Splitting) → concrete 4-micro-op concurrent HWX
   execution soundness under `runProgramConcurrent` over every complete concurrent hardware trace
   permitted by `verifyHwxTasksWithFootprints`.
-/

namespace Vane.Spec

open Vane.IR
open Vane.Ane
open Vane.Verify
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp

/-- Frozen end-to-end C2 multi-task PE + NE Act + NE Conv DAG backend soundness statement with
    Spatial H-Strip Splitting (`stripAxis = 2`, `stripCount ≥ 1`). -/
def S_c2_strip_dag : Prop :=
  ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram),
    compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm) →
    aneOut.stripAxis = 2 →
    aneOut.stripCount ≥ 1 →
    cm.verifySummary.total = aneOut.stripCount * aneIn.graph.nodes.size →
    (h : DagAneProgram aneIn) →
    ∀ (xs : DagAneInputs aneIn h),
      ∃ y, Machine.runProgram cm.hwx cm.info (dagAneInputSurfaces aneIn h xs) = .ok #[y] ∧
        ∀ (ch : Fin (dagAneOutDims aneIn h).c) (r : Fin (dagAneOutDims aneIn h).h)
          (col : Fin (dagAneOutDims aneIn h).w),
          elem (dagAneOutDims aneIn h) y ch r col = some (dagAneSem aneIn h xs ch r col)

/-- Frozen end-to-end CoreIR → CoreFuse → LayoutSelect → compileAneProgram (with Spatial H-Strip
    Splitting) → concrete 4-micro-op concurrent HWX execution soundness. -/
def S_e2e_core_to_hwx_strip_concurrent : Prop :=
  ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
    (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
    WellFormed g0 →
    let g2 := fuseSiluCore (viewSimplify (dce g0) fuel)
    (hCore : CoreDagGraph g2) →
    lowerCoreToAne g2 opts = .ok aneProg →
    compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
    aneOut.stripAxis = 2 →
    aneOut.stripCount ≥ 1 →
    cm.verifySummary.total = aneOut.stripCount * aneProg.graph.nodes.size →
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
                  hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩)

/-- Fail-closed end-to-end CoreIR → CoreFuse → LayoutSelect → compileAneProgram → concrete
    4-micro-op concurrent HWX execution soundness under `strictVerified = true` (`--strict-verified`).
    Requires NO `CoreDagGraph`, NO `DagAneProgram`, NO `stripAxis = 2`, and NO task-count hypothesis:
    whenever `opts.strictVerified = true` and compilation succeeds, `g2` is guaranteed to be a
    `CoreDagGraph`, `verifyHwxTasksWithFootprints` succeeds, and every complete concurrent hardware
    trace computes the exact `coreFp16Sem` output of `g0`. -/
def S_e2e_strict_verified_concurrent : Prop :=
  ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
    (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
    WellFormed g0 →
    opts.strictVerified = true →
    let g2 := fuseSiluCore (viewSimplify (dce g0) fuel)
    lowerCoreToAne g2 opts = .ok aneProg →
    compileAneProgram aneProg stripMode allowW true = .ok (aneOut, cm) →
    ∃ (hCore : CoreDagGraph g2) (summary : TaskVerifySummary)
      (fps : Array VerifiedTaskFootprint),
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
                  hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩)

end Vane.Spec
