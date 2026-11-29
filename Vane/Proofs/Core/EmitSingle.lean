import Vane.Proofs.Core.PackSplit

/-!
# `emitProgram` on a single task

For a program with one task and no kernel relocations, `emitProgram` is a straight pipeline:
pack the task's writes, encode its header, encode the one-task stream, emit and re-validate the
container, derive the load sections. `emitProgram_single_eq` states this as an equation, so it
serves both to analyse a successful run and to show that a run succeeds.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Hwx
open Vane.Sections
open Vane.Program
open Vane.Proofs.HwxRoundTrip

/-- The task stream `emitProgram` builds for a single task. -/
def singleTaskStream (target : Target) (header : Array UInt32) (records : Array RegRecord) : TaskStream :=
  { prologue := target.profile.defaultPrologue, tasks := #[{ header := header, records := records }],
    trailingZeroBlocks := 0 }

/-- The container program `emitProgram` builds around a task stream when there are no
    relocations. -/
def programOfSpec (spec : ProgramSpec) (stream : TaskStream) : HwxProgram :=
  { target := spec.target, surfaces := spec.surfaces, constants := spec.constants, kernel := spec.kernel,
    scratch := spec.scratch, taskStream := stream, relocations := #[], ident := spec.ident }

/-- The `header[4]` override `emitProgram` passes to the header encoder. -/
def header4Override (td : TaskDesc) : Option UInt32 :=
  match td.header4Override with
  | some v => some v
  | none => if td.isFirst && td.isLast && td.header4 != taskHeaderWord4Const then some td.header4 else none

theorem emitProgram_single_eq (spec : ProgramSpec) (td : TaskDesc) (ene : Nat)
    (hTasks : spec.tasks = #[td]) (hRel : td.kernelRelocs = #[])
    (hExt : td.extProducerTask = none) (hEne : td.eneOverride = some ene) :
    emitProgram spec = (do
      let recs ← packTaskRecordsSplit td.plainWrites td.barWrites
      let header ← encodeTaskHeaderMulti spec.target td.taskId (9 + recordWordsCount (recs.1 ++ recs.2)) ene
        td.isFirst td.isLast td.liveL2Mask (header4Override td) none
      let stream := singleTaskStream spec.target header (recs.1 ++ recs.2)
      let _ ← encodeTaskStream spec.target stream
      let hwxBytes ← emitHwx (programOfSpec spec stream)
      let info ← validateHwx hwxBytes
      let secs ← buildSectionsFromInfo info
      validateSectionsWithInfo info secs
      pure { hwx := hwxBytes, info := info, sections := secs }) := by
  unfold emitProgram
  simp only [hTasks]
  simp [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, hRel, hExt, hEne, singleTaskStream,
    programOfSpec, header4Override]
  rfl

end Vane.Proofs.Core
