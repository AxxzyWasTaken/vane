import Vane.Proofs.Core.PackSplit
import Vane.Proofs.Core.Words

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

/-! ## fp16 surfaces -/

/-- The surface `makeFp16Surface` builds for a single-batch `(c, h, w)` fp16 tensor: rows of
    `alignUp (2 * w) 64` bytes, planes of `h` rows, `c` planes. -/
def fp16Surface (target : Target) (shortName symbolName : String) (dir : SurfaceDirection)
    (c h w : Nat) : SurfaceSpec :=
  let span := c * (h * alignUp (2 * w) dmaLineBytes)
  { shortName := shortName, symbolName := symbolName, direction := dir, n := 1,
    channels := c.toUInt32, height := h.toUInt32, width := w.toUInt32,
    rowStride := (alignUp (2 * w) dmaLineBytes).toUInt64,
    planeStride := (h * alignUp (2 * w) dmaLineBytes).toUInt64,
    batchStride := span.toUInt64,
    sectionSize := some (if target.profile.fvmlibUseSpanSize then span.toUInt64
      else (alignUp span pageSize).toUInt64),
    allocSize := some (alignUp span pageSize).toUInt64 }

/-- `makeFp16Surface` succeeds exactly on non-empty shapes whose dimensions fit 32 bits and whose
    page-rounded span fits 64 bits, and then returns `fp16Surface`. -/
theorem makeFp16Surface_ok_iff (target : Target) (shortName symbolName : String) (dir : SurfaceDirection)
    (c h w : Nat) (s : SurfaceSpec) :
    makeFp16Surface target shortName symbolName dir c h w = .ok s ↔
      1 ≤ c ∧ 1 ≤ h ∧ 1 ≤ w ∧ c ≤ maxU32Nat ∧ h ≤ maxU32Nat ∧ w ≤ maxU32Nat ∧
      alignUp (c * (h * alignUp (2 * w) dmaLineBytes)) pageSize ≤ maxU64Nat ∧
      s = fp16Surface target shortName symbolName dir c h w := by
  unfold makeFp16Surface
  simp only [except_if_throw_ok_iff, natToU32Checked_bind_ok_iff, natToU64Checked_bind_ok_iff, Nat.one_mul,
    pure, Except.pure, Except.ok.injEq, fp16Surface]
  generalize alignUp (2 * w) dmaLineBytes = row
  have hge := Vane.Proofs.alignUp_ge (c * (h * row)) pageSize
  constructor
  · rintro ⟨hz, _, hc, hh, hw, _, _, _, _, hal, hs⟩
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hz
    exact ⟨by omega, by omega, by omega, hc, hh, hw, hal, hs.symm⟩
  · rintro ⟨h1, h2, h3, hc, hh, hw, hal, rfl⟩
    have hRow : row ≤ h * row := Nat.le_mul_of_pos_left row h2
    have hPlane : h * row ≤ c * (h * row) := Nat.le_mul_of_pos_left (h * row) h1
    refine ⟨?_, by decide, hc, hh, hw, by omega, by omega, by omega, by omega, hal, rfl⟩
    simp only [Bool.or_eq_true, beq_iff_eq, not_or]
    omega

end Vane.Proofs.Core
