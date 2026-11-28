import Vane.Proofs.C5TaskEmitDefs

/-!
# Sub-Milestone C5b — Section 3.2: `emitNeActTask` → `verifyNeActTaskMulti` Soundness (evaluation lemma & direct-result cases)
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

-- ----------------------------------------------------------------------------
-- 3.2 Task-Level Emitter 2: `emitNeActTask` → `Vane.Verify.verifyNeActTaskMulti`
-- ----------------------------------------------------------------------------

def actDirectAddrs : List Nat :=
  [regWin, regHin, regCin, regWout, regHout, regCout, regBatchN, regDwGroups, regTH, regNeCommon, regNeTile, regTargetCfg, regSrc1Cfg, regResCfg, regNeOp, regNeScale, regSrc2Cfg, regKernelStage, regSrc1Base, regSrc1ChanStride, regSrc1RowStride, regSrc1RowBytesA, regSrc1RowBytesB, regSrc1DmaCfg, regSrc1DmaRowStride, regSrc1DmaPlaneStride, regSrc1Fmt, regResBase, regResDmaRowStride, regResDmaPlaneStride, regResFmt, regOut0, regOut1, regOut2, regOut3, regOut4, regOut5, regSrc1BaseLo, regSrc1BaseHi, regSrc1Dep, regResBaseLo, regResBaseHi, regResDep]

def actStagedAddrs : List Nat :=
  [regWin, regHin, regCin, regWout, regHout, regCout, regBatchN, regDwGroups, regTH, regNeCommon, regNeTile, regTargetCfg, regSrc1Cfg, regResCfg, regNeOp, regNeScale, regSrc2Cfg, regKernelStage, regSrc1Base, regSrc1ChanStride, regSrc1RowStride, regSrc1RowBytesA, regSrc1RowBytesB, regSrc1DmaCfg, regSrc1DmaRowStride, regSrc1DmaPlaneStride, regSrc1Fmt, regResBase, regResDmaRowStride, regResDmaPlaneStride, regResFmt, regResChanStride, regResRowStride, regResRowBytesA, regResRowBytesB, regOut0, regOut1, regOut2, regOut3, regOut4, regOut5, regSrc1BaseLo, regSrc1BaseHi, regSrc1Dep, regResBaseLo, regResBaseHi, regResDep]

set_option maxHeartbeats 400000 in
theorem emitNeActTask_act_eval
    (target : Target) (buffers : Array BufferStorage)
    (dims : TensorDims) (logNE f fat shPref shMax th srcStageBase resStageBase : Nat)
    (direct : Bool) (actSpec : NeActSpec) (inSlot outSlot : UInt8)
    (wWin wHin wDw wTH wNeCom wNeTile wSrc1Cfg wResCfg wOp wNeScale wSrc1Dep wResDep wOut2 : UInt32)
    (hAct : actSpec = .relu ∨ actSpec = .copy)
    (hWU32 : dims.w ≤ maxU32Nat) (hHU32 : dims.h ≤ maxU32Nat)
    (hCU32 : dims.c ≤ maxU32Nat) (hThU32 : th ≤ maxU32Nat)
    (hSrcU32 : srcStageBase ≤ maxU32Nat) (hResU32 : resStageBase ≤ maxU32Nat)
    (hRowU32 : 2 * min (alignUp dims.w 8) (((128 : Nat) <<< fat) >>> shPref) ≤ maxU32Nat)
    (hUU32 : dims.c * (2 * min (alignUp dims.w 8) (((128 : Nat) <<< fat) >>> shPref)) ≤ maxU32Nat)
    (hDrowU32 : !direct = true → 2 * min (alignUp dims.w 8) (max (((128 : Nat) <<< fat) >>> shPref) 32) ≤ maxU32Nat)
    (hDuU32 : !direct = true → dims.c * (2 * min (alignUp dims.w 8) (max (((128 : Nat) <<< fat) >>> shPref) 32)) ≤ maxU32Nat)
    (hDmaRowU32 : alignUp (2 * dims.w) 64 ≤ maxU32Nat)
    (hDmaU32 : dims.h * alignUp (2 * dims.w) 64 ≤ maxU32Nat)
    (hWinE : encodeWord (dim16Layout "Win") #[("val", dims.w.toUInt32)] = .ok wWin)
    (hHinE : encodeWord (dim16Layout "Hin") #[("val", dims.h.toUInt32)] = .ok wHin)
    (hDwE : encodeWord dwGroupsLayout #[("perGroupIn", 1)] = .ok wDw)
    (hTHE : encodeWord (dim16Layout "TH") #[("val", th.toUInt32)] = .ok wTH)
    (hNeComE : encodeNeConvCommonWord shPref shMax f 0 = .ok wNeCom)
    (hNeTileE : encodeNeConvTileWord 0 fat (logNE - f - fat) = .ok wNeTile)
    (hSrc1CfgE : encodeSrcPortCfgMulti "src1Cfg" true false false false false false = .ok wSrc1Cfg)
    (hResCfgE : encodeResPortCfgMulti true false direct = .ok wResCfg)
    (hOpE : encodeNeActOpWord false (actSpec == .relu) false = .ok wOp)
    (hNeScaleE : encodeWord neScaleLayout #[("val", fp16OneBits)] = .ok wNeScale)
    (hSrc1DepE : encodeSrcDepMulti "src1Dep" 0 0 0 = .ok wSrc1Dep)
    (hResDepE : encodeWord resDepLayout #[("code", resDepCode target), ("task", 0), ("direct", if direct then 1 else 0)] = .ok wResDep)
    (hOutWritesE : outputStageWrites 0 = .ok #[
      { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
      { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
      { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }]) :
    let stripW := ((128 : Nat) <<< fat) >>> shPref
    let row := 2 * min (alignUp dims.w 8) stripW
    let u := dims.c * row
    let drow := 2 * min (alignUp dims.w 8) (max stripW 32)
    let du := dims.c * drow
    let t : NeActTiling := { logNE := logNE, f := f, fat := fat, shPref := shPref, shMax := shMax, tileHeight := th }
    let lp : NeActTaskPlan := { tiling := t, direct := direct, srcStageBase := srcStageBase, resStageBase := resStageBase, l2TaskPeak := 0 }
    let sh4 : Shape4D := { n := 1, c := dims.c, h := dims.h, w := dims.w }
    let pt : PreparedEmitTask := {
      task := {
        id := 0, name := "neAct", logicalId := "neAct", opKind := "neAct",
        engine := .ne, isNeCompute := false, op := .neAct (.act actSpec) none 0,
        tilePlan := .neAct lp none, inputs := #[0], output := 1, outShape := sh4
      },
      src1Storage := .surface 0 .input inSlot 0 {} sh4,
      src2Storage? := none,
      resStorage := .surface 1 .output outSlot 0 {} sh4,
      l2Accesses := #[], dramAccesses := #[], hasSrc1Dma := true, hasSrc2Dma := false
    }
    let sync : TaskSyncInfo := { hasSrc1Dma := true }
    emitNeActTask target 1 0 buffers pt sync (.act actSpec) = .ok {
      taskId := 0, logNE := logNE, eneOverride := some (logNE + 1),
      header4Override := if actSpec == .copy then some taskHeaderWord4CopyConst else none,
      isFirst := true, isLast := true, liveL2Mask := 0,
      plainWrites :=
        (#[{ byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin },
           { byteAddr := regCin, value := dims.c.toUInt32 },
           { byteAddr := regWout, value := wWin }, { byteAddr := regHout, value := wHin },
           { byteAddr := regCout, value := dims.c.toUInt32 },
           { byteAddr := regBatchN, value := 1 }, { byteAddr := regDwGroups, value := wDw },
           { byteAddr := regTH, value := wTH }, { byteAddr := regNeCommon, value := wNeCom },
           { byteAddr := regNeTile, value := wNeTile }, { byteAddr := regTargetCfg, value := targetCfgValue target },
           { byteAddr := regSrc1Cfg, value := wSrc1Cfg }, { byteAddr := regResCfg, value := wResCfg },
           { byteAddr := regNeOp, value := wOp }, { byteAddr := regNeScale, value := wNeScale },
           { byteAddr := regSrc2Cfg, value := src2CfgValue },
           { byteAddr := regKernelStage, value := kernelStageNoKernValue },
           { byteAddr := regSrc1Base, value := srcStageBase.toUInt32 },
           { byteAddr := regSrc1ChanStride, value := row.toUInt32 },
           { byteAddr := regSrc1RowStride, value := u.toUInt32 },
           { byteAddr := regSrc1RowBytesA, value := u.toUInt32 },
           { byteAddr := regSrc1RowBytesB, value := u.toUInt32 },
           { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
           { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32 },
           { byteAddr := regSrc1DmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32 },
           { byteAddr := regSrc1Fmt, value := srcFmtWordP1 },
           { byteAddr := regResBase, value := resStageBase.toUInt32 },
           { byteAddr := regResDmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32 },
           { byteAddr := regResDmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32 },
           { byteAddr := regResFmt, value := resFmtWordP1 }] ++
         (if !direct then
           #[{ byteAddr := regResChanStride, value := drow.toUInt32 },
             { byteAddr := regResRowStride, value := du.toUInt32 },
             { byteAddr := regResRowBytesA, value := du.toUInt32 },
             { byteAddr := regResRowBytesB, value := du.toUInt32 }]
          else #[]) ++
         #[{ byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
           { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
           { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }]),
      barWrites := #[
        { baseByteAddr := regSrc1BaseLo, barSlot := inSlot, values := #[0, 0] },
        { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] },
        { baseByteAddr := regResBaseLo, barSlot := outSlot, values := #[0, 0] },
        { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }],
      kernelRelocs := #[]
    } := by
  intro stripW row u drow du t lp sh4 pt sync
  have h0U32 : (0 : Nat) ≤ maxU32Nat := by unfold maxU32Nat; omega
  have h0Chk : ∀ lbl, natToU32Checked 0 lbl = .ok 0 := fun lbl => by
    rw [c5_natToU32Checked_ok 0 lbl h0U32]; rfl
  unfold emitNeActTask
  dsimp only [pt, lp, t, sync, sh4, shape4DToDims, surfaceDmaWindow]
  refine c5_bind_ok (h0Chk "taskId") ?_
  refine c5_bind_ok hSrc1CfgE ?_
  rcases hAct with rfl | rfl <;> (
    refine c5_bind_ok rfl ?_
    refine c5_bind_ok (c5_natToU32Checked_ok dims.w "W" hWU32) ?_
    refine c5_bind_ok hWinE ?_
    refine c5_bind_ok (c5_natToU32Checked_ok dims.h "H" hHU32) ?_
    refine c5_bind_ok hHinE ?_
    refine c5_bind_ok (c5_natToU32Checked_ok dims.c "C" hCU32) ?_
    refine c5_bind_ok hDwE ?_
    refine c5_bind_ok (c5_natToU32Checked_ok th "TH" hThU32) ?_
    refine c5_bind_ok hTHE ?_
    refine c5_bind_ok hNeComE ?_
    refine c5_bind_ok hNeTileE ?_
    refine c5_bind_ok hResCfgE ?_
    refine c5_bind_ok hOpE ?_
    refine c5_bind_ok hNeScaleE ?_
    refine c5_bind_ok (c5_natToU32Checked_ok srcStageBase "src1Base" hSrcU32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok row "src1ChanStride" hRowU32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok u "src1RowStride" hUU32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok u "src1RowBytesA" hUU32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok u "src1RowBytesB" hUU32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok (alignUp (2 * dims.w) 64) "src1DmaRowStride" hDmaRowU32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok (dims.h * alignUp (2 * dims.w) 64) "src1DmaPlaneStride" hDmaU32) ?_
    refine c5_bind_ok hSrc1DepE ?_
    refine c5_bind_ok (by simp only [Nat.zero_mul, Nat.add_zero]; exact h0Chk "src1BaseLo") ?_
    refine c5_bind_ok (c5_natToU32Checked_ok resStageBase "resBase" hResU32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok (alignUp (2 * dims.w) 64) "resDmaRowStride" hDmaRowU32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok (dims.h * alignUp (2 * dims.w) 64) "resDmaPlaneStride" hDmaU32) ?_
    cases direct
    · refine c5_bind_ok (c5_natToU32Checked_ok drow "resChanStride" (hDrowU32 rfl)) ?_
      refine c5_bind_ok (c5_natToU32Checked_ok du "resRowStride" (hDuU32 rfl)) ?_
      refine c5_bind_ok (c5_natToU32Checked_ok du "resRowBytesA" (hDuU32 rfl)) ?_
      refine c5_bind_ok (c5_natToU32Checked_ok du "resRowBytesB" (hDuU32 rfl)) ?_
      refine c5_bind_ok hResDepE ?_
      refine c5_bind_ok (by simp only [Nat.zero_mul, Nat.add_zero]; exact h0Chk "resBaseLo") ?_
      refine c5_bind_ok hOutWritesE ?_
      apply congrArg Except.ok
      simp only [Bool.not_false, Bool.true_and, ↓reduceIte, show (0 == 0) = true from rfl, show (0 + 1 == 1) = true from rfl,
        TaskDesc.mk.injEq, true_and, and_true]
      constructor
      · apply Array.toList_inj.mp; simp only [Array.toList_append, Array.toList_push, List.cons_append, List.nil_append]
      · apply Array.toList_inj.mp; simp only [Array.toList_append, List.cons_append, List.nil_append]
    · refine c5_bind_ok hResDepE ?_
      refine c5_bind_ok (by simp only [Nat.zero_mul, Nat.add_zero]; exact h0Chk "resBaseLo") ?_
      refine c5_bind_ok hOutWritesE ?_
      apply congrArg Except.ok
      simp only [Bool.not_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte, show (0 == 0) = true from rfl, show (0 + 1 == 1) = true from rfl,
        TaskDesc.mk.injEq, true_and, and_true]
      constructor
      · apply Array.toList_inj.mp; simp only [Array.toList_append, Array.toList_push, List.cons_append, List.nil_append]
      · apply Array.toList_inj.mp; simp only [Array.toList_append, List.cons_append, List.nil_append])

set_option maxHeartbeats 800000 in
theorem emitNeActTask_verifyNeActTaskMulti_direct_relu
    (target : Target) (buffers : Array BufferStorage)
    (dims : TensorDims) (logNE f fat shPref shMax th srcStageBase resStageBase totalWords : Nat)
    (inSlot outSlot : UInt8)
    (inSurf outSurf : ValidatedSurface) (info : HwxInfo) (payloadOff : Nat → Nat)
    (hTgt : info.target = target)
    (hC : 1 ≤ dims.c ∧ dims.c ≤ 65535)
    (hH : 1 ≤ dims.h ∧ dims.h ≤ 65535)
    (hW : 1 ≤ dims.w ∧ dims.w ≤ 65535)
    (hF : f ≤ 4) (hFat : fat ≤ 1) (hLog : f + fat ≤ logNE ∧ logNE ≤ 4 ∧ logNE - f - fat ≤ 3)
    (hSh : shPref ≤ shMax ∧ shMax ≤ 4)
    (hTh : 1 ≤ th ∧ th ≤ dims.h)
    (hWords : 9 ≤ totalWords ∧ totalWords ≤ 0x7ff)
    (hBar0 : resolveBarTarget info barSlotConfigZero = .ok .configZero)
    (hBarIn : resolveBarTarget info inSlot = .ok (.surface inSurf))
    (hBarOut : resolveBarTarget info outSlot = .ok (.surface outSurf))
    (hInDir : inSurf.direction = .input) (hInN : inSurf.n = 1)
    (hInC : inSurf.channels.toNat = dims.c) (hInH : dims.h ≤ inSurf.height.toNat) (hInW : inSurf.width.toNat = dims.w)
    (hOutDir : outSurf.direction = .output) (hOutN : outSurf.n = 1)
    (hOutC : outSurf.channels.toNat = dims.c) (hOutH : dims.h ≤ outSurf.height.toNat) (hOutW : outSurf.width.toNat = dims.w)
    (hInCap : dims.c * (dims.h * alignUp (2 * dims.w) 64) ≤ min inSurf.span.toNat inSurf.sect.size.toNat)
    (hOutCap : dims.c * (dims.h * alignUp (2 * dims.w) 64) ≤ min outSurf.span.toNat outSurf.sect.size.toNat)
    (hDmaU32 : dims.h * alignUp (2 * dims.w) 64 ≤ maxU32Nat)
    (hSrcBase64 : srcStageBase % 64 = 0) (hResBase64 : resStageBase % 64 = 0)
    (hL2Fit :
      let stripW := ((128 : Nat) <<< fat) >>> shPref
      let row := 2 * min (alignUp dims.w 8) stripW
      let u := dims.c * row
      let sz1 := th * u
      let direct := target.profile.directThreshold fat shMax ≥ min 32 dims.w
      let drow := 2 * min (alignUp dims.w 8) (max stripW 32)
      let du := dims.c * drow
      let szRes := if direct then neActDirectResBytes f fat else th * du
      srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase))
    (hDirEq0 : decide (target.profile.directThreshold fat shMax ≥ min 32 dims.w) = true) :
    let direct : Bool := decide (target.profile.directThreshold fat shMax ≥ min 32 dims.w)
    let t : NeActTiling := {
      logNE := logNE, f := f, fat := fat, shPref := shPref, shMax := shMax, tileHeight := th
    }
    let lp : NeActTaskPlan := {
      tiling := t, direct := direct, srcStageBase := srcStageBase, resStageBase := resStageBase, l2TaskPeak := 0
    }
    let sh4 : Shape4D := { n := 1, c := dims.c, h := dims.h, w := dims.w }
    let pt : PreparedEmitTask := {
      task := {
        id := 0, name := "neAct", logicalId := "neAct", opKind := "neAct",
        engine := .ne, isNeCompute := false, op := .neAct (.act NeActSpec.relu) none 0,
        tilePlan := .neAct lp none, inputs := #[0], output := 1, outShape := sh4
      },
      src1Storage := .surface 0 .input inSlot 0 {} sh4,
      src2Storage? := none,
      resStorage := .surface 1 .output outSlot 0 {} sh4,
      l2Accesses := #[], dramAccesses := #[], hasSrc1Dma := true, hasSrc2Dma := false
    }
    let sync : TaskSyncInfo := { hasSrc1Dma := true }
    let h4Override : Option UInt32 := if NeActSpec.relu == .copy then some taskHeaderWord4CopyConst else none
    ∃ td hdr fp,
      emitNeActTask target 1 0 buffers pt sync (.act NeActSpec.relu) = .ok td ∧
      encodeTaskHeaderMulti target 0 totalWords (logNE + 1) true true 0 h4Override none = .ok hdr ∧
      verifyNeActTaskMulti 1 false false info (decodedTaskOfTaskDesc td hdr payloadOff) = .ok fp ∧
      fp.kind = .neAct ∧ fp.engine = .ne ∧ fp.taskIndex = 0 := by
  intro direct t lp sh4 pt sync h4Override
  have hDirEq : direct = true := hDirEq0
  let stripW := ((128 : Nat) <<< fat) >>> shPref
  let row := 2 * min (alignUp dims.w 8) stripW
  let u := dims.c * row
  let sz1 := th * u
  let drow := 2 * min (alignUp dims.w 8) (max stripW 32)
  let du := dims.c * drow
  let szRes := if direct then neActDirectResBytes f fat else th * du
  have hStripB : 8 ≤ stripW ∧ stripW ≤ 256 := c5_stripW_bounds fat shPref hFat (by omega)
  have hRowPos : row > 0 := by
    dsimp only [row]; have h1 := c5_alignUp_8_ge dims.w; omega
  have hDrowPos : drow > 0 := by
    dsimp only [drow]; have h1 := c5_alignUp_8_ge dims.w; omega
  have hUPos : u > 0 := Nat.mul_pos (by omega) hRowPos
  have hDuPos : du > 0 := Nat.mul_pos (by omega) hDrowPos
  have hSz1Pos : sz1 > 0 := Nat.mul_pos (by omega) hUPos
  have hDirResPos : neActDirectResBytes f fat > 0 := by
    unfold neActDirectResBytes
    have hpow : 0 < (1 : Nat) <<< (f + fat) := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
    exact Nat.mul_pos hpow (by omega)
  have hSzResPos : szRes > 0 := by
    dsimp only [szRes]; rw [hDirEq]; simp only [↓reduceIte]; exact hDirResPos
  have hL2Fit' : srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase) := by
    simpa [direct, stripW, row, u, sz1, drow, du, szRes] using hL2Fit
  have hSrcU32 : srcStageBase ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hResU32 : resStageBase ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hULeSz1 : u ≤ sz1 := Nat.le_mul_of_pos_left u (by omega)
  have hUU32 : u ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hRowLeU : row ≤ u := Nat.le_mul_of_pos_left row (by omega)
  have hRowU32 : row ≤ maxU32Nat := by omega
  have hDmaRowGe : 2 * dims.w ≤ alignUp (2 * dims.w) 64 := c5_alignUp_64_ge (2 * dims.w)
  have hDmaRow64 : alignUp (2 * dims.w) 64 % 64 = 0 := c5_alignUp_64_dvd (2 * dims.w)
  have hDmaRowU32 : alignUp (2 * dims.w) 64 ≤ maxU32Nat := by
    have : alignUp (2 * dims.w) 64 ≤ dims.h * alignUp (2 * dims.w) 64 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- Encode all register words
  obtain ⟨wWin, hWinE, hWinD⟩ := c5_dim16_roundTrip "Win" dims.w (by omega)
  obtain ⟨wHin, hHinE, hHinD⟩ := c5_dim16_roundTrip "Hin" dims.h (by omega)
  obtain ⟨wTH, hTHE, hTHD⟩ := c5_dim16_roundTrip "TH" th (by omega)
  obtain ⟨wNeCom, hNeComE, hNCKind, hNCShP, hNCShM, hNCShX, hNCF, hNCW⟩ :=
    encodeNeConvCommonWord_verifier_sound shPref shMax f 0 hSh.1 hSh.2 hF (by decide)
  obtain ⟨wNeTile, hNeTileE, hNTOcg, hNTFat, hNTWu⟩ :=
    encodeNeConvTileWord_verifier_sound 0 fat (logNE - f - fat) (by omega) hFat hLog.2.2
  obtain ⟨wSrc1Cfg, hSrc1CfgE, hS1P, hS1Mode, hS1Dma, hS1W4, hS1P20, hS1W5, hS1P22, hS1HN, hS1HP⟩ :=
    encodeSrcPortCfgMulti_succeeds "src1Cfg" true false false false false false
  obtain ⟨wResCfg, hResCfgE, hRP, hRDma, hRMode, hRDir, hRW4, hRW5, hRP20, hRP22⟩ :=
    encodeResPortCfgMulti_succeeds true false direct
  obtain ⟨wSrc1Dep, hSrc1DepE, hSDCode, hSDTask, hSDDist, hSDK⟩ := c5_src1Dep_zero_roundTrip
  obtain ⟨wResDep, hResDepE, hRDCode, hRDTask, hRDDir⟩ := c5_resDep_roundTrip target direct
  obtain ⟨wOut2, hOut2E, hOut2F, hOut2T⟩ := c5_out2_zero_roundTrip
  obtain ⟨wNeScale, hNeScaleE, hNeScaleD, _, _⟩ := c5_neScale_one_ext
  obtain ⟨⟨wDw, hDwE, hDwD⟩, ⟨wOpRelu, hOpReluE, hORNS, hORR, hORL⟩⟩ := neAct_control_regs_sound false true false
  obtain ⟨_, ⟨wOpCopy, hOpCopyE, hOCNS, hOCR, hOCL⟩⟩ := neAct_control_regs_sound false false false
  obtain ⟨hdr, h0, h2, h8, hHdrE, hHdrEq, h0Tid, h0W, h2F, h2L, h8A, h8L, h8E⟩ :=
    encodeTaskHeaderMulti_9_sound target 0 totalWords (logNE + 1) true true 0 h4Override (by omega) hWords.1 hWords.2 (by omega)
  have hOutWritesE : outputStageWrites 0 = .ok #[
      { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
      { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
      { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }] := by
    unfold outputStageWrites
    have h0U : (0 : Nat).toUInt32 = 0 := rfl
    simp only [bind, Except.bind, pure, Except.pure, c5_natToU32Checked_ok 0 _ (by unfold maxU32Nat; omega), h0U, hOut2E]
  -- Useful conversions
  have hWinN : dims.w.toUInt32.toNat = dims.w := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hHinN : dims.h.toUInt32.toNat = dims.h := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hCinN : dims.c.toUInt32.toNat = dims.c := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hThN : th.toUInt32.toNat = th := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hFN : f.toUInt32.toNat = f := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hFatN : fat.toUInt32.toNat = fat := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hWuN : (logNE - f - fat).toUInt32.toNat = logNE - f - fat := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hShPN : shPref.toUInt32.toNat = shPref := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hShXN : shMax.toUInt32.toNat = shMax := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hLog1N : (logNE + 1).toUInt32.toNat = logNE + 1 := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hSrcBN : srcStageBase.toUInt32.toNat = srcStageBase := c5_u32_toNat_eq _ hSrcU32
  have hResBN : resStageBase.toUInt32.toNat = resStageBase := c5_u32_toNat_eq _ hResU32
  have hRowN : row.toUInt32.toNat = row := c5_u32_toNat_eq _ hRowU32
  have hUN : u.toUInt32.toNat = u := c5_u32_toNat_eq _ hUU32
  have hDmaRowN : (alignUp (2 * dims.w) 64).toUInt32.toNat = alignUp (2 * dims.w) 64 := c5_u32_toNat_eq _ hDmaRowU32
  have hDmaPlN : (dims.h * alignUp (2 * dims.w) 64).toUInt32.toNat = dims.h * alignUp (2 * dims.w) 64 := c5_u32_toNat_eq _ hDmaU32
  have hExtEq : (dims.c - 1) * (dims.h * alignUp (2 * dims.w) 64) + dims.h * alignUp (2 * dims.w) 64 =
      dims.c * (dims.h * alignUp (2 * dims.w) 64) := by
    cases hc : dims.c with | zero => omega | succ c' => simp [Nat.succ_mul]
  have hExtPos : dims.c * (dims.h * alignUp (2 * dims.w) 64) > 0 :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hNotInCap : ¬ (dims.c * (dims.h * alignUp (2 * dims.w) 64) > min inSurf.span.toNat inSurf.sect.size.toNat) := by omega
  have hNotOutCap : ¬ (dims.c * (dims.h * alignUp (2 * dims.w) 64) > min outSurf.span.toNat outSurf.sect.size.toNat) := by omega
  have hSrcCap : ¬ (srcStageBase + sz1 > l2CapacityBytes) := by omega
  have hTwu : t.wu = logNE - f - fat := rfl
  have hTstrip : t.stripWidth = stripW := rfl
  have hF16One : f16PosOne.toUInt32 = fp16OneBits := rfl
  have h0U : (0 : Nat).toUInt32 = 0 := rfl
  have hRowDef : 2 * min (alignUp dims.w 8) stripW = row := rfl
  have hUDef : dims.c * row = u := rfl
  have hDrowDef : 2 * min (alignUp dims.w 8) (max stripW 32) = drow := rfl
  have hDuDef : dims.c * drow = du := rfl
  -- Split `direct` so `du`/`drow` U32 bounds are available in the staged branch & array lengths are concrete!
  have hResCap : ¬ (resStageBase + neActDirectResBytes f fat > l2CapacityBytes) := by
    dsimp only [szRes] at hL2Fit'; rw [hDirEq] at hL2Fit'; simp only [↓reduceIte] at hL2Fit'; omega
  have hOlapF : (srcStageBase < resStageBase + neActDirectResBytes f fat ∧
      resStageBase < srcStageBase + sz1) → False := by
    intro ⟨ha, hb⟩; dsimp only [szRes] at hL2Fit'; rw [hDirEq] at hL2Fit'; simp only [↓reduceIte] at hL2Fit'; omega
  have hDirV : decide (target.profile.directThreshold fat shMax ≥ min 32 dims.w) = true := hDirEq
  have hDirGe : min 32 dims.w ≤ target.profile.directThreshold fat shMax := of_decide_eq_true hDirV
  let tdOut : TaskDesc := {
    taskId := 0, logNE := logNE, eneOverride := some (logNE + 1), header4Override := none,
    isFirst := true, isLast := true, liveL2Mask := 0,
    plainWrites :=
      #[{ byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin },
        { byteAddr := regCin, value := dims.c.toUInt32 },
        { byteAddr := regWout, value := wWin }, { byteAddr := regHout, value := wHin },
        { byteAddr := regCout, value := dims.c.toUInt32 },
        { byteAddr := regBatchN, value := 1 }, { byteAddr := regDwGroups, value := wDw },
        { byteAddr := regTH, value := wTH }, { byteAddr := regNeCommon, value := wNeCom },
        { byteAddr := regNeTile, value := wNeTile }, { byteAddr := regTargetCfg, value := targetCfgValue target },
        { byteAddr := regSrc1Cfg, value := wSrc1Cfg }, { byteAddr := regResCfg, value := wResCfg },
        { byteAddr := regNeOp, value := wOpRelu }, { byteAddr := regNeScale, value := wNeScale },
        { byteAddr := regSrc2Cfg, value := src2CfgValue },
        { byteAddr := regKernelStage, value := kernelStageNoKernValue },
        { byteAddr := regSrc1Base, value := srcStageBase.toUInt32 },
        { byteAddr := regSrc1ChanStride, value := row.toUInt32 },
        { byteAddr := regSrc1RowStride, value := u.toUInt32 },
        { byteAddr := regSrc1RowBytesA, value := u.toUInt32 },
        { byteAddr := regSrc1RowBytesB, value := u.toUInt32 },
        { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
        { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32 },
        { byteAddr := regSrc1DmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32 },
        { byteAddr := regSrc1Fmt, value := srcFmtWordP1 },
        { byteAddr := regResBase, value := resStageBase.toUInt32 },
        { byteAddr := regResDmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32 },
        { byteAddr := regResDmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32 },
        { byteAddr := regResFmt, value := resFmtWordP1 },
        { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
        { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
        { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }],
    barWrites := #[
      { baseByteAddr := regSrc1BaseLo, barSlot := inSlot, values := #[0, 0] },
      { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] },
      { baseByteAddr := regResBaseLo, barSlot := outSlot, values := #[0, 0] },
      { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }],
    kernelRelocs := #[]
  }
  have hTdE : emitNeActTask target 1 0 buffers pt sync (.act .relu) = .ok tdOut := by

    have hRes := emitNeActTask_act_eval target buffers dims logNE f fat shPref shMax th srcStageBase resStageBase
      direct .relu inSlot outSlot wWin wHin wDw wTH wNeCom wNeTile wSrc1Cfg wResCfg
      wOpRelu wNeScale wSrc1Dep wResDep wOut2 (Or.inl rfl)
      (by unfold maxU32Nat; omega) (by unfold maxU32Nat; omega)
      (by unfold maxU32Nat; omega) (by unfold maxU32Nat; omega)
      hSrcU32 hResU32 hRowU32 hUU32 (fun h => by rw [hDirEq] at h; cases h) (fun h => by rw [hDirEq] at h; cases h) hDmaRowU32 hDmaU32
      hWinE hHinE hDwE hTHE hNeComE hNeTileE hSrc1CfgE hResCfgE hOpReluE hNeScaleE hSrc1DepE hResDepE hOutWritesE
    rw [hRes]; apply congrArg Except.ok
    simp only [tdOut, hDirEq, show (NeActSpec.relu == .copy) = false from rfl,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, TaskDesc.mk.injEq, true_and, and_true]
    apply Array.toList_inj.mp; simp only [Array.toList_append, List.cons_append, List.nil_append]; rfl
  suffices hVer : ∃ l2 dr sy, verifyNeActTaskMulti 1 false false info (decodedTaskOfTaskDesc tdOut hdr payloadOff) =
      .ok { taskIndex := 0, kind := .neAct, engine := .ne, isNeCompute := false,
            liveL2Mask := 0, l2Accesses := l2, dramAccesses := dr, sync := sy } by
    obtain ⟨l2, dr, sy, hVer⟩ := hVer
    exact ⟨tdOut, hdr, _, hTdE, hHdrE, hVer, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩; rotate_left 3
  let wsActD : Array DecodedWrite :=
    #[{ byteAddr := regWin, value := wWin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regWin },
      { byteAddr := regHin, value := wHin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regHin },
      { byteAddr := regCin, value := dims.c.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regCin },
      { byteAddr := regWout, value := wWin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regWout },
      { byteAddr := regHout, value := wHin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regHout },
      { byteAddr := regCout, value := dims.c.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regCout },
      { byteAddr := regBatchN, value := 1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regBatchN },
      { byteAddr := regDwGroups, value := wDw, barSlot := none, recordLen := 1, payloadOffset := payloadOff regDwGroups },
      { byteAddr := regTH, value := wTH, barSlot := none, recordLen := 1, payloadOffset := payloadOff regTH },
      { byteAddr := regNeCommon, value := wNeCom, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeCommon },
      { byteAddr := regNeTile, value := wNeTile, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeTile },
      { byteAddr := regTargetCfg, value := targetCfgValue target, barSlot := none, recordLen := 1, payloadOffset := payloadOff regTargetCfg },
      { byteAddr := regSrc1Cfg, value := wSrc1Cfg, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Cfg },
      { byteAddr := regResCfg, value := wResCfg, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResCfg },
      { byteAddr := regNeOp, value := wOpRelu, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeOp },
      { byteAddr := regNeScale, value := wNeScale, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeScale },
      { byteAddr := regSrc2Cfg, value := src2CfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc2Cfg },
      { byteAddr := regKernelStage, value := kernelStageNoKernValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regKernelStage },
      { byteAddr := regSrc1Base, value := srcStageBase.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Base },
      { byteAddr := regSrc1ChanStride, value := row.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1ChanStride },
      { byteAddr := regSrc1RowStride, value := u.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowStride },
      { byteAddr := regSrc1RowBytesA, value := u.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowBytesA },
      { byteAddr := regSrc1RowBytesB, value := u.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowBytesB },
      { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaCfg },
      { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaRowStride },
      { byteAddr := regSrc1DmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaPlaneStride },
      { byteAddr := regSrc1Fmt, value := srcFmtWordP1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Fmt },
      { byteAddr := regResBase, value := resStageBase.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResBase },
      { byteAddr := regResDmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaRowStride },
      { byteAddr := regResDmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaPlaneStride },
      { byteAddr := regResFmt, value := resFmtWordP1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResFmt },
      { byteAddr := regOut0, value := out0Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut0 },
      { byteAddr := regOut1, value := out1Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut1 },
      { byteAddr := regOut2, value := wOut2, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut2 },
      { byteAddr := regOut3, value := out3Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut3 },
      { byteAddr := regOut4, value := out4Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut4 },
      { byteAddr := regOut5, value := out5Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut5 },
      { byteAddr := regSrc1BaseLo, value := 0, barSlot := some inSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseLo },
      { byteAddr := regSrc1BaseHi, value := 0, barSlot := some inSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseHi },
      { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep },
      { byteAddr := regResBaseLo, value := 0, barSlot := some outSlot, recordLen := 2, payloadOffset := payloadOff regResBaseLo },
      { byteAddr := regResBaseHi, value := 0, barSlot := some outSlot, recordLen := 2, payloadOffset := payloadOff regResBaseHi },
      { byteAddr := regResDep, value := wResDep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regResDep }]
  let wsO : Array DecodedWrite := wsActD
  have hWsDef : wsO = wsActD := rfl
  clear_value wsO
  have hAddrs : wsO.toList.map (·.byteAddr) = actDirectAddrs := by rw [hWsDef]; rfl
  let tAct : DecodedTask :=
    { taskIndex := 0, startOffset := 0,
      header := #[h0, 0, h2, 0, taskHeaderWord4Multi target true true, 0, 0, 0, h8],
      writes := wsO }
  have hTaskEq : decodedTaskOfTaskDesc tdOut hdr payloadOff = tAct := by
    unfold decodedTaskOfTaskDesc decodedWritesOfTaskDesc
    dsimp only [tAct]; rw [hWsDef]
    rw [hHdrEq]; dsimp only [tdOut, h4Override]; rw [c5_barFoldl_4_2121]
    simp only [List.map_toArray, List.map_cons, List.map_nil]; rfl
  rw [hTaskEq]; unfold verifyNeActTaskMulti; rw [hTgt]
  refine c5_bind_ok (c5_vVerifyTaskHeader9_single_ok target tAct false true _ h0 h2 (taskHeaderWord4Multi target true true) h8
    totalWords (logNE + 1) rfl rfl (by simpa using h0Tid) h0W (c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)) hWords
    (by simpa using h2F) (by simpa using h2L) (Or.inl rfl) h8A (by simpa using h8L) (by simpa using h8E) hLog1N
    ⟨(fun h => by cases h), (fun _ => by omega)⟩) ?_
  refine c5_bind_ok (c5_vCheckNoDuplicateWrites_ok wsO _ (by rw [hAddrs]; decide)) ?_
  refine c5_if_neg_ok (c5_isSome_list_false wsO regConvCfg (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regDwGroups "dwGroups" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok hDwD ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regWin "Win" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regHin "Hin" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regCin "Cin" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regWout "Wout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regHout "Hout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regCout "Cout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regTH "TH" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeCommon "neCommon" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeTile "neTile" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regTargetCfg "targetCfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_let_batchN_one_ok wsO (by rw [hWsDef]; rfl) rfl ?_
  refine c5_bind_ok hWinD ?_
  refine c5_bind_ok hHinD ?_
  refine c5_bind_ok (c5_dim16_rename hWinD) ?_
  refine c5_bind_ok (c5_dim16_rename hHinD) ?_
  refine c5_bind_ok hTHD ?_
  refine c5_if_neg_ok (by change ¬ (dims.w.toUInt32.toNat == 0 || dims.h.toUInt32.toNat == 0 || dims.c.toUInt32.toNat == 0) = true; simp [hWinN, hHinN, hCinN]; omega) ?_
  refine c5_if_neg_ok (by change ¬ (dims.w.toUInt32.toNat != dims.w.toUInt32.toNat || dims.h.toUInt32.toNat != dims.h.toUInt32.toNat || dims.c.toUInt32.toNat != dims.c.toUInt32.toNat) = true; simp) ?_
  refine c5_if_neg_ok (by simp [hThN, hHinN]; omega) ?_
  refine c5_if_neg_ok (by change ¬ (targetCfgValue target != targetCfgValue target) = true; simp) ?_
  refine c5_bind_ok hNCKind ?_
  refine c5_bind_ok hNCShP ?_
  refine c5_bind_ok hNCShM ?_
  refine c5_bind_ok hNCShX ?_
  refine c5_bind_ok hNCF ?_
  refine c5_bind_ok hNCW ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hShPN, hShXN]; omega) ?_
  refine c5_bind_ok hNTOcg ?_
  refine c5_bind_ok hNTFat ?_
  refine c5_bind_ok hNTWu ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by
    simp only [hFatN, hWuN, hFN, Nat.add_sub_cancel]; simp; omega) ?_
  refine c5_if_neg_ok (by
    simp only [hFatN, hShPN]; change ¬ (stripW < 8 || stripW > 256) = true; simp; omega) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Cfg "src1Cfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_vDecodeSrcPortCfg_first_ok _ "src1Cfg" wSrc1Cfg _ hS1Mode hS1HN hS1HP hS1W4 hS1W5 hS1Dma hS1P hS1P20 hS1P22) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc2Cfg "src2Cfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResCfg "resCfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_vDecodeResPortCfg_first_last_ok wResCfg true _ hRMode (by rw [hDirEq] at hRDir; exact hRDir) hRW4 hRW5 hRDma hRP hRP20 hRP22) ?_
  refine c5_bind_ok (c5_resolveBasePair_ok info wsO regSrc1BaseLo regSrc1BaseHi _ _ _ _ _ inSlot (.surface inSurf) (c5_find_list_some (by rw [hWsDef]; rfl)) (c5_find_list_some (by rw [hWsDef]; rfl)) rfl rfl hBarIn) ?_
  refine c5_if_neg_ok (by rw [hInDir]; decide) ?_
  refine c5_if_neg_ok (by simp [hInN]) ?_
  refine c5_if_neg_ok (by simp [hInC, hInW, hCinN, hHinN, hWinN]; omega) ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok (c5_resolveBasePair_ok info wsO regResBaseLo regResBaseHi _ _ _ _ _ outSlot (.surface outSurf) (c5_find_list_some (by rw [hWsDef]; rfl)) (c5_find_list_some (by rw [hWsDef]; rfl)) rfl rfl hBarOut) ?_
  refine c5_if_neg_ok (by rw [hOutDir]; decide) ?_
  refine c5_if_neg_ok (by simp [hOutN]) ?_
  refine c5_if_neg_ok (by simp [hOutC, hOutW, hCinN, hHinN, hWinN]; omega) ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeOp "neOp" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok hORNS ?_
  refine c5_bind_ok hORR ?_
  refine c5_bind_ok hORL ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeScale "neScale" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok hNeScaleD ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (c5_vCheckOmitted_ok wsO _ _ _ (by rw [hAddrs]; decide)) ?_
  refine c5_bind_ok (c5_vVerifyKernelStageMulti_noKern_ok wsO _ _ (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  refine c5_bind_ok (c5_vCheckOmitted_ok wsO _ _ _ (by rw [hAddrs]; decide)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Base "src1Base" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1ChanStride "src1ChanStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowStride "src1RowStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowBytesA "src1RowBytesA" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowBytesB "src1RowBytesB" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by
    change ¬ (row.toUInt32.toNat != 2 * min (alignUp dims.w.toUInt32.toNat 8) (((128 : Nat) <<< fat.toUInt32.toNat) >>> shPref.toUInt32.toNat))
    rw [hRowN, hWinN, hFatN, hShPN]; simp [row, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ ((u.toUInt32.toNat < dims.c.toUInt32.toNat * (2 * min (alignUp dims.w.toUInt32.toNat 8) (((128 : Nat) <<< fat.toUInt32.toNat) >>> shPref.toUInt32.toNat)) ||
               (u.toUInt32.toNat - dims.c.toUInt32.toNat * (2 * min (alignUp dims.w.toUInt32.toNat 8) (((128 : Nat) <<< fat.toUInt32.toNat) >>> shPref.toUInt32.toNat))) % 16 != 0) = true)
    rw [hUN, hCinN, hWinN, hFatN, hShPN]; simp [u, row, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ ((u.toUInt32.toNat != dims.c.toUInt32.toNat * (2 * min (alignUp dims.w.toUInt32.toNat 8) (((128 : Nat) <<< fat.toUInt32.toNat) >>> shPref.toUInt32.toNat)) ||
               u.toUInt32.toNat != dims.c.toUInt32.toNat * (2 * min (alignUp dims.w.toUInt32.toNat 8) (((128 : Nat) <<< fat.toUInt32.toNat) >>> shPref.toUInt32.toNat))) = true)
    rw [hUN, hCinN, hWinN, hFatN, hShPN]; simp [u, row, stripW]) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResBase "resBase" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by
    change ¬ (true != decide (min 32 dims.w.toUInt32.toNat ≤ target.profile.directThreshold fat.toUInt32.toNat shMax.toUInt32.toNat))
    simp [hWinN, hFatN, hShXN, hDirGe]) ?_
  refine c5_if_pos_ok (by decide) ?_
  refine c5_bind_ok (c5_vCheckOmitted_ok wsO _ _ _ (by rw [hAddrs]; decide)) ?_
  refine c5_bind_ok (c5_vCheckTaskL2Accesses_2_ok _ _ _
    (by simp only [hSrcBN, hThN, hUN]; exact Nat.lt_add_of_pos_right hSz1Pos)
    (by simp only [hSrcBN, hThN, hUN]; exact Nat.not_lt.mp hSrcCap) (by simp only [hSrcBN]; exact hSrcBase64)
    (by change resStageBase.toUInt32.toNat < resStageBase.toUInt32.toNat + ((1 : Nat) <<< (f.toUInt32.toNat + fat.toUInt32.toNat)) * 512
        simp only [hResBN, hFN, hFatN]; exact Nat.lt_add_of_pos_right hDirResPos)
    (by change resStageBase.toUInt32.toNat + ((1 : Nat) <<< (f.toUInt32.toNat + fat.toUInt32.toNat)) * 512 ≤ l2CapacityBytes
        simp only [hResBN, hFN, hFatN]; exact Nat.not_lt.mp hResCap)
    (by simp only [hResBN]; exact hResBase64)
    (by change srcStageBase.toUInt32.toNat + th.toUInt32.toNat * u.toUInt32.toNat ≤ resStageBase.toUInt32.toNat ∨
               resStageBase.toUInt32.toNat + ((1 : Nat) <<< (f.toUInt32.toNat + fat.toUInt32.toNat)) * 512 ≤ srcStageBase.toUInt32.toNat
        simp only [hSrcBN, hResBN, hThN, hUN, hFN, hFatN]
        have hD := hL2Fit'.2.2; dsimp only [szRes, sz1] at hD; rw [hDirEq] at hD; simp only [↓reduceIte] at hD
        exact hD)) ?_
  refine c5_bind_ok (c5_vDecodeSrcDep_first_ok info wsO regSrc1Dep regSrc1DmaCfg "src1Dep" "src1DmaCfg" s!"task {tAct.taskIndex} (NE act)"
    { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep }
    { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaCfg } hBar0 (c5_find_list_some (by rw [hWsDef]; rfl)) rfl hSDCode hSDTask hSDDist hSDK (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Fmt "src1Fmt" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (c5_vVerifyDmaStridesAndBounds_ok wsO dims.c.toUInt32.toNat dims.h.toUInt32.toNat dims.w.toUInt32.toNat _ (min inSurf.span.toNat inSurf.sect.size.toNat) true
    regSrc1DmaRowStride regSrc1DmaPlaneStride "src1DmaRowStride" "src1DmaPlaneStride" "input DMA" s!"surface '{inSurf.shortName}'" s!"task {tAct.taskIndex} (NE act)"
    { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaRowStride }
    { byteAddr := regSrc1DmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaPlaneStride }
    (alignUp (2 * dims.w) 64) (dims.h * alignUp (2 * dims.w) 64)
    (by rw [hCinN]; exact hC.1) (by rw [hHinN]; exact hH.1) (by dsimp only; decide) (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaRowN (by rw [hWinN]; exact hDmaRowGe) hDmaRow64 (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaPlN (by rw [hHinN]; exact Nat.le_refl _)
    (by rw [hCinN, hHinN, hExtEq]; exact hExtPos) (by rw [hCinN, hHinN, hExtEq]; exact hInCap) (fun _ _ _ => by simp [hHinN])) ?_
  refine c5_bind_ok hBar0 ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResDep "resDep" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok hRDCode ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok hRDTask ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok hRDDir ?_
  refine c5_if_neg_ok (by simp [hDirEq]) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResFmt "resFmt" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (c5_vVerifyDmaStridesAndBounds_ok wsO dims.c.toUInt32.toNat dims.h.toUInt32.toNat dims.w.toUInt32.toNat _ (min outSurf.span.toNat outSurf.sect.size.toNat) true
    regResDmaRowStride regResDmaPlaneStride "resDmaRowStride" "resDmaPlaneStride" "output DMA" s!"surface '{outSurf.shortName}'" s!"task {tAct.taskIndex} (NE act)"
    { byteAddr := regResDmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaRowStride }
    { byteAddr := regResDmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaPlaneStride }
    (alignUp (2 * dims.w) 64) (dims.h * alignUp (2 * dims.w) 64)
    (by rw [hCinN]; exact hC.1) (by rw [hHinN]; exact hH.1) (by dsimp only; decide) (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaRowN (by rw [hWinN]; exact hDmaRowGe) hDmaRow64 (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaPlN (by rw [hHinN]; exact Nat.le_refl _)
    (by rw [hCinN, hHinN, hExtEq]; exact hExtPos) (by rw [hCinN, hHinN, hExtEq]; exact hOutCap) (fun _ _ _ => by simp [hHinN])) ?_
  refine c5_bind_ok (c5_vVerifyOutputStageMulti_last_ok wsO _
  { byteAddr := regOut0, value := out0Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut0 }
  { byteAddr := regOut1, value := out1Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut1 }
  { byteAddr := regOut2, value := wOut2, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut2 }
  { byteAddr := regOut3, value := out3Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut3 }
  { byteAddr := regOut4, value := out4Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut4 }
  { byteAddr := regOut5, value := out5Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut5 } (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) hOut2F hOut2T (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  refine c5_bind_ok (c5_vCheckAllowedRegs_ok wsO _ _ (by rw [hAddrs]; simp only [Array.toList_append, Array.toList_push, List.cons_append, List.nil_append]; decide)) ?_
  rfl

set_option maxHeartbeats 800000 in
theorem emitNeActTask_verifyNeActTaskMulti_direct_copy
    (target : Target) (buffers : Array BufferStorage)
    (dims : TensorDims) (logNE f fat shPref shMax th srcStageBase resStageBase totalWords : Nat)
    (inSlot outSlot : UInt8)
    (inSurf outSurf : ValidatedSurface) (info : HwxInfo) (payloadOff : Nat → Nat)
    (hTgt : info.target = target)
    (hC : 1 ≤ dims.c ∧ dims.c ≤ 65535)
    (hH : 1 ≤ dims.h ∧ dims.h ≤ 65535)
    (hW : 1 ≤ dims.w ∧ dims.w ≤ 65535)
    (hF : f ≤ 4) (hFat : fat ≤ 1) (hLog : f + fat ≤ logNE ∧ logNE ≤ 4 ∧ logNE - f - fat ≤ 3)
    (hSh : shPref ≤ shMax ∧ shMax ≤ 4)
    (hTh : 1 ≤ th ∧ th ≤ dims.h)
    (hWords : 9 ≤ totalWords ∧ totalWords ≤ 0x7ff)
    (hBar0 : resolveBarTarget info barSlotConfigZero = .ok .configZero)
    (hBarIn : resolveBarTarget info inSlot = .ok (.surface inSurf))
    (hBarOut : resolveBarTarget info outSlot = .ok (.surface outSurf))
    (hInDir : inSurf.direction = .input) (hInN : inSurf.n = 1)
    (hInC : inSurf.channels.toNat = dims.c) (hInH : dims.h ≤ inSurf.height.toNat) (hInW : inSurf.width.toNat = dims.w)
    (hOutDir : outSurf.direction = .output) (hOutN : outSurf.n = 1)
    (hOutC : outSurf.channels.toNat = dims.c) (hOutH : dims.h ≤ outSurf.height.toNat) (hOutW : outSurf.width.toNat = dims.w)
    (hInCap : dims.c * (dims.h * alignUp (2 * dims.w) 64) ≤ min inSurf.span.toNat inSurf.sect.size.toNat)
    (hOutCap : dims.c * (dims.h * alignUp (2 * dims.w) 64) ≤ min outSurf.span.toNat outSurf.sect.size.toNat)
    (hDmaU32 : dims.h * alignUp (2 * dims.w) 64 ≤ maxU32Nat)
    (hSrcBase64 : srcStageBase % 64 = 0) (hResBase64 : resStageBase % 64 = 0)
    (hL2Fit :
      let stripW := ((128 : Nat) <<< fat) >>> shPref
      let row := 2 * min (alignUp dims.w 8) stripW
      let u := dims.c * row
      let sz1 := th * u
      let direct := target.profile.directThreshold fat shMax ≥ min 32 dims.w
      let drow := 2 * min (alignUp dims.w 8) (max stripW 32)
      let du := dims.c * drow
      let szRes := if direct then neActDirectResBytes f fat else th * du
      srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase))
    (hDirEq0 : decide (target.profile.directThreshold fat shMax ≥ min 32 dims.w) = true) :
    let direct : Bool := decide (target.profile.directThreshold fat shMax ≥ min 32 dims.w)
    let t : NeActTiling := {
      logNE := logNE, f := f, fat := fat, shPref := shPref, shMax := shMax, tileHeight := th
    }
    let lp : NeActTaskPlan := {
      tiling := t, direct := direct, srcStageBase := srcStageBase, resStageBase := resStageBase, l2TaskPeak := 0
    }
    let sh4 : Shape4D := { n := 1, c := dims.c, h := dims.h, w := dims.w }
    let pt : PreparedEmitTask := {
      task := {
        id := 0, name := "neAct", logicalId := "neAct", opKind := "neAct",
        engine := .ne, isNeCompute := false, op := .neAct (.act NeActSpec.copy) none 0,
        tilePlan := .neAct lp none, inputs := #[0], output := 1, outShape := sh4
      },
      src1Storage := .surface 0 .input inSlot 0 {} sh4,
      src2Storage? := none,
      resStorage := .surface 1 .output outSlot 0 {} sh4,
      l2Accesses := #[], dramAccesses := #[], hasSrc1Dma := true, hasSrc2Dma := false
    }
    let sync : TaskSyncInfo := { hasSrc1Dma := true }
    let h4Override : Option UInt32 := if NeActSpec.copy == .copy then some taskHeaderWord4CopyConst else none
    ∃ td hdr fp,
      emitNeActTask target 1 0 buffers pt sync (.act NeActSpec.copy) = .ok td ∧
      encodeTaskHeaderMulti target 0 totalWords (logNE + 1) true true 0 h4Override none = .ok hdr ∧
      verifyNeActTaskMulti 1 false false info (decodedTaskOfTaskDesc td hdr payloadOff) = .ok fp ∧
      fp.kind = .neAct ∧ fp.engine = .ne ∧ fp.taskIndex = 0 := by
  intro direct t lp sh4 pt sync h4Override
  have hDirEq : direct = true := hDirEq0
  let stripW := ((128 : Nat) <<< fat) >>> shPref
  let row := 2 * min (alignUp dims.w 8) stripW
  let u := dims.c * row
  let sz1 := th * u
  let drow := 2 * min (alignUp dims.w 8) (max stripW 32)
  let du := dims.c * drow
  let szRes := if direct then neActDirectResBytes f fat else th * du
  have hStripB : 8 ≤ stripW ∧ stripW ≤ 256 := c5_stripW_bounds fat shPref hFat (by omega)
  have hRowPos : row > 0 := by
    dsimp only [row]; have h1 := c5_alignUp_8_ge dims.w; omega
  have hDrowPos : drow > 0 := by
    dsimp only [drow]; have h1 := c5_alignUp_8_ge dims.w; omega
  have hUPos : u > 0 := Nat.mul_pos (by omega) hRowPos
  have hDuPos : du > 0 := Nat.mul_pos (by omega) hDrowPos
  have hSz1Pos : sz1 > 0 := Nat.mul_pos (by omega) hUPos
  have hDirResPos : neActDirectResBytes f fat > 0 := by
    unfold neActDirectResBytes
    have hpow : 0 < (1 : Nat) <<< (f + fat) := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
    exact Nat.mul_pos hpow (by omega)
  have hSzResPos : szRes > 0 := by
    dsimp only [szRes]; rw [hDirEq]; simp only [↓reduceIte]; exact hDirResPos
  have hL2Fit' : srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase) := by
    simpa [direct, stripW, row, u, sz1, drow, du, szRes] using hL2Fit
  have hSrcU32 : srcStageBase ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hResU32 : resStageBase ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hULeSz1 : u ≤ sz1 := Nat.le_mul_of_pos_left u (by omega)
  have hUU32 : u ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hRowLeU : row ≤ u := Nat.le_mul_of_pos_left row (by omega)
  have hRowU32 : row ≤ maxU32Nat := by omega
  have hDmaRowGe : 2 * dims.w ≤ alignUp (2 * dims.w) 64 := c5_alignUp_64_ge (2 * dims.w)
  have hDmaRow64 : alignUp (2 * dims.w) 64 % 64 = 0 := c5_alignUp_64_dvd (2 * dims.w)
  have hDmaRowU32 : alignUp (2 * dims.w) 64 ≤ maxU32Nat := by
    have : alignUp (2 * dims.w) 64 ≤ dims.h * alignUp (2 * dims.w) 64 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- Encode all register words
  obtain ⟨wWin, hWinE, hWinD⟩ := c5_dim16_roundTrip "Win" dims.w (by omega)
  obtain ⟨wHin, hHinE, hHinD⟩ := c5_dim16_roundTrip "Hin" dims.h (by omega)
  obtain ⟨wTH, hTHE, hTHD⟩ := c5_dim16_roundTrip "TH" th (by omega)
  obtain ⟨wNeCom, hNeComE, hNCKind, hNCShP, hNCShM, hNCShX, hNCF, hNCW⟩ :=
    encodeNeConvCommonWord_verifier_sound shPref shMax f 0 hSh.1 hSh.2 hF (by decide)
  obtain ⟨wNeTile, hNeTileE, hNTOcg, hNTFat, hNTWu⟩ :=
    encodeNeConvTileWord_verifier_sound 0 fat (logNE - f - fat) (by omega) hFat hLog.2.2
  obtain ⟨wSrc1Cfg, hSrc1CfgE, hS1P, hS1Mode, hS1Dma, hS1W4, hS1P20, hS1W5, hS1P22, hS1HN, hS1HP⟩ :=
    encodeSrcPortCfgMulti_succeeds "src1Cfg" true false false false false false
  obtain ⟨wResCfg, hResCfgE, hRP, hRDma, hRMode, hRDir, hRW4, hRW5, hRP20, hRP22⟩ :=
    encodeResPortCfgMulti_succeeds true false direct
  obtain ⟨wSrc1Dep, hSrc1DepE, hSDCode, hSDTask, hSDDist, hSDK⟩ := c5_src1Dep_zero_roundTrip
  obtain ⟨wResDep, hResDepE, hRDCode, hRDTask, hRDDir⟩ := c5_resDep_roundTrip target direct
  obtain ⟨wOut2, hOut2E, hOut2F, hOut2T⟩ := c5_out2_zero_roundTrip
  obtain ⟨wNeScale, hNeScaleE, hNeScaleD, _, _⟩ := c5_neScale_one_ext
  obtain ⟨⟨wDw, hDwE, hDwD⟩, ⟨wOpRelu, hOpReluE, hORNS, hORR, hORL⟩⟩ := neAct_control_regs_sound false true false
  obtain ⟨_, ⟨wOpCopy, hOpCopyE, hOCNS, hOCR, hOCL⟩⟩ := neAct_control_regs_sound false false false
  obtain ⟨hdr, h0, h2, h8, hHdrE, hHdrEq, h0Tid, h0W, h2F, h2L, h8A, h8L, h8E⟩ :=
    encodeTaskHeaderMulti_9_sound target 0 totalWords (logNE + 1) true true 0 h4Override (by omega) hWords.1 hWords.2 (by omega)
  have hOutWritesE : outputStageWrites 0 = .ok #[
      { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
      { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
      { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }] := by
    unfold outputStageWrites
    have h0U : (0 : Nat).toUInt32 = 0 := rfl
    simp only [bind, Except.bind, pure, Except.pure, c5_natToU32Checked_ok 0 _ (by unfold maxU32Nat; omega), h0U, hOut2E]
  -- Useful conversions
  have hWinN : dims.w.toUInt32.toNat = dims.w := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hHinN : dims.h.toUInt32.toNat = dims.h := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hCinN : dims.c.toUInt32.toNat = dims.c := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hThN : th.toUInt32.toNat = th := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hFN : f.toUInt32.toNat = f := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hFatN : fat.toUInt32.toNat = fat := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hWuN : (logNE - f - fat).toUInt32.toNat = logNE - f - fat := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hShPN : shPref.toUInt32.toNat = shPref := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hShXN : shMax.toUInt32.toNat = shMax := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hLog1N : (logNE + 1).toUInt32.toNat = logNE + 1 := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hSrcBN : srcStageBase.toUInt32.toNat = srcStageBase := c5_u32_toNat_eq _ hSrcU32
  have hResBN : resStageBase.toUInt32.toNat = resStageBase := c5_u32_toNat_eq _ hResU32
  have hRowN : row.toUInt32.toNat = row := c5_u32_toNat_eq _ hRowU32
  have hUN : u.toUInt32.toNat = u := c5_u32_toNat_eq _ hUU32
  have hDmaRowN : (alignUp (2 * dims.w) 64).toUInt32.toNat = alignUp (2 * dims.w) 64 := c5_u32_toNat_eq _ hDmaRowU32
  have hDmaPlN : (dims.h * alignUp (2 * dims.w) 64).toUInt32.toNat = dims.h * alignUp (2 * dims.w) 64 := c5_u32_toNat_eq _ hDmaU32
  have hExtEq : (dims.c - 1) * (dims.h * alignUp (2 * dims.w) 64) + dims.h * alignUp (2 * dims.w) 64 =
      dims.c * (dims.h * alignUp (2 * dims.w) 64) := by
    cases hc : dims.c with | zero => omega | succ c' => simp [Nat.succ_mul]
  have hExtPos : dims.c * (dims.h * alignUp (2 * dims.w) 64) > 0 :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hNotInCap : ¬ (dims.c * (dims.h * alignUp (2 * dims.w) 64) > min inSurf.span.toNat inSurf.sect.size.toNat) := by omega
  have hNotOutCap : ¬ (dims.c * (dims.h * alignUp (2 * dims.w) 64) > min outSurf.span.toNat outSurf.sect.size.toNat) := by omega
  have hSrcCap : ¬ (srcStageBase + sz1 > l2CapacityBytes) := by omega
  have hTwu : t.wu = logNE - f - fat := rfl
  have hTstrip : t.stripWidth = stripW := rfl
  have hF16One : f16PosOne.toUInt32 = fp16OneBits := rfl
  have h0U : (0 : Nat).toUInt32 = 0 := rfl
  have hRowDef : 2 * min (alignUp dims.w 8) stripW = row := rfl
  have hUDef : dims.c * row = u := rfl
  have hDrowDef : 2 * min (alignUp dims.w 8) (max stripW 32) = drow := rfl
  have hDuDef : dims.c * drow = du := rfl
  -- Split `direct` so `du`/`drow` U32 bounds are available in the staged branch & array lengths are concrete!
  have hResCap : ¬ (resStageBase + neActDirectResBytes f fat > l2CapacityBytes) := by
    dsimp only [szRes] at hL2Fit'; rw [hDirEq] at hL2Fit'; simp only [↓reduceIte] at hL2Fit'; omega
  have hOlapF : (srcStageBase < resStageBase + neActDirectResBytes f fat ∧
      resStageBase < srcStageBase + sz1) → False := by
    intro ⟨ha, hb⟩; dsimp only [szRes] at hL2Fit'; rw [hDirEq] at hL2Fit'; simp only [↓reduceIte] at hL2Fit'; omega
  have hDirV : decide (target.profile.directThreshold fat shMax ≥ min 32 dims.w) = true := hDirEq
  have hDirGe : min 32 dims.w ≤ target.profile.directThreshold fat shMax := of_decide_eq_true hDirV
  let tdOut : TaskDesc := {
    taskId := 0, logNE := logNE, eneOverride := some (logNE + 1), header4Override := some taskHeaderWord4CopyConst,
    isFirst := true, isLast := true, liveL2Mask := 0,
    plainWrites :=
      #[{ byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin },
        { byteAddr := regCin, value := dims.c.toUInt32 },
        { byteAddr := regWout, value := wWin }, { byteAddr := regHout, value := wHin },
        { byteAddr := regCout, value := dims.c.toUInt32 },
        { byteAddr := regBatchN, value := 1 }, { byteAddr := regDwGroups, value := wDw },
        { byteAddr := regTH, value := wTH }, { byteAddr := regNeCommon, value := wNeCom },
        { byteAddr := regNeTile, value := wNeTile }, { byteAddr := regTargetCfg, value := targetCfgValue target },
        { byteAddr := regSrc1Cfg, value := wSrc1Cfg }, { byteAddr := regResCfg, value := wResCfg },
        { byteAddr := regNeOp, value := wOpCopy }, { byteAddr := regNeScale, value := wNeScale },
        { byteAddr := regSrc2Cfg, value := src2CfgValue },
        { byteAddr := regKernelStage, value := kernelStageNoKernValue },
        { byteAddr := regSrc1Base, value := srcStageBase.toUInt32 },
        { byteAddr := regSrc1ChanStride, value := row.toUInt32 },
        { byteAddr := regSrc1RowStride, value := u.toUInt32 },
        { byteAddr := regSrc1RowBytesA, value := u.toUInt32 },
        { byteAddr := regSrc1RowBytesB, value := u.toUInt32 },
        { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
        { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32 },
        { byteAddr := regSrc1DmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32 },
        { byteAddr := regSrc1Fmt, value := srcFmtWordP1 },
        { byteAddr := regResBase, value := resStageBase.toUInt32 },
        { byteAddr := regResDmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32 },
        { byteAddr := regResDmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32 },
        { byteAddr := regResFmt, value := resFmtWordP1 },
        { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
        { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
        { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }],
    barWrites := #[
      { baseByteAddr := regSrc1BaseLo, barSlot := inSlot, values := #[0, 0] },
      { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] },
      { baseByteAddr := regResBaseLo, barSlot := outSlot, values := #[0, 0] },
      { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }],
    kernelRelocs := #[]
  }
  have hTdE : emitNeActTask target 1 0 buffers pt sync (.act .copy) = .ok tdOut := by

    have hRes := emitNeActTask_act_eval target buffers dims logNE f fat shPref shMax th srcStageBase resStageBase
      direct .copy inSlot outSlot wWin wHin wDw wTH wNeCom wNeTile wSrc1Cfg wResCfg
      wOpCopy wNeScale wSrc1Dep wResDep wOut2 (Or.inr rfl)
      (by unfold maxU32Nat; omega) (by unfold maxU32Nat; omega)
      (by unfold maxU32Nat; omega) (by unfold maxU32Nat; omega)
      hSrcU32 hResU32 hRowU32 hUU32 (fun h => by rw [hDirEq] at h; cases h) (fun h => by rw [hDirEq] at h; cases h) hDmaRowU32 hDmaU32
      hWinE hHinE hDwE hTHE hNeComE hNeTileE hSrc1CfgE hResCfgE hOpCopyE hNeScaleE hSrc1DepE hResDepE hOutWritesE
    rw [hRes]; apply congrArg Except.ok
    simp only [tdOut, hDirEq, show (NeActSpec.copy == .copy) = true from rfl,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, TaskDesc.mk.injEq, true_and, and_true]
    apply Array.toList_inj.mp; simp only [Array.toList_append, List.cons_append, List.nil_append]; rfl
  suffices hVer : ∃ l2 dr sy, verifyNeActTaskMulti 1 false false info (decodedTaskOfTaskDesc tdOut hdr payloadOff) =
      .ok { taskIndex := 0, kind := .neAct, engine := .ne, isNeCompute := false,
            liveL2Mask := 0, l2Accesses := l2, dramAccesses := dr, sync := sy } by
    obtain ⟨l2, dr, sy, hVer⟩ := hVer
    exact ⟨tdOut, hdr, _, hTdE, hHdrE, hVer, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩; rotate_left 3
  let wsActD : Array DecodedWrite :=
    #[{ byteAddr := regWin, value := wWin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regWin },
      { byteAddr := regHin, value := wHin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regHin },
      { byteAddr := regCin, value := dims.c.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regCin },
      { byteAddr := regWout, value := wWin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regWout },
      { byteAddr := regHout, value := wHin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regHout },
      { byteAddr := regCout, value := dims.c.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regCout },
      { byteAddr := regBatchN, value := 1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regBatchN },
      { byteAddr := regDwGroups, value := wDw, barSlot := none, recordLen := 1, payloadOffset := payloadOff regDwGroups },
      { byteAddr := regTH, value := wTH, barSlot := none, recordLen := 1, payloadOffset := payloadOff regTH },
      { byteAddr := regNeCommon, value := wNeCom, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeCommon },
      { byteAddr := regNeTile, value := wNeTile, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeTile },
      { byteAddr := regTargetCfg, value := targetCfgValue target, barSlot := none, recordLen := 1, payloadOffset := payloadOff regTargetCfg },
      { byteAddr := regSrc1Cfg, value := wSrc1Cfg, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Cfg },
      { byteAddr := regResCfg, value := wResCfg, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResCfg },
      { byteAddr := regNeOp, value := wOpCopy, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeOp },
      { byteAddr := regNeScale, value := wNeScale, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeScale },
      { byteAddr := regSrc2Cfg, value := src2CfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc2Cfg },
      { byteAddr := regKernelStage, value := kernelStageNoKernValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regKernelStage },
      { byteAddr := regSrc1Base, value := srcStageBase.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Base },
      { byteAddr := regSrc1ChanStride, value := row.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1ChanStride },
      { byteAddr := regSrc1RowStride, value := u.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowStride },
      { byteAddr := regSrc1RowBytesA, value := u.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowBytesA },
      { byteAddr := regSrc1RowBytesB, value := u.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowBytesB },
      { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaCfg },
      { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaRowStride },
      { byteAddr := regSrc1DmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaPlaneStride },
      { byteAddr := regSrc1Fmt, value := srcFmtWordP1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Fmt },
      { byteAddr := regResBase, value := resStageBase.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResBase },
      { byteAddr := regResDmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaRowStride },
      { byteAddr := regResDmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaPlaneStride },
      { byteAddr := regResFmt, value := resFmtWordP1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResFmt },
      { byteAddr := regOut0, value := out0Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut0 },
      { byteAddr := regOut1, value := out1Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut1 },
      { byteAddr := regOut2, value := wOut2, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut2 },
      { byteAddr := regOut3, value := out3Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut3 },
      { byteAddr := regOut4, value := out4Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut4 },
      { byteAddr := regOut5, value := out5Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut5 },
      { byteAddr := regSrc1BaseLo, value := 0, barSlot := some inSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseLo },
      { byteAddr := regSrc1BaseHi, value := 0, barSlot := some inSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseHi },
      { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep },
      { byteAddr := regResBaseLo, value := 0, barSlot := some outSlot, recordLen := 2, payloadOffset := payloadOff regResBaseLo },
      { byteAddr := regResBaseHi, value := 0, barSlot := some outSlot, recordLen := 2, payloadOffset := payloadOff regResBaseHi },
      { byteAddr := regResDep, value := wResDep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regResDep }]
  let wsO : Array DecodedWrite := wsActD
  have hWsDef : wsO = wsActD := rfl
  clear_value wsO
  have hAddrs : wsO.toList.map (·.byteAddr) = actDirectAddrs := by rw [hWsDef]; rfl
  let tAct : DecodedTask :=
    { taskIndex := 0, startOffset := 0,
      header := #[h0, 0, h2, 0, taskHeaderWord4CopyConst, 0, 0, 0, h8],
      writes := wsO }
  have hTaskEq : decodedTaskOfTaskDesc tdOut hdr payloadOff = tAct := by
    unfold decodedTaskOfTaskDesc decodedWritesOfTaskDesc
    dsimp only [tAct]; rw [hWsDef]
    rw [hHdrEq]; dsimp only [tdOut, h4Override]; rw [c5_barFoldl_4_2121]
    simp only [List.map_toArray, List.map_cons, List.map_nil]; rfl
  rw [hTaskEq]; unfold verifyNeActTaskMulti; rw [hTgt]
  refine c5_bind_ok (c5_vVerifyTaskHeader9_single_ok target tAct false true _ h0 h2 taskHeaderWord4CopyConst h8
    totalWords (logNE + 1) rfl rfl (by simpa using h0Tid) h0W (c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)) hWords
    (by simpa using h2F) (by simpa using h2L) (Or.inr ⟨rfl, rfl⟩) h8A (by simpa using h8L) (by simpa using h8E) hLog1N
    ⟨(fun h => by cases h), (fun _ => by omega)⟩) ?_
  refine c5_bind_ok (c5_vCheckNoDuplicateWrites_ok wsO _ (by rw [hAddrs]; decide)) ?_
  refine c5_if_neg_ok (c5_isSome_list_false wsO regConvCfg (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regDwGroups "dwGroups" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok hDwD ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regWin "Win" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regHin "Hin" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regCin "Cin" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regWout "Wout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regHout "Hout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regCout "Cout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regTH "TH" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeCommon "neCommon" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeTile "neTile" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regTargetCfg "targetCfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_let_batchN_one_ok wsO (by rw [hWsDef]; rfl) rfl ?_
  refine c5_bind_ok hWinD ?_
  refine c5_bind_ok hHinD ?_
  refine c5_bind_ok (c5_dim16_rename hWinD) ?_
  refine c5_bind_ok (c5_dim16_rename hHinD) ?_
  refine c5_bind_ok hTHD ?_
  refine c5_if_neg_ok (by change ¬ (dims.w.toUInt32.toNat == 0 || dims.h.toUInt32.toNat == 0 || dims.c.toUInt32.toNat == 0) = true; simp [hWinN, hHinN, hCinN]; omega) ?_
  refine c5_if_neg_ok (by change ¬ (dims.w.toUInt32.toNat != dims.w.toUInt32.toNat || dims.h.toUInt32.toNat != dims.h.toUInt32.toNat || dims.c.toUInt32.toNat != dims.c.toUInt32.toNat) = true; simp) ?_
  refine c5_if_neg_ok (by simp [hThN, hHinN]; omega) ?_
  refine c5_if_neg_ok (by change ¬ (targetCfgValue target != targetCfgValue target) = true; simp) ?_
  refine c5_bind_ok hNCKind ?_
  refine c5_bind_ok hNCShP ?_
  refine c5_bind_ok hNCShM ?_
  refine c5_bind_ok hNCShX ?_
  refine c5_bind_ok hNCF ?_
  refine c5_bind_ok hNCW ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hShPN, hShXN]; omega) ?_
  refine c5_bind_ok hNTOcg ?_
  refine c5_bind_ok hNTFat ?_
  refine c5_bind_ok hNTWu ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by
    simp only [hFatN, hWuN, hFN, Nat.add_sub_cancel]; simp; omega) ?_
  refine c5_if_neg_ok (by
    simp only [hFatN, hShPN]; change ¬ (stripW < 8 || stripW > 256) = true; simp; omega) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Cfg "src1Cfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_vDecodeSrcPortCfg_first_ok _ "src1Cfg" wSrc1Cfg _ hS1Mode hS1HN hS1HP hS1W4 hS1W5 hS1Dma hS1P hS1P20 hS1P22) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc2Cfg "src2Cfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResCfg "resCfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_vDecodeResPortCfg_first_last_ok wResCfg true _ hRMode (by rw [hDirEq] at hRDir; exact hRDir) hRW4 hRW5 hRDma hRP hRP20 hRP22) ?_
  refine c5_bind_ok (c5_resolveBasePair_ok info wsO regSrc1BaseLo regSrc1BaseHi _ _ _ _ _ inSlot (.surface inSurf) (c5_find_list_some (by rw [hWsDef]; rfl)) (c5_find_list_some (by rw [hWsDef]; rfl)) rfl rfl hBarIn) ?_
  refine c5_if_neg_ok (by rw [hInDir]; decide) ?_
  refine c5_if_neg_ok (by simp [hInN]) ?_
  refine c5_if_neg_ok (by simp [hInC, hInW, hCinN, hHinN, hWinN]; omega) ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok (c5_resolveBasePair_ok info wsO regResBaseLo regResBaseHi _ _ _ _ _ outSlot (.surface outSurf) (c5_find_list_some (by rw [hWsDef]; rfl)) (c5_find_list_some (by rw [hWsDef]; rfl)) rfl rfl hBarOut) ?_
  refine c5_if_neg_ok (by rw [hOutDir]; decide) ?_
  refine c5_if_neg_ok (by simp [hOutN]) ?_
  refine c5_if_neg_ok (by simp [hOutC, hOutW, hCinN, hHinN, hWinN]; omega) ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeOp "neOp" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok hOCNS ?_
  refine c5_bind_ok hOCR ?_
  refine c5_bind_ok hOCL ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeScale "neScale" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok hNeScaleD ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (c5_vCheckOmitted_ok wsO _ _ _ (by rw [hAddrs]; decide)) ?_
  refine c5_bind_ok (c5_vVerifyKernelStageMulti_noKern_ok wsO _ _ (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  refine c5_bind_ok (c5_vCheckOmitted_ok wsO _ _ _ (by rw [hAddrs]; decide)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Base "src1Base" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1ChanStride "src1ChanStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowStride "src1RowStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowBytesA "src1RowBytesA" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowBytesB "src1RowBytesB" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by
    change ¬ (row.toUInt32.toNat != 2 * min (alignUp dims.w.toUInt32.toNat 8) (((128 : Nat) <<< fat.toUInt32.toNat) >>> shPref.toUInt32.toNat))
    rw [hRowN, hWinN, hFatN, hShPN]; simp [row, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ ((u.toUInt32.toNat < dims.c.toUInt32.toNat * (2 * min (alignUp dims.w.toUInt32.toNat 8) (((128 : Nat) <<< fat.toUInt32.toNat) >>> shPref.toUInt32.toNat)) ||
               (u.toUInt32.toNat - dims.c.toUInt32.toNat * (2 * min (alignUp dims.w.toUInt32.toNat 8) (((128 : Nat) <<< fat.toUInt32.toNat) >>> shPref.toUInt32.toNat))) % 16 != 0) = true)
    rw [hUN, hCinN, hWinN, hFatN, hShPN]; simp [u, row, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ ((u.toUInt32.toNat != dims.c.toUInt32.toNat * (2 * min (alignUp dims.w.toUInt32.toNat 8) (((128 : Nat) <<< fat.toUInt32.toNat) >>> shPref.toUInt32.toNat)) ||
               u.toUInt32.toNat != dims.c.toUInt32.toNat * (2 * min (alignUp dims.w.toUInt32.toNat 8) (((128 : Nat) <<< fat.toUInt32.toNat) >>> shPref.toUInt32.toNat))) = true)
    rw [hUN, hCinN, hWinN, hFatN, hShPN]; simp [u, row, stripW]) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResBase "resBase" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by
    change ¬ (true != decide (min 32 dims.w.toUInt32.toNat ≤ target.profile.directThreshold fat.toUInt32.toNat shMax.toUInt32.toNat))
    simp [hWinN, hFatN, hShXN, hDirGe]) ?_
  refine c5_if_pos_ok (by decide) ?_
  refine c5_bind_ok (c5_vCheckOmitted_ok wsO _ _ _ (by rw [hAddrs]; decide)) ?_
  refine c5_bind_ok (c5_vCheckTaskL2Accesses_2_ok _ _ _
    (by simp only [hSrcBN, hThN, hUN]; exact Nat.lt_add_of_pos_right hSz1Pos)
    (by simp only [hSrcBN, hThN, hUN]; exact Nat.not_lt.mp hSrcCap) (by simp only [hSrcBN]; exact hSrcBase64)
    (by change resStageBase.toUInt32.toNat < resStageBase.toUInt32.toNat + ((1 : Nat) <<< (f.toUInt32.toNat + fat.toUInt32.toNat)) * 512
        simp only [hResBN, hFN, hFatN]; exact Nat.lt_add_of_pos_right hDirResPos)
    (by change resStageBase.toUInt32.toNat + ((1 : Nat) <<< (f.toUInt32.toNat + fat.toUInt32.toNat)) * 512 ≤ l2CapacityBytes
        simp only [hResBN, hFN, hFatN]; exact Nat.not_lt.mp hResCap)
    (by simp only [hResBN]; exact hResBase64)
    (by change srcStageBase.toUInt32.toNat + th.toUInt32.toNat * u.toUInt32.toNat ≤ resStageBase.toUInt32.toNat ∨
               resStageBase.toUInt32.toNat + ((1 : Nat) <<< (f.toUInt32.toNat + fat.toUInt32.toNat)) * 512 ≤ srcStageBase.toUInt32.toNat
        simp only [hSrcBN, hResBN, hThN, hUN, hFN, hFatN]
        have hD := hL2Fit'.2.2; dsimp only [szRes, sz1] at hD; rw [hDirEq] at hD; simp only [↓reduceIte] at hD
        exact hD)) ?_
  refine c5_bind_ok (c5_vDecodeSrcDep_first_ok info wsO regSrc1Dep regSrc1DmaCfg "src1Dep" "src1DmaCfg" s!"task {tAct.taskIndex} (NE act)"
    { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep }
    { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaCfg } hBar0 (c5_find_list_some (by rw [hWsDef]; rfl)) rfl hSDCode hSDTask hSDDist hSDK (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Fmt "src1Fmt" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (c5_vVerifyDmaStridesAndBounds_ok wsO dims.c.toUInt32.toNat dims.h.toUInt32.toNat dims.w.toUInt32.toNat _ (min inSurf.span.toNat inSurf.sect.size.toNat) true
    regSrc1DmaRowStride regSrc1DmaPlaneStride "src1DmaRowStride" "src1DmaPlaneStride" "input DMA" s!"surface '{inSurf.shortName}'" s!"task {tAct.taskIndex} (NE act)"
    { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaRowStride }
    { byteAddr := regSrc1DmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaPlaneStride }
    (alignUp (2 * dims.w) 64) (dims.h * alignUp (2 * dims.w) 64)
    (by rw [hCinN]; exact hC.1) (by rw [hHinN]; exact hH.1) (by dsimp only; decide) (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaRowN (by rw [hWinN]; exact hDmaRowGe) hDmaRow64 (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaPlN (by rw [hHinN]; exact Nat.le_refl _)
    (by rw [hCinN, hHinN, hExtEq]; exact hExtPos) (by rw [hCinN, hHinN, hExtEq]; exact hInCap) (fun _ _ _ => by simp [hHinN])) ?_
  refine c5_bind_ok hBar0 ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResDep "resDep" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok hRDCode ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok hRDTask ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok hRDDir ?_
  refine c5_if_neg_ok (by simp [hDirEq]) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResFmt "resFmt" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (c5_vVerifyDmaStridesAndBounds_ok wsO dims.c.toUInt32.toNat dims.h.toUInt32.toNat dims.w.toUInt32.toNat _ (min outSurf.span.toNat outSurf.sect.size.toNat) true
    regResDmaRowStride regResDmaPlaneStride "resDmaRowStride" "resDmaPlaneStride" "output DMA" s!"surface '{outSurf.shortName}'" s!"task {tAct.taskIndex} (NE act)"
    { byteAddr := regResDmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaRowStride }
    { byteAddr := regResDmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaPlaneStride }
    (alignUp (2 * dims.w) 64) (dims.h * alignUp (2 * dims.w) 64)
    (by rw [hCinN]; exact hC.1) (by rw [hHinN]; exact hH.1) (by dsimp only; decide) (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaRowN (by rw [hWinN]; exact hDmaRowGe) hDmaRow64 (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaPlN (by rw [hHinN]; exact Nat.le_refl _)
    (by rw [hCinN, hHinN, hExtEq]; exact hExtPos) (by rw [hCinN, hHinN, hExtEq]; exact hOutCap) (fun _ _ _ => by simp [hHinN])) ?_
  refine c5_bind_ok (c5_vVerifyOutputStageMulti_last_ok wsO _
  { byteAddr := regOut0, value := out0Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut0 }
  { byteAddr := regOut1, value := out1Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut1 }
  { byteAddr := regOut2, value := wOut2, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut2 }
  { byteAddr := regOut3, value := out3Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut3 }
  { byteAddr := regOut4, value := out4Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut4 }
  { byteAddr := regOut5, value := out5Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut5 } (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) hOut2F hOut2T (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  refine c5_bind_ok (c5_vCheckAllowedRegs_ok wsO _ _ (by rw [hAddrs]; simp only [Array.toList_append, Array.toList_push, List.cons_append, List.nil_append]; decide)) ?_
  rfl

end Vane.Proofs.C5WholePass
