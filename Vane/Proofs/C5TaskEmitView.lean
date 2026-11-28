import Vane.Proofs.C5TaskEmitViewDirect

/-!
# Sub-Milestone C5b — Section 3.4: `emitDmaViewTask` → `verifyNeViewTaskMulti` Soundness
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
-- 3.4 Task-Level Emitter 4: `emitDmaViewTask` → `Vane.Verify.verifyNeViewTaskMulti`
-- ----------------------------------------------------------------------------


set_option maxHeartbeats 800000 in
private theorem emitDmaViewTask_verifyNeViewTaskMulti_staged
    (target : Target) (cp : ViewCopy)
    (fat shPref shMax th srcStageBase resStageBase totalWords : Nat)
    (inSlot outSlot : UInt8) (inSurf outSurf : ValidatedSurface) (info : HwxInfo) (payloadOff : Nat → Nat)
    (hTgt : info.target = target)
    (hN : cp.n = 1) (hD : cp.d = 1) (hTr : cp.transposeCW = false)
    (hC : 2 ≤ cp.c ∧ cp.c ≤ 65535) (hH : 2 ≤ cp.h ∧ cp.h ≤ 65535) (hW : 1 ≤ cp.w ∧ cp.w ≤ 65535)
    (hFat : fat ≤ 1) (hSh : shPref ≤ shMax ∧ shMax ≤ 4) (hTh : 1 ≤ th ∧ th ≤ cp.h)
    (hWords : 9 ≤ totalWords ∧ totalWords ≤ 0x7ff)
    (hSlotsNe : outSlot ≠ inSlot)
    (hBar0 : resolveBarTarget info barSlotConfigZero = .ok .configZero)
    (hBarIn : resolveBarTarget info inSlot = .ok (.surface inSurf))
    (hBarOut : resolveBarTarget info outSlot = .ok (.surface outSurf))
    (hInDir : inSurf.direction = .input) (hOutDir : outSurf.direction = .output)
    (hInOff : cp.inOff % 64 = 0 ∧ cp.inOff ≤ maxU32Nat)
    (hOutOff : cp.outOff % 64 = 0 ∧ cp.outOff ≤ maxU32Nat)
    (hInRow : cp.inRowStride > 0 ∧ cp.inRowStride % 64 = 0 ∧ cp.inRowStride ≤ maxU32Nat)
    (hInPl : cp.inPlaneStride > 0 ∧ cp.inPlaneStride % 64 = 0 ∧ cp.inPlaneStride ≤ maxU32Nat)
    (hOutRow : cp.outRowStride > 0 ∧ cp.outRowStride % 64 = 0 ∧ cp.outRowStride ≤ maxU32Nat)
    (hOutPl : cp.outPlaneStride > 0 ∧ cp.outPlaneStride % 64 = 0 ∧ cp.outPlaneStride ≤ maxU32Nat)
    (hInTile : alignUp (cp.inOff + (2 * cp.w + (cp.h - 1) * cp.inRowStride + (cp.c - 1) * cp.inPlaneStride)) 64 ≤
      min inSurf.span.toNat inSurf.sect.size.toNat)
    (hOutTile : alignUp (cp.outOff + (2 * cp.w + (cp.h - 1) * cp.outRowStride + (cp.c - 1) * cp.outPlaneStride)) 64 ≤
      min outSurf.span.toNat outSurf.sect.size.toNat)
    (hSrcBase64 : srcStageBase % 64 = 0) (hResBase64 : resStageBase % 64 = 0)
    (hL2Fit :
      let stripW := ((128 : Nat) <<< fat) >>> shPref
      let chs := 2 * min (alignUp cp.w 8) (max stripW 32)
      let row := cp.c * chs
      let sz1 := th * row
      let direct := target.profile.directThreshold fat shMax ≥ min 32 cp.w
      let szRes := if direct then ((1 : Nat) <<< fat) * 512 else th * row
      srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase))
    (hDirEq0 : decide (target.profile.directThreshold fat shMax ≥ min 32 cp.w) = false) :
    let direct : Bool := decide (target.profile.directThreshold fat shMax ≥ min 32 cp.w)
    let t : Tiling := {
      logNE := fat, f := 0, fat := fat, ocg := 0, shPref := shPref, shMax := shMax, tileHeight := th
    }
    let vp : ViewTaskPlan := {
      tiling := t, direct := direct, srcStageBase := srcStageBase, resStageBase := resStageBase, l2TaskPeak := 0
    }
    let sh4 : Shape4D := { n := 1, c := cp.c, h := cp.h, w := cp.w }
    let pt : PreparedEmitTask := {
      task := {
        id := 0, name := "view", logicalId := "view", opKind := "dmaView",
        engine := .ne, isNeCompute := false, op := .dmaView default "view",
        tilePlan := .dmaView vp cp false false, inputs := #[0], output := 1, outShape := sh4
      },
      src1Storage := .surface 0 .input inSlot 0 {} sh4,
      src2Storage? := none,
      resStorage := .surface 1 .output outSlot 0 {} sh4,
      l2Accesses := #[], dramAccesses := #[], hasSrc1Dma := true, hasSrc2Dma := false
    }
    let sync : TaskSyncInfo := { hasSrc1Dma := true }
    ∃ td hdr fp,
      emitDmaViewTask target 1 pt sync vp cp = .ok td ∧
      encodeTaskHeaderMulti target 0 totalWords (fat + 1) true true 0 none none = .ok hdr ∧
      verifyNeViewTaskMulti 1 false false info (decodedTaskOfTaskDesc td hdr payloadOff) = .ok fp ∧
      fp.kind = .neView ∧ fp.engine = .ne ∧ fp.taskIndex = 0 := by
  intro direct t vp sh4 pt sync
  have hDirEq : direct = false := hDirEq0
  let stripW := ((128 : Nat) <<< fat) >>> shPref
  let chs := 2 * min (alignUp cp.w 8) (max stripW 32)
  let row := cp.c * chs
  let sz1 := th * row
  let szRes := if direct then ((1 : Nat) <<< fat) * 512 else th * row
  have hStripB : 8 ≤ stripW ∧ stripW ≤ 256 := c5_stripW_bounds fat shPref hFat (by omega)
  have hChsPos : chs > 0 := by dsimp only [chs]; have := c5_alignUp_8_ge cp.w; omega
  have hRowPos : row > 0 := Nat.mul_pos (by omega) hChsPos
  have hSz1Pos : sz1 > 0 := Nat.mul_pos (by omega) hRowPos
  have hDirResPos : ((1 : Nat) <<< fat) * 512 > 0 := by
    have hpow : 0 < (1 : Nat) <<< fat := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.two_pow_pos _
    exact Nat.mul_pos hpow (by omega)
  have hL2Fit' : srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase) := by
    simpa [direct, stripW, chs, row, sz1, szRes] using hL2Fit
  have hSrcU32 : srcStageBase ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hResU32 : resStageBase ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hRowLe : row ≤ sz1 := Nat.le_mul_of_pos_left row (by omega)
  have hRowU32 : row ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hChsLe : chs ≤ row := Nat.le_mul_of_pos_left chs (by omega)
  have hChsU32 : chs ≤ maxU32Nat := by omega
  -- Encode all register words
  obtain ⟨wWin, hWinE, hWinD⟩ := c5_dim16_roundTrip "Win" cp.w (by omega)
  obtain ⟨wHin, hHinE, hHinD⟩ := c5_dim16_roundTrip "Hin" cp.h (by omega)
  obtain ⟨wBatchN, hBatchE, hBatchD⟩ := c5_dim16_roundTrip "BatchN" 1 (by omega)
  obtain ⟨wTH, hTHE, hTHD⟩ := c5_dim16_roundTrip "TH" th (by omega)
  obtain ⟨⟨wDw, hDwE, hDwD⟩, _⟩ := neAct_control_regs_sound false false false
  obtain ⟨wNeCom, hNeComE, hNCKind, hNCShP, hNCShM, hNCShX, hNCF, hNCTO, hNCTW⟩ :=
    encodeDmaViewCommonWord_verifier_sound shPref shMax 0 false false hSh.1 hSh.2 (by omega)
  obtain ⟨wNeTile, hNeTileE, hNTOcg, hNTFat, hNTWu⟩ :=
    encodeNeConvTileWord_verifier_sound 0 fat 0 (by omega) hFat (by omega)
  obtain ⟨wSrc1Cfg, hSrc1CfgE, hS1P, hS1Mode, hS1Dma, hS1W4, hS1P20, hS1W5, hS1P22, hS1HN, hS1HP⟩ :=
    encodeSrcPortCfgMulti_succeeds "src1Cfg" true false false false false false
  obtain ⟨wResCfg, hResCfgE, hRP, hRDma, hRMode, hRDir, hRW4, hRW5, hRP20, hRP22⟩ :=
    encodeResPortCfgMulti_succeeds true false direct
  obtain ⟨wSrc1Dep, hSrc1DepE, hSDCode, hSDTask, hSDDist, hSDK⟩ := c5_src1Dep_zero_roundTrip
  obtain ⟨wResDep, hResDepE, hRDCode, hRDTask, hRDDir⟩ := c5_resDep_roundTrip target direct
  obtain ⟨wOut2, hOut2E, hOut2F, hOut2T⟩ := c5_out2_zero_roundTrip
  obtain ⟨hdr, h0, h2, h8, hHdrE, hHdrEq, h0Tid, h0W, h2F, h2L, h8A, h8L, h8E⟩ :=
    encodeTaskHeaderMulti_9_sound target 0 totalWords (fat + 1) true true 0 none (by omega) hWords.1 hWords.2 (by omega)
  -- Conversions
  have hWinN : cp.w.toUInt32.toNat = cp.w := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hHinN : cp.h.toUInt32.toNat = cp.h := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hCinN : cp.c.toUInt32.toNat = cp.c := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hThN : th.toUInt32.toNat = th := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hFatN : fat.toUInt32.toNat = fat := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hFat1N : (fat + 1).toUInt32.toNat = fat + 1 := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hShPN : shPref.toUInt32.toNat = shPref := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hShXN : shMax.toUInt32.toNat = shMax := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hSrcBN : srcStageBase.toUInt32.toNat = srcStageBase := c5_u32_toNat_eq _ hSrcU32
  have hResBN : resStageBase.toUInt32.toNat = resStageBase := c5_u32_toNat_eq _ hResU32
  have hChsN : chs.toUInt32.toNat = chs := c5_u32_toNat_eq _ hChsU32
  have hRowN : row.toUInt32.toNat = row := c5_u32_toNat_eq _ hRowU32
  have hInOffN : cp.inOff.toUInt32.toNat = cp.inOff := c5_u32_toNat_eq _ hInOff.2
  have hOutOffN : cp.outOff.toUInt32.toNat = cp.outOff := c5_u32_toNat_eq _ hOutOff.2
  have hInRN : cp.inRowStride.toUInt32.toNat = cp.inRowStride := c5_u32_toNat_eq _ hInRow.2.2
  have hInPN : cp.inPlaneStride.toUInt32.toNat = cp.inPlaneStride := c5_u32_toNat_eq _ hInPl.2.2
  have hOutRN : cp.outRowStride.toUInt32.toNat = cp.outRowStride := c5_u32_toNat_eq _ hOutRow.2.2
  have hOutPN : cp.outPlaneStride.toUInt32.toNat = cp.outPlaneStride := c5_u32_toNat_eq _ hOutPl.2.2
  have h0U : (0 : Nat).toUInt32 = 0 := rfl
  have h1U : (1 : Nat).toUInt32 = 1 := rfl
  have hSrcChsDef : viewSrcChanStride { cp with inOff := 0 + cp.inOff, outOff := 0 + cp.outOff } t = chs := rfl
  have hSrcRowDef : viewSrcRowStride { cp with inOff := 0 + cp.inOff, outOff := 0 + cp.outOff } t = row := by
    unfold viewSrcRowStride viewSrcChanStride; simp [hD, t, chs, row, stripW]
  have hResChsDef : viewResChanStride { cp with inOff := 0 + cp.inOff, outOff := 0 + cp.outOff } t = chs := by
    unfold viewResChanStride; simp [hTr, t, chs, stripW]
  have hResRowDef : viewResRowStride { cp with inOff := 0 + cp.inOff, outOff := 0 + cp.outOff } t = row := by
    unfold viewResRowStride viewResChanStride; simp [hTr, t, chs, row, stripW]
  have hNeComRaw : encodeWord neViewCommonLayout #[
      ("kind", 0), ("shPref", shPref.toUInt32), ("shMin", shPref.toUInt32), ("shMax", shMax.toUInt32),
      ("F", 0), ("transposeOut", 0), ("transposeWideGroup", 0)] = .ok wNeCom := by
    unfold encodeDmaViewCommonWord at hNeComE
    simp only [c5_natToU32Checked_ok shPref _ (by unfold maxU32Nat; omega),
      c5_natToU32Checked_ok shMax _ (by unfold maxU32Nat; omega),
      c5_natToU32Checked_ok 0 _ (by unfold maxU32Nat; omega),
      h0U, Bool.false_eq_true, ↓reduceIte, bind, Except.bind] at hNeComE
    exact hNeComE
  have hNeTileRaw : encodeWord neTileLayout #[("ocg", 0), ("fat", fat.toUInt32), ("WU", 0)] = .ok wNeTile := by
    unfold encodeNeConvTileWord at hNeTileE
    simp only [c5_natToU32Checked_ok 0 _ (by unfold maxU32Nat; omega),
      c5_natToU32Checked_ok fat _ (by unfold maxU32Nat; omega), h0U, bind, Except.bind] at hNeTileE
    exact hNeTileE
  have hSrc1CfgRaw : encodeWord (portCfgMultiLayout "src1Cfg") #[
      ("mode", portModeDma), ("handoffNe", 0), ("handoffPe", 0), ("waitNe4", 1), ("waitNe5", 1),
      ("dmaFlag", 1), ("P", 1), ("waitPe20", 1), ("waitPe22", 1)] = .ok wSrc1Cfg := by
    simpa [encodeSrcPortCfgMulti] using hSrc1CfgE
  have hResCfgRaw : encodeWord resCfgMultiLayout #[
      ("mode", portModeDma), ("direct", if direct then 1 else 0), ("waitNe4", 1), ("waitNe5", 1),
      ("dmaFlag", 1), ("P", 1), ("waitPe20", 1), ("waitPe22", 1)] = .ok wResCfg := by
    simpa [encodeResPortCfgMulti] using hResCfgE
  have hSrc1DepRaw : encodeWord (srcDepMultiLayout "src1Dep") #[
      ("code", srcDepCodeDma), ("task", 0), ("depDist", 0), ("depKind", 0)] = .ok wSrc1Dep := by
    simpa [encodeSrcDepMulti, natToU32Checked, maxU32Nat, bind, Except.bind] using hSrc1DepE
  have hSrcCap : ¬ (srcStageBase + sz1 > l2CapacityBytes) := by omega
  have hInTileNot : ¬ (alignUp (cp.inOff + (2 * cp.w + (cp.h - 1) * cp.inRowStride + (cp.c - 1) * cp.inPlaneStride)) 64 >
      min inSurf.span.toNat inSurf.sect.size.toNat) := by omega
  have hOutTileNot : ¬ (alignUp (cp.outOff + (2 * cp.w + (cp.h - 1) * cp.outRowStride + (cp.c - 1) * cp.outPlaneStride)) 64 >
      min outSurf.span.toNat outSurf.sect.size.toNat) := by omega
  have hInAnd : (cp.inOff &&& 0xffffffff) = cp.inOff := by
    have : cp.inOff < 2 ^ 32 := by unfold maxU32Nat at hInOff; omega
    have hm : (0xffffffff : Nat) = 2 ^ 32 - 1 := rfl
    rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt this]
  have hInHi : cp.inOff >>> 32 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; unfold maxU32Nat at hInOff; exact Nat.div_eq_of_lt (by omega)
  have hOutAnd : (cp.outOff &&& 0xffffffff) = cp.outOff := by
    have : cp.outOff < 2 ^ 32 := by unfold maxU32Nat at hOutOff; omega
    have hm : (0xffffffff : Nat) = 2 ^ 32 - 1 := rfl
    rw [hm, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt this]
  have hOutHi : cp.outOff >>> 32 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]; unfold maxU32Nat at hOutOff; exact Nat.div_eq_of_lt (by omega)
  have hResCap : ¬ (resStageBase + th * row > l2CapacityBytes) := by
    dsimp only [szRes] at hL2Fit'; rw [hDirEq] at hL2Fit'; simp only [Bool.false_eq_true, ↓reduceIte] at hL2Fit'; omega
  have hOlapF : (srcStageBase < resStageBase + th * row ∧ resStageBase < srcStageBase + sz1) → False := by
    intro ⟨ha, hb⟩; dsimp only [szRes] at hL2Fit'; rw [hDirEq] at hL2Fit'; simp only [Bool.false_eq_true, ↓reduceIte] at hL2Fit'; omega
  have hDirLt : ¬ (min 32 cp.w ≤ target.profile.directThreshold fat shMax) := of_decide_eq_false hDirEq
  let tdOut : TaskDesc := {
    taskId := 0, logNE := fat, eneOverride := some (fat + 1), isFirst := true, isLast := true, liveL2Mask := 0,
    plainWrites :=
      #[{ byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin },
        { byteAddr := regCin, value := cp.c.toUInt32 },
        { byteAddr := regWout, value := wWin }, { byteAddr := regHout, value := wHin },
        { byteAddr := regCout, value := cp.c.toUInt32 },
        { byteAddr := regBatchN, value := wBatchN }, { byteAddr := regDwGroups, value := wDw },
        { byteAddr := regTH, value := wTH }, { byteAddr := regNeCommon, value := wNeCom },
        { byteAddr := regNeTile, value := wNeTile }, { byteAddr := regTargetCfg, value := targetCfgValue target },
        { byteAddr := regSrc1Cfg, value := wSrc1Cfg },
        { byteAddr := regSrc1Base, value := srcStageBase.toUInt32 },
        { byteAddr := regSrc1ChanStride, value := chs.toUInt32 },
        { byteAddr := regSrc1RowStride, value := row.toUInt32 },
        { byteAddr := regSrc1RowBytesA, value := row.toUInt32 },
        { byteAddr := regSrc1RowBytesB, value := row.toUInt32 },
        { byteAddr := regResCfg, value := wResCfg },
        { byteAddr := regResBase, value := resStageBase.toUInt32 },
        { byteAddr := regNeOp, value := neOpViewCopy }, { byteAddr := regNeScale, value := neScaleOne },
        { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
        { byteAddr := regSrc1Fmt, value := srcFmtWordP1 }, { byteAddr := regResFmt, value := resFmtWordP1 },
        { byteAddr := regSrc2Cfg, value := src2CfgValue },
        { byteAddr := regResChanStride, value := chs.toUInt32 },
        { byteAddr := regResRowStride, value := row.toUInt32 },
        { byteAddr := regResRowBytesA, value := row.toUInt32 },
        { byteAddr := regResRowBytesB, value := row.toUInt32 },
        { byteAddr := regSrc1DmaRowStride, value := cp.inRowStride.toUInt32 },
        { byteAddr := regSrc1DmaPlaneStride, value := cp.inPlaneStride.toUInt32 },
        { byteAddr := regResDmaRowStride, value := cp.outRowStride.toUInt32 },
        { byteAddr := regResDmaPlaneStride, value := cp.outPlaneStride.toUInt32 },
        { byteAddr := regKernelStage, value := kernelStageNoKernValue },
        { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
        { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
        { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }],
    barWrites := #[
      { baseByteAddr := regSrc1BaseLo, barSlot := inSlot, values := #[cp.inOff.toUInt32, 0] },
      { baseByteAddr := regResBaseLo, barSlot := outSlot, values := #[cp.outOff.toUInt32, 0] },
      { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] },
      { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }],
    kernelRelocs := #[]
  }
  have hTdE : emitDmaViewTask target 1 pt sync vp cp = .ok tdOut := by
    have hRes := emitDmaViewTask_view_eval target cp fat shPref shMax th srcStageBase resStageBase direct inSlot outSlot
      wWin wHin wBatchN wDw wTH wNeCom wNeTile wSrc1Cfg wResCfg wSrc1Dep wResDep wOut2
      hN hD hTr hC hH hW hFat hSh hTh hInOff.2 hOutOff.2 hInRow.2.2 hInPl.2.2 hOutRow.2.2 hOutPl.2.2
      hSrcU32 hResU32 hChsU32 hRowU32 hInAnd hInHi hOutAnd hOutHi
      hWinE hHinE (by simpa using hBatchE) hDwE hTHE hNeComRaw hNeTileRaw hSrc1CfgRaw hResCfgRaw hOut2E hSrc1DepRaw hResDepE
    rw [hRes]; apply congrArg Except.ok
    simp only [tdOut, hDirEq, Bool.not_false, ↓reduceIte, TaskDesc.mk.injEq, true_and, and_true]
    apply Array.toList_inj.mp; simp only [Array.toList_append, List.cons_append, List.nil_append]; rfl
  suffices hVer : ∃ l2 dr sy, verifyNeViewTaskMulti 1 false false info (decodedTaskOfTaskDesc tdOut hdr payloadOff) =
      .ok { taskIndex := 0, kind := .neView, engine := .ne, isNeCompute := false,
            isMultiBatch := false, liveL2Mask := 0, l2Accesses := l2, dramAccesses := dr, sync := sy } by
    obtain ⟨l2, dr, sy, hVer⟩ := hVer
    exact ⟨tdOut, hdr, _, hTdE, hHdrE, hVer, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩; rotate_left 3
  let wsViewS : Array DecodedWrite :=
    #[{ byteAddr := regWin, value := wWin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regWin },
      { byteAddr := regHin, value := wHin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regHin },
      { byteAddr := regCin, value := cp.c.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regCin },
      { byteAddr := regWout, value := wWin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regWout },
      { byteAddr := regHout, value := wHin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regHout },
      { byteAddr := regCout, value := cp.c.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regCout },
      { byteAddr := regBatchN, value := wBatchN, barSlot := none, recordLen := 1, payloadOffset := payloadOff regBatchN },
      { byteAddr := regDwGroups, value := wDw, barSlot := none, recordLen := 1, payloadOffset := payloadOff regDwGroups },
      { byteAddr := regTH, value := wTH, barSlot := none, recordLen := 1, payloadOffset := payloadOff regTH },
      { byteAddr := regNeCommon, value := wNeCom, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeCommon },
      { byteAddr := regNeTile, value := wNeTile, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeTile },
      { byteAddr := regTargetCfg, value := targetCfgValue target, barSlot := none, recordLen := 1, payloadOffset := payloadOff regTargetCfg },
      { byteAddr := regSrc1Cfg, value := wSrc1Cfg, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Cfg },
      { byteAddr := regSrc1Base, value := srcStageBase.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Base },
      { byteAddr := regSrc1ChanStride, value := chs.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1ChanStride },
      { byteAddr := regSrc1RowStride, value := row.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowStride },
      { byteAddr := regSrc1RowBytesA, value := row.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowBytesA },
      { byteAddr := regSrc1RowBytesB, value := row.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowBytesB },
      { byteAddr := regResCfg, value := wResCfg, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResCfg },
      { byteAddr := regResBase, value := resStageBase.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResBase },
      { byteAddr := regNeOp, value := neOpViewCopy, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeOp },
      { byteAddr := regNeScale, value := neScaleOne, barSlot := none, recordLen := 1, payloadOffset := payloadOff regNeScale },
      { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaCfg },
      { byteAddr := regSrc1Fmt, value := srcFmtWordP1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Fmt },
      { byteAddr := regResFmt, value := resFmtWordP1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResFmt },
      { byteAddr := regSrc2Cfg, value := src2CfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc2Cfg },
      { byteAddr := regResChanStride, value := chs.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResChanStride },
      { byteAddr := regResRowStride, value := row.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResRowStride },
      { byteAddr := regResRowBytesA, value := row.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResRowBytesA },
      { byteAddr := regResRowBytesB, value := row.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResRowBytesB },
      { byteAddr := regSrc1DmaRowStride, value := cp.inRowStride.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaRowStride },
      { byteAddr := regSrc1DmaPlaneStride, value := cp.inPlaneStride.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaPlaneStride },
      { byteAddr := regResDmaRowStride, value := cp.outRowStride.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaRowStride },
      { byteAddr := regResDmaPlaneStride, value := cp.outPlaneStride.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaPlaneStride },
      { byteAddr := regKernelStage, value := kernelStageNoKernValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regKernelStage },
      { byteAddr := regOut0, value := out0Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut0 },
      { byteAddr := regOut1, value := out1Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut1 },
      { byteAddr := regOut2, value := wOut2, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut2 },
      { byteAddr := regOut3, value := out3Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut3 },
      { byteAddr := regOut4, value := out4Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut4 },
      { byteAddr := regOut5, value := out5Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut5 },
      { byteAddr := regSrc1BaseLo, value := cp.inOff.toUInt32, barSlot := some inSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseLo },
      { byteAddr := regSrc1BaseHi, value := 0, barSlot := some inSlot, recordLen := 2, payloadOffset := payloadOff regSrc1BaseHi },
      { byteAddr := regResBaseLo, value := cp.outOff.toUInt32, barSlot := some outSlot, recordLen := 2, payloadOffset := payloadOff regResBaseLo },
      { byteAddr := regResBaseHi, value := 0, barSlot := some outSlot, recordLen := 2, payloadOffset := payloadOff regResBaseHi },
      { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep },
      { byteAddr := regResDep, value := wResDep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regResDep }]
  let wsO : Array DecodedWrite := wsViewS
  have hWsDef : wsO = wsViewS := rfl
  clear_value wsO
  have hAddrs : wsO.toList.map (·.byteAddr) = viewStagedAddrs := by rw [hWsDef]; rfl
  let tView : DecodedTask :=
    { taskIndex := 0, startOffset := 0,
      header := #[h0, 0, h2, 0, taskHeaderWord4Multi target true true, 0, 0, 0, h8],
      writes := wsO }
  have hTaskEq : decodedTaskOfTaskDesc tdOut hdr payloadOff = tView := by
    unfold decodedTaskOfTaskDesc decodedWritesOfTaskDesc
    dsimp only [tView]; rw [hWsDef]
    rw [hHdrEq]; dsimp only [tdOut]; rw [c5_barFoldl_4_2211]
    simp only [List.map_toArray, List.map_cons, List.map_nil]; rfl
  rw [hTaskEq]; unfold verifyNeViewTaskMulti; rw [hTgt]
  refine c5_bind_ok (c5_vVerifyTaskHeader9_single_ok target tView false false _ h0 h2 (taskHeaderWord4Multi target true true) h8
    totalWords (fat + 1) rfl rfl (by simpa using h0Tid) h0W (c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)) hWords
    (by simpa using h2F) (by simpa using h2L) (Or.inl rfl) h8A (by simpa using h8L) (by simpa using h8E) hFat1N
    ⟨(fun h => by cases h), (fun _ => by omega)⟩) ?_
  refine c5_bind_ok (c5_vCheckNoDuplicateWrites_ok wsO _ (by rw [hAddrs]; decide)) ?_
  refine c5_bind_ok (c5_vCheckNoUnmodelledDmaRegs_ok wsO _ (by rw [hAddrs]; decide)) ?_
  refine c5_bind_ok (c5_vCheckOmitted_ok wsO _ _ _ (by rw [hAddrs]; decide)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regWin "Win" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regHin "Hin" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regCin "Cin" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regWout "Wout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regHout "Hout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regCout "Cout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regDwGroups "dwGroups" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regTH "TH" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeCommon "neCommon" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeTile "neTile" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regTargetCfg "targetCfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok hWinD (c5_bind_ok hHinD (c5_bind_ok (c5_dim16_rename hWinD) (c5_bind_ok (c5_dim16_rename hHinD) ?_)))
  refine c5_match_dim_none_ok wsO regDin "Din" (by rw [hWsDef]; rfl) ?_
  refine c5_match_dim_none_ok wsO regDout "Dout" (by rw [hWsDef]; rfl) ?_
  refine c5_match_batchN_ok wsO (by rw [hWsDef]; rfl) (by exact hBatchD) ?_
  refine c5_bind_ok hTHD ?_
  refine c5_if_neg_ok (by change ¬ (cp.w.toUInt32.toNat == 0 || cp.h.toUInt32.toNat == 0 || cp.c.toUInt32.toNat == 0 || 1 == 0 || 1 == 0) = true; simp [hWinN, hHinN, hCinN]; omega) ?_
  refine c5_if_neg_ok (by change ¬ (cp.w.toUInt32.toNat != cp.w.toUInt32.toNat || cp.h.toUInt32.toNat != cp.h.toUInt32.toNat || cp.c.toUInt32.toNat != cp.c.toUInt32.toNat || 1 != 1) = true; simp) ?_
  refine c5_if_neg_ok (by simp [hThN, hHinN]; omega) ?_
  refine c5_if_neg_ok (by change ¬ (targetCfgValue target != targetCfgValue target) = true; simp) ?_
  refine c5_bind_ok hNCKind (c5_bind_ok hNCShP (c5_bind_ok hNCShM (c5_bind_ok hNCShX (c5_bind_ok hNCF (c5_bind_ok hNCTO (c5_bind_ok hNCTW ?_))))))
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp [hShPN, hShXN]; omega) ?_
  refine c5_bind_ok hDwD ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok hNTOcg (c5_bind_ok hNTFat (c5_bind_ok hNTWu ?_))
  refine c5_if_neg_ok (by simp) ?_
  refine c5_if_neg_ok (by simp [hFatN]; omega) ?_
  refine c5_if_neg_ok (by
    change ¬ (((128 : Nat) <<< fat.toUInt32.toNat >>> shPref.toUInt32.toNat < 8 ||
               (128 : Nat) <<< fat.toUInt32.toNat >>> shPref.toUInt32.toNat > 256 ||
               (128 : Nat) <<< fat.toUInt32.toNat >>> shPref.toUInt32.toNat < 8 ||
               (128 : Nat) <<< fat.toUInt32.toNat >>> shPref.toUInt32.toNat > 256) = true)
    simp only [hFatN, hShPN]; dsimp only [stripW] at hStripB; simp; omega) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeOp "neOp" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regNeScale "neScale" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Cfg "src1Cfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_vDecodeSrcPortCfg_first_ok _ "src1Cfg" wSrc1Cfg _ hS1Mode hS1HN hS1HP hS1W4 hS1W5 hS1Dma hS1P hS1P20 hS1P22) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc2Cfg "src2Cfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResCfg "resCfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_vDecodeResPortCfg_first_last_ok wResCfg false _ hRMode (by rw [hDirEq] at hRDir; exact hRDir) hRW4 hRW5 hRDma hRP hRP20 hRP22) ?_
  refine c5_bind_ok (c5_resolveBasePair_ok info wsO regSrc1BaseLo regSrc1BaseHi _ _ _ _ _ inSlot (.surface inSurf) (c5_find_list_some (by rw [hWsDef]; rfl)) (c5_find_list_some (by rw [hWsDef]; rfl)) rfl rfl hBarIn) ?_
  refine c5_if_neg_ok (by rw [hInDir]; decide) ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok (c5_resolveBasePair_ok info wsO regResBaseLo regResBaseHi _ _ _ _ _ outSlot (.surface outSurf) (c5_find_list_some (by rw [hWsDef]; rfl)) (c5_find_list_some (by rw [hWsDef]; rfl)) rfl rfl hBarOut) ?_
  refine c5_if_neg_ok (by rw [hOutDir]; decide) ?_
  refine c5_if_neg_ok (by simp [hSlotsNe]) ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Base "src1Base" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1ChanStride "src1ChanStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowStride "src1RowStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowBytesA "src1RowBytesA" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowBytesB "src1RowBytesB" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by
    change ¬ (chs.toUInt32.toNat != 2 * min (alignUp cp.w.toUInt32.toNat 8) (max ((128 : Nat) <<< fat.toUInt32.toNat >>> shPref.toUInt32.toNat) 32))
    rw [hChsN, hWinN, hFatN, hShPN]; simp [chs, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ ((row.toUInt32.toNat < 1 * (cp.c.toUInt32.toNat * (2 * min (alignUp cp.w.toUInt32.toNat 8) (max ((128 : Nat) <<< fat.toUInt32.toNat >>> shPref.toUInt32.toNat) 32))) ||
               (row.toUInt32.toNat - 1 * (cp.c.toUInt32.toNat * (2 * min (alignUp cp.w.toUInt32.toNat 8) (max ((128 : Nat) <<< fat.toUInt32.toNat >>> shPref.toUInt32.toNat) 32)))) % 16 != 0) = true)
    rw [hRowN, hCinN, hWinN, hFatN, hShPN]; simp [row, chs, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ ((row.toUInt32.toNat != cp.c.toUInt32.toNat * (2 * min (alignUp cp.w.toUInt32.toNat 8) (max ((128 : Nat) <<< fat.toUInt32.toNat >>> shPref.toUInt32.toNat) 32)) ||
               row.toUInt32.toNat != 1 * (cp.c.toUInt32.toNat * (2 * min (alignUp cp.w.toUInt32.toNat 8) (max ((128 : Nat) <<< fat.toUInt32.toNat >>> shPref.toUInt32.toNat) 32)))) = true)
    rw [hRowN, hCinN, hWinN, hFatN, hShPN]; simp [row, chs, stripW]) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResBase "resBase" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by
    change ¬ (false != decide (min 32 cp.w.toUInt32.toNat ≤ target.profile.directThreshold fat.toUInt32.toNat shMax.toUInt32.toNat))
    simp [hWinN, hFatN, hShXN, hDirLt]) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResChanStride "resChanStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResRowStride "resRowStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResRowBytesA "resRowBytesA" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResRowBytesB "resRowBytesB" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by
    change ¬ (chs.toUInt32.toNat != 2 * min (alignUp cp.w.toUInt32.toNat 8) (max ((128 : Nat) <<< fat.toUInt32.toNat >>> shPref.toUInt32.toNat) 32))
    rw [hChsN, hWinN, hFatN, hShPN]; simp [chs, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ ((row.toUInt32.toNat < cp.c.toUInt32.toNat * (2 * min (alignUp cp.w.toUInt32.toNat 8) (max ((128 : Nat) <<< fat.toUInt32.toNat >>> shPref.toUInt32.toNat) 32)) ||
               (row.toUInt32.toNat - cp.c.toUInt32.toNat * (2 * min (alignUp cp.w.toUInt32.toNat 8) (max ((128 : Nat) <<< fat.toUInt32.toNat >>> shPref.toUInt32.toNat) 32))) % 16 != 0) = true)
    rw [hRowN, hCinN, hWinN, hFatN, hShPN]; simp [row, chs, stripW]) ?_
  refine c5_if_neg_ok (by
    change ¬ ((row.toUInt32.toNat != cp.c.toUInt32.toNat * (2 * min (alignUp cp.w.toUInt32.toNat 8) (max ((128 : Nat) <<< fat.toUInt32.toNat >>> shPref.toUInt32.toNat) 32)) ||
               row.toUInt32.toNat != cp.c.toUInt32.toNat * (2 * min (alignUp cp.w.toUInt32.toNat 8) (max ((128 : Nat) <<< fat.toUInt32.toNat >>> shPref.toUInt32.toNat) 32))) = true)
    rw [hRowN, hCinN, hWinN, hFatN, hShPN]; simp [row, chs, stripW]) ?_
  refine c5_bind_ok (c5_vCheckTaskL2Accesses_2_ok _ _ _
    (by simp only [hSrcBN, hThN, hRowN]; exact Nat.lt_add_of_pos_right hSz1Pos)
    (by simp only [hSrcBN, hThN, hRowN]; exact Nat.not_lt.mp hSrcCap) (by simp only [hSrcBN]; exact hSrcBase64)
    (by simp only [hResBN, hThN, hRowN]; exact Nat.lt_add_of_pos_right hSz1Pos)
    (by simp only [hResBN, hThN, hRowN]; exact Nat.not_lt.mp hResCap) (by simp only [hResBN]; exact hResBase64)
    (by simp only [hSrcBN, hResBN, hThN, hRowN]; have hD := hL2Fit'.2.2; dsimp only [szRes, sz1] at hD; rw [hDirEq] at hD; simp only [Bool.false_eq_true, ↓reduceIte] at hD; exact hD)) ?_
  refine c5_bind_ok (c5_vDecodeSrcDep_first_ok info wsO regSrc1Dep regSrc1DmaCfg "src1Dep" "src1DmaCfg" s!"task {tView.taskIndex} (NE view)"
    { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep }
    { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaCfg } hBar0 (c5_find_list_some (by rw [hWsDef]; rfl)) rfl hSDCode hSDTask hSDDist hSDK (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Fmt "src1Fmt" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_if_neg_ok (by change ¬ (((0 : Nat) <<< 32 ||| cp.inOff.toUInt32.toNat) % 64 != 0) = true; simp [hInOffN, hInOff.1]) ?_
  refine c5_bind_ok (c5_view_checkStride_some_ok wsO cp.h.toUInt32.toNat regSrc1DmaRowStride cp.inRowStride "src1DmaRowStride" "input DMA" s!"task {tView.taskIndex} (NE view)"
    { byteAddr := regSrc1DmaRowStride, value := cp.inRowStride.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaRowStride }
    (by rw [hWsDef]; rfl) hInRN hInRow.2.1 (fun _ => by omega)) ?_
  refine c5_bind_ok (c5_view_checkStride_some_ok wsO cp.c.toUInt32.toNat regSrc1DmaPlaneStride cp.inPlaneStride "src1DmaPlaneStride" "input DMA" s!"task {tView.taskIndex} (NE view)"
    { byteAddr := regSrc1DmaPlaneStride, value := cp.inPlaneStride.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaPlaneStride }
    (by rw [hWsDef]; rfl) hInPN hInPl.2.1 (fun _ => by omega)) ?_
  refine c5_bind_ok (c5_view_checkStride_none_ok wsO regSrc1DmaDStride "src1DmaDStride" "input DMA" s!"task {tView.taskIndex} (NE view)" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_view_checkStride_none_ok wsO regSrc1DmaNStride "src1DmaNStride" "input DMA" s!"task {tView.taskIndex} (NE view)" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp only [show (0 : UInt32).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or, hInOffN, hWinN, hHinN, hCinN, Nat.sub_self, Nat.zero_mul, Nat.add_zero]; exact hInTileNot) ?_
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
  refine c5_if_neg_ok (by change ¬ (((0 : Nat) <<< 32 ||| cp.outOff.toUInt32.toNat) % 64 != 0) = true; simp [hOutOffN, hOutOff.1]) ?_
  refine c5_bind_ok (c5_view_checkStride_some_ok wsO cp.h.toUInt32.toNat regResDmaRowStride cp.outRowStride "resDmaRowStride" "output DMA" s!"task {tView.taskIndex} (NE view)"
    { byteAddr := regResDmaRowStride, value := cp.outRowStride.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaRowStride }
    (by rw [hWsDef]; rfl) hOutRN hOutRow.2.1 (fun _ => by omega)) ?_
  refine c5_bind_ok (c5_view_checkStride_some_ok wsO cp.c.toUInt32.toNat regResDmaPlaneStride cp.outPlaneStride "resDmaPlaneStride" "output DMA" s!"task {tView.taskIndex} (NE view)"
    { byteAddr := regResDmaPlaneStride, value := cp.outPlaneStride.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaPlaneStride }
    (by rw [hWsDef]; rfl) hOutPN hOutPl.2.1 (fun _ => by omega)) ?_
  refine c5_bind_ok (c5_view_checkStride_none_ok wsO regResDmaDStride "resDmaDStride" "output DMA" s!"task {tView.taskIndex} (NE view)" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_view_checkStride_none_ok wsO regResDmaNStride "resDmaNStride" "output DMA" s!"task {tView.taskIndex} (NE view)" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp only [show (0 : UInt32).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or, hOutOffN, hWinN, hHinN, hCinN, Nat.sub_self, Nat.zero_mul, Nat.add_zero]; exact hOutTileNot) ?_
  refine c5_if_neg_ok (by
    simp only [show (0 : UInt32).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or, hOutOffN, hWinN, hHinN, hCinN, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
    exact hOutTileNot) ?_
  refine c5_bind_ok (c5_vVerifyKernelStageMulti_noKern_ok wsO _ _ (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  refine c5_bind_ok (c5_vVerifyOutputStageMulti_last_ok wsO _
    { byteAddr := regOut0, value := out0Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut0 }
    { byteAddr := regOut1, value := out1Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut1 }
    { byteAddr := regOut2, value := wOut2, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut2 }
    { byteAddr := regOut3, value := out3Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut3 }
    { byteAddr := regOut4, value := out4Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut4 }
    { byteAddr := regOut5, value := out5Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut5 } (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) hOut2F hOut2T (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  refine c5_bind_ok (c5_vCheckAllowedRegs_ok wsO _ _ (by rw [hAddrs]; simp only [Array.toList_append, Array.toList_push, List.cons_append, List.nil_append]; decide)) ?_
  rfl



/-- **Deliverable 3.4 (Real `emitDmaViewTask` / `buildViewTaskMulti` → Real TCB `verifyNeViewTaskMulti`)**:
    For a single NE/PE task that is both first and last (`totalTasks = 1`, task id 0, default
    `TaskSyncInfo`), reading its input from a BAR-bound input surface and writing its result to a
    BAR-bound output surface (no L2-resident or BAR 3 scratch operands), and for ANY `target : Target`, symbolic `ViewCopy` (`n = 1, d = 1, transposeCW = false`, `2 ≤ c, h ≤ 65535`,
    `1 ≤ w ≤ 65535`, symbolic 64B-aligned offsets & positive 64B-aligned strides satisfying `ane_hx_dma_tile`
    surface bounds), legal tiling (`fat ≤ 1`, `shPref ≤ shMax ≤ 4`, `1 ≤ th ≤ h`), disjoint 64B-aligned L2
    staging bases within 2 MiB, and BAR-bound input/output surfaces in `info`,
    `emitDmaViewTask` emits a `TaskDesc` whose decoded task passes the REAL TCB verifier
    `Vane.Verify.verifyNeViewTaskMulti` with `.ok fp`, `fp.kind = .neView`, `fp.engine = .ne`! -/
theorem emitDmaViewTask_verifyNeViewTaskMulti_sound
    (target : Target) (cp : ViewCopy)
    (fat shPref shMax th srcStageBase resStageBase totalWords : Nat)
    (inSlot outSlot : UInt8) (inSurf outSurf : ValidatedSurface) (info : HwxInfo) (payloadOff : Nat → Nat)
    (hTgt : info.target = target)
    (hN : cp.n = 1) (hD : cp.d = 1) (hTr : cp.transposeCW = false)
    (hC : 2 ≤ cp.c ∧ cp.c ≤ 65535) (hH : 2 ≤ cp.h ∧ cp.h ≤ 65535) (hW : 1 ≤ cp.w ∧ cp.w ≤ 65535)
    (hFat : fat ≤ 1) (hSh : shPref ≤ shMax ∧ shMax ≤ 4) (hTh : 1 ≤ th ∧ th ≤ cp.h)
    (hWords : 9 ≤ totalWords ∧ totalWords ≤ 0x7ff)
    (hSlotsNe : outSlot ≠ inSlot)
    (hBar0 : resolveBarTarget info barSlotConfigZero = .ok .configZero)
    (hBarIn : resolveBarTarget info inSlot = .ok (.surface inSurf))
    (hBarOut : resolveBarTarget info outSlot = .ok (.surface outSurf))
    (hInDir : inSurf.direction = .input) (hOutDir : outSurf.direction = .output)
    (hInOff : cp.inOff % 64 = 0 ∧ cp.inOff ≤ maxU32Nat)
    (hOutOff : cp.outOff % 64 = 0 ∧ cp.outOff ≤ maxU32Nat)
    (hInRow : cp.inRowStride > 0 ∧ cp.inRowStride % 64 = 0 ∧ cp.inRowStride ≤ maxU32Nat)
    (hInPl : cp.inPlaneStride > 0 ∧ cp.inPlaneStride % 64 = 0 ∧ cp.inPlaneStride ≤ maxU32Nat)
    (hOutRow : cp.outRowStride > 0 ∧ cp.outRowStride % 64 = 0 ∧ cp.outRowStride ≤ maxU32Nat)
    (hOutPl : cp.outPlaneStride > 0 ∧ cp.outPlaneStride % 64 = 0 ∧ cp.outPlaneStride ≤ maxU32Nat)
    (hInTile : alignUp (cp.inOff + (2 * cp.w + (cp.h - 1) * cp.inRowStride + (cp.c - 1) * cp.inPlaneStride)) 64 ≤
      min inSurf.span.toNat inSurf.sect.size.toNat)
    (hOutTile : alignUp (cp.outOff + (2 * cp.w + (cp.h - 1) * cp.outRowStride + (cp.c - 1) * cp.outPlaneStride)) 64 ≤
      min outSurf.span.toNat outSurf.sect.size.toNat)
    (hSrcBase64 : srcStageBase % 64 = 0) (hResBase64 : resStageBase % 64 = 0)
    (hL2Fit :
      let stripW := ((128 : Nat) <<< fat) >>> shPref
      let chs := 2 * min (alignUp cp.w 8) (max stripW 32)
      let row := cp.c * chs
      let sz1 := th * row
      let direct := target.profile.directThreshold fat shMax ≥ min 32 cp.w
      let szRes := if direct then ((1 : Nat) <<< fat) * 512 else th * row
      srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase)) :
    let direct : Bool := decide (target.profile.directThreshold fat shMax ≥ min 32 cp.w)
    let t : Tiling := {
      logNE := fat, f := 0, fat := fat, ocg := 0, shPref := shPref, shMax := shMax, tileHeight := th
    }
    let vp : ViewTaskPlan := {
      tiling := t, direct := direct, srcStageBase := srcStageBase, resStageBase := resStageBase, l2TaskPeak := 0
    }
    let sh4 : Shape4D := { n := 1, c := cp.c, h := cp.h, w := cp.w }
    let pt : PreparedEmitTask := {
      task := {
        id := 0, name := "view", logicalId := "view", opKind := "dmaView",
        engine := .ne, isNeCompute := false, op := .dmaView default "view",
        tilePlan := .dmaView vp cp false false, inputs := #[0], output := 1, outShape := sh4
      },
      src1Storage := .surface 0 .input inSlot 0 {} sh4,
      src2Storage? := none,
      resStorage := .surface 1 .output outSlot 0 {} sh4,
      l2Accesses := #[], dramAccesses := #[], hasSrc1Dma := true, hasSrc2Dma := false
    }
    let sync : TaskSyncInfo := { hasSrc1Dma := true }
    ∃ td hdr fp,
      emitDmaViewTask target 1 pt sync vp cp = .ok td ∧
      encodeTaskHeaderMulti target 0 totalWords (fat + 1) true true 0 none none = .ok hdr ∧
      verifyNeViewTaskMulti 1 false false info (decodedTaskOfTaskDesc td hdr payloadOff) = .ok fp ∧
      fp.kind = .neView ∧ fp.engine = .ne ∧ fp.taskIndex = 0 := by
  rcases Bool.eq_false_or_eq_true (decide (target.profile.directThreshold fat shMax ≥ min 32 cp.w)) with hDirEq | hDirEq
  · exact emitDmaViewTask_verifyNeViewTaskMulti_direct target cp fat shPref shMax th srcStageBase resStageBase totalWords
      inSlot outSlot inSurf outSurf info payloadOff hTgt hN hD hTr hC hH hW hFat hSh hTh hWords hSlotsNe
      hBar0 hBarIn hBarOut hInDir hOutDir hInOff hOutOff hInRow hInPl hOutRow hOutPl hInTile hOutTile
      hSrcBase64 hResBase64 hL2Fit hDirEq
  · exact emitDmaViewTask_verifyNeViewTaskMulti_staged target cp fat shPref shMax th srcStageBase resStageBase totalWords
      inSlot outSlot inSurf outSurf info payloadOff hTgt hN hD hTr hC hH hW hFat hSh hTh hWords hSlotsNe
      hBar0 hBarIn hBarOut hInDir hOutDir hInOff hOutOff hInRow hInPl hOutRow hOutPl hInTile hOutTile
      hSrcBase64 hResBase64 hL2Fit hDirEq

end Vane.Proofs.C5WholePass
