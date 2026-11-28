import Vane.Proofs.C5TaskEmitDefs

/-!
# Sub-Milestone C5b — Section 3.4: `emitDmaViewTask` → `verifyNeViewTaskMulti` Soundness (helpers & evaluation lemma)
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

theorem c5_view_checkStride_some_ok (ws : Array DecodedWrite) (dim addr sv : Nat)
    (nm dirLbl prefixMsg : String) (wr : DecodedWrite)
    (hFind : ws.toList.find? (fun w => w.byteAddr == addr) = some wr)
    (hVal : wr.value.toNat = sv) (h64 : sv % 64 = 0) (hPos : dim > 1 → sv ≠ 0) :
    (do
      match ws.find? (fun w => w.byteAddr == addr) with
      | some wr =>
        let sv := wr.value.toNat
        if sv % 64 != 0 then
          throw s!"{prefixMsg}: {dirLbl} {nm} ({sv}) is not {64}-byte aligned"
        if dim > 1 && sv == 0 then
          throw s!"{prefixMsg}: {dirLbl} {nm} must be > 0 for dim={dim} > 1"
        pure sv
      | none =>
        if dim > 1 then
          throw s!"{prefixMsg}: {dirLbl} missing required stride {nm} ({toHex addr}) for dim={dim} > 1"
        pure 0 : Except String Nat) = .ok sv := by
  rw [← Array.find?_toList, hFind]; dsimp only; rw [hVal]
  have h1 : (sv % 64 != 0) = false := by simp [h64]
  have h2 : (decide (dim > 1) && (sv == 0)) = false := by
    by_cases hd : dim > 1
    · simp [hd, hPos hd]
    · simp [hd]
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]

theorem c5_view_checkStride_none_ok (ws : Array DecodedWrite) (addr : Nat)
    (nm dirLbl prefixMsg : String)
    (hFind : ws.toList.find? (fun w => w.byteAddr == addr) = none) :
    (do
      match ws.find? (fun w => w.byteAddr == addr) with
      | some wr =>
        let sv := wr.value.toNat
        if sv % 64 != 0 then
          throw s!"{prefixMsg}: {dirLbl} {nm} ({sv}) is not {64}-byte aligned"
        if 1 > 1 && sv == 0 then
          throw s!"{prefixMsg}: {dirLbl} {nm} must be > 0 for dim={1} > 1"
        pure sv
      | none =>
        if 1 > 1 then
          throw s!"{prefixMsg}: {dirLbl} missing required stride {nm} ({toHex addr}) for dim={1} > 1"
        pure 0 : Except String Nat) = .ok 0 := by
  rw [← Array.find?_toList, hFind]; rfl

def viewDirectAddrs : List Nat :=
  [regWin, regHin, regCin, regWout, regHout, regCout, regBatchN, regDwGroups, regTH, regNeCommon, regNeTile, regTargetCfg, regSrc1Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride, regSrc1RowBytesA, regSrc1RowBytesB, regResCfg, regResBase, regNeOp, regNeScale, regSrc1DmaCfg, regSrc1Fmt, regResFmt, regSrc2Cfg, regSrc1DmaRowStride, regSrc1DmaPlaneStride, regResDmaRowStride, regResDmaPlaneStride, regKernelStage, regOut0, regOut1, regOut2, regOut3, regOut4, regOut5, regSrc1BaseLo, regSrc1BaseHi, regResBaseLo, regResBaseHi, regSrc1Dep, regResDep]

def viewStagedAddrs : List Nat :=
  [regWin, regHin, regCin, regWout, regHout, regCout, regBatchN, regDwGroups, regTH, regNeCommon, regNeTile, regTargetCfg, regSrc1Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride, regSrc1RowBytesA, regSrc1RowBytesB, regResCfg, regResBase, regNeOp, regNeScale, regSrc1DmaCfg, regSrc1Fmt, regResFmt, regSrc2Cfg, regResChanStride, regResRowStride, regResRowBytesA, regResRowBytesB, regSrc1DmaRowStride, regSrc1DmaPlaneStride, regResDmaRowStride, regResDmaPlaneStride, regKernelStage, regOut0, regOut1, regOut2, regOut3, regOut4, regOut5, regSrc1BaseLo, regSrc1BaseHi, regResBaseLo, regResBaseHi, regSrc1Dep, regResDep]

theorem c5_ite_true {α : Type} {P : Prop} [Decidable P] (h : P) {a b r : α} (hr : a = r) :
    (if P then a else b) = r := by
  split
  · exact hr
  · contradiction

theorem c5_ite_false {α : Type} {P : Prop} [Decidable P] (h : ¬ P) {a b r : α} (hr : b = r) :
    (if P then a else b) = r := by
  split
  · contradiction
  · exact hr

set_option maxHeartbeats 400000 in
theorem emitDmaViewTask_view_eval
    (target : Target) (cp : ViewCopy)
    (fat shPref shMax th srcStageBase resStageBase : Nat)
    (direct : Bool) (inSlot outSlot : UInt8)
    (wWin wHin wBatchN wDw wTH wNeCom wNeTile wSrc1Cfg wResCfg wSrc1Dep wResDep wOut2 : UInt32)
    (hN : cp.n = 1) (hD : cp.d = 1) (hTr : cp.transposeCW = false)
    (hC : 2 ≤ cp.c ∧ cp.c ≤ 65535) (hH : 2 ≤ cp.h ∧ cp.h ≤ 65535) (hW : 1 ≤ cp.w ∧ cp.w ≤ 65535)
    (hFat : fat ≤ 1) (hSh : shPref ≤ shMax ∧ shMax ≤ 4) (hTh : 1 ≤ th ∧ th ≤ cp.h)
    (hInOff : cp.inOff ≤ maxU32Nat) (hOutOff : cp.outOff ≤ maxU32Nat)
    (hInRow : cp.inRowStride ≤ maxU32Nat) (hInPl : cp.inPlaneStride ≤ maxU32Nat)
    (hOutRow : cp.outRowStride ≤ maxU32Nat) (hOutPl : cp.outPlaneStride ≤ maxU32Nat)
    (hSrcU32 : srcStageBase ≤ maxU32Nat) (hResU32 : resStageBase ≤ maxU32Nat)
    (hChsU32 : 2 * min (alignUp cp.w 8) (max (((128 : Nat) <<< fat) >>> shPref) 32) ≤ maxU32Nat)
    (hRowU32 : cp.c * (2 * min (alignUp cp.w 8) (max (((128 : Nat) <<< fat) >>> shPref) 32)) ≤ maxU32Nat)
    (hInAnd : (cp.inOff &&& 0xffffffff) = cp.inOff) (hInHi : cp.inOff >>> 32 = 0)
    (hOutAnd : (cp.outOff &&& 0xffffffff) = cp.outOff) (hOutHi : cp.outOff >>> 32 = 0)
    (hWinE : encodeWord (dim16Layout "Win") #[("val", cp.w.toUInt32)] = .ok wWin)
    (hHinE : encodeWord (dim16Layout "Hin") #[("val", cp.h.toUInt32)] = .ok wHin)
    (hBatchE : encodeWord (dim16Layout "BatchN") #[("val", 1)] = .ok wBatchN)
    (hDwE : encodeWord dwGroupsLayout #[("perGroupIn", 1)] = .ok wDw)
    (hTHE : encodeWord (dim16Layout "TH") #[("val", th.toUInt32)] = .ok wTH)
    (hNeComRaw : encodeWord neViewCommonLayout #[
      ("kind", 0), ("shPref", shPref.toUInt32), ("shMin", shPref.toUInt32), ("shMax", shMax.toUInt32),
      ("F", 0), ("transposeOut", 0), ("transposeWideGroup", 0)] = .ok wNeCom)
    (hNeTileRaw : encodeWord neTileLayout #[("ocg", 0), ("fat", fat.toUInt32), ("WU", 0)] = .ok wNeTile)
    (hSrc1CfgRaw : encodeWord (portCfgMultiLayout "src1Cfg") #[
      ("mode", portModeDma), ("handoffNe", 0), ("handoffPe", 0), ("waitNe4", 1), ("waitNe5", 1),
      ("dmaFlag", 1), ("P", 1), ("waitPe20", 1), ("waitPe22", 1)] = .ok wSrc1Cfg)
    (hResCfgRaw : encodeWord resCfgMultiLayout #[
      ("mode", portModeDma), ("direct", if direct then 1 else 0), ("waitNe4", 1), ("waitNe5", 1),
      ("dmaFlag", 1), ("P", 1), ("waitPe20", 1), ("waitPe22", 1)] = .ok wResCfg)
    (hOut2E : encodeWord out2Layout #[("form", out2FormValue), ("task", 0)] = .ok wOut2)
    (hSrc1DepRaw : encodeWord (srcDepMultiLayout "src1Dep") #[
      ("code", srcDepCodeDma), ("task", 0), ("depDist", 0), ("depKind", 0)] = .ok wSrc1Dep)
    (hResDepE : encodeWord resDepLayout #[("code", resDepCode target), ("task", 0), ("direct", if direct then 1 else 0)] = .ok wResDep) :
    let chs := 2 * min (alignUp cp.w 8) (max (((128 : Nat) <<< fat) >>> shPref) 32)
    let row := cp.c * chs
    let t : Tiling := { logNE := fat, f := 0, fat := fat, ocg := 0, shPref := shPref, shMax := shMax, tileHeight := th }
    let vp : ViewTaskPlan := { tiling := t, direct := direct, srcStageBase := srcStageBase, resStageBase := resStageBase, l2TaskPeak := 0 }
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
    emitDmaViewTask target 1 pt sync vp cp = .ok {
      taskId := 0, logNE := fat, eneOverride := some (fat + 1), isFirst := true, isLast := true, liveL2Mask := 0,
      plainWrites :=
        (#[{ byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin },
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
           { byteAddr := regSrc2Cfg, value := src2CfgValue }] ++
         (if !direct then
           #[{ byteAddr := regResChanStride, value := chs.toUInt32 },
             { byteAddr := regResRowStride, value := row.toUInt32 },
             { byteAddr := regResRowBytesA, value := row.toUInt32 },
             { byteAddr := regResRowBytesB, value := row.toUInt32 }]
          else #[]) ++
         #[{ byteAddr := regSrc1DmaRowStride, value := cp.inRowStride.toUInt32 },
           { byteAddr := regSrc1DmaPlaneStride, value := cp.inPlaneStride.toUInt32 },
           { byteAddr := regResDmaRowStride, value := cp.outRowStride.toUInt32 },
           { byteAddr := regResDmaPlaneStride, value := cp.outPlaneStride.toUInt32 },
           { byteAddr := regKernelStage, value := kernelStageNoKernValue },
           { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
           { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
           { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }]),
      barWrites := #[
        { baseByteAddr := regSrc1BaseLo, barSlot := inSlot, values := #[cp.inOff.toUInt32, 0] },
        { baseByteAddr := regResBaseLo, barSlot := outSlot, values := #[cp.outOff.toUInt32, 0] },
        { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] },
        { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }],
      kernelRelocs := #[]
    } := by
  intro chs row t vp sh4 pt sync
  have h0U32 : (0 : Nat) ≤ maxU32Nat := by unfold maxU32Nat; omega
  have h1U32 : (1 : Nat) ≤ maxU32Nat := by unfold maxU32Nat; omega
  have h0Chk : ∀ lbl, natToU32Checked 0 lbl = .ok 0 := fun lbl => by
    rw [c5_natToU32Checked_ok 0 lbl h0U32]; rfl
  have h1Chk : ∀ lbl, natToU32Checked 1 lbl = .ok 1 := fun lbl => by
    rw [c5_natToU32Checked_ok 1 lbl h1U32]; rfl
  have hWu : t.wu = 0 := by unfold Tiling.wu; dsimp only [t]; omega
  have hCpZero : ({ cp with inOff := 0 + cp.inOff, outOff := 0 + cp.outOff } : ViewCopy) = cp := by
    cases cp; simp
  have hSrcChs : viewSrcChanStride cp t = chs := by unfold viewSrcChanStride; rfl
  have hSrcRow : viewSrcRowStride cp t = row := by
    unfold viewSrcRowStride viewSrcChanStride; simp only [hD, Nat.one_mul]; rfl
  have hResChs : viewResChanStride cp t = chs := by
    unfold viewResChanStride; simp only [hTr, Bool.false_eq_true, ↓reduceIte]; rfl
  have hResRow : viewResRowStride cp t = row := by
    unfold viewResRowStride viewResChanStride; simp only [hTr, Bool.false_eq_true, ↓reduceIte]; rfl
  have hEmitEq : emitDmaViewTask target 1 pt sync vp cp = buildViewTaskMulti target cp vp 0 1 inSlot outSlot false sync 0 := by
    unfold emitDmaViewTask
    dsimp only [pt, vp, sync]
    simp only [Bool.not_false, Bool.and_self, ↓reduceIte, bind, Except.bind, pure, Except.pure, hCpZero]
  rw [hEmitEq]
  unfold buildViewTaskMulti
  dsimp only [t, vp, sync]
  refine c5_bind_ok (c5_natToU32Checked_ok cp.w "Win" (by unfold maxU32Nat; omega)) ?_
  refine c5_bind_ok hWinE ?_
  refine c5_bind_ok (c5_natToU32Checked_ok cp.h "Hin" (by unfold maxU32Nat; omega)) ?_
  refine c5_bind_ok hHinE ?_
  refine c5_bind_ok (c5_natToU32Checked_ok cp.c "Cin" (by unfold maxU32Nat; omega)) ?_
  refine c5_bind_ok (by rw [hN]; exact h1Chk "BatchN") ?_
  refine c5_bind_ok hBatchE ?_
  refine c5_bind_ok (by rw [hTr]; exact h1Chk "groupCode") ?_
  refine c5_bind_ok hDwE ?_
  refine c5_bind_ok (c5_natToU32Checked_ok th "TH" (by unfold maxU32Nat; omega)) ?_
  refine c5_bind_ok hTHE ?_
  refine c5_bind_ok (c5_natToU32Checked_ok shPref "shPref" (by unfold maxU32Nat; omega)) ?_
  refine c5_bind_ok (c5_natToU32Checked_ok shPref "shMin" (by unfold maxU32Nat; omega)) ?_
  refine c5_bind_ok (c5_natToU32Checked_ok shMax "shMax" (by unfold maxU32Nat; omega)) ?_
  refine c5_bind_ok (h0Chk "F") ?_
  refine c5_bind_ok (by rw [hTr]; exact hNeComRaw) ?_
  refine c5_bind_ok (h0Chk "ocg") ?_
  refine c5_bind_ok (c5_natToU32Checked_ok fat "fat" (by unfold maxU32Nat; omega)) ?_
  refine c5_bind_ok (by rw [hWu]; exact h0Chk "WU") ?_
  refine c5_bind_ok hNeTileRaw ?_
  refine c5_bind_ok hSrc1CfgRaw ?_
  refine c5_bind_ok hResCfgRaw ?_
  refine c5_bind_ok (c5_natToU32Checked_ok srcStageBase "src1Base" hSrcU32) ?_
  refine c5_bind_ok (by rw [hSrcChs]; exact c5_natToU32Checked_ok chs "src1ChanStride" hChsU32) ?_
  refine c5_bind_ok (by rw [hSrcRow]; exact c5_natToU32Checked_ok row "src1RowStride" hRowU32) ?_
  refine c5_bind_ok (by rw [hSrcChs]; exact c5_natToU32Checked_ok row "src1RowBytesA" hRowU32) ?_
  refine c5_bind_ok (by rw [hD, hSrcChs, Nat.one_mul]; exact c5_natToU32Checked_ok row "src1RowBytesB" hRowU32) ?_
  refine c5_bind_ok (c5_natToU32Checked_ok resStageBase "resBase" hResU32) ?_
  refine c5_ite_false (by omega) ?_
  refine c5_ite_true (by decide) ?_
  have hGtH : cp.h > 1 := by omega
  have hGtC : cp.c > 1 := by omega
  have hNotN : ¬ (cp.n > 1) := by omega
  have hNotD : ¬ (cp.d > 1) := by omega
  cases direct
  · refine c5_ite_true (by decide) ?_
    refine c5_bind_ok (by rw [hResChs]; exact c5_natToU32Checked_ok chs "resChanStride" hChsU32) ?_
    refine c5_bind_ok (by rw [hResRow]; exact c5_natToU32Checked_ok row "resRowStride" hRowU32) ?_
    refine c5_bind_ok (by rw [hTr, hResChs]; exact c5_natToU32Checked_ok row "resRowBytesA" hRowU32) ?_
    refine c5_bind_ok (by rw [hTr, hResChs]; exact c5_natToU32Checked_ok row "resRowBytesB" hRowU32) ?_
    refine c5_ite_true hGtH ?_
    refine c5_bind_ok (c5_natToU32Checked_ok cp.inRowStride "src1DmaRowStride" hInRow) ?_
    refine c5_ite_true hGtC ?_
    refine c5_bind_ok (c5_natToU32Checked_ok cp.inPlaneStride "src1DmaPlaneStride" hInPl) ?_
    refine c5_ite_false hNotD ?_
    refine c5_ite_false hNotN ?_
    refine c5_ite_true hGtH ?_
    refine c5_bind_ok (c5_natToU32Checked_ok cp.outRowStride "resDmaRowStride" hOutRow) ?_
    refine c5_ite_true (by rw [hTr]; exact hGtC) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok cp.outPlaneStride "resDmaPlaneStride" hOutPl) ?_
    refine c5_ite_false hNotD ?_
    refine c5_ite_false hNotN ?_
    refine c5_bind_ok (h0Chk "taskId") ?_
    refine c5_ite_true (by decide) ?_
    refine c5_bind_ok hOut2E ?_
    refine c5_bind_ok (h0Chk "src1DepDist") ?_
    refine c5_bind_ok (h0Chk "src1DepKind") ?_
    refine c5_bind_ok hSrc1DepRaw ?_
    refine c5_bind_ok hResDepE ?_
    refine c5_bind_ok (by rw [hInAnd]; exact c5_natToU32Checked_ok cp.inOff "src1BaseLo" hInOff) ?_
    refine c5_bind_ok (by rw [hInHi]; exact h0Chk "src1BaseHi") ?_
    refine c5_bind_ok (by rw [hOutAnd]; exact c5_natToU32Checked_ok cp.outOff "resBaseLo" hOutOff) ?_
    refine c5_bind_ok (by rw [hOutHi]; exact h0Chk "resBaseHi") ?_
    apply congrArg Except.ok
    simp only [Bool.not_false, ↓reduceIte, show (0 == 0) = true from rfl, show (0 + 1 == 1) = true from rfl,
      TaskDesc.mk.injEq, true_and, and_true]
    apply Array.toList_inj.mp; simp only [Array.toList_append, Array.toList_push, List.cons_append, List.nil_append]
  · refine c5_ite_false (by decide) ?_
    refine c5_ite_true hGtH ?_
    refine c5_bind_ok (c5_natToU32Checked_ok cp.inRowStride "src1DmaRowStride" hInRow) ?_
    refine c5_ite_true hGtC ?_
    refine c5_bind_ok (c5_natToU32Checked_ok cp.inPlaneStride "src1DmaPlaneStride" hInPl) ?_
    refine c5_ite_false hNotD ?_
    refine c5_ite_false hNotN ?_
    refine c5_ite_true hGtH ?_
    refine c5_bind_ok (c5_natToU32Checked_ok cp.outRowStride "resDmaRowStride" hOutRow) ?_
    refine c5_ite_true (by rw [hTr]; exact hGtC) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok cp.outPlaneStride "resDmaPlaneStride" hOutPl) ?_
    refine c5_ite_false hNotD ?_
    refine c5_ite_false hNotN ?_
    refine c5_bind_ok (h0Chk "taskId") ?_
    refine c5_ite_true (by decide) ?_
    refine c5_bind_ok hOut2E ?_
    refine c5_bind_ok (h0Chk "src1DepDist") ?_
    refine c5_bind_ok (h0Chk "src1DepKind") ?_
    refine c5_bind_ok hSrc1DepRaw ?_
    refine c5_bind_ok hResDepE ?_
    refine c5_bind_ok (by rw [hInAnd]; exact c5_natToU32Checked_ok cp.inOff "src1BaseLo" hInOff) ?_
    refine c5_bind_ok (by rw [hInHi]; exact h0Chk "src1BaseHi") ?_
    refine c5_bind_ok (by rw [hOutAnd]; exact c5_natToU32Checked_ok cp.outOff "resBaseLo" hOutOff) ?_
    refine c5_bind_ok (by rw [hOutHi]; exact h0Chk "resBaseHi") ?_
    apply congrArg Except.ok
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, show (0 == 0) = true from rfl, show (0 + 1 == 1) = true from rfl,
      TaskDesc.mk.injEq, true_and, and_true]
    apply Array.toList_inj.mp; simp only [Array.toList_append, Array.toList_push, List.cons_append, List.nil_append]

end Vane.Proofs.C5WholePass
