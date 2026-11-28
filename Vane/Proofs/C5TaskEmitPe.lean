import Vane.Proofs.C5TaskEmitDefs

/-!
# Sub-Milestone C5b — Section 3.1: `emitPeTask` → `verifyPeTaskMulti` Soundness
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

private def peDirectAddrs : List Nat :=
  [regWin, regHin, regCin, regWout, regHout, regCout, regBatchN, regTH, regPeCommon, regPeTile,
   regTargetCfg, regSrc1Cfg, regResCfg, regSrc2Cfg, regPeOp, regSrc1Base, regSrc1ChanStride,
   regSrc1RowStride, regSrc1RowBytesA, regSrc1RowBytesB, regSrc1DmaCfg, regSrc1DmaRowStride,
   regSrc1DmaPlaneStride, regSrc1Fmt, regResBase, regResDmaRowStride, regResDmaPlaneStride,
   regResFmt, regKernelStage, regOut0, regOut1, regOut2, regOut3, regOut4, regOut5,
   regSrc1BaseLo, regSrc1BaseHi, regSrc1Dep, regResBaseLo, regResBaseHi, regResDep]

private def peStagedAddrs : List Nat :=
  [regWin, regHin, regCin, regWout, regHout, regCout, regBatchN, regTH, regPeCommon, regPeTile,
   regTargetCfg, regSrc1Cfg, regResCfg, regSrc2Cfg, regPeOp, regSrc1Base, regSrc1ChanStride,
   regSrc1RowStride, regSrc1RowBytesA, regSrc1RowBytesB, regSrc1DmaCfg, regSrc1DmaRowStride,
   regSrc1DmaPlaneStride, regSrc1Fmt, regResBase, regResDmaRowStride, regResDmaPlaneStride,
   regResFmt, regResChanStride, regResRowStride, regResRowBytesA, regResRowBytesB,
   regKernelStage, regOut0, regOut1, regOut2, regOut3, regOut4, regOut5,
   regSrc1BaseLo, regSrc1BaseHi, regSrc1Dep, regResBaseLo, regResBaseHi, regResDep]

private theorem c5_pe_allowed_op_ok {β : Type} (ws : Array DecodedWrite) (w : DecodedWrite)
    {k1 : DecodedWrite → Except String β} {k2 : Except String β} {b : β}
    (hf : ws.toList.find? (fun x => x.byteAddr == regPeOp) = some w)
    (hk : k1 w = .ok b) :
    (match ws.find? (fun x => x.byteAddr == regPeOp) with
      | some v => k1 v
      | none => k2) = .ok b := by
  rw [← Array.find?_toList, hf]; exact hk

set_option maxHeartbeats 400000 in
private theorem emitPeTask_unary_eval
    (target : Target) (buffers : Array BufferStorage)
    (dims : TensorDims) (k th srcStageBase resStageBase : Nat)
    (direct : Bool) (op : PeOp) (inSlot outSlot : UInt8)
    (wWin wHin wTH wPeTile wSrc1Cfg wResCfg wSrc1Dep wResDep wOut2 : UInt32)
    (hOp : op = .abs ∨ op = .square)
    (hWU32 : dims.w ≤ maxU32Nat) (hHU32 : dims.h ≤ maxU32Nat)
    (hCU32 : dims.c ≤ maxU32Nat) (hThU32 : th ≤ maxU32Nat)
    (hSrcU32 : srcStageBase ≤ maxU32Nat) (hResU32 : resStageBase ≤ maxU32Nat)
    (hRow1U32 : 2 * min (alignUp dims.w 8) (max (peStripWidth k) 32) ≤ maxU32Nat)
    (hU1U32 : dims.c * (2 * min (alignUp dims.w 8) (max (peStripWidth k) 32)) ≤ maxU32Nat)
    (hDmaRowU32 : alignUp (2 * dims.w) 64 ≤ maxU32Nat)
    (hDmaU32 : dims.h * alignUp (2 * dims.w) 64 ≤ maxU32Nat)
    (hWinE : encodeWord (dim16Layout "Win") #[("val", dims.w.toUInt32)] = .ok wWin)
    (hHinE : encodeWord (dim16Layout "Hin") #[("val", dims.h.toUInt32)] = .ok wHin)
    (hTHE : encodeWord (dim16Layout "TH") #[("val", th.toUInt32)] = .ok wTH)
    (hPeComE : encodeWord peCommonLayout #[("mode", peCommonOneSrcValue)] = .ok peCommonOneSrcValue)
    (hPeTileE : encodePeTileWord false k th = .ok wPeTile)
    (hSrc1CfgE : encodeSrcPortCfgMulti "src1Cfg" true false false false false false = .ok wSrc1Cfg)
    (hResCfgE : encodeResPortCfgMulti true false direct = .ok wResCfg)
    (hSrc1DepE : encodeSrcDepMulti "src1Dep" 0 0 0 = .ok wSrc1Dep)
    (hResDepE : encodeWord resDepLayout #[("code", resDepCode target), ("task", 0), ("direct", if direct then 1 else 0)] = .ok wResDep)
    (hOutWritesE : outputStageWrites 0 = .ok #[
      { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
      { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
      { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }]) :
    let row1 := 2 * min (alignUp dims.w 8) (max (peStripWidth k) 32)
    let u1 := dims.c * row1
    let pp : PeTaskPlan := {
      outDims := dims, hwSrc1 := dims, hwSrc2? := none,
      tiling := { k := k, tileHeight := th }, direct := direct,
      src1StageBase := srcStageBase, src2StageBase := 0, resStageBase := resStageBase, l2TaskPeak := 0
    }
    let sh4 : Shape4D := { n := 1, c := dims.c, h := dims.h, w := dims.w }
    let pt : PreparedEmitTask := {
      task := {
        id := 0, name := "pe", logicalId := "pe", opKind := "pe",
        engine := .pe, isNeCompute := false, op := .pe (.unary op) none,
        tilePlan := .pe pp, inputs := #[0], output := 1, outShape := sh4
      },
      src1Storage := .surface 0 .input inSlot 0 {} sh4,
      src2Storage? := none,
      resStorage := .surface 1 .output outSlot 0 {} sh4,
      l2Accesses := #[], dramAccesses := #[], hasSrc1Dma := true, hasSrc2Dma := false
    }
    let sync : TaskSyncInfo := { hasSrc1Dma := true }
    emitPeTask target 1 buffers pt sync (.unary op) = .ok {
      taskId := 0, logNE := 0, eneOverride := some 0, isFirst := true, isLast := true, liveL2Mask := 0,
      plainWrites :=
        (#[{ byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin },
           { byteAddr := regCin, value := dims.c.toUInt32 },
           { byteAddr := regWout, value := wWin }, { byteAddr := regHout, value := wHin },
           { byteAddr := regCout, value := dims.c.toUInt32 },
           { byteAddr := regBatchN, value := 1 }, { byteAddr := regTH, value := wTH },
           { byteAddr := regPeCommon, value := peCommonOneSrcValue }, { byteAddr := regPeTile, value := wPeTile },
           { byteAddr := regTargetCfg, value := 0 }, { byteAddr := regSrc1Cfg, value := wSrc1Cfg },
           { byteAddr := regResCfg, value := wResCfg }, { byteAddr := regSrc2Cfg, value := src2CfgValue },
           { byteAddr := regPeOp, value := if op == .abs then peOpAbsValue else peOpSquareValue },
           { byteAddr := regSrc1Base, value := srcStageBase.toUInt32 },
           { byteAddr := regSrc1ChanStride, value := row1.toUInt32 },
           { byteAddr := regSrc1RowStride, value := u1.toUInt32 },
           { byteAddr := regSrc1RowBytesA, value := u1.toUInt32 },
           { byteAddr := regSrc1RowBytesB, value := u1.toUInt32 },
           { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
           { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32 },
           { byteAddr := regSrc1DmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32 },
           { byteAddr := regSrc1Fmt, value := srcFmtWordP1 },
           { byteAddr := regResBase, value := resStageBase.toUInt32 },
           { byteAddr := regResDmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32 },
           { byteAddr := regResDmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32 },
           { byteAddr := regResFmt, value := resFmtWordP1 }] ++
         (if !direct then
           #[{ byteAddr := regResChanStride, value := row1.toUInt32 },
             { byteAddr := regResRowStride, value := u1.toUInt32 },
             { byteAddr := regResRowBytesA, value := u1.toUInt32 },
             { byteAddr := regResRowBytesB, value := u1.toUInt32 }]
          else #[]) ++
         #[{ byteAddr := regKernelStage, value := kernelStageNoKernValue },
           { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
           { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
           { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }]),
      barWrites := #[
        { baseByteAddr := regSrc1BaseLo, barSlot := inSlot, values := #[0, 0] },
        { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] },
        { baseByteAddr := regResBaseLo, barSlot := outSlot, values := #[0, 0] },
        { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }
      ],
      kernelRelocs := #[]
    } := by
  intro row1 u1 pp sh4 pt sync
  have h0U32 : (0 : Nat) ≤ maxU32Nat := by unfold maxU32Nat; omega
  have h0U : (0 : Nat).toUInt32 = 0 := rfl
  have h0Chk : ∀ lbl, natToU32Checked 0 lbl = .ok 0 := fun lbl => by
    rw [c5_natToU32Checked_ok 0 lbl h0U32]; rfl
  unfold emitPeTask
  dsimp only [pt, pp, sync, surfaceDmaWindow]
  refine c5_bind_ok (h0Chk "taskId") ?_
  refine c5_bind_ok hSrc1CfgE ?_
  refine c5_bind_ok (c5_natToU32Checked_ok dims.w "W" hWU32) ?_
  refine c5_bind_ok hWinE ?_
  refine c5_bind_ok (c5_natToU32Checked_ok dims.h "H" hHU32) ?_
  refine c5_bind_ok hHinE ?_
  refine c5_bind_ok (c5_natToU32Checked_ok dims.c "C" hCU32) ?_
  refine c5_bind_ok (c5_natToU32Checked_ok th "TH" hThU32) ?_
  refine c5_bind_ok hTHE ?_
  refine c5_bind_ok hPeComE ?_
  refine c5_bind_ok hPeTileE ?_
  refine c5_bind_ok hResCfgE ?_
  rcases hOp with rfl | rfl <;> (
    refine c5_bind_ok (c5_natToU32Checked_ok srcStageBase "src1Base" hSrcU32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok row1 "src1ChanStride" hRow1U32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok u1 "src1RowStride" hU1U32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok u1 "src1RowBytesA" hU1U32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok u1 "src1RowBytesB" hU1U32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok (alignUp (2 * dims.w) 64) "src1DmaRowStride" hDmaRowU32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok (dims.h * alignUp (2 * dims.w) 64) "src1DmaPlaneStride" hDmaU32) ?_
    refine c5_bind_ok hSrc1DepE ?_
    refine c5_bind_ok (by simp only [Nat.zero_mul, Nat.add_zero]; exact h0Chk "src1BaseLo") ?_
    refine c5_bind_ok (c5_natToU32Checked_ok resStageBase "resBase" hResU32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok (alignUp (2 * dims.w) 64) "resDmaRowStride" hDmaRowU32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok (dims.h * alignUp (2 * dims.w) 64) "resDmaPlaneStride" hDmaU32) ?_
    cases direct
    · refine c5_bind_ok (c5_natToU32Checked_ok row1 "resChanStride" hRow1U32) ?_
      refine c5_bind_ok (c5_natToU32Checked_ok u1 "resRowStride" hU1U32) ?_
      refine c5_bind_ok (c5_natToU32Checked_ok u1 "resRowBytesA" hU1U32) ?_
      refine c5_bind_ok (c5_natToU32Checked_ok u1 "resRowBytesB" hU1U32) ?_
      refine c5_bind_ok hResDepE ?_
      refine c5_bind_ok (by simp only [Nat.zero_mul, Nat.add_zero]; exact h0Chk "resBaseLo") ?_
      refine c5_bind_ok hOutWritesE ?_
      apply congrArg Except.ok
      simp only [Bool.not_false, ↓reduceIte, show (0 == 0) = true from rfl, show (0 + 1 == 1) = true from rfl,
        TaskDesc.mk.injEq, true_and, and_true]
      constructor
      · apply Array.toList_inj.mp; simp only [Array.toList_append, Array.toList_push, List.cons_append, List.nil_append]; rfl
      · apply Array.toList_inj.mp; simp only [Array.toList_append, List.cons_append, List.nil_append]
    · refine c5_bind_ok hResDepE ?_
      refine c5_bind_ok (by simp only [Nat.zero_mul, Nat.add_zero]; exact h0Chk "resBaseLo") ?_
      refine c5_bind_ok hOutWritesE ?_
      apply congrArg Except.ok
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, show (0 == 0) = true from rfl, show (0 + 1 == 1) = true from rfl,
        TaskDesc.mk.injEq, true_and, and_true]
      constructor
      · apply Array.toList_inj.mp; simp only [Array.toList_append, Array.toList_push, List.cons_append, List.nil_append]; rfl
      · apply Array.toList_inj.mp; simp only [Array.toList_append, List.cons_append, List.nil_append])

set_option maxHeartbeats 800000 in
private theorem emitPeTask_verifyPeTaskMulti_direct
    (target : Target) (buffers : Array BufferStorage)
    (dims : TensorDims) (k th srcStageBase resStageBase totalWords : Nat)
    (op : PeOp) (inSlot outSlot : UInt8)
    (inSurf outSurf : ValidatedSurface) (info : HwxInfo) (payloadOff : Nat → Nat)
    (hTgt : info.target = target)
    (hOp : op = .abs ∨ op = .square)
    (hC : 1 ≤ dims.c ∧ dims.c ≤ 65535)
    (hH : 1 ≤ dims.h ∧ dims.h ≤ 65535)
    (hW : 1 ≤ dims.w ∧ dims.w ≤ 65535)
    (hK : 4 ≤ k ∧ k ≤ 9)
    (hTh : 1 ≤ th ∧ th ≤ dims.h)
    (hWords : 9 ≤ totalWords ∧ totalWords ≤ 0x7ff)
    (hSlotsNe : outSlot ≠ inSlot)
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
      let stripW := peStripWidth k
      let row1 := 2 * min (alignUp dims.w 8) (max stripW 32)
      let u1 := dims.c * row1
      let sz1 := (if dims.h > 1 then th else 1) * u1
      let direct := peIsDirect target dims.w k
      let szRes := if direct then peDirectResBytes dims.c row1 th else th * u1
      srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase))
    (hDirEq0 : peIsDirect target dims.w k = true) :
    let direct := peIsDirect target dims.w k
    let pp : PeTaskPlan := {
      outDims := dims, hwSrc1 := dims, hwSrc2? := none,
      tiling := { k := k, tileHeight := th }, direct := direct,
      src1StageBase := srcStageBase, src2StageBase := 0, resStageBase := resStageBase,
      l2TaskPeak := 0
    }
    let sh4 : Shape4D := { n := 1, c := dims.c, h := dims.h, w := dims.w }
    let pt : PreparedEmitTask := {
      task := {
        id := 0, name := "pe", logicalId := "pe", opKind := "pe",
        engine := .pe, isNeCompute := false, op := .pe (.unary op) none,
        tilePlan := .pe pp, inputs := #[0], output := 1, outShape := sh4
      },
      src1Storage := .surface 0 .input inSlot 0 {} sh4,
      src2Storage? := none,
      resStorage := .surface 1 .output outSlot 0 {} sh4,
      l2Accesses := #[], dramAccesses := #[], hasSrc1Dma := true, hasSrc2Dma := false
    }
    let sync : TaskSyncInfo := { hasSrc1Dma := true }
    ∃ td hdr fp,
      emitPeTask target 1 buffers pt sync (.unary op) = .ok td ∧
      encodeTaskHeaderMulti target 0 totalWords 0 true true 0 none none = .ok hdr ∧
      verifyPeTaskMulti 1 false false info (decodedTaskOfTaskDesc td hdr payloadOff) = .ok fp ∧
      fp.kind = .peOp ∧ fp.engine = .pe ∧ fp.taskIndex = 0 := by
  intro direct pp sh4 pt sync
  have hDirEq : direct = true := hDirEq0
  -- Common arithmetic bounds
  let stripW := peStripWidth k
  let row1 := 2 * min (alignUp dims.w 8) (max stripW 32)
  let u1 := dims.c * row1
  let sz1 := (if dims.h > 1 then th else 1) * u1
  let szRes := if direct then peDirectResBytes dims.c row1 th else th * u1
  have hRow1Pos : row1 > 0 := by
    dsimp only [row1]
    have h1 := c5_alignUp_8_ge dims.w
    omega
  have hU1Pos : u1 > 0 := Nat.mul_pos (by omega) hRow1Pos
  have hSz1Pos : sz1 > 0 := by
    dsimp only [sz1]
    split <;> exact Nat.mul_pos (by omega) hU1Pos
  have hSzResPos : szRes > 0 := by
    dsimp only [szRes]
    by_cases hD : direct = true
    · simp only [hD, ↓reduceIte]
      unfold peDirectResBytes dmaLineBytes
      have := c5_alignUp_64_ge (max 2048 (min (dims.c * row1 * th) (4 * row1 * th)))
      omega
    · simp only [hD]
      exact Nat.mul_pos (by omega) hU1Pos
  have hL2Fit' : srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase) := hL2Fit
  have hSrcU32 : srcStageBase ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hResU32 : resStageBase ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hU1LeSz1 : u1 ≤ sz1 := by
    dsimp only [sz1]; split
    · exact Nat.le_mul_of_pos_left u1 (by omega)
    · simp
  have hU1U32 : u1 ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hRow1LeU1 : row1 ≤ u1 := Nat.le_mul_of_pos_left row1 (by omega)
  have hRow1U32 : row1 ≤ maxU32Nat := by omega
  have hDmaRow := alignUp (2 * dims.w) 64
  have hDmaRowGe : 2 * dims.w ≤ alignUp (2 * dims.w) 64 := c5_alignUp_64_ge (2 * dims.w)
  have hDmaRow64 : alignUp (2 * dims.w) 64 % 64 = 0 := c5_alignUp_64_dvd (2 * dims.w)
  have hDmaRowU32 : alignUp (2 * dims.w) 64 ≤ maxU32Nat := by
    have : alignUp (2 * dims.w) 64 ≤ dims.h * alignUp (2 * dims.w) 64 :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- Encode all register words
  obtain ⟨wWin, hWinE, hWinD⟩ := c5_dim16_roundTrip "Win" dims.w (by omega)
  obtain ⟨wHin, hHinE, hHinD⟩ := c5_dim16_roundTrip "Hin" dims.h (by omega)
  obtain ⟨wTH, hTHE, hTHD⟩ := c5_dim16_roundTrip "TH" th (by omega)
  obtain ⟨wPeTile, hPeTileE, hPeTileK, hPeTileM⟩ :=
    encodePeTileWord_verifier_sound false k th hK.1 (by unfold peMaxK; simp; omega)
  obtain ⟨wSrc1Cfg, hSrc1CfgE, hS1P, hS1Mode, hS1Dma, hS1W4, hS1P20, hS1W5, hS1P22, hS1HN, hS1HP⟩ :=
    encodeSrcPortCfgMulti_succeeds "src1Cfg" true false false false false false
  obtain ⟨wResCfg, hResCfgE, hRP, hRDma, hRMode, hRDir, hRW4, hRW5, hRP20, hRP22⟩ :=
    encodeResPortCfgMulti_succeeds true false direct
  obtain ⟨wSrc1Dep, hSrc1DepE, hSDCode, hSDTask, hSDDist, hSDK⟩ := c5_src1Dep_zero_roundTrip
  obtain ⟨wResDep, hResDepE, hRDCode, hRDTask, hRDDir⟩ := c5_resDep_roundTrip target direct
  obtain ⟨wOut2, hOut2E, hOut2F, hOut2T⟩ := c5_out2_zero_roundTrip
  obtain ⟨hdr, h0, h2, h8, hHdrE, hHdrEq, h0Tid, h0W, h2F, h2L, h8A, h8L, h8E⟩ :=
    encodeTaskHeaderMulti_9_sound target 0 totalWords 0 true true 0 none (by omega) hWords.1 hWords.2 (by omega)
  have hPeComE : encodeWord peCommonLayout #[("mode", peCommonOneSrcValue)] = .ok peCommonOneSrcValue := rfl
  have hPeComD : decodeFieldChecked peCommonLayout peCommonOneSrcValue "mode" = .ok peCommonOneSrcValue := rfl
  have hOutWritesE : outputStageWrites 0 = .ok #[
      { byteAddr := regOut0, value := out0Value },
      { byteAddr := regOut1, value := out1Value },
      { byteAddr := regOut2, value := wOut2 },
      { byteAddr := regOut3, value := out3Value },
      { byteAddr := regOut4, value := out4Value },
      { byteAddr := regOut5, value := out5Value }] := by
    unfold outputStageWrites
    have h0U : (0 : Nat).toUInt32 = 0 := rfl
    simp only [bind, Except.bind, pure, Except.pure, c5_natToU32Checked_ok 0 _ (by unfold maxU32Nat; omega), h0U, hOut2E]
  -- Evaluate `emitPeTask`
  have hEmit : ∃ td, emitPeTask target 1 buffers pt sync (.unary op) = .ok td ∧
      td.taskId = 0 ∧
      td.plainWrites =
        (#[{ byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin },
           { byteAddr := regCin, value := dims.c.toUInt32 },
           { byteAddr := regWout, value := wWin }, { byteAddr := regHout, value := wHin },
           { byteAddr := regCout, value := dims.c.toUInt32 },
           { byteAddr := regBatchN, value := 1 }, { byteAddr := regTH, value := wTH },
           { byteAddr := regPeCommon, value := peCommonOneSrcValue }, { byteAddr := regPeTile, value := wPeTile },
           { byteAddr := regTargetCfg, value := 0 }, { byteAddr := regSrc1Cfg, value := wSrc1Cfg },
           { byteAddr := regResCfg, value := wResCfg }, { byteAddr := regSrc2Cfg, value := src2CfgValue },
           { byteAddr := regPeOp, value := if op == .abs then peOpAbsValue else peOpSquareValue },
           { byteAddr := regSrc1Base, value := srcStageBase.toUInt32 },
           { byteAddr := regSrc1ChanStride, value := row1.toUInt32 },
           { byteAddr := regSrc1RowStride, value := u1.toUInt32 },
           { byteAddr := regSrc1RowBytesA, value := u1.toUInt32 },
           { byteAddr := regSrc1RowBytesB, value := u1.toUInt32 },
           { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
           { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32 },
           { byteAddr := regSrc1DmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32 },
           { byteAddr := regSrc1Fmt, value := srcFmtWordP1 },
           { byteAddr := regResBase, value := resStageBase.toUInt32 },
           { byteAddr := regResDmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32 },
           { byteAddr := regResDmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32 },
           { byteAddr := regResFmt, value := resFmtWordP1 }] ++
         (if !direct then
           #[{ byteAddr := regResChanStride, value := row1.toUInt32 },
             { byteAddr := regResRowStride, value := u1.toUInt32 },
             { byteAddr := regResRowBytesA, value := u1.toUInt32 },
             { byteAddr := regResRowBytesB, value := u1.toUInt32 }]
          else #[]) ++
         #[{ byteAddr := regKernelStage, value := kernelStageNoKernValue },
           { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
           { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
           { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }]) ∧
      td.barWrites = #[
        { baseByteAddr := regSrc1BaseLo, barSlot := inSlot, values := #[0, 0] },
        { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] },
        { baseByteAddr := regResBaseLo, barSlot := outSlot, values := #[0, 0] },
        { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }
      ] := by
    refine ⟨{
        taskId := 0, logNE := 0, eneOverride := some 0, isFirst := true, isLast := true, liveL2Mask := 0,
        plainWrites :=
          (#[{ byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin },
             { byteAddr := regCin, value := dims.c.toUInt32 },
             { byteAddr := regWout, value := wWin }, { byteAddr := regHout, value := wHin },
             { byteAddr := regCout, value := dims.c.toUInt32 },
             { byteAddr := regBatchN, value := 1 }, { byteAddr := regTH, value := wTH },
             { byteAddr := regPeCommon, value := peCommonOneSrcValue }, { byteAddr := regPeTile, value := wPeTile },
             { byteAddr := regTargetCfg, value := 0 }, { byteAddr := regSrc1Cfg, value := wSrc1Cfg },
             { byteAddr := regResCfg, value := wResCfg }, { byteAddr := regSrc2Cfg, value := src2CfgValue },
             { byteAddr := regPeOp, value := if op == .abs then peOpAbsValue else peOpSquareValue },
             { byteAddr := regSrc1Base, value := srcStageBase.toUInt32 },
             { byteAddr := regSrc1ChanStride, value := row1.toUInt32 },
             { byteAddr := regSrc1RowStride, value := u1.toUInt32 },
             { byteAddr := regSrc1RowBytesA, value := u1.toUInt32 },
             { byteAddr := regSrc1RowBytesB, value := u1.toUInt32 },
             { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
             { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32 },
             { byteAddr := regSrc1DmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32 },
             { byteAddr := regSrc1Fmt, value := srcFmtWordP1 },
             { byteAddr := regResBase, value := resStageBase.toUInt32 },
             { byteAddr := regResDmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32 },
             { byteAddr := regResDmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32 },
             { byteAddr := regResFmt, value := resFmtWordP1 }] ++
           (if !direct then
             #[{ byteAddr := regResChanStride, value := row1.toUInt32 },
               { byteAddr := regResRowStride, value := u1.toUInt32 },
               { byteAddr := regResRowBytesA, value := u1.toUInt32 },
               { byteAddr := regResRowBytesB, value := u1.toUInt32 }]
            else #[]) ++
           #[{ byteAddr := regKernelStage, value := kernelStageNoKernValue },
             { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
             { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
             { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }]),
        barWrites := #[
          { baseByteAddr := regSrc1BaseLo, barSlot := inSlot, values := #[0, 0] },
          { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] },
          { baseByteAddr := regResBaseLo, barSlot := outSlot, values := #[0, 0] },
          { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }
        ],
        kernelRelocs := #[]
      }, ?_, rfl, rfl, rfl⟩
    exact emitPeTask_unary_eval target buffers dims k th srcStageBase resStageBase direct op inSlot outSlot
      wWin wHin wTH wPeTile wSrc1Cfg wResCfg wSrc1Dep wResDep wOut2 hOp
      (by unfold maxU32Nat; omega) (by unfold maxU32Nat; omega)
      (by unfold maxU32Nat; omega) (by unfold maxU32Nat; omega)
      hSrcU32 hResU32 hRow1U32 hU1U32 hDmaRowU32 hDmaU32
      hWinE hHinE hTHE hPeComE hPeTileE hSrc1CfgE hResCfgE hSrc1DepE hResDepE hOutWritesE
  obtain ⟨td, hTdE, hTdId, hTdPlain, hTdBar⟩ := hEmit
  refine ⟨td, hdr, ?_⟩
  -- Run the REAL TCB verifier `verifyPeTaskMulti` on `decodedTaskOfTaskDesc td hdr payloadOff`!
  have hWinN : dims.w.toUInt32.toNat = dims.w := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hHinN : dims.h.toUInt32.toNat = dims.h := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hCinN : dims.c.toUInt32.toNat = dims.c := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hThN : th.toUInt32.toNat = th := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hKN : k.toUInt32.toNat = k := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hMN : (peTileM false k th).toUInt32.toNat = peTileM false k th := by
    have hm := (pe_peTileM_matches_verifier false k th hK.1 (by unfold peMaxK; simp; omega)).2.1
    exact c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hSrcBN : srcStageBase.toUInt32.toNat = srcStageBase := c5_u32_toNat_eq _ hSrcU32
  have hResBN : resStageBase.toUInt32.toNat = resStageBase := c5_u32_toNat_eq _ hResU32
  have hRow1N : row1.toUInt32.toNat = row1 := c5_u32_toNat_eq _ hRow1U32
  have hU1N : u1.toUInt32.toNat = u1 := c5_u32_toNat_eq _ hU1U32
  have hDmaRowN : (alignUp (2 * dims.w) 64).toUInt32.toNat = alignUp (2 * dims.w) 64 := c5_u32_toNat_eq _ hDmaRowU32
  have hDmaPlN : (dims.h * alignUp (2 * dims.w) 64).toUInt32.toNat = dims.h * alignUp (2 * dims.w) 64 := c5_u32_toNat_eq _ hDmaU32
  have hExtEq : (dims.c - 1) * (dims.h * alignUp (2 * dims.w) 64) + dims.h * alignUp (2 * dims.w) 64 =
      dims.c * (dims.h * alignUp (2 * dims.w) 64) := by
    cases hc : dims.c with
    | zero => omega
    | succ c' => simp [Nat.succ_mul]
  have hExtPos : dims.c * (dims.h * alignUp (2 * dims.w) 64) > 0 :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hNoDlViol : !(direct && decide (dims.w > stripW) && (stripW % 32 != 0)) = true := by
    dsimp only [direct, stripW, peIsDirect]
    by_cases h1 : dims.w > peStripWidth k ∧ peStripWidth k % 32 ≠ 0
    · have hb : (decide (dims.w > peStripWidth k) && (peStripWidth k % 32 != 0)) = true := by simp [h1.1, h1.2]
      simp [hb]
    · have hb : (decide (dims.w > peStripWidth k) && (peStripWidth k % 32 != 0)) = false := by
        cases hc1 : decide (dims.w > peStripWidth k) <;> cases hc2 : (peStripWidth k % 32 != 0) <;> simp_all
      simp [hb, Bool.and_assoc]
  -- Split `direct` (true vs false) and `op` (`abs` vs `square`)
  have hL2Fit' : srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase) := by
    simpa [direct, stripW, row1, u1, sz1, szRes] using hL2Fit
  -- Factor PE op word so `abs` and `square` share one proof per `direct` mode
  have hPeOpOk : ((if op == .abs then peOpAbsValue else peOpSquareValue) != peOpAbsValue &&
      (if op == .abs then peOpAbsValue else peOpSquareValue) != peOpSquareValue) = false := by
    rcases hOp with rfl | rfl <;> rfl
  have hTwN : totalWords.toUInt32.toNat = totalWords := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have h0N : (0 : Nat).toUInt32.toNat = 0 := rfl
  have hDirResPos : peDirectResBytes dims.c row1 th > 0 := by
    unfold peDirectResBytes dmaLineBytes
    have h1 := c5_alignUp_64_ge (max 2048 (min (dims.c * row1 * th) (4 * row1 * th)))
    have h2 : 2048 ≤ max 2048 (min (dims.c * row1 * th) (4 * row1 * th)) := Nat.le_max_left _ _
    omega
  have hStgResPos : th * u1 > 0 := Nat.mul_pos hTh.1 hU1Pos
  have hExpM : peTileM false k th = min (9 - k) (if th ≤ 1 then 0 else Nat.log2 (th - 1) + 1) := by
    unfold peTileM peMaxK ceilLog2; rfl
  have hSrc1ChsEq : row1 = 2 * min (alignUp dims.w 8) (max ((1 : Nat) <<< k) 32) := rfl
  -- Unified O(1) verifier step proof for both `direct = true` and `direct = false`
  have hDirV : peIsDirect target dims.w k = true := hDirEq
  have hL2T : srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + peDirectResBytes dims.c row1 th ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + peDirectResBytes dims.c row1 th ≤ srcStageBase) := by
    have h := hL2Fit'; dsimp only [szRes] at h; rw [hDirEq] at h; simpa using h
  suffices hVer : ∃ l2 dr sy, verifyPeTaskMulti 1 false false info (decodedTaskOfTaskDesc td hdr payloadOff) =
      .ok { taskIndex := 0, kind := .peOp, engine := .pe, isNeCompute := false,
            liveL2Mask := 0, l2Accesses := l2, dramAccesses := dr, sync := sy } by
    obtain ⟨l2, dr, sy, hVer⟩ := hVer
    exact ⟨_, hTdE, hHdrE, hVer, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩; rotate_left 3
  let wsDirect : Array DecodedWrite :=
    #[{ byteAddr := regWin, value := wWin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regWin },
      { byteAddr := regHin, value := wHin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regHin },
      { byteAddr := regCin, value := dims.c.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regCin },
      { byteAddr := regWout, value := wWin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regWout },
      { byteAddr := regHout, value := wHin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regHout },
      { byteAddr := regCout, value := dims.c.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regCout },
      { byteAddr := regBatchN, value := 1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regBatchN },
      { byteAddr := regTH, value := wTH, barSlot := none, recordLen := 1, payloadOffset := payloadOff regTH },
      { byteAddr := regPeCommon, value := peCommonOneSrcValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regPeCommon },
      { byteAddr := regPeTile, value := wPeTile, barSlot := none, recordLen := 1, payloadOffset := payloadOff regPeTile },
      { byteAddr := regTargetCfg, value := 0, barSlot := none, recordLen := 1, payloadOffset := payloadOff regTargetCfg },
      { byteAddr := regSrc1Cfg, value := wSrc1Cfg, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Cfg },
      { byteAddr := regResCfg, value := wResCfg, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResCfg },
      { byteAddr := regSrc2Cfg, value := src2CfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc2Cfg },
      { byteAddr := regPeOp, value := if op == .abs then peOpAbsValue else peOpSquareValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regPeOp },
      { byteAddr := regSrc1Base, value := srcStageBase.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Base },
      { byteAddr := regSrc1ChanStride, value := row1.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1ChanStride },
      { byteAddr := regSrc1RowStride, value := u1.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowStride },
      { byteAddr := regSrc1RowBytesA, value := u1.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowBytesA },
      { byteAddr := regSrc1RowBytesB, value := u1.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowBytesB },
      { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaCfg },
      { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaRowStride },
      { byteAddr := regSrc1DmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaPlaneStride },
      { byteAddr := regSrc1Fmt, value := srcFmtWordP1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Fmt },
      { byteAddr := regResBase, value := resStageBase.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResBase },
      { byteAddr := regResDmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaRowStride },
      { byteAddr := regResDmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaPlaneStride },
      { byteAddr := regResFmt, value := resFmtWordP1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResFmt },
      { byteAddr := regKernelStage, value := kernelStageNoKernValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regKernelStage },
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
  let wsO : Array DecodedWrite := wsDirect
  have hWsDef : wsO = wsDirect := rfl
  clear_value wsO
  have hAddrs : wsO.toList.map (·.byteAddr) = peDirectAddrs := by rw [hWsDef]; rfl
  let tDirect : DecodedTask :=
    { taskIndex := 0, startOffset := 0,
      header := #[h0, 0, h2, 0, taskHeaderWord4Multi target true true, 0, 0, 0, h8],
      writes := wsO }
  have hTaskEq : decodedTaskOfTaskDesc td hdr payloadOff = tDirect := by
    unfold decodedTaskOfTaskDesc decodedWritesOfTaskDesc
    dsimp only [tDirect]; rw [hWsDef]
    rw [hTdId, hHdrEq, hTdPlain, hTdBar, hDirEq, c5_barFoldl_4_2121]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Array.append_empty, Array.map_append,
      List.map_toArray, List.map_cons, List.map_nil]
    rfl
  rw [hTaskEq]
  unfold verifyPeTaskMulti; rw [hTgt]
  -- 1. Header
  refine c5_bind_ok (c5_vVerifyTaskHeader9_single_ok target tDirect true false _ h0 h2 (taskHeaderWord4Multi target true true) h8
    totalWords 0 rfl rfl (by simpa using h0Tid) h0W hTwN hWords (by simpa using h2F) (by simpa using h2L)
    (Or.inl rfl) h8A (by simpa using h8L) (by simpa using h8E) h0N ⟨fun _ => rfl, fun h => by cases h⟩) ?_
  -- 2. No duplicate writes, no unmodelled DMA regs, omitted regs
  refine c5_bind_ok (c5_vCheckNoDuplicateWrites_ok wsO _ (by rw [hAddrs]; decide)) ?_
  refine c5_bind_ok (c5_vCheckNoUnmodelledDmaRegs_ok wsO _ (by rw [hAddrs]; decide)) ?_
  refine c5_bind_ok (c5_vCheckOmitted_ok wsO _ _ _ (by rw [hAddrs]; decide)) ?_
  -- 3. Common block & PE control registers (10 requireDecodedWrite; batchN=1 reduces by rfl)
  refine c5_bind_ok (c5_req_list_ok wsO regWin "Win" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regHin "Hin" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regCin "Cin" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regWout "Wout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regHout "Hout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regCout "Cout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regTH "TH" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regPeCommon "peCommon" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regPeTile "peTile" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regTargetCfg "targetCfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_let_batchN_one_ok wsO (by rw [hWsDef]; rfl) rfl ?_
  refine c5_bind_ok hWinD ?_
  refine c5_bind_ok hHinD ?_
  refine c5_bind_ok (c5_dim16_rename hWinD) ?_
  refine c5_bind_ok (c5_dim16_rename hHinD) ?_
  refine c5_bind_ok hTHD ?_
  refine c5_if_neg_ok (by change ¬ (dims.w.toUInt32.toNat == 0 || dims.h.toUInt32.toNat == 0 || dims.c.toUInt32.toNat == 0 || dims.c.toUInt32.toNat > 65535) = true; simp [hWinN, hHinN, hCinN]; omega) ?_
  refine c5_if_neg_ok (by change ¬ (dims.w.toUInt32.toNat != dims.w.toUInt32.toNat || dims.h.toUInt32.toNat != dims.h.toUInt32.toNat || dims.c.toUInt32.toNat != dims.c.toUInt32.toNat) = true; simp) ?_
  refine c5_if_neg_ok (by change ¬ ((0 : UInt32) != 0) = true; decide) ?_
  refine c5_bind_ok hPeComD ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok hPeTileK ?_
  refine c5_bind_ok hPeTileM ?_
  refine c5_if_neg_ok (by simp [hKN, peCommonOneSrcValue, peCommonTwoSrcValue]; omega) ?_
  refine c5_if_neg_ok (by simp [hThN, hHinN]; omega) ?_
  refine c5_if_neg_ok (by
    rw [hMN, hKN, hThN, hExpM]
    simp only [peCommonOneSrcValue, peCommonTwoSrcValue, bne_iff_ne, ne_eq]
    intro h; exact h rfl) ?_
  -- 4. Port configs (`src1Cfg`, `src2Cfg`, `resCfg`)
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Cfg "src1Cfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_vDecodeSrcPortCfg_first_ok _ "src1Cfg" wSrc1Cfg _ hS1Mode hS1HN hS1HP hS1W4 hS1W5 hS1Dma hS1P hS1P20 hS1P22) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc2Cfg "src2Cfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResCfg "resCfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_vDecodeResPortCfg_first_last_ok wResCfg true _ hRMode (by rw [hDirEq] at hRDir; exact hRDir) hRW4 hRW5 hRDma hRP hRP20 hRP22) ?_
  -- 5. 1-source broadcast/omitted src2 checks
  refine c5_if_let_peBcast_none_ok wsO (by rw [hWsDef]; rfl) ?_
  refine c5_bind_ok (c5_vCheckOmitted_ok wsO _ _ _ (by rw [hAddrs]; decide)) ?_
  refine c5_bind_ok rfl ?_
  -- 6. Resolve DMA endpoints (`src1`, `res`)
  refine c5_bind_ok (c5_resolveBasePair_ok info wsO regSrc1BaseLo regSrc1BaseHi _ _ _ _ _ inSlot (.surface inSurf) (c5_find_list_some (by rw [hWsDef]; rfl)) (c5_find_list_some (by rw [hWsDef]; rfl)) rfl rfl hBarIn) ?_
  refine c5_if_neg_ok (by rw [hInDir]; decide) ?_
  refine c5_if_neg_ok (by simp [hInN]) ?_
  refine c5_if_neg_ok (by simp [hInC, hInW, hCinN, hHinN, hWinN]; omega) ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok (c5_resolveBasePair_ok info wsO regResBaseLo regResBaseHi _ _ _ _ _ outSlot (.surface outSurf) (c5_find_list_some (by rw [hWsDef]; rfl)) (c5_find_list_some (by rw [hWsDef]; rfl)) rfl rfl hBarOut) ?_
  refine c5_if_neg_ok (by rw [hOutDir]; decide) ?_
  refine c5_if_neg_ok (by simp [hOutN]) ?_
  refine c5_if_neg_ok (by simp [hOutC, hOutW, hCinN, hHinN, hWinN]; omega) ?_
  refine c5_if_neg_ok (by simp [hSlotsNe]) ?_
  refine c5_bind_ok rfl ?_
  -- 7. PE arithmetic block
  refine c5_if_neg_ok (by decide) ?_
  refine c5_pe_match_op_ok wsO { byteAddr := regPeOp, value := if op == .abs then peOpAbsValue else peOpSquareValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regPeOp }
    (by rw [hWsDef]; rfl) (by simp [hPeOpOk]) (by rw [hWsDef]; rfl) (by rw [hWsDef]; rfl) (by rw [hWsDef]; rfl) ?_
  -- 8. L2 staging (`src1`, `res` direct) & `vCheckTaskL2Accesses`
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Base "src1Base" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1ChanStride "src1ChanStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowStride "src1RowStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowBytesA "src1RowBytesA" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowBytesB "src1RowBytesB" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by rw [hRow1N, hWinN, hKN, hSrc1ChsEq]; simp) ?_
  refine c5_if_neg_ok (by rw [hRow1N, hWinN, hKN, hSrc1ChsEq]; simp [peCommonOneSrcValue, peCommonTwoSrcValue]) ?_
  refine c5_if_neg_ok (by rw [hU1N, hCinN, hRow1N]; simp [u1]) ?_
  refine c5_if_neg_ok (by rw [hU1N, hCinN, hRow1N]; simp [u1]) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResBase "resBase" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by
    have h := hNoDlViol; rw [hDirEq] at h
    have h' : dims.w ≤ 1 <<< k ∨ 1 <<< k % 32 = 0 := by simpa [stripW, peStripWidth] using h
    rw [hWinN, hKN]
    simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq]
    rintro ⟨h1, h2⟩; omega) ?_
  refine c5_if_neg_ok (by rw [hWinN, hKN]; change ¬ (true != peIsDirect target dims.w k) = true; rw [hDirV]; decide) ?_
  refine c5_if_pos_ok (by decide) ?_
  refine c5_bind_ok (c5_vCheckOmitted_ok wsO _ _ _ (by rw [hAddrs]; decide)) ?_
  refine c5_bind_ok (c5_vCheckTaskL2Accesses_2_ok _ _ _
    (by simp only [hSrcBN, hHinN, hThN, hU1N]; exact Nat.lt_add_of_pos_right hSz1Pos)
    (by simp only [hSrcBN, hHinN, hThN, hU1N]; exact hL2T.1) (by simp only [hSrcBN]; exact hSrcBase64)
    (by simp only [hResBN, hCinN, hWinN, hKN, hThN, ← hSrc1ChsEq]; exact Nat.lt_add_of_pos_right hDirResPos)
    (by simp only [hResBN, hCinN, hWinN, hKN, hThN, ← hSrc1ChsEq]; exact hL2T.2.1) (by simp only [hResBN]; exact hResBase64)
    (by simp only [hSrcBN, hResBN, hHinN, hCinN, hWinN, hKN, hThN, hU1N, ← hSrc1ChsEq]; exact hL2T.2.2)) ?_
  -- 9. DMA deps, formats, bounds (`src1`, `res`)
  refine c5_bind_ok (c5_vDecodeSrcDep_first_ok info wsO regSrc1Dep regSrc1DmaCfg "src1Dep" "src1DmaCfg" s!"task {tDirect.taskIndex} (PE)"
    { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep }
    { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaCfg } hBar0 (c5_find_list_some (by rw [hWsDef]; rfl)) rfl hSDCode hSDTask hSDDist hSDK (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Fmt "src1Fmt" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (c5_vVerifyDmaStridesAndBounds_ok wsO dims.c.toUInt32.toNat dims.h.toUInt32.toNat dims.w.toUInt32.toNat _ (min inSurf.span.toNat inSurf.sect.size.toNat) true
    regSrc1DmaRowStride regSrc1DmaPlaneStride "src1DmaRowStride" "src1DmaPlaneStride" "input DMA" s!"surface '{inSurf.shortName}'" _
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
    regResDmaRowStride regResDmaPlaneStride "resDmaRowStride" "resDmaPlaneStride" "output DMA" s!"surface '{outSurf.shortName}'" _
    { byteAddr := regResDmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaRowStride }
    { byteAddr := regResDmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaPlaneStride }
    (alignUp (2 * dims.w) 64) (dims.h * alignUp (2 * dims.w) 64)
    (by rw [hCinN]; exact hC.1) (by rw [hHinN]; exact hH.1) (by dsimp only; decide) (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaRowN (by rw [hWinN]; exact hDmaRowGe) hDmaRow64 (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaPlN (by rw [hHinN]; exact Nat.le_refl _)
    (by rw [hCinN, hHinN, hExtEq]; exact hExtPos) (by rw [hCinN, hHinN, hExtEq]; exact hOutCap) (fun _ _ _ => by simp [hHinN])) ?_
  -- 10. Kernel stage, output stage, allowlist, final pure
  refine c5_bind_ok (c5_vVerifyKernelStageMulti_noKern_ok wsO _ _ (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  refine c5_bind_ok (c5_vVerifyOutputStageMulti_last_ok wsO _
    { byteAddr := regOut0, value := out0Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut0 }
    { byteAddr := regOut1, value := out1Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut1 }
    { byteAddr := regOut2, value := wOut2, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut2 }
    { byteAddr := regOut3, value := out3Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut3 }
    { byteAddr := regOut4, value := out4Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut4 }
    { byteAddr := regOut5, value := out5Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut5 } (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) hOut2F hOut2T (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  change (match wsO.find? (fun x => x.byteAddr == regPeOp) with
    | some _ => _
    | none => _) = _
  refine c5_pe_allowed_op_ok wsO _ (by rw [hWsDef]; rfl) ?_
  refine c5_bind_ok (c5_vCheckAllowedRegs_ok wsO _ _ (by
    rw [hAddrs]
    simp only [Array.toList_append, Array.toList_push, List.cons_append, List.nil_append]
    decide)) ?_
  rfl

set_option maxHeartbeats 800000 in
private theorem emitPeTask_verifyPeTaskMulti_staged
    (target : Target) (buffers : Array BufferStorage)
    (dims : TensorDims) (k th srcStageBase resStageBase totalWords : Nat)
    (op : PeOp) (inSlot outSlot : UInt8)
    (inSurf outSurf : ValidatedSurface) (info : HwxInfo) (payloadOff : Nat → Nat)
    (hTgt : info.target = target)
    (hOp : op = .abs ∨ op = .square)
    (hC : 1 ≤ dims.c ∧ dims.c ≤ 65535)
    (hH : 1 ≤ dims.h ∧ dims.h ≤ 65535)
    (hW : 1 ≤ dims.w ∧ dims.w ≤ 65535)
    (hK : 4 ≤ k ∧ k ≤ 9)
    (hTh : 1 ≤ th ∧ th ≤ dims.h)
    (hWords : 9 ≤ totalWords ∧ totalWords ≤ 0x7ff)
    (hSlotsNe : outSlot ≠ inSlot)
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
      let stripW := peStripWidth k
      let row1 := 2 * min (alignUp dims.w 8) (max stripW 32)
      let u1 := dims.c * row1
      let sz1 := (if dims.h > 1 then th else 1) * u1
      let direct := peIsDirect target dims.w k
      let szRes := if direct then peDirectResBytes dims.c row1 th else th * u1
      srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase))
    (hDirEq0 : peIsDirect target dims.w k = false) :
    let direct := peIsDirect target dims.w k
    let pp : PeTaskPlan := {
      outDims := dims, hwSrc1 := dims, hwSrc2? := none,
      tiling := { k := k, tileHeight := th }, direct := direct,
      src1StageBase := srcStageBase, src2StageBase := 0, resStageBase := resStageBase,
      l2TaskPeak := 0
    }
    let sh4 : Shape4D := { n := 1, c := dims.c, h := dims.h, w := dims.w }
    let pt : PreparedEmitTask := {
      task := {
        id := 0, name := "pe", logicalId := "pe", opKind := "pe",
        engine := .pe, isNeCompute := false, op := .pe (.unary op) none,
        tilePlan := .pe pp, inputs := #[0], output := 1, outShape := sh4
      },
      src1Storage := .surface 0 .input inSlot 0 {} sh4,
      src2Storage? := none,
      resStorage := .surface 1 .output outSlot 0 {} sh4,
      l2Accesses := #[], dramAccesses := #[], hasSrc1Dma := true, hasSrc2Dma := false
    }
    let sync : TaskSyncInfo := { hasSrc1Dma := true }
    ∃ td hdr fp,
      emitPeTask target 1 buffers pt sync (.unary op) = .ok td ∧
      encodeTaskHeaderMulti target 0 totalWords 0 true true 0 none none = .ok hdr ∧
      verifyPeTaskMulti 1 false false info (decodedTaskOfTaskDesc td hdr payloadOff) = .ok fp ∧
      fp.kind = .peOp ∧ fp.engine = .pe ∧ fp.taskIndex = 0 := by
  intro direct pp sh4 pt sync
  have hDirEq : direct = false := hDirEq0
  -- Common arithmetic bounds
  let stripW := peStripWidth k
  let row1 := 2 * min (alignUp dims.w 8) (max stripW 32)
  let u1 := dims.c * row1
  let sz1 := (if dims.h > 1 then th else 1) * u1
  let szRes := if direct then peDirectResBytes dims.c row1 th else th * u1
  have hRow1Pos : row1 > 0 := by
    dsimp only [row1]
    have h1 := c5_alignUp_8_ge dims.w
    omega
  have hU1Pos : u1 > 0 := Nat.mul_pos (by omega) hRow1Pos
  have hSz1Pos : sz1 > 0 := by
    dsimp only [sz1]
    split <;> exact Nat.mul_pos (by omega) hU1Pos
  have hSzResPos : szRes > 0 := by
    dsimp only [szRes]
    by_cases hD : direct = true
    · simp only [hD, ↓reduceIte]
      unfold peDirectResBytes dmaLineBytes
      have := c5_alignUp_64_ge (max 2048 (min (dims.c * row1 * th) (4 * row1 * th)))
      omega
    · simp only [hD]
      exact Nat.mul_pos (by omega) hU1Pos
  have hL2Fit' : srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase) := hL2Fit
  have hSrcU32 : srcStageBase ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hResU32 : resStageBase ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hU1LeSz1 : u1 ≤ sz1 := by
    dsimp only [sz1]; split
    · exact Nat.le_mul_of_pos_left u1 (by omega)
    · simp
  have hU1U32 : u1 ≤ maxU32Nat := by unfold maxU32Nat l2CapacityBytes at *; omega
  have hRow1LeU1 : row1 ≤ u1 := Nat.le_mul_of_pos_left row1 (by omega)
  have hRow1U32 : row1 ≤ maxU32Nat := by omega
  have hDmaRow := alignUp (2 * dims.w) 64
  have hDmaRowGe : 2 * dims.w ≤ alignUp (2 * dims.w) 64 := c5_alignUp_64_ge (2 * dims.w)
  have hDmaRow64 : alignUp (2 * dims.w) 64 % 64 = 0 := c5_alignUp_64_dvd (2 * dims.w)
  have hDmaRowU32 : alignUp (2 * dims.w) 64 ≤ maxU32Nat := by
    have : alignUp (2 * dims.w) 64 ≤ dims.h * alignUp (2 * dims.w) 64 :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  -- Encode all register words
  obtain ⟨wWin, hWinE, hWinD⟩ := c5_dim16_roundTrip "Win" dims.w (by omega)
  obtain ⟨wHin, hHinE, hHinD⟩ := c5_dim16_roundTrip "Hin" dims.h (by omega)
  obtain ⟨wTH, hTHE, hTHD⟩ := c5_dim16_roundTrip "TH" th (by omega)
  obtain ⟨wPeTile, hPeTileE, hPeTileK, hPeTileM⟩ :=
    encodePeTileWord_verifier_sound false k th hK.1 (by unfold peMaxK; simp; omega)
  obtain ⟨wSrc1Cfg, hSrc1CfgE, hS1P, hS1Mode, hS1Dma, hS1W4, hS1P20, hS1W5, hS1P22, hS1HN, hS1HP⟩ :=
    encodeSrcPortCfgMulti_succeeds "src1Cfg" true false false false false false
  obtain ⟨wResCfg, hResCfgE, hRP, hRDma, hRMode, hRDir, hRW4, hRW5, hRP20, hRP22⟩ :=
    encodeResPortCfgMulti_succeeds true false direct
  obtain ⟨wSrc1Dep, hSrc1DepE, hSDCode, hSDTask, hSDDist, hSDK⟩ := c5_src1Dep_zero_roundTrip
  obtain ⟨wResDep, hResDepE, hRDCode, hRDTask, hRDDir⟩ := c5_resDep_roundTrip target direct
  obtain ⟨wOut2, hOut2E, hOut2F, hOut2T⟩ := c5_out2_zero_roundTrip
  obtain ⟨hdr, h0, h2, h8, hHdrE, hHdrEq, h0Tid, h0W, h2F, h2L, h8A, h8L, h8E⟩ :=
    encodeTaskHeaderMulti_9_sound target 0 totalWords 0 true true 0 none (by omega) hWords.1 hWords.2 (by omega)
  have hPeComE : encodeWord peCommonLayout #[("mode", peCommonOneSrcValue)] = .ok peCommonOneSrcValue := rfl
  have hPeComD : decodeFieldChecked peCommonLayout peCommonOneSrcValue "mode" = .ok peCommonOneSrcValue := rfl
  have hOutWritesE : outputStageWrites 0 = .ok #[
      { byteAddr := regOut0, value := out0Value },
      { byteAddr := regOut1, value := out1Value },
      { byteAddr := regOut2, value := wOut2 },
      { byteAddr := regOut3, value := out3Value },
      { byteAddr := regOut4, value := out4Value },
      { byteAddr := regOut5, value := out5Value }] := by
    unfold outputStageWrites
    have h0U : (0 : Nat).toUInt32 = 0 := rfl
    simp only [bind, Except.bind, pure, Except.pure, c5_natToU32Checked_ok 0 _ (by unfold maxU32Nat; omega), h0U, hOut2E]
  -- Evaluate `emitPeTask`
  have hEmit : ∃ td, emitPeTask target 1 buffers pt sync (.unary op) = .ok td ∧
      td.taskId = 0 ∧
      td.plainWrites =
        (#[{ byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin },
           { byteAddr := regCin, value := dims.c.toUInt32 },
           { byteAddr := regWout, value := wWin }, { byteAddr := regHout, value := wHin },
           { byteAddr := regCout, value := dims.c.toUInt32 },
           { byteAddr := regBatchN, value := 1 }, { byteAddr := regTH, value := wTH },
           { byteAddr := regPeCommon, value := peCommonOneSrcValue }, { byteAddr := regPeTile, value := wPeTile },
           { byteAddr := regTargetCfg, value := 0 }, { byteAddr := regSrc1Cfg, value := wSrc1Cfg },
           { byteAddr := regResCfg, value := wResCfg }, { byteAddr := regSrc2Cfg, value := src2CfgValue },
           { byteAddr := regPeOp, value := if op == .abs then peOpAbsValue else peOpSquareValue },
           { byteAddr := regSrc1Base, value := srcStageBase.toUInt32 },
           { byteAddr := regSrc1ChanStride, value := row1.toUInt32 },
           { byteAddr := regSrc1RowStride, value := u1.toUInt32 },
           { byteAddr := regSrc1RowBytesA, value := u1.toUInt32 },
           { byteAddr := regSrc1RowBytesB, value := u1.toUInt32 },
           { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
           { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32 },
           { byteAddr := regSrc1DmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32 },
           { byteAddr := regSrc1Fmt, value := srcFmtWordP1 },
           { byteAddr := regResBase, value := resStageBase.toUInt32 },
           { byteAddr := regResDmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32 },
           { byteAddr := regResDmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32 },
           { byteAddr := regResFmt, value := resFmtWordP1 }] ++
         (if !direct then
           #[{ byteAddr := regResChanStride, value := row1.toUInt32 },
             { byteAddr := regResRowStride, value := u1.toUInt32 },
             { byteAddr := regResRowBytesA, value := u1.toUInt32 },
             { byteAddr := regResRowBytesB, value := u1.toUInt32 }]
          else #[]) ++
         #[{ byteAddr := regKernelStage, value := kernelStageNoKernValue },
           { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
           { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
           { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }]) ∧
      td.barWrites = #[
        { baseByteAddr := regSrc1BaseLo, barSlot := inSlot, values := #[0, 0] },
        { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] },
        { baseByteAddr := regResBaseLo, barSlot := outSlot, values := #[0, 0] },
        { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }
      ] := by
    refine ⟨{
        taskId := 0, logNE := 0, eneOverride := some 0, isFirst := true, isLast := true, liveL2Mask := 0,
        plainWrites :=
          (#[{ byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin },
             { byteAddr := regCin, value := dims.c.toUInt32 },
             { byteAddr := regWout, value := wWin }, { byteAddr := regHout, value := wHin },
             { byteAddr := regCout, value := dims.c.toUInt32 },
             { byteAddr := regBatchN, value := 1 }, { byteAddr := regTH, value := wTH },
             { byteAddr := regPeCommon, value := peCommonOneSrcValue }, { byteAddr := regPeTile, value := wPeTile },
             { byteAddr := regTargetCfg, value := 0 }, { byteAddr := regSrc1Cfg, value := wSrc1Cfg },
             { byteAddr := regResCfg, value := wResCfg }, { byteAddr := regSrc2Cfg, value := src2CfgValue },
             { byteAddr := regPeOp, value := if op == .abs then peOpAbsValue else peOpSquareValue },
             { byteAddr := regSrc1Base, value := srcStageBase.toUInt32 },
             { byteAddr := regSrc1ChanStride, value := row1.toUInt32 },
             { byteAddr := regSrc1RowStride, value := u1.toUInt32 },
             { byteAddr := regSrc1RowBytesA, value := u1.toUInt32 },
             { byteAddr := regSrc1RowBytesB, value := u1.toUInt32 },
             { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
             { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32 },
             { byteAddr := regSrc1DmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32 },
             { byteAddr := regSrc1Fmt, value := srcFmtWordP1 },
             { byteAddr := regResBase, value := resStageBase.toUInt32 },
             { byteAddr := regResDmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32 },
             { byteAddr := regResDmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32 },
             { byteAddr := regResFmt, value := resFmtWordP1 }] ++
           (if !direct then
             #[{ byteAddr := regResChanStride, value := row1.toUInt32 },
               { byteAddr := regResRowStride, value := u1.toUInt32 },
               { byteAddr := regResRowBytesA, value := u1.toUInt32 },
               { byteAddr := regResRowBytesB, value := u1.toUInt32 }]
            else #[]) ++
           #[{ byteAddr := regKernelStage, value := kernelStageNoKernValue },
             { byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
             { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
             { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }]),
        barWrites := #[
          { baseByteAddr := regSrc1BaseLo, barSlot := inSlot, values := #[0, 0] },
          { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] },
          { baseByteAddr := regResBaseLo, barSlot := outSlot, values := #[0, 0] },
          { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }
        ],
        kernelRelocs := #[]
      }, ?_, rfl, rfl, rfl⟩
    exact emitPeTask_unary_eval target buffers dims k th srcStageBase resStageBase direct op inSlot outSlot
      wWin wHin wTH wPeTile wSrc1Cfg wResCfg wSrc1Dep wResDep wOut2 hOp
      (by unfold maxU32Nat; omega) (by unfold maxU32Nat; omega)
      (by unfold maxU32Nat; omega) (by unfold maxU32Nat; omega)
      hSrcU32 hResU32 hRow1U32 hU1U32 hDmaRowU32 hDmaU32
      hWinE hHinE hTHE hPeComE hPeTileE hSrc1CfgE hResCfgE hSrc1DepE hResDepE hOutWritesE
  obtain ⟨td, hTdE, hTdId, hTdPlain, hTdBar⟩ := hEmit
  refine ⟨td, hdr, ?_⟩
  -- Run the REAL TCB verifier `verifyPeTaskMulti` on `decodedTaskOfTaskDesc td hdr payloadOff`!
  have hWinN : dims.w.toUInt32.toNat = dims.w := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hHinN : dims.h.toUInt32.toNat = dims.h := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hCinN : dims.c.toUInt32.toNat = dims.c := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hThN : th.toUInt32.toNat = th := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hKN : k.toUInt32.toNat = k := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hMN : (peTileM false k th).toUInt32.toNat = peTileM false k th := by
    have hm := (pe_peTileM_matches_verifier false k th hK.1 (by unfold peMaxK; simp; omega)).2.1
    exact c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have hSrcBN : srcStageBase.toUInt32.toNat = srcStageBase := c5_u32_toNat_eq _ hSrcU32
  have hResBN : resStageBase.toUInt32.toNat = resStageBase := c5_u32_toNat_eq _ hResU32
  have hRow1N : row1.toUInt32.toNat = row1 := c5_u32_toNat_eq _ hRow1U32
  have hU1N : u1.toUInt32.toNat = u1 := c5_u32_toNat_eq _ hU1U32
  have hDmaRowN : (alignUp (2 * dims.w) 64).toUInt32.toNat = alignUp (2 * dims.w) 64 := c5_u32_toNat_eq _ hDmaRowU32
  have hDmaPlN : (dims.h * alignUp (2 * dims.w) 64).toUInt32.toNat = dims.h * alignUp (2 * dims.w) 64 := c5_u32_toNat_eq _ hDmaU32
  have hExtEq : (dims.c - 1) * (dims.h * alignUp (2 * dims.w) 64) + dims.h * alignUp (2 * dims.w) 64 =
      dims.c * (dims.h * alignUp (2 * dims.w) 64) := by
    cases hc : dims.c with
    | zero => omega
    | succ c' => simp [Nat.succ_mul]
  have hExtPos : dims.c * (dims.h * alignUp (2 * dims.w) 64) > 0 :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hNoDlViol : !(direct && decide (dims.w > stripW) && (stripW % 32 != 0)) = true := by
    dsimp only [direct, stripW, peIsDirect]
    by_cases h1 : dims.w > peStripWidth k ∧ peStripWidth k % 32 ≠ 0
    · have hb : (decide (dims.w > peStripWidth k) && (peStripWidth k % 32 != 0)) = true := by simp [h1.1, h1.2]
      simp [hb]
    · have hb : (decide (dims.w > peStripWidth k) && (peStripWidth k % 32 != 0)) = false := by
        cases hc1 : decide (dims.w > peStripWidth k) <;> cases hc2 : (peStripWidth k % 32 != 0) <;> simp_all
      simp [hb, Bool.and_assoc]
  -- Split `direct` (true vs false) and `op` (`abs` vs `square`)
  have hL2Fit' : srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase) := by
    simpa [direct, stripW, row1, u1, sz1, szRes] using hL2Fit
  -- Factor PE op word so `abs` and `square` share one proof per `direct` mode
  have hPeOpOk : ((if op == .abs then peOpAbsValue else peOpSquareValue) != peOpAbsValue &&
      (if op == .abs then peOpAbsValue else peOpSquareValue) != peOpSquareValue) = false := by
    rcases hOp with rfl | rfl <;> rfl
  have hTwN : totalWords.toUInt32.toNat = totalWords := c5_u32_toNat_eq _ (by unfold maxU32Nat; omega)
  have h0N : (0 : Nat).toUInt32.toNat = 0 := rfl
  have hDirResPos : peDirectResBytes dims.c row1 th > 0 := by
    unfold peDirectResBytes dmaLineBytes
    have h1 := c5_alignUp_64_ge (max 2048 (min (dims.c * row1 * th) (4 * row1 * th)))
    have h2 : 2048 ≤ max 2048 (min (dims.c * row1 * th) (4 * row1 * th)) := Nat.le_max_left _ _
    omega
  have hStgResPos : th * u1 > 0 := Nat.mul_pos hTh.1 hU1Pos
  have hExpM : peTileM false k th = min (9 - k) (if th ≤ 1 then 0 else Nat.log2 (th - 1) + 1) := by
    unfold peTileM peMaxK ceilLog2; rfl
  have hSrc1ChsEq : row1 = 2 * min (alignUp dims.w 8) (max ((1 : Nat) <<< k) 32) := rfl
  -- Unified O(1) verifier step proof for both `direct = true` and `direct = false`
  have hDirV : peIsDirect target dims.w k = false := hDirEq
  have hL2F : srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + th * u1 ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + th * u1 ≤ srcStageBase) := by
    have h := hL2Fit'; dsimp only [szRes] at h; rw [hDirEq] at h; simpa using h
  suffices hVer : ∃ l2 dr sy, verifyPeTaskMulti 1 false false info (decodedTaskOfTaskDesc td hdr payloadOff) =
      .ok { taskIndex := 0, kind := .peOp, engine := .pe, isNeCompute := false,
            liveL2Mask := 0, l2Accesses := l2, dramAccesses := dr, sync := sy } by
    obtain ⟨l2, dr, sy, hVer⟩ := hVer
    exact ⟨_, hTdE, hHdrE, hVer, rfl, rfl, rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩; rotate_left 3
  let wsStaged : Array DecodedWrite :=
    #[{ byteAddr := regWin, value := wWin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regWin },
      { byteAddr := regHin, value := wHin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regHin },
      { byteAddr := regCin, value := dims.c.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regCin },
      { byteAddr := regWout, value := wWin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regWout },
      { byteAddr := regHout, value := wHin, barSlot := none, recordLen := 1, payloadOffset := payloadOff regHout },
      { byteAddr := regCout, value := dims.c.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regCout },
      { byteAddr := regBatchN, value := 1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regBatchN },
      { byteAddr := regTH, value := wTH, barSlot := none, recordLen := 1, payloadOffset := payloadOff regTH },
      { byteAddr := regPeCommon, value := peCommonOneSrcValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regPeCommon },
      { byteAddr := regPeTile, value := wPeTile, barSlot := none, recordLen := 1, payloadOffset := payloadOff regPeTile },
      { byteAddr := regTargetCfg, value := 0, barSlot := none, recordLen := 1, payloadOffset := payloadOff regTargetCfg },
      { byteAddr := regSrc1Cfg, value := wSrc1Cfg, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Cfg },
      { byteAddr := regResCfg, value := wResCfg, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResCfg },
      { byteAddr := regSrc2Cfg, value := src2CfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc2Cfg },
      { byteAddr := regPeOp, value := if op == .abs then peOpAbsValue else peOpSquareValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regPeOp },
      { byteAddr := regSrc1Base, value := srcStageBase.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Base },
      { byteAddr := regSrc1ChanStride, value := row1.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1ChanStride },
      { byteAddr := regSrc1RowStride, value := u1.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowStride },
      { byteAddr := regSrc1RowBytesA, value := u1.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowBytesA },
      { byteAddr := regSrc1RowBytesB, value := u1.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1RowBytesB },
      { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaCfg },
      { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaRowStride },
      { byteAddr := regSrc1DmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaPlaneStride },
      { byteAddr := regSrc1Fmt, value := srcFmtWordP1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1Fmt },
      { byteAddr := regResBase, value := resStageBase.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResBase },
      { byteAddr := regResDmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaRowStride },
      { byteAddr := regResDmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaPlaneStride },
      { byteAddr := regResFmt, value := resFmtWordP1, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResFmt },
      { byteAddr := regResChanStride, value := row1.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResChanStride },
      { byteAddr := regResRowStride, value := u1.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResRowStride },
      { byteAddr := regResRowBytesA, value := u1.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResRowBytesA },
      { byteAddr := regResRowBytesB, value := u1.toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResRowBytesB },
      { byteAddr := regKernelStage, value := kernelStageNoKernValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regKernelStage },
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
  let wsO : Array DecodedWrite := wsStaged
  have hWsDef : wsO = wsStaged := rfl
  clear_value wsO
  have hAddrs : wsO.toList.map (·.byteAddr) = peStagedAddrs := by rw [hWsDef]; rfl
  let tStaged : DecodedTask :=
    { taskIndex := 0, startOffset := 0,
      header := #[h0, 0, h2, 0, taskHeaderWord4Multi target true true, 0, 0, 0, h8],
      writes := wsO }
  have hTaskEq : decodedTaskOfTaskDesc td hdr payloadOff = tStaged := by
    unfold decodedTaskOfTaskDesc decodedWritesOfTaskDesc
    dsimp only [tStaged]; rw [hWsDef]
    rw [hTdId, hHdrEq, hTdPlain, hTdBar, hDirEq, c5_barFoldl_4_2121]
    congr 1
    apply Array.toList_inj.mp
    simp only [Bool.not_false, ↓reduceIte, Array.toList_append, Array.toList_map,
      List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rfl
  rw [hTaskEq]
  unfold verifyPeTaskMulti; rw [hTgt]
  refine c5_bind_ok (c5_vVerifyTaskHeader9_single_ok target tStaged true false _ h0 h2 (taskHeaderWord4Multi target true true) h8
    totalWords 0 rfl rfl (by simpa using h0Tid) h0W hTwN hWords (by simpa using h2F) (by simpa using h2L)
    (Or.inl rfl) h8A (by simpa using h8L) (by simpa using h8E) h0N ⟨fun _ => rfl, fun h => by cases h⟩) ?_
  refine c5_bind_ok (c5_vCheckNoDuplicateWrites_ok wsO _ (by rw [hAddrs]; decide)) ?_
  refine c5_bind_ok (c5_vCheckNoUnmodelledDmaRegs_ok wsO _ (by rw [hAddrs]; decide)) ?_
  refine c5_bind_ok (c5_vCheckOmitted_ok wsO _ _ _ (by rw [hAddrs]; decide)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regWin "Win" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regHin "Hin" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regCin "Cin" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regWout "Wout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regHout "Hout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regCout "Cout" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regTH "TH" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regPeCommon "peCommon" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regPeTile "peTile" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regTargetCfg "targetCfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_let_batchN_one_ok wsO (by rw [hWsDef]; rfl) rfl ?_
  refine c5_bind_ok hWinD ?_
  refine c5_bind_ok hHinD ?_
  refine c5_bind_ok (c5_dim16_rename hWinD) ?_
  refine c5_bind_ok (c5_dim16_rename hHinD) ?_
  refine c5_bind_ok hTHD ?_
  refine c5_if_neg_ok (by change ¬ (dims.w.toUInt32.toNat == 0 || dims.h.toUInt32.toNat == 0 || dims.c.toUInt32.toNat == 0 || dims.c.toUInt32.toNat > 65535) = true; simp [hWinN, hHinN, hCinN]; omega) ?_
  refine c5_if_neg_ok (by change ¬ (dims.w.toUInt32.toNat != dims.w.toUInt32.toNat || dims.h.toUInt32.toNat != dims.h.toUInt32.toNat || dims.c.toUInt32.toNat != dims.c.toUInt32.toNat) = true; simp) ?_
  refine c5_if_neg_ok (by change ¬ ((0 : UInt32) != 0) = true; decide) ?_
  refine c5_bind_ok hPeComD ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok hPeTileK ?_
  refine c5_bind_ok hPeTileM ?_
  refine c5_if_neg_ok (by simp [hKN, peCommonOneSrcValue, peCommonTwoSrcValue]; omega) ?_
  refine c5_if_neg_ok (by simp [hThN, hHinN]; omega) ?_
  refine c5_if_neg_ok (by
    rw [hMN, hKN, hThN, hExpM]
    simp only [peCommonOneSrcValue, peCommonTwoSrcValue, bne_iff_ne, ne_eq]
    intro h; exact h rfl) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Cfg "src1Cfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_vDecodeSrcPortCfg_first_ok _ "src1Cfg" wSrc1Cfg _ hS1Mode hS1HN hS1HP hS1W4 hS1W5 hS1Dma hS1P hS1P20 hS1P22) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc2Cfg "src2Cfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResCfg "resCfg" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_vDecodeResPortCfg_first_last_ok wResCfg false _ hRMode (by rw [hDirEq] at hRDir; exact hRDir) hRW4 hRW5 hRDma hRP hRP20 hRP22) ?_
  refine c5_if_let_peBcast_none_ok wsO (by rw [hWsDef]; rfl) ?_
  refine c5_bind_ok (c5_vCheckOmitted_ok wsO _ _ _ (by rw [hAddrs]; decide)) ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok (c5_resolveBasePair_ok info wsO regSrc1BaseLo regSrc1BaseHi _ _ _ _ _ inSlot (.surface inSurf) (c5_find_list_some (by rw [hWsDef]; rfl)) (c5_find_list_some (by rw [hWsDef]; rfl)) rfl rfl hBarIn) ?_
  refine c5_if_neg_ok (by rw [hInDir]; decide) ?_
  refine c5_if_neg_ok (by simp [hInN]) ?_
  refine c5_if_neg_ok (by simp [hInC, hInW, hCinN, hHinN, hWinN]; omega) ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok rfl ?_
  refine c5_bind_ok (c5_resolveBasePair_ok info wsO regResBaseLo regResBaseHi _ _ _ _ _ outSlot (.surface outSurf) (c5_find_list_some (by rw [hWsDef]; rfl)) (c5_find_list_some (by rw [hWsDef]; rfl)) rfl rfl hBarOut) ?_
  refine c5_if_neg_ok (by rw [hOutDir]; decide) ?_
  refine c5_if_neg_ok (by simp [hOutN]) ?_
  refine c5_if_neg_ok (by simp [hOutC, hOutW, hCinN, hHinN, hWinN]; omega) ?_
  refine c5_if_neg_ok (by simp [hSlotsNe]) ?_
  refine c5_bind_ok rfl ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_pe_match_op_ok wsO { byteAddr := regPeOp, value := if op == .abs then peOpAbsValue else peOpSquareValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regPeOp }
    (by rw [hWsDef]; rfl) (by simp [hPeOpOk]) (by rw [hWsDef]; rfl) (by rw [hWsDef]; rfl) (by rw [hWsDef]; rfl) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Base "src1Base" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1ChanStride "src1ChanStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowStride "src1RowStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowBytesA "src1RowBytesA" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1RowBytesB "src1RowBytesB" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by rw [hRow1N, hWinN, hKN, hSrc1ChsEq]; simp) ?_
  refine c5_if_neg_ok (by rw [hRow1N, hWinN, hKN, hSrc1ChsEq]; simp [peCommonOneSrcValue, peCommonTwoSrcValue]) ?_
  refine c5_if_neg_ok (by rw [hU1N, hCinN, hRow1N]; simp [u1]) ?_
  refine c5_if_neg_ok (by rw [hU1N, hCinN, hRow1N]; simp [u1]) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResBase "resBase" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_if_neg_ok (by rw [hWinN, hKN]; change ¬ (false != peIsDirect target dims.w k) = true; rw [hDirV]; decide) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResChanStride "resChanStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResRowStride "resRowStride" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResRowBytesA "resRowBytesA" (by rw [hWsDef]; rfl)) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regResRowBytesB "resRowBytesB" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by rw [hRow1N, hWinN, hKN, hSrc1ChsEq]; simp) ?_
  refine c5_if_neg_ok (by rw [hRow1N, hWinN, hKN, hSrc1ChsEq]; simp) ?_
  refine c5_if_neg_ok (by rw [hU1N, hCinN, hWinN, hKN, ← hSrc1ChsEq]; simp [u1]) ?_
  refine c5_if_neg_ok (by rw [hU1N, hCinN, hWinN, hKN, ← hSrc1ChsEq]; simp [u1]) ?_
  refine c5_bind_ok (c5_vCheckTaskL2Accesses_2_ok _ _ _
    (by simp only [hSrcBN, hHinN, hThN, hU1N]; exact Nat.lt_add_of_pos_right hSz1Pos)
    (by simp only [hSrcBN, hHinN, hThN, hU1N]; exact hL2F.1) (by simp only [hSrcBN]; exact hSrcBase64)
    (by simp only [hResBN, hThN, hU1N]; exact Nat.lt_add_of_pos_right hStgResPos)
    (by simp only [hResBN, hThN, hU1N]; exact hL2F.2.1) (by simp only [hResBN]; exact hResBase64)
    (by simp only [hSrcBN, hResBN, hHinN, hThN, hU1N]; exact hL2F.2.2)) ?_
  refine c5_bind_ok (c5_vDecodeSrcDep_first_ok info wsO regSrc1Dep regSrc1DmaCfg "src1Dep" "src1DmaCfg" s!"task {tStaged.taskIndex} (PE)"
    { byteAddr := regSrc1Dep, value := wSrc1Dep, barSlot := some barSlotConfigZero, recordLen := 1, payloadOffset := payloadOff regSrc1Dep }
    { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue, barSlot := none, recordLen := 1, payloadOffset := payloadOff regSrc1DmaCfg } hBar0 (c5_find_list_some (by rw [hWsDef]; rfl)) rfl hSDCode hSDTask hSDDist hSDK (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  refine c5_bind_ok (c5_req_list_ok wsO regSrc1Fmt "src1Fmt" (by rw [hWsDef]; rfl)) ?_
  refine c5_if_neg_ok (by simp) ?_
  refine c5_bind_ok (c5_vVerifyDmaStridesAndBounds_ok wsO dims.c.toUInt32.toNat dims.h.toUInt32.toNat dims.w.toUInt32.toNat _ (min inSurf.span.toNat inSurf.sect.size.toNat) true
    regSrc1DmaRowStride regSrc1DmaPlaneStride "src1DmaRowStride" "src1DmaPlaneStride" "input DMA" s!"surface '{inSurf.shortName}'" _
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
    regResDmaRowStride regResDmaPlaneStride "resDmaRowStride" "resDmaPlaneStride" "output DMA" s!"surface '{outSurf.shortName}'" _
    { byteAddr := regResDmaRowStride, value := (alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaRowStride }
    { byteAddr := regResDmaPlaneStride, value := (dims.h * alignUp (2 * dims.w) 64).toUInt32, barSlot := none, recordLen := 1, payloadOffset := payloadOff regResDmaPlaneStride }
    (alignUp (2 * dims.w) 64) (dims.h * alignUp (2 * dims.w) 64)
    (by rw [hCinN]; exact hC.1) (by rw [hHinN]; exact hH.1) (by dsimp only; decide) (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaRowN (by rw [hWinN]; exact hDmaRowGe) hDmaRow64 (c5_find_list_some (by rw [hWsDef]; rfl)) hDmaPlN (by rw [hHinN]; exact Nat.le_refl _)
    (by rw [hCinN, hHinN, hExtEq]; exact hExtPos) (by rw [hCinN, hHinN, hExtEq]; exact hOutCap) (fun _ _ _ => by simp [hHinN])) ?_
  refine c5_bind_ok (c5_vVerifyKernelStageMulti_noKern_ok wsO _ _ (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  refine c5_bind_ok (c5_vVerifyOutputStageMulti_last_ok wsO _
    { byteAddr := regOut0, value := out0Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut0 }
    { byteAddr := regOut1, value := out1Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut1 }
    { byteAddr := regOut2, value := wOut2, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut2 }
    { byteAddr := regOut3, value := out3Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut3 }
    { byteAddr := regOut4, value := out4Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut4 }
    { byteAddr := regOut5, value := out5Value, barSlot := none, recordLen := 1, payloadOffset := payloadOff regOut5 } (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) hOut2F hOut2T (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl (c5_find_list_some (by rw [hWsDef]; rfl)) rfl) ?_
  change (match wsO.find? (fun x => x.byteAddr == regPeOp) with
    | some _ => _
    | none => _) = _
  refine c5_pe_allowed_op_ok wsO _ (by rw [hWsDef]; rfl) ?_
  refine c5_bind_ok (c5_vCheckAllowedRegs_ok wsO _ _ (by
    rw [hAddrs]
    simp only [Array.toList_append, Array.toList_push, List.cons_append, List.nil_append]
    decide)) ?_
  rfl

/-- **Deliverable 3.1 (Real `emitPeTask` → Real TCB `verifyPeTaskMulti`)**:
    For a single NE/PE task that is both first and last (`totalTasks = 1`, task id 0, default
    `TaskSyncInfo`), reading its input from a BAR-bound input surface and writing its result to a
    BAR-bound output surface (no L2-resident or BAR 3 scratch operands), and for ANY `target : Target`, symbolic well-formed dims `(c, h, w)` with `1 ≤ c, h, w ≤ 65535`, unary PE
    op `op ∈ {.abs, .square}`, legal PE tiling (`4 ≤ k ≤ 9`, `1 ≤ th ≤ h`, direct or staged result),
    disjoint 64B-aligned L2 staging bases within 2 MiB, and BAR-bound input/output surfaces in `info`,
    `emitPeTask` emits a `TaskDesc` whose decoded task passes the REAL TCB verifier
    `Vane.Verify.verifyPeTaskMulti` with `.ok fp`, `fp.kind = .peOp`, `fp.engine = .pe`. -/
theorem emitPeTask_verifyPeTaskMulti_sound
    (target : Target) (buffers : Array BufferStorage)
    (dims : TensorDims) (k th srcStageBase resStageBase totalWords : Nat)
    (op : PeOp) (inSlot outSlot : UInt8)
    (inSurf outSurf : ValidatedSurface) (info : HwxInfo) (payloadOff : Nat → Nat)
    (hTgt : info.target = target)
    (hOp : op = .abs ∨ op = .square)
    (hC : 1 ≤ dims.c ∧ dims.c ≤ 65535)
    (hH : 1 ≤ dims.h ∧ dims.h ≤ 65535)
    (hW : 1 ≤ dims.w ∧ dims.w ≤ 65535)
    (hK : 4 ≤ k ∧ k ≤ 9)
    (hTh : 1 ≤ th ∧ th ≤ dims.h)
    (hWords : 9 ≤ totalWords ∧ totalWords ≤ 0x7ff)
    (hSlotsNe : outSlot ≠ inSlot)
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
      let stripW := peStripWidth k
      let row1 := 2 * min (alignUp dims.w 8) (max stripW 32)
      let u1 := dims.c * row1
      let sz1 := (if dims.h > 1 then th else 1) * u1
      let direct := peIsDirect target dims.w k
      let szRes := if direct then peDirectResBytes dims.c row1 th else th * u1
      srcStageBase + sz1 ≤ l2CapacityBytes ∧ resStageBase + szRes ≤ l2CapacityBytes ∧
      (srcStageBase + sz1 ≤ resStageBase ∨ resStageBase + szRes ≤ srcStageBase)) :
    let direct := peIsDirect target dims.w k
    let pp : PeTaskPlan := {
      outDims := dims, hwSrc1 := dims, hwSrc2? := none,
      tiling := { k := k, tileHeight := th }, direct := direct,
      src1StageBase := srcStageBase, src2StageBase := 0, resStageBase := resStageBase,
      l2TaskPeak := 0
    }
    let sh4 : Shape4D := { n := 1, c := dims.c, h := dims.h, w := dims.w }
    let pt : PreparedEmitTask := {
      task := {
        id := 0, name := "pe", logicalId := "pe", opKind := "pe",
        engine := .pe, isNeCompute := false, op := .pe (.unary op) none,
        tilePlan := .pe pp, inputs := #[0], output := 1, outShape := sh4
      },
      src1Storage := .surface 0 .input inSlot 0 {} sh4,
      src2Storage? := none,
      resStorage := .surface 1 .output outSlot 0 {} sh4,
      l2Accesses := #[], dramAccesses := #[], hasSrc1Dma := true, hasSrc2Dma := false
    }
    let sync : TaskSyncInfo := { hasSrc1Dma := true }
    ∃ td hdr fp,
      emitPeTask target 1 buffers pt sync (.unary op) = .ok td ∧
      encodeTaskHeaderMulti target 0 totalWords 0 true true 0 none none = .ok hdr ∧
      verifyPeTaskMulti 1 false false info (decodedTaskOfTaskDesc td hdr payloadOff) = .ok fp ∧
      fp.kind = .peOp ∧ fp.engine = .pe ∧ fp.taskIndex = 0 := by
  rcases Bool.eq_false_or_eq_true (peIsDirect target dims.w k) with hDirEq | hDirEq
  · exact emitPeTask_verifyPeTaskMulti_direct target buffers dims k th srcStageBase resStageBase totalWords
      op inSlot outSlot inSurf outSurf info payloadOff hTgt hOp hC hH hW hK hTh hWords hSlotsNe
      hBar0 hBarIn hBarOut hInDir hInN hInC hInH hInW hOutDir hOutN hOutC hOutH hOutW
      hInCap hOutCap hDmaU32 hSrcBase64 hResBase64 hL2Fit hDirEq
  · exact emitPeTask_verifyPeTaskMulti_staged target buffers dims k th srcStageBase resStageBase totalWords
      op inSlot outSlot inSurf outSurf info payloadOff hTgt hOp hC hH hW hK hTh hWords hSlotsNe
      hBar0 hBarIn hBarOut hInDir hInN hInC hInH hInW hOutDir hOutN hOutC hOutH hOutW
      hInCap hOutCap hDmaU32 hSrcBase64 hResBase64 hL2Fit hDirEq

end Vane.Proofs.C5WholePass
