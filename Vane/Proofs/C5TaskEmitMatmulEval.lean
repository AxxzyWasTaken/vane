import Vane.Proofs.C5TaskEmitMatmulHelpers

/-!
# Sub-Milestone C5b — Fast `emitNeMatmulTask` Evaluation Lemma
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

private theorem c5_mm_ite_true {α : Type} {P : Prop} [Decidable P] (h : P) {a b r : α} (hr : a = r) :
    (if P then a else b) = r := by
  split
  · exact hr
  · contradiction

private theorem c5_mm_ite_false {α : Type} {P : Prop} [Decidable P] (h : ¬ P) {a b r : α} (hr : b = r) :
    (if P then a else b) = r := by
  split
  · contradiction
  · exact hr

set_option maxHeartbeats 400000 in
/-- Fast `c5_bind_ok`-based evaluation of `emitNeMatmulTask` for single-task external-input
    `neMatmul` (both `direct = true/false` and `isDyn = true/false`, symbolic `1 ≤ m ≤ 16`). -/
theorem emitNeMatmulTask_ext_eval
    (target : Target) (m k nCols m0 totalM shPref shMax srcStageBase resStageBase : Nat)
    (scaleBits : UInt16) (direct isDyn : Bool) (aSlot bSlot ySlot : UInt8)
    (wWin wHin wConvCfg wTH wNeCom wNeTile wNeScale wKS wSrc1Cfg wResCfg wSlotExt wSlotProd wSlotOff wSrc1Dep wResDep wOut2 : UInt32)
    (hM : 1 ≤ m ∧ m ≤ 16) (hTotalM : m ≤ totalM)
    (hK : 2 ≤ k ∧ k ≤ 65535) (hChunk64K : matmulChunkSize k ≤ maxKernelChunkBytes)
    (hN : 1 ≤ nCols ∧ nCols ≤ 65535) (hScale : f16IsFinite scaleBits = true)
    (hDynEq : decide (m * 1 > 1) = isDyn)
    (hKernOffU32 : m0 * matmulChunkSize k ≤ maxU32Nat)
    (hSrcU32 : srcStageBase ≤ maxU32Nat) (hResU32 : resStageBase ≤ maxU32Nat)
    (hChsU32 : 2 * min (alignUp nCols 8) (max ((128 : Nat) >>> shPref) 32) ≤ maxU32Nat)
    (hSz1U32 : k * (2 * min (alignUp nCols 8) (max ((128 : Nat) >>> shPref) 32)) ≤ maxU32Nat)
    (hDuU32 : direct = false → m * (2 * min (alignUp nCols 8) (max ((128 : Nat) >>> shPref) 32)) ≤ maxU32Nat)
    (hRowBNU32 : alignUp (2 * nCols) 64 ≤ maxU32Nat)
    (hChunkMulU32 : ∀ s, s ≤ 16 → s * matmulChunkSize k ≤ maxU32Nat)
    (hKernAnd : ((m0 * matmulChunkSize k) &&& 0xffffffff) = m0 * matmulChunkSize k)
    (hKernHi : (m0 * matmulChunkSize k) >>> 32 = 0)
    (hWinE : encodeWord (dim16Layout "Win") #[("val", nCols.toUInt32)] = .ok wWin)
    (hHinE : encodeWord (dim16Layout "Hin") #[("val", 1)] = .ok wHin)
    (hConvE : encodeWord convCfgLayout #[
      ("kw", 1), ("kh", 1), ("sx", 1), ("sy", 1), ("pl", 0), ("pt", 0), ("hx", 1), ("vy", 1)] = .ok wConvCfg)
    (hTHE : encodeWord (dim16Layout "TH") #[("val", 1)] = .ok wTH)
    (hNeComE : encodeMatmulCommonWord nCols shPref shMax (ceilLog2 m) isDyn = .ok wNeCom)
    (hNeTileE : encodeWord neTileLayout #[("ocg", 0), ("fat", 0), ("WU", 0)] = .ok wNeTile)
    (hNeCfgE : encodeWord (neMatmulCfgLayout target) #[("dynKern", 1)] = .ok (neCfgDynValue target))
    (hNeScaleE : encodeWord neScaleLayout #[("val", scaleBits.toUInt32)] = .ok wNeScale)
    (hKSE : encodeMatmulKernelStageWord target true isDyn 0 = .ok wKS)
    (hSrc1CfgRaw : encodeWord (portCfgMultiLayout "src1Cfg") #[
      ("mode", portModeDma), ("handoffNe", 0), ("handoffPe", 0), ("waitNe4", 1), ("waitNe5", 1),
      ("dmaFlag", 1), ("P", 1), ("waitPe20", 1), ("waitPe22", 1)] = .ok wSrc1Cfg)
    (hResCfgRaw : encodeWord resCfgMultiLayout #[
      ("mode", portModeDma), ("direct", if direct then 1 else 0), ("waitNe4", 1), ("waitNe5", 1),
      ("dmaFlag", 1), ("P", 1), ("waitPe20", 1), ("waitPe22", 1)] = .ok wResCfg)
    (hSlotExtE : encodeWord chunkSlotDynLayout #[
      ("enable", 1), ("on20", 1), ("produced", 0), ("keepLive", 0), ("task", 0)] = .ok wSlotExt)
    (hSlotProdE : encodeWord chunkSlotDynLayout #[
      ("enable", 1), ("on20", 0), ("produced", 1), ("keepLive", 0), ("task", 0)] = .ok wSlotProd)
    (hSlotOffE : encodeWord chunkSlotDynLayout #[
      ("enable", 0), ("on20", 1), ("produced", 0), ("keepLive", 0), ("task", 0)] = .ok wSlotOff)
    (hSrc1DepRaw : encodeWord (srcDepMultiLayout "src1Dep") #[
      ("code", srcDepCodeDma), ("task", 0), ("depDist", 0), ("depKind", 0)] = .ok wSrc1Dep)
    (hResDepE : encodeWord resDepLayout #[("code", resDepCode target), ("task", 0), ("direct", if direct then 1 else 0)] = .ok wResDep)
    (hOut2E : encodeWord out2Layout #[("form", out2FormValue), ("task", 0)] = .ok wOut2) :
    let f := ceilLog2 m
    let stripW := (128 : Nat) >>> shPref
    let chs := 2 * min (alignUp nCols 8) (max stripW 32)
    let sz1 := k * chs
    let du := m * chs
    let chunkSize := matmulChunkSize k
    let rowBN := alignUp (2 * nCols) 64
    let mmPlan : MatmulTaskPlan := {
      tiling := { logNE := f, f := f, fat := 0, ocg := 0, shPref := shPref, shMax := shMax, tileHeight := 1 },
      direct := direct, srcStageBase := srcStageBase, resStageBase := resStageBase, l2TaskPeak := 0
    }
    let shA : Shape4D := { n := 1, c := totalM, h := 1, w := k }
    let shB : Shape4D := { n := 1, c := k, h := 1, w := nCols }
    let shY : Shape4D := { n := 1, c := m, h := 1, w := nCols }
    let pt : PreparedEmitTask := {
      task := {
        id := 0, name := "matmul", logicalId := "matmul", opKind := "neMatmul",
        engine := .ne, isNeCompute := true,
        op := .neMatmul 1 m k nCols false false scaleBits m0 totalM,
        tilePlan := .neMatmul mmPlan, inputs := #[0, 1], output := 2, outShape := shY
      },
      src1Storage := .surface 1 .input bSlot 0 {} shB,
      src2Storage? := none,
      resStorage := .surface 2 .output ySlot 0 {} shY,
      l2Accesses := #[], dramAccesses := #[], hasSrc1Dma := true, hasSrc2Dma := false,
      kernStorage? := some (.surface 0 .input aSlot 0 {} shA)
    }
    let sync : TaskSyncInfo := { hasSrc1Dma := true }
    let pPre : Array RegWrite :=
      #[{ byteAddr := regWin, value := wWin }, { byteAddr := regHin, value := wHin },
        { byteAddr := regCin, value := k.toUInt32 },
        { byteAddr := regWout, value := wWin }, { byteAddr := regHout, value := wHin },
        { byteAddr := regCout, value := m.toUInt32 },
        { byteAddr := regConvCfg, value := wConvCfg }, { byteAddr := regTH, value := wTH },
        { byteAddr := regNeCommon, value := wNeCom }, { byteAddr := regNeTile, value := wNeTile },
        { byteAddr := regTargetCfg, value := targetCfgValue target },
        { byteAddr := regSrc1Cfg, value := wSrc1Cfg }, { byteAddr := regResCfg, value := wResCfg },
        { byteAddr := regNeCfg, value := neCfgDynValue target }, { byteAddr := regNeOp, value := neOpMatmul },
        { byteAddr := regNeScale, value := wNeScale }, { byteAddr := regKernelStage, value := wKS }] ++
      (if isDyn then #[{ byteAddr := regKernelRoundStride, value := (m * chunkSize).toUInt32 }] else #[]) ++
      #[{ byteAddr := regSrc2Cfg, value := src2CfgValue }]
    let chunkPlain : Array RegWrite :=
      (List.range' 0 16).foldl (fun acc s =>
        if s < m then acc ++ #[{ byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32 },
                               { byteAddr := regChunkSize s, value := chunkSize.toUInt32 }]
        else acc) #[]
    let chunkBars : Array BarRegWrite :=
      (List.range' 0 16).foldl (fun acc s =>
        if s < m then acc.push { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] }
        else acc) #[]
    let pPost : Array RegWrite :=
      #[{ byteAddr := regSrc1Base, value := srcStageBase.toUInt32 },
        { byteAddr := regSrc1ChanStride, value := chs.toUInt32 },
        { byteAddr := regSrc1RowStride, value := sz1.toUInt32 },
        { byteAddr := regSrc1RowBytesA, value := sz1.toUInt32 },
        { byteAddr := regSrc1RowBytesB, value := sz1.toUInt32 },
        { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
        { byteAddr := regSrc1Fmt, value := srcFmtWordP1 },
        { byteAddr := regSrc1DmaPlaneStride, value := rowBN.toUInt32 },
        { byteAddr := regResBase, value := resStageBase.toUInt32 },
        { byteAddr := regResFmt, value := resFmtWordP1 }] ++
      (if !direct then
        #[{ byteAddr := regResChanStride, value := chs.toUInt32 },
          { byteAddr := regResRowStride, value := du.toUInt32 },
          { byteAddr := regResRowBytesA, value := du.toUInt32 },
          { byteAddr := regResRowBytesB, value := du.toUInt32 }]
       else #[]) ++
      (if isDyn then #[{ byteAddr := regResDmaPlaneStride, value := rowBN.toUInt32 }] else #[]) ++
      #[{ byteAddr := regOut0, value := out0Value }, { byteAddr := regOut1, value := out1Value },
        { byteAddr := regOut2, value := wOut2 }, { byteAddr := regOut3, value := out3Value },
        { byteAddr := regOut4, value := out4Value }, { byteAddr := regOut5, value := out5Value }]
    let bPre : Array BarRegWrite :=
      #[{ baseByteAddr := regKernelBaseLo, barSlot := aSlot, values := #[(m0 * chunkSize).toUInt32, 0] }]
    let bPost : Array BarRegWrite :=
      #[{ baseByteAddr := regSrc1BaseLo, barSlot := bSlot, values := #[0, 0] },
        { baseByteAddr := regSrc1Dep, barSlot := barSlotConfigZero, values := #[wSrc1Dep] },
        { baseByteAddr := regResBaseLo, barSlot := ySlot, values := #[0, 0] },
        { baseByteAddr := regResDep, barSlot := barSlotConfigZero, values := #[wResDep] }]
    emitNeMatmulTask target 1 pt sync 1 m k nCols scaleBits m0 totalM mmPlan false = .ok {
      taskId := 0, logNE := f, eneOverride := some (f + 1), isFirst := true, isLast := true, liveL2Mask := 0,
      plainWrites := pPre ++ chunkPlain ++ pPost,
      barWrites := bPre ++ chunkBars ++ bPost,
      kernelRelocs := #[]
    } := by
  intro f stripW chs sz1 du chunkSize rowBN mmPlan shA shB shY pt sync pPre chunkPlain chunkBars pPost bPre bPost
  have h0U32 : (0 : Nat) ≤ maxU32Nat := by unfold maxU32Nat; omega
  have h0Chk : ∀ lbl, natToU32Checked 0 lbl = .ok 0 := fun lbl => by
    rw [c5_natToU32Checked_ok 0 lbl h0U32]; rfl
  have hChunkU32 : chunkSize ≤ maxU32Nat := by
    have := hChunkMulU32 1 (by omega); simpa [chunkSize] using this
  have hEmitEq : emitNeMatmulTask target 1 pt sync 1 m k nCols scaleBits m0 totalM mmPlan false =
      buildMatmulTaskMulti target 1 m k nCols scaleBits mmPlan 0 1 aSlot (m0 * chunkSize) false none
        (.surface bSlot 0) (.surface ySlot 0) sync 0 false totalM := by
    unfold emitNeMatmulTask
    dsimp only [pt, sync]
    have hEff : (if totalM == 0 then m else totalM) = totalM := by
      by_cases h0 : totalM = 0 <;> simp [h0] <;> omega
    simp only [hEff, Nat.zero_add, bind, Except.bind, pure, Except.pure]; rfl
  rw [hEmitEq]
  have hChunkLoop : ∀ (p0 : Array RegWrite) (b0 : Array BarRegWrite),
      forIn (m := Except String) ([:16] : Std.Legacy.Range) (p0, b0) (fun s (p, b) => do
        let mut p := p; let mut b := b
        if s < min 16 m then
          if false then
            p := p.push { byteAddr := regChunkSlot s, value := wSlotProd }
          else
            b := b.push { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] }
          p := p ++ #[
            { byteAddr := regChunkOffset s, value := ← natToU32Checked (s * chunkSize) s!"chunkOffset[{s}]" },
            { byteAddr := regChunkSize s, value := ← natToU32Checked chunkSize s!"chunkSize[{s}]" }]
        else if !true then
          p := p.push { byteAddr := regChunkSlot s, value := wSlotOff }
        pure (.yield (p, b))) = .ok (p0 ++ chunkPlain, b0 ++ chunkBars) := by
    intro p0 b0
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hMin : min 16 m = m := Nat.min_eq_right hM.2
    have hGen : ∀ (len start : Nat), start + len ≤ 16 → ∀ (accP : Array RegWrite) (accB : Array BarRegWrite),
        forIn (m := Except String) (List.range' start len) (p0 ++ accP, b0 ++ accB) (fun s (p, b) => do
          let mut p := p; let mut b := b
          if s < min 16 m then
            if false then
              p := p.push { byteAddr := regChunkSlot s, value := wSlotProd }
            else
              b := b.push { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] }
            p := p ++ #[
              { byteAddr := regChunkOffset s, value := ← natToU32Checked (s * chunkSize) s!"chunkOffset[{s}]" },
              { byteAddr := regChunkSize s, value := ← natToU32Checked chunkSize s!"chunkSize[{s}]" }]
          else if !true then
            p := p.push { byteAddr := regChunkSlot s, value := wSlotOff }
          pure (ForInStep.yield (p, b))) =
        .ok (p0 ++ (List.range' start len).foldl (fun acc s =>
               if s < m then acc ++ #[{ byteAddr := regChunkOffset s, value := (s * chunkSize).toUInt32 },
                                      { byteAddr := regChunkSize s, value := chunkSize.toUInt32 }]
               else acc) accP,
             b0 ++ (List.range' start len).foldl (fun acc s =>
               if s < m then acc.push { baseByteAddr := regChunkSlot s, barSlot := barSlotConfigZero, values := #[wSlotExt] }
               else acc) accB) := by
      intro len; induction len with
      | zero => intro _ _ _ _; rfl
      | succ l ih =>
        intro start hb accP accB
        simp only [List.range', List.forIn_cons, List.foldl_cons]
        by_cases hsm : start < m
        · have hStep : (do
            let mut p := p0 ++ accP; let mut b := b0 ++ accB
            if start < min 16 m then
              if false then p := p.push { byteAddr := regChunkSlot start, value := wSlotProd }
              else b := b.push { baseByteAddr := regChunkSlot start, barSlot := barSlotConfigZero, values := #[wSlotExt] }
              p := p ++ #[
                { byteAddr := regChunkOffset start, value := ← natToU32Checked (start * chunkSize) s!"chunkOffset[{start}]" },
                { byteAddr := regChunkSize start, value := ← natToU32Checked chunkSize s!"chunkSize[{start}]" }]
            else if !true then p := p.push { byteAddr := regChunkSlot start, value := wSlotOff }
            pure (ForInStep.yield (p, b)) : Except String (ForInStep (Array RegWrite × Array BarRegWrite))) =
            .ok (ForInStep.yield (p0 ++ (accP ++ #[{ byteAddr := regChunkOffset start, value := (start * chunkSize).toUInt32 },
                                          { byteAddr := regChunkSize start, value := chunkSize.toUInt32 }]),
                         b0 ++ accB.push { baseByteAddr := regChunkSlot start, barSlot := barSlotConfigZero, values := #[wSlotExt] })) := by
            simp only [hMin, hsm, Bool.false_eq_true, ↓reduceIte,
              c5_natToU32Checked_ok (start * chunkSize) _ (hChunkMulU32 start (by omega)),
              c5_natToU32Checked_ok chunkSize _ hChunkU32, bind, Except.bind, pure, Except.pure, Array.append_assoc]
            congr 2; rw [Array.push_eq_append, Array.push_eq_append, Array.append_assoc]
          rw [hStep]; dsimp only [bind, Except.bind]
          simp only [hsm, ↓reduceIte]
          exact ih (start + 1) (by omega) _ _
        · have hStep : (do
            let mut p := p0 ++ accP; let mut b := b0 ++ accB
            if start < min 16 m then
              if false then p := p.push { byteAddr := regChunkSlot start, value := wSlotProd }
              else b := b.push { baseByteAddr := regChunkSlot start, barSlot := barSlotConfigZero, values := #[wSlotExt] }
              p := p ++ #[
                { byteAddr := regChunkOffset start, value := ← natToU32Checked (start * chunkSize) s!"chunkOffset[{start}]" },
                { byteAddr := regChunkSize start, value := ← natToU32Checked chunkSize s!"chunkSize[{start}]" }]
            else if !true then p := p.push { byteAddr := regChunkSlot start, value := wSlotOff }
            pure (ForInStep.yield (p, b)) : Except String (ForInStep (Array RegWrite × Array BarRegWrite))) =
            .ok (ForInStep.yield (p0 ++ accP, b0 ++ accB)) := by
            simp only [hMin, hsm, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
          rw [hStep]; dsimp only [bind, Except.bind]
          simp only [hsm, ↓reduceIte]
          exact ih (start + 1) (by omega) _ _
    have h0 := hGen 16 0 (by omega) #[] #[]
    simp only [Array.append_empty] at h0
    exact h0
  unfold buildMatmulTaskMulti
  dsimp only [mmPlan, sync]
  refine c5_if_neg_ok (by simp; omega) ?_
  refine c5_if_neg_ok (by omega) ?_
  refine c5_if_neg_ok (by simp [hScale]) ?_
  refine c5_if_neg_ok (by decide) ?_
  refine c5_bind_ok (h0Chk "matmul taskId") ?_
  refine c5_if_neg_ok (by omega) ?_
  refine c5_bind_ok (c5_natToU32Checked_ok nCols "Win" (by unfold maxU32Nat; omega)) ?_
  refine c5_bind_ok hWinE ?_
  refine c5_bind_ok hHinE ?_
  refine c5_bind_ok (c5_natToU32Checked_ok k "Cin" (by unfold maxU32Nat; omega)) ?_
  refine c5_bind_ok (c5_natToU32Checked_ok m "Cout" (by unfold maxU32Nat; omega)) ?_
  refine c5_bind_ok hConvE ?_
  refine c5_bind_ok hTHE ?_
  refine c5_bind_ok (by rw [hDynEq]; exact hNeComE) ?_
  refine c5_bind_ok hNeTileE ?_
  refine c5_bind_ok hNeCfgE ?_
  refine c5_bind_ok hNeScaleE ?_
  refine c5_bind_ok (by rw [show (0 + 1 == 1) = true from rfl, hDynEq]; exact hKSE) ?_
  refine c5_bind_ok hSrc1CfgRaw ?_
  refine c5_bind_ok hResCfgRaw ?_
  refine c5_mm_ite_false (by omega) ?_
  cases isDyn
  · have hNotM : ¬ (m > 1) := by
      intro hm
      have ht : decide (m * 1 > 1) = true := decide_eq_true (by omega)
      rw [ht] at hDynEq; cases hDynEq
    refine c5_mm_ite_false (by intro h; rw [hDynEq] at h; cases h) ?_
    refine c5_mm_ite_true (by decide) ?_
    refine c5_bind_ok (by dsimp only [chunkSize]; rw [hKernAnd]; exact c5_natToU32Checked_ok (m0 * matmulChunkSize k) "kernelBaseLo" hKernOffU32) ?_
    refine c5_bind_ok (by dsimp only [chunkSize]; rw [hKernHi]; exact h0Chk "kernelBaseHi") ?_
    refine c5_bind_ok hSlotExtE ?_
    refine c5_bind_ok hSlotProdE ?_
    refine c5_bind_ok hSlotOffE ?_
    refine c5_bind_ok (hChunkLoop _ bPre) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok sz1 "src1RowBytes" hSz1U32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok srcStageBase "src1Base" hSrcU32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok chs "src1ChanStride" hChsU32) ?_
    refine c5_mm_ite_true (by omega) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok rowBN "src1DmaPlaneStride" hRowBNU32) ?_
    refine c5_mm_ite_false (by omega) ?_
    refine c5_bind_ok (h0Chk "src1DepDist") ?_
    refine c5_bind_ok (h0Chk "src1DepKind") ?_
    refine c5_bind_ok hSrc1DepRaw ?_
    refine c5_bind_ok (h0Chk "src1BaseLo") ?_
    refine c5_bind_ok (h0Chk "src1BaseHi") ?_
    refine c5_bind_ok (c5_natToU32Checked_ok resStageBase "resBase" hResU32) ?_
    cases direct
    · refine c5_mm_ite_true (by decide) ?_
      refine c5_bind_ok (c5_natToU32Checked_ok du "resRowBytes" (hDuU32 rfl)) ?_
      refine c5_bind_ok (c5_natToU32Checked_ok chs "resChanStride" hChsU32) ?_
      refine c5_mm_ite_false hNotM ?_
      refine c5_mm_ite_false (by omega) ?_
      refine c5_bind_ok hResDepE ?_
      refine c5_bind_ok (h0Chk "resBaseLo") ?_
      refine c5_bind_ok (h0Chk "resBaseHi") ?_
      refine c5_mm_ite_true (by decide) ?_
      refine c5_bind_ok hOut2E ?_
      apply congrArg Except.ok
      simp only [show (0 == 0) = true from rfl, show (0 + 1 == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte,
        TaskDesc.mk.injEq, true_and, and_true]
      constructor
      · apply Array.toList_inj.mp
        simp only [pPre, pPost, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          Array.toList_append, Array.toList_push, List.cons_append, List.nil_append, List.append_assoc]
      · apply Array.toList_inj.mp
        simp only [bPre, bPost, Array.toList_append, List.cons_append, List.nil_append, List.append_assoc]
    · refine c5_mm_ite_false (by decide) ?_
      refine c5_mm_ite_false hNotM ?_
      refine c5_mm_ite_false (by omega) ?_
      refine c5_bind_ok hResDepE ?_
      refine c5_bind_ok (h0Chk "resBaseLo") ?_
      refine c5_bind_ok (h0Chk "resBaseHi") ?_
      refine c5_mm_ite_true (by decide) ?_
      refine c5_bind_ok hOut2E ?_
      apply congrArg Except.ok
      simp only [show (0 == 0) = true from rfl, show (0 + 1 == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte,
        TaskDesc.mk.injEq, true_and, and_true]
      constructor
      · apply Array.toList_inj.mp
        simp only [pPre, pPost, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Array.toList_append, Array.toList_push, List.cons_append, List.nil_append, List.append_assoc]
      · apply Array.toList_inj.mp
        simp only [bPre, bPost, Array.toList_append, List.cons_append, List.nil_append, List.append_assoc]
  · have hGtM : m > 1 := by have : m * 1 > 1 := of_decide_eq_true hDynEq; omega
    refine c5_mm_ite_true hDynEq ?_
    refine c5_bind_ok (by
      rw [show (if m > 1 then m else 1) * matmulChunkSize k = m * matmulChunkSize k by simp [hGtM]]
      exact c5_natToU32Checked_ok (m * matmulChunkSize k) "kernelRoundStride" (hChunkMulU32 m hM.2)) ?_
    refine c5_mm_ite_true (by decide) ?_
    refine c5_bind_ok (by dsimp only [chunkSize]; rw [hKernAnd]; exact c5_natToU32Checked_ok (m0 * matmulChunkSize k) "kernelBaseLo" hKernOffU32) ?_
    refine c5_bind_ok (by dsimp only [chunkSize]; rw [hKernHi]; exact h0Chk "kernelBaseHi") ?_
    refine c5_bind_ok hSlotExtE ?_
    refine c5_bind_ok hSlotProdE ?_
    refine c5_bind_ok hSlotOffE ?_
    refine c5_bind_ok (hChunkLoop _ bPre) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok sz1 "src1RowBytes" hSz1U32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok srcStageBase "src1Base" hSrcU32) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok chs "src1ChanStride" hChsU32) ?_
    refine c5_mm_ite_true (by omega) ?_
    refine c5_bind_ok (c5_natToU32Checked_ok rowBN "src1DmaPlaneStride" hRowBNU32) ?_
    refine c5_mm_ite_false (by omega) ?_
    refine c5_bind_ok (h0Chk "src1DepDist") ?_
    refine c5_bind_ok (h0Chk "src1DepKind") ?_
    refine c5_bind_ok hSrc1DepRaw ?_
    refine c5_bind_ok (h0Chk "src1BaseLo") ?_
    refine c5_bind_ok (h0Chk "src1BaseHi") ?_
    refine c5_bind_ok (c5_natToU32Checked_ok resStageBase "resBase" hResU32) ?_
    cases direct
    · refine c5_mm_ite_true (by decide) ?_
      refine c5_bind_ok (c5_natToU32Checked_ok du "resRowBytes" (hDuU32 rfl)) ?_
      refine c5_bind_ok (c5_natToU32Checked_ok chs "resChanStride" hChsU32) ?_
      refine c5_mm_ite_true hGtM ?_
      refine c5_bind_ok (c5_natToU32Checked_ok rowBN "resDmaPlaneStride" hRowBNU32) ?_
      refine c5_mm_ite_false (by omega) ?_
      refine c5_bind_ok hResDepE ?_
      refine c5_bind_ok (h0Chk "resBaseLo") ?_
      refine c5_bind_ok (h0Chk "resBaseHi") ?_
      refine c5_mm_ite_true (by decide) ?_
      refine c5_bind_ok hOut2E ?_
      apply congrArg Except.ok
      simp only [show (0 == 0) = true from rfl, show (0 + 1 == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte,
        TaskDesc.mk.injEq, true_and, and_true]
      constructor
      · apply Array.toList_inj.mp
        simp only [pPre, pPost, Bool.not_false, ↓reduceIte,
          Array.toList_append, Array.toList_push, List.cons_append, List.nil_append, List.append_assoc]; rfl
      · apply Array.toList_inj.mp
        simp only [bPre, bPost, Array.toList_append, List.cons_append, List.nil_append, List.append_assoc]
    · refine c5_mm_ite_false (by decide) ?_
      refine c5_mm_ite_true hGtM ?_
      refine c5_bind_ok (c5_natToU32Checked_ok rowBN "resDmaPlaneStride" hRowBNU32) ?_
      refine c5_mm_ite_false (by omega) ?_
      refine c5_bind_ok hResDepE ?_
      refine c5_bind_ok (h0Chk "resBaseLo") ?_
      refine c5_bind_ok (h0Chk "resBaseHi") ?_
      refine c5_mm_ite_true (by decide) ?_
      refine c5_bind_ok hOut2E ?_
      apply congrArg Except.ok
      simp only [show (0 == 0) = true from rfl, show (0 + 1 == 1) = true from rfl, Bool.false_eq_true, ↓reduceIte,
        TaskDesc.mk.injEq, true_and, and_true]
      constructor
      · apply Array.toList_inj.mp
        simp only [pPre, pPost, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Array.toList_append, Array.toList_push, List.cons_append, List.nil_append, List.append_assoc]; rfl
      · apply Array.toList_inj.mp
        simp only [bPre, bPost, Array.toList_append, List.cons_append, List.nil_append, List.append_assoc]

end Vane.Proofs.C5WholePass
