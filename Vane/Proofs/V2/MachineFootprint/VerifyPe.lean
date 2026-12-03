import Vane.Proofs.V2.MachineFootprint.VerifyCommon

/-!
# PE Op-Family Footprint Containment (`verifyPeTaskMulti_footprint`)
-/

namespace Vane.Proofs.V2

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

set_option maxHeartbeats 2000000 in
theorem verifyPeTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyPeTaskMulti n hpNe hpPe info task = .ok fp)
    (hPe : (do
      let mode ← decodeFieldChecked peCommonLayout (← reg task.writes regPeCommon "peCommon") "mode"
      if mode == peCommonTwoSrcValue then
        decodeTwoSrcOp info task.writes
      else if mode != peCommonOneSrcValue then
        unsupported s!"PE mode {toHex mode.toNat}"
      else
        match task.writes.find? (fun (w : DecodedWrite) => w.byteAddr == regPeOp) with
        | none =>
          let inScale ← chainConst (α := F16Exact) task.writes regPeInScale "peInScale"
          let bias    ← chainConst (α := F16Exact) task.writes regPeBias "peBias"
          let scale   ← chainConst (α := F16Exact) task.writes regPeScale "peScale"
          if inScale.isNone && bias.isNone && scale.isNone then
            .error "PE chain task without a constant"
          decodeOneSrcOp info task.writes chainRegs false (peF16Chain inScale bias scale)
        | some w =>
          if w.value == peOpAbsValue then decodeOneSrcOp info task.writes knownRegs false (peF16Unary .abs)
          else if w.value == peOpSquareValue then decodeOneSrcOp info task.writes knownRegs false (peF16Unary .square)
          else unsupported s!"peOp {toHex w.value.toNat}") = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  -- Peel `verifyPeTaskMulti` step by step without expanding nested join points.
  unfold verifyPeTaskMulti at hVer
  obtain ⟨⟨taskId, _, h7⟩, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoDuplicateWrites
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoUnmodelledDmaRegs
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckOmitted
  obtain ⟨wWin, hWinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHin, hHinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCin, hCinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wWout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTH, hThW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wPeCommon, hPcW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wPeTile, hPtW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTargetCfg, _, hVer⟩ := ex_bind_mf hVer
  have hfWin := myRequireDecodedWrite_ok hWinW
  have hfHin := myRequireDecodedWrite_ok hHinW
  have hfCin := myRequireDecodedWrite_ok hCinW
  have hfTh := myRequireDecodedWrite_ok hThW
  have hfPc := myRequireDecodedWrite_ok hPcW
  have hfPt := myRequireDecodedWrite_ok hPtW
  extract_lets -underBinder +onlyGivenNames jpBatch at hVer
  have hVer1 : jpBatch () = Except.ok fp := by
    split at hVer
    · exact (ex_throw_ite hVer).2
    · exact hVer
  clear hVer; dsimp -zeta only [jpBatch] at hVer1; clear jpBatch
  obtain ⟨outWU, hOutW, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨outHU, hOutH, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨woutU, _, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨houtU, _, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨thU, hThU, hVer1⟩ := ex_bind_mf hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- dims pos
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- out == in
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- targetCfg == 0
  obtain ⟨peMode, hPeMode, hVer1⟩ := ex_bind_mf hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- peMode 0x20 or 0x30
  obtain ⟨kU, hKU, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨mU, _, hVer1⟩ := ex_bind_mf hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- k range
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- th range
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- m == expM
  obtain ⟨wSrc1Cfg, hS1CfgW, hVer1⟩ := ex_bind_mf hVer1
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW
  obtain ⟨src1Cfg, hS1Cfg, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨m1V, hm1V⟩ : ∃ m1, decodeFieldChecked (portCfgMultiLayout "src1Cfg") wSrc1Cfg.value "mode" = .ok m1 := by
    obtain ⟨m1, hm1, _⟩ := ex_bind_mf hS1Cfg; exact ⟨m1, hm1⟩
  -- Match `hPe`'s `peCommon` mode with `peMode`
  obtain ⟨pcV, hPcReg, hPe⟩ := ex_bind_mf hPe
  obtain ⟨wPc', hfPc', rfl⟩ := reg_eq_find hPcReg
  rw [hfPc] at hfPc'; cases hfPc'
  obtain ⟨peMode', hPeMode', hPe⟩ := ex_bind_mf hPe
  rw [hPeMode] at hPeMode'; cases hPeMode'
  -- Split on `twoSource := peMode == peCommonTwoSrcValue`
  cases hTwo : (peMode == peCommonTwoSrcValue) with
  | true =>
    simp only [hTwo, ↓reduceIte] at hPe
    -- Peel `src2Cfg?` (twoSource = true)
    extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer1
    simp only [hTwo, ↓reduceIte] at hVer1
    obtain ⟨wSrc2Cfg, hS2CfgW, hVer1⟩ := ex_bind_mf hVer1
    have hfS2Cfg := myRequireDecodedWrite_ok hS2CfgW
    obtain ⟨s2Opt, hS2Opt, hVer1⟩ := ex_bind_mf hVer1
    obtain ⟨s2Cfg, hS2Cfg, rfl⟩ := ex_map_ok hS2Opt
    obtain ⟨m2V, hm2V⟩ : ∃ m2, decodeFieldChecked (portCfgMultiLayout "src2Cfg") wSrc2Cfg.value "mode" = .ok m2 := by
      obtain ⟨m2, hm2, _⟩ := ex_bind_mf hS2Cfg; exact ⟨m2, hm2⟩
    dsimp -zeta only [jpS2Cfg] at hVer1
    -- Peel `resCfg`
    obtain ⟨wResCfg, hResCfgW, hVer1⟩ := ex_bind_mf hVer1
    have hfResCfg := myRequireDecodedWrite_ok hResCfgW
    obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer1⟩ := ex_bind_mf hVer1
    obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
    -- Decode `hPe : decodeTwoSrcOp info task.writes = .ok op`
    obtain ⟨_, bop, c, h, w, th, bcast, c1, h1, w1, c2, h2, w2, src1, src2, dst, src1Stage?, src2Stage?, dstStage?,
      hDims, hTh, hBcast, hD1, hD2, hSrc1, hSrc2, hDst, hSS1, hSS2, hDS, rfl⟩ := decodeTwoSrcOp_extract hPe
    · have ⟨hc0, hh0, hw0⟩ := decodeDims_pos hDims
      have ⟨hc1c, hh1c, hw1c⟩ := srcDims_cases hD1
      have ⟨hc2c, hh2c, hw2c⟩ := srcDims_cases hD2
      have hc1p : 0 < c1 := by rcases hc1c with rfl | rfl <;> omega
      have hh1p : 0 < h1 := by rcases hh1c with rfl | rfl <;> omega
      have hc2p : 0 < c2 := by rcases hc2c with rfl | rfl <;> omega
      have hh2p : 0 < h2 := by rcases hh2c with rfl | rfl <;> omega
      have ⟨hsSrc1, _⟩ := decodeSrcMemPort_props hSrc1
      have ⟨hsSrc2, _⟩ := decodeSrcMemPort_props hSrc2
      have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
      obtain ⟨wW', winU', wH', hinU', wC', hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, _⟩ :=
        decodeDims_extract hDims
      rw [hfWin] at hfW'; cases hfW'; rw [hOutW] at hWin'; cases hWin'
      rw [hfHin] at hfH'; cases hfH'; rw [hOutH] at hHin'; cases hHin'
      rw [hfCin] at hfC'; cases hfC'
      obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
      rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
      obtain ⟨wBc, hfBc, rfl⟩ := reg_eq_find hBcast
      -- Step 5 (broadcast) via `extract_lets`
      extract_lets -underBinder +onlyGivenNames jpBcast at hVer1
      simp -zeta only [hTwo, ↓reduceIte] at hVer1
      have hBcFind : task.writes.find? (fun w => w.byteAddr == regPeBcast) = some wBc := hfBc
      -- Reduce `bcastWord` via `hBcFind`
      extract_lets -underBinder +onlyGivenNames bcastWord at hVer1
      have hBcastEq : bcastWord = wBc.value := by
        change (match task.writes.find? (fun w => w.byteAddr == regPeBcast) with | some wb => wb.value | none => 0) = wBc.value
        rw [hBcFind]
      rw [hBcastEq] at hVer1; clear bcastWord hBcastEq
      obtain ⟨b1W, hB1W, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨b1H, hB1H, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨b1C, hB1C, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨b2W, hB2W, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨b2H, hB2H, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨b2C, hB2C, hVer1⟩ := ex_bind_mf hVer1
      have ⟨_, hVer1⟩ := ex_throw_ite hVer1
      have ⟨_, hVer1⟩ := ex_throw_ite hVer1
      dsimp -zeta only at hVer1
      extract_lets -underBinder +onlyGivenNames c1v h1v w1v c2v h2v w2v jpBc1 at hVer1
      have hVerBc1 : jpBc1 () = Except.ok fp := by
        split at hVer1
        · have ⟨_, hVer1⟩ := ex_throw_ite hVer1
          exact (ex_throw_ite hVer1).2
        · exact hVer1
      clear hVer1; dsimp -zeta only [jpBc1] at hVerBc1; clear jpBc1
      extract_lets -underBinder +onlyGivenNames jpBc2 at hVerBc1
      have hVerBc2 : jpBc2 () = Except.ok fp := by
        split at hVerBc1
        · have ⟨_, hVerBc1⟩ := ex_throw_ite hVerBc1
          exact (ex_throw_ite hVerBc1).2
        · exact hVerBc1
      clear hVerBc1; dsimp -zeta only [jpBc2] at hVerBc2
      obtain ⟨_, hEqBc, hVerBc2⟩ := ex_bind_mf hVerBc2; cases hEqBc
      dsimp -zeta only [jpBcast, c1v, h1v, w1v, c2v, h2v, w2v] at hVerBc2
      -- Match `(c1, h1, w1)` and `(c2, h2, w2)`
      unfold srcDims at hD1 hD2
      obtain ⟨fc1, hFc1, hD1⟩ := ex_bind_mf hD1
      obtain ⟨fh1, hFh1, hD1⟩ := ex_bind_mf hD1
      obtain ⟨fw1, hFw1, hD1⟩ := ex_bind_mf hD1
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hD1
      rw [show ("src1" ++ "C") = "src1C" from rfl, hB1C] at hFc1; cases hFc1
      rw [show ("src1" ++ "H") = "src1H" from rfl, hB1H] at hFh1; cases hFh1
      rw [show ("src1" ++ "W") = "src1W" from rfl, hB1W] at hFw1; cases hFw1
      rcases hD1 with ⟨rfl, rfl, rfl⟩
      obtain ⟨fc2, hFc2, hD2⟩ := ex_bind_mf hD2
      obtain ⟨fh2, hFh2, hD2⟩ := ex_bind_mf hD2
      obtain ⟨fw2, hFw2, hD2⟩ := ex_bind_mf hD2
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hD2
      rw [show ("src2" ++ "C") = "src2C" from rfl, hB2C] at hFc2; cases hFc2
      rw [show ("src2" ++ "H") = "src2H" from rfl, hB2H] at hFh2; cases hFh2
      rw [show ("src2" ++ "W") = "src2W" from rfl, hB2W] at hFw2; cases hFw2
      rcases hD2 with ⟨rfl, rfl, rfl⟩
      -- Extract ports from `decodeSrcMemPort` / `decodeResMemPort`
      obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc1
      rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
      obtain ⟨cfgW2', m2', hfC2', hm2', hS2L2Ex, hS2DmaEx⟩ := decodeSrcMemPort_extract hSrc2
      rw [hfS2Cfg] at hfC2'; cases hfC2'; rw [hm2V] at hm2'; cases hm2'
      obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
      rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
      -- Step 6: resolve `src1DmaTarget?`, `src2DmaTarget?`, `resDmaTarget?`
      extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 jpS1Tgt at hVerBc2
      obtain ⟨hS1IsL2, hVerBc2⟩ := ex_ite_infer_cond hVerBc2 (b := (m1V == portModeL2)) (by
        obtain ⟨m1, hm1, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        rw [hm1V] at hm1; cases hm1
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        cases hFirst : (task.taskIndex == 0) with
        | true =>
          simp only [hFirst, ↓reduceIte] at hS1Cfg
          have ⟨hNotL2, hS1Cfg⟩ := ex_throw_ite hS1Cfg
          have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
          cases hS1Cfg; exact hNotL2.symm
        | false =>
          simp only [hFirst, Bool.false_eq_true, ↓reduceIte] at hS1Cfg
          have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
          cases hm : (m1V == portModeL2) with
          | true =>
            simp only [hm, ↓reduceIte] at hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            cases hS1Cfg; exact rfl
          | false =>
            simp only [hm, Bool.false_eq_true, ↓reduceIte] at hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            cases hS1Cfg; exact rfl)
      have hS1TgtEx : ∃ s1Tgt,
          (m1V = portModeL2 → s1Tgt = none) ∧
          (m1V ≠ portModeL2 → ∃ slot tgt off, s1Tgt = some (slot, tgt, off) ∧
            resolveBarTarget info slot = .ok tgt ∧
            src1.port.base = off ∧
            match tgt with
            | .surface s => src1.target = .inputSurf s.sect.addr s.span.toNat
            | .scratch sc => src1.target = .scratch sc.size.toNat
            | _ => False) ∧
          jpS1Tgt s1Tgt = Except.ok fp := by
        cases hL2 : (m1V == portModeL2) with
        | true =>
          simp -zeta only [hL2, ↓reduceIte] at hVerBc2
          obtain ⟨⟨⟩, _, hVerBc2⟩ := ex_bind_mf hVerBc2
          obtain ⟨_, hP, hVerBc2⟩ := ex_bind_mf hVerBc2; cases hP
          have hEq := beq_iff_eq.mp hL2
          exact ⟨none, fun _ => rfl, fun hne => absurd hEq hne, hVerBc2⟩
        | false =>
          simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVerBc2
          obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVerBc2⟩ := ex_bind_mf hVerBc2
          obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
          have hNe := beq_eq_false_iff_ne.mp hL2
          obtain ⟨_, _, _, wLo', wHi', slot', tgt', hfLo', hfHi',
            hSLo', hSHi', hResT', hB1, hTgtMatch⟩ := hS1DmaEx hNe
          rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
          rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
          cases tgt with
          | surface s =>
            dsimp -zeta only at hVerBc2
            have ⟨_, hVerBc2⟩ := ex_throw_ite hVerBc2
            have ⟨_, hVerBc2⟩ := ex_throw_ite hVerBc2
            have ⟨_, hVerBc2⟩ := ex_throw_ite hVerBc2
            obtain ⟨_, hP, hVerBc2⟩ := ex_bind_mf hVerBc2; cases hP
            exact ⟨some (slot, .surface s, off), fun heq => absurd heq hNe,
              fun _ => ⟨slot, .surface s, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩,
              hVerBc2⟩
          | scratch sc =>
            dsimp -zeta only at hVerBc2
            have ⟨_, hVerBc2⟩ := ex_throw_ite hVerBc2
            have ⟨_, hVerBc2⟩ := ex_throw_ite hVerBc2
            obtain ⟨_, hP, hVerBc2⟩ := ex_bind_mf hVerBc2; cases hP
            exact ⟨some (slot, .scratch sc, off), fun heq => absurd heq hNe,
              fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩,
              hVerBc2⟩
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer2⟩ := hS1TgtEx
      dsimp -zeta only [jpS1Tgt] at hVer2
      -- Resolve `src2DmaTarget?`
      extract_lets -underBinder +onlyGivenNames jpS2Tgt at hVer2
      obtain ⟨hS2IsL2, hVer2⟩ := ex_ite_infer_cond hVer2 (b := (m2V == portModeL2)) (by
        obtain ⟨m2, hm2, hS2Cfg⟩ := ex_bind_mf hS2Cfg
        rw [hm2V] at hm2; cases hm2
        obtain ⟨_, _, hS2Cfg⟩ := ex_bind_mf hS2Cfg
        obtain ⟨_, _, hS2Cfg⟩ := ex_bind_mf hS2Cfg
        obtain ⟨_, _, hS2Cfg⟩ := ex_bind_mf hS2Cfg
        obtain ⟨_, _, hS2Cfg⟩ := ex_bind_mf hS2Cfg
        obtain ⟨_, _, hS2Cfg⟩ := ex_bind_mf hS2Cfg
        obtain ⟨_, _, hS2Cfg⟩ := ex_bind_mf hS2Cfg
        obtain ⟨_, _, hS2Cfg⟩ := ex_bind_mf hS2Cfg
        obtain ⟨_, _, hS2Cfg⟩ := ex_bind_mf hS2Cfg
        have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
        have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
        cases hFirst : (task.taskIndex == 0) with
        | true =>
          simp only [hFirst, ↓reduceIte] at hS2Cfg
          have ⟨hNotL2, hS2Cfg⟩ := ex_throw_ite hS2Cfg
          have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
          cases hS2Cfg; exact hNotL2.symm
        | false =>
          simp only [hFirst, Bool.false_eq_true, ↓reduceIte] at hS2Cfg
          have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
          cases hm : (m2V == portModeL2) with
          | true =>
            simp only [hm, ↓reduceIte] at hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            cases hS2Cfg; exact rfl
          | false =>
            simp only [hm, Bool.false_eq_true, ↓reduceIte] at hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            have ⟨_, hS2Cfg⟩ := ex_throw_ite hS2Cfg
            cases hS2Cfg; exact rfl)
      have hS2TgtEx : ∃ s2Tgt,
          (m2V = portModeL2 → s2Tgt = none) ∧
          (m2V ≠ portModeL2 → ∃ slot tgt off, s2Tgt = some (slot, tgt, off) ∧
            resolveBarTarget info slot = .ok tgt ∧
            src2.port.base = off ∧
            match tgt with
            | .surface s => src2.target = .inputSurf s.sect.addr s.span.toNat
            | .scratch sc => src2.target = .scratch sc.size.toNat
            | _ => False) ∧
          jpS2Tgt s2Tgt = Except.ok fp := by
        cases hL2 : (m2V == portModeL2) with
        | true =>
          simp -zeta only [hL2, ↓reduceIte] at hVer2
          obtain ⟨⟨⟩, _, hVer2⟩ := ex_bind_mf hVer2
          obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
          have hEq := beq_iff_eq.mp hL2
          exact ⟨none, fun _ => rfl, fun hne => absurd hEq hne, hVer2⟩
        | false =>
          simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer2
          obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer2⟩ := ex_bind_mf hVer2
          obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
          have hNe := beq_eq_false_iff_ne.mp hL2
          obtain ⟨_, _, _, wLo', wHi', slot', tgt', hfLo', hfHi',
            hSLo', hSHi', hResT', hB2, hTgtMatch⟩ := hS2DmaEx hNe
          rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
          rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
          cases tgt with
          | surface s =>
            dsimp -zeta only at hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
            exact ⟨some (slot, .surface s, off), fun heq => absurd heq hNe,
              fun _ => ⟨slot, .surface s, off, rfl, hResT, hB2.trans hOff.symm, hTgtMatch⟩,
              hVer2⟩
          | scratch sc =>
            dsimp -zeta only at hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
            exact ⟨some (slot, .scratch sc, off), fun heq => absurd heq hNe,
              fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB2.trans hOff.symm, hTgtMatch⟩,
              hVer2⟩
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨src2DmaTgt?, hS2TgtL2, hS2TgtDma, hVer3⟩ := hS2TgtEx
      dsimp -zeta only [jpS2Tgt] at hVer3
      -- Resolve `resDmaTarget?`
      extract_lets -underBinder +onlyGivenNames jpResTgt at hVer3
      have hResTgtEx : ∃ rTgt,
          (resIsL2 = true → rTgt = none) ∧
          (resIsL2 = false → ∃ slot tgt off, rTgt = some (slot, tgt, off) ∧
            resolveBarTarget info slot = .ok tgt ∧
            dst.port.base = off ∧
            match tgt with
            | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
            | .scratch sc => dst.target = .scratch sc.size.toNat
            | _ => False) ∧
          jpResTgt rTgt = Except.ok fp := by
        cases hRL2 : resIsL2 with
        | true =>
          simp -zeta only [hRL2, ↓reduceIte] at hVer3
          obtain ⟨⟨⟩, _, hVer3⟩ := ex_bind_mf hVer3
          obtain ⟨_, hP, hVer3⟩ := ex_bind_mf hVer3; cases hP
          exact ⟨none, fun _ => rfl, (fun hc => by cases hc), hVer3⟩
        | false =>
          simp -zeta only [hRL2, Bool.false_eq_true, ↓reduceIte] at hVer3
          obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer3⟩ := ex_bind_mf hVer3
          obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
          have hNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
          obtain ⟨_, _, _, wLo', wHi', slot', tgt', hfLo', hfHi',
            hSLo', hSHi', hResT', hBR, hTgtMatch⟩ := hResDmaEx hNe
          rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
          rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
          cases tgt with
          | surface s =>
            dsimp -zeta only at hVer3
            have ⟨_, hVer3⟩ := ex_throw_ite hVer3
            have ⟨_, hVer3⟩ := ex_throw_ite hVer3
            have ⟨_, hVer3⟩ := ex_throw_ite hVer3
            dsimp -zeta only at hVer3
            extract_lets -underBinder +onlyGivenNames jpA1 at hVer3
            have hVer3a : jpA1 () = Except.ok fp := by
              split at hVer3
              · exact (ex_throw_ite hVer3).2
              · exact hVer3
            dsimp -zeta only [jpA1] at hVer3a
            extract_lets -underBinder +onlyGivenNames jpA2 at hVer3a
            have hVer3b : jpA2 () = Except.ok fp := by
              split at hVer3a
              · exact (ex_throw_ite hVer3a).2
              · exact hVer3a
            dsimp -zeta only [jpA2] at hVer3b
            obtain ⟨_, hP, hVer3b⟩ := ex_bind_mf hVer3b; cases hP
            exact ⟨some (slot, .surface s, off), (fun hc => by cases hc),
              fun _ => ⟨slot, .surface s, off, rfl, hResT, hBR.trans hOff.symm, hTgtMatch⟩,
              hVer3b⟩
          | scratch sc =>
            dsimp -zeta only at hVer3
            have ⟨_, hVer3⟩ := ex_throw_ite hVer3
            have ⟨_, hVer3⟩ := ex_throw_ite hVer3
            obtain ⟨_, hP, hVer3⟩ := ex_bind_mf hVer3; cases hP
            exact ⟨some (slot, .scratch sc, off), (fun hc => by cases hc),
              fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hBR.trans hOff.symm, hTgtMatch⟩,
              hVer3⟩
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨resDmaTgt?, hResTgtL2, hResTgtDma, hVer4⟩ := hResTgtEx
      dsimp -zeta only [jpResTgt] at hVer4
      -- Step 7: skip PE arithmetic block
      extract_lets -underBinder +onlyGivenNames peOpW peBiasW peScaleW peInScaleW jpS7 at hVer4
      simp -zeta only [hTwo, ↓reduceIte] at hVer4
      have hVer5 : jpS7 () = Except.ok fp := by
        cases hOp : peOpW with
        | some szw =>
          simp -zeta only [hOp] at hVer4
          have ⟨_, hVer4⟩ := ex_throw_ite hVer4
          exact (ex_throw_ite hVer4).2
        | none =>
          simp -zeta only [hOp] at hVer4
          simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer4
      dsimp -zeta only [jpS7] at hVer5
      -- Step 8: L2 accesses (`src1`, `src2`, `res`)
      extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer5
      obtain ⟨wSrc1Base, hS1BW, hVer5⟩ := ex_bind_mf hVer5
      obtain ⟨wSrc1Chs, hS1CW, hVer5⟩ := ex_bind_mf hVer5
      obtain ⟨wSrc1Row, hS1RW, hVer5⟩ := ex_bind_mf hVer5
      have hfS1B := myRequireDecodedWrite_ok hS1BW
      have hfS1C := myRequireDecodedWrite_ok hS1CW
      have hfS1R := myRequireDecodedWrite_ok hS1RW
      extract_lets -underBinder +onlyGivenNames s1L2B s1Chs s1Row jpL2_1 at hVer5
      have hVer5 := (ex_ite_infer_cond hVer5 hS1IsL2).2
      have hL2_1 : ∃ (l2_1 : Array VerifiedL2Access),
          (src1.target = .l2 →
            ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.lo ≤ src1.port.base ∧
              src1.port.base + src1.port.extent
                (if b1C == 1 then 1 else wCin.value.toNat)
                (if b1H == 1 then 1 else outHU.toNat)
                (if b1W == 1 then 1 else outWU.toNat) ≤ a.hi) ∧
          (∀ r, src1Stage? = some r →
            ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
          jpL2_1 () l2_1 = Except.ok fp := by
        cases hL2 : (m1V == portModeL2) with
        | true =>
          simp -zeta only [hL2, ↓reduceIte] at hVer5
          obtain ⟨⟨⟩, _, hVer5⟩ := ex_bind_mf hVer5
          have ⟨_, hVer5⟩ := ex_throw_ite hVer5
          have ⟨hRowEq, hVer5⟩ := ex_throw_ite hVer5
          have hModeL2 : m1V = portModeL2 := beq_iff_eq.mp hL2
          obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hS1L2Ex hModeL2
          rw [hfS1B] at hfB'; cases hfB'; rw [hfS1C] at hfC'; cases hfC'; rw [hfS1R] at hfR'; cases hfR'
          have hRowVal : wSrc1Row.value.toNat = (if b1C == 1 then 1 else wCin.value.toNat) * (2 * alignUp (if b1W == 1 then 1 else outWU.toNat) 8) :=
            bne_eq_false_iff_eq.mp hRowEq
          refine ⟨l2Accs0.push
            { lo := s1L2B
              hi := s1L2B + alignUp ((if b1H == 1 then 1 else outHU.toNat) * ((if b1C == 1 then 1 else wCin.value.toNat) * (2 * alignUp (if b1W == 1 then 1 else outWU.toNat) 8))) 64
              isWrite := false, role := .src1L2 }, ?_, ?_, hVer5⟩
          · intro _
            refine ⟨_, mem_toList_push_right _ _, trivial, by simp [s1L2B, hB], ?_⟩
            rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [s1L2B]
          · intro r hr
            have hNone := (decodeSrcStage_props hSS1).1 hTgtL2
            rw [hNone] at hr; cases hr
        | false =>
          simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer5
          obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
          obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
          have ⟨_, hVer5⟩ := ex_throw_ite_prop hVer5; dsimp -zeta only at hVer5
          have ⟨_, hVer5⟩ := ex_throw_ite hVer5
          have ⟨_, hVer5⟩ := ex_throw_ite hVer5
          have ⟨_, hVer5⟩ := ex_throw_ite hVer5
          have hModeNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
          have hTgtNe := (hS1DmaEx hModeNe).2.1
          refine ⟨l2Accs0.push
            { lo := s1L2B
              hi := s1L2B + (if (if b1H == 1 then 1 else outHU.toNat) > 1 then thU.toNat else 1) * s1Row
              isWrite := true, role := .src1Stage }, ?_, ?_, hVer5⟩
          · intro hEq; exact absurd hEq hTgtNe
          · intro r hr
            obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeSrcStage_some_extract (hSS1.trans (congrArg Except.ok hr))
            rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
            refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [s1L2B, hLo], ?_⟩
            rw [hHi]; simp [s1L2B, s1Row]
      obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer6⟩ := hL2_1
      dsimp -zeta only [jpL2_1] at hVer6
      -- src2 L2 access
      extract_lets -underBinder +onlyGivenNames jpL2_2 at hVer6
      obtain ⟨wSrc2Base, hS2BW, hVer6⟩ := ex_bind_mf hVer6
      obtain ⟨wSrc2Chs, hS2CW, hVer6⟩ := ex_bind_mf hVer6
      obtain ⟨wSrc2Row, hS2RW, hVer6⟩ := ex_bind_mf hVer6
      have hfS2B := myRequireDecodedWrite_ok hS2BW
      have hfS2C := myRequireDecodedWrite_ok hS2CW
      have hfS2R := myRequireDecodedWrite_ok hS2RW
      extract_lets -underBinder +onlyGivenNames s2L2B s2Chs s2Row at hVer6
      have hVer6 := (ex_ite_infer_cond hVer6 hS2IsL2).2
      have hL2_2 : ∃ (l2_2 : Array VerifiedL2Access),
          (∀ x ∈ l2_1.toList, x ∈ l2_2.toList) ∧
          (src2.target = .l2 →
            ∃ a ∈ l2_2.toList, l2OpTouches (.s2 t) a ∧ a.lo ≤ src2.port.base ∧
              src2.port.base + src2.port.extent
                (if b2C == 1 then 1 else wCin.value.toNat)
                (if b2H == 1 then 1 else outHU.toNat)
                (if b2W == 1 then 1 else outWU.toNat) ≤ a.hi) ∧
          (∀ r, src2Stage? = some r →
            ∃ a ∈ l2_2.toList, l2OpTouches (.s2 t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
          jpL2_2 () l2_2 = Except.ok fp := by
        cases hL2 : (m2V == portModeL2) with
        | true =>
          simp -zeta only [hL2, ↓reduceIte] at hVer6
          obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6
          have ⟨_, hVer6⟩ := ex_throw_ite hVer6
          have ⟨hRowEq, hVer6⟩ := ex_throw_ite hVer6
          have hModeL2 : m2V = portModeL2 := beq_iff_eq.mp hL2
          obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hS2L2Ex hModeL2
          rw [hfS2B] at hfB'; cases hfB'; rw [hfS2C] at hfC'; cases hfC'; rw [hfS2R] at hfR'; cases hfR'
          have hRowVal : wSrc2Row.value.toNat = (if b2C == 1 then 1 else wCin.value.toNat) * (2 * alignUp (if b2W == 1 then 1 else outWU.toNat) 8) :=
            bne_eq_false_iff_eq.mp hRowEq
          refine ⟨l2_1.push { lo := s2L2B,
                              hi := s2L2B + alignUp ((if b2H == 1 then 1 else outHU.toNat) * ((if b2C == 1 then 1 else wCin.value.toNat) * (2 * alignUp (if b2W == 1 then 1 else outWU.toNat) 8))) 64,
                              isWrite := false, role := .src2L2 },
            fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer6⟩
          · intro _
            refine ⟨_, mem_toList_push_right _ _, trivial, by simp [s2L2B, hB], ?_⟩
            rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [s2L2B]
          · intro r hr
            have hNone := (decodeSrcStage_props hSS2).1 hTgtL2
            rw [hNone] at hr; cases hr
        | false =>
          simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer6
          obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
          obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
          have ⟨_, hVer6⟩ := ex_throw_ite_prop hVer6; dsimp -zeta only at hVer6
          have ⟨_, hVer6⟩ := ex_throw_ite hVer6
          have ⟨_, hVer6⟩ := ex_throw_ite hVer6
          have ⟨_, hVer6⟩ := ex_throw_ite hVer6
          have hModeNe : m2V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
          have hTgtNe := (hS2DmaEx hModeNe).2.1
          refine ⟨l2_1.push { lo := s2L2B,
                              hi := s2L2B + (if (if b2H == 1 then 1 else outHU.toNat) > 1 then thU.toNat else 1) * s2Row,
                              isWrite := true, role := .src2Stage },
            fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer6⟩
          · intro hEq; exact absurd hEq hTgtNe
          · intro r hr
            obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeSrcStage_some_extract (hSS2.trans (congrArg Except.ok hr))
            rw [hfS2B] at hfB'; cases hfB'; rw [hfS2R] at hfR'; cases hfR'
            refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [s2L2B, hLo], ?_⟩
            rw [hHi]; simp [s2L2B, s2Row]
      obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer7⟩ := hL2_2
      dsimp -zeta only [jpL2_2] at hVer7
      -- res L2 access
      obtain ⟨wResBase, hResBW, hVer7⟩ := ex_bind_mf hVer7
      have hfResB := myRequireDecodedWrite_ok hResBW
      extract_lets -underBinder +onlyGivenNames resL2B jpL2_3 at hVer7
      have hL2_3 : ∃ (l2_3 : Array VerifiedL2Access),
          (∀ x ∈ l2_2.toList, x ∈ l2_3.toList) ∧
          (dst.target = .l2 →
            ∃ a ∈ l2_3.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
              dst.port.base + dst.port.extent wCin.value.toNat outHU.toNat outWU.toNat ≤ a.hi) ∧
          (∀ r, dstStage? = some r →
            ∃ a ∈ l2_3.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
          jpL2_3 () l2_3 = Except.ok fp := by
        cases hL2 : resIsL2 with
        | true =>
          simp -zeta only [hL2, ↓reduceIte] at hVer7
          obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer7
          obtain ⟨wResChs, hRCW, hVer7⟩ := ex_bind_mf hVer7
          obtain ⟨wResRow, hRRW, hVer7⟩ := ex_bind_mf hVer7
          have hfRC := myRequireDecodedWrite_ok hRCW
          have hfRR := myRequireDecodedWrite_ok hRRW
          have ⟨_, hVer7⟩ := ex_throw_ite hVer7
          have ⟨hRowEq, hVer7⟩ := ex_throw_ite hVer7
          have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hL2)
          obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hResL2Ex hModeL2
          rw [hfResB] at hfB'; cases hfB'; rw [hfRC] at hfC'; cases hfC'; rw [hfRR] at hfR'; cases hfR'
          have hRowVal : wResRow.value.toNat = wCin.value.toNat * (2 * alignUp outWU.toNat 8) :=
            bne_eq_false_iff_eq.mp hRowEq
          refine ⟨l2_2.push { lo := resL2B,
                              hi := resL2B + alignUp (outHU.toNat * (wCin.value.toNat * (2 * alignUp outWU.toNat 8))) 64,
                              isWrite := true, role := .resL2 },
            fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer7⟩
          · intro _
            refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hB], ?_⟩
            rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [resL2B]
          · intro r hr
            have hNone := (decodeResStage_props hDS).1 hTgtL2
            rw [hNone] at hr; cases hr
        | false =>
          simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer7
          have ⟨_, hVer7⟩ := ex_throw_ite hVer7
          have ⟨_, hVer7⟩ := ex_throw_ite hVer7
          have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2)
          have hTgtNe := (hResDmaEx hModeNe).2.1
          cases hDir : direct with
          | true =>
            simp -zeta only [hDir, ↓reduceIte] at hVer7
            obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer7
            have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
            let expDrow := 2 * min (alignUp outWU.toNat 8) (max ((1 : Nat) <<< kU.toNat) 32)
            refine ⟨l2_2.push { lo := resL2B,
                                hi := resL2B + alignUp (max 2048 (min (wCin.value.toNat * expDrow * thU.toNat) (4 * expDrow * thU.toNat))) 64,
                                isWrite := true, role := .resStage },
              fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer7⟩
            · intro hEq; exact absurd hEq hTgtNe
            · intro r hr
              obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
                decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
              rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
              rw [hfResB] at hfB'; cases hfB'
              obtain ⟨wPT', kU', hfPT', hK', hHi⟩ := hD1 hDir1
              rw [hfPt] at hfPT'; cases hfPT'; rw [hKU] at hK'; cases hK'
              refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
              rw [hHi]; simp [resL2B, expDrow]
          | false =>
            simp -zeta only [hDir, Bool.false_eq_true, ↓reduceIte] at hVer7
            obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
            obtain ⟨wResRow, hRRW, hVer7⟩ := ex_bind_mf hVer7
            obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
            obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
            have hfRR := myRequireDecodedWrite_ok hRRW
            have ⟨_, hVer7⟩ := ex_throw_ite_prop hVer7; dsimp -zeta only at hVer7
            have ⟨_, hVer7⟩ := ex_throw_ite hVer7
            have ⟨_, hVer7⟩ := ex_throw_ite hVer7
            have ⟨_, hVer7⟩ := ex_throw_ite hVer7
            have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hDir)
            refine ⟨l2_2.push { lo := resL2B,
                                hi := resL2B + thU.toNat * wResRow.value.toNat,
                                isWrite := true, role := .resStage },
              fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer7⟩
            · intro hEq; exact absurd hEq hTgtNe
            · intro r hr
              obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩ :=
                decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
              rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
              rw [hfResB] at hfB'; cases hfB'
              obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
              rw [hfRR] at hfR'; cases hfR'
              refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
              rw [hHi]; simp [resL2B]
      obtain ⟨l2_3, hL2_23, hL2_3_res, hL2_3_stg, hVer8⟩ := hL2_3
      dsimp -zeta only [jpL2_3] at hVer8
      obtain ⟨⟨⟩, _, hVer8⟩ := ex_bind_mf hVer8 -- vCheckTaskL2Accesses
      -- Step 9: DRAM accesses (`src1Dma`, `src2Dma`, `resDma`)
      extract_lets -underBinder +onlyGivenNames jpD1 at hVer8
      have hDram1 : ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
          (src1.target ≠ .l2 →
            ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src1.target a.resource ∧
              a.isWrite = false ∧ a.lo ≤ src1.port.base ∧
              src1.port.base + src1.port.extent
                (if b1C == 1 then 1 else wCin.value.toNat)
                (if b1H == 1 then 1 else outHU.toNat)
                (if b1W == 1 then 1 else outWU.toNat) ≤ a.hi) ∧
          jpD1 () d1 sy1 = Except.ok fp := by
        by_cases hMode : m1V = portModeL2
        · have hNone := hS1TgtL2 hMode; rw [hNone] at hVer8
          exact ⟨dramAccs0, sync0, fun hne => absurd (hS1L2Ex hMode).1 hne, hVer8⟩
        · obtain ⟨slot, tgt, off, hSome, hResT, hB1, hTgtMatch⟩ := hS1TgtDma hMode
          rw [hSome] at hVer8; dsimp -zeta only at hVer8
          obtain ⟨⟨_, _⟩, _, hVer8⟩ := ex_bind_mf hVer8
          obtain ⟨_, _, hVer8⟩ := ex_bind_mf hVer8
          have ⟨_, hVer8⟩ := ex_throw_ite hVer8
          obtain ⟨⟨ext, _⟩, hExt, hVer8⟩ := ex_bind_mf hVer8
          cases tgt with
          | surface s =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hS1DmaEx hMode).2.2.1 hsSrc1
              hc1p hh1p (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨dramAccs0.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := false, port := .src1Dma },
              _, ?_, hVer8⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
            · dsimp only; rw [hB1]; exact Nat.le_refl _
            · dsimp only; rw [hB1]; omega
          | scratch sc =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hS1DmaEx hMode).2.2.1 hsSrc1
              hc1p hh1p (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨dramAccs0.push { resource := .scratch, lo := off, hi := off + ext, isWrite := false, port := .src1Dma },
              _, ?_, hVer8⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
            · dsimp only; rw [hB1]; exact Nat.le_refl _
            · dsimp only; rw [hB1]; omega
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨d1, sy1, hD1Cov, hVer9⟩ := hDram1
      dsimp -zeta only [jpD1] at hVer9
      extract_lets -underBinder +onlyGivenNames jpD2 at hVer9
      have hDram2 : ∃ (d2 : Array VerifiedDramAccess) (sy2 : TaskSyncInfo),
          (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
          (src2.target ≠ .l2 →
            ∃ a ∈ d2.toList, (.s2 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src2.target a.resource ∧
              a.isWrite = false ∧ a.lo ≤ src2.port.base ∧
              src2.port.base + src2.port.extent
                (if b2C == 1 then 1 else wCin.value.toNat)
                (if b2H == 1 then 1 else outHU.toNat)
                (if b2W == 1 then 1 else outWU.toNat) ≤ a.hi) ∧
          jpD2 () d2 sy2 = Except.ok fp := by
        by_cases hMode : m2V = portModeL2
        · have hNone := hS2TgtL2 hMode; rw [hNone] at hVer9
          exact ⟨d1, sy1, fun _ hx => hx, fun hne => absurd (hS2L2Ex hMode).1 hne, hVer9⟩
        · obtain ⟨slot, tgt, off, hSome, hResT, hB2, hTgtMatch⟩ := hS2TgtDma hMode
          rw [hSome] at hVer9; dsimp -zeta only at hVer9
          obtain ⟨⟨_, _⟩, _, hVer9⟩ := ex_bind_mf hVer9
          obtain ⟨_, _, hVer9⟩ := ex_bind_mf hVer9
          have ⟨_, hVer9⟩ := ex_throw_ite hVer9
          obtain ⟨⟨ext, _⟩, hExt, hVer9⟩ := ex_bind_mf hVer9
          cases tgt with
          | surface s =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hS2DmaEx hMode).2.2.1 hsSrc2
              hc2p hh2p (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨d1.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := false, port := .src2Dma },
              _, fun _ hx => mem_toList_push_left hx, ?_, hVer9⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
            · dsimp only; rw [hB2]; exact Nat.le_refl _
            · dsimp only; rw [hB2]; omega
          | scratch sc =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hS2DmaEx hMode).2.2.1 hsSrc2
              hc2p hh2p (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨d1.push { resource := .scratch, lo := off, hi := off + ext, isWrite := false, port := .src2Dma },
              _, fun _ hx => mem_toList_push_left hx, ?_, hVer9⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
            · dsimp only; rw [hB2]; exact Nat.le_refl _
            · dsimp only; rw [hB2]; omega
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨d2, sy2, hD12, hD2Cov, hVer10⟩ := hDram2
      dsimp -zeta only [jpD2] at hVer10
      extract_lets -underBinder +onlyGivenNames jpD3 at hVer10
      have hDram3 : ∃ (d3 : Array VerifiedDramAccess),
          (∀ x ∈ d2.toList, x ∈ d3.toList) ∧
          (dst.target ≠ .l2 →
            ∃ a ∈ d3.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
              a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
              dst.port.base + dst.port.extent wCin.value.toNat outHU.toNat outWU.toNat ≤ a.hi) ∧
          jpD3 () d3 = Except.ok fp := by
        cases hRL2 : resIsL2 with
        | true =>
          have hNone := hResTgtL2 hRL2; rw [hNone] at hVer10
          have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hRL2)
          exact ⟨d2, fun _ hx => hx, fun hne => absurd (hResL2Ex hModeL2).1 hne, hVer10⟩
        | false =>
          obtain ⟨slot, tgt, off, hSome, hResT, hBR, hTgtMatch⟩ := hResTgtDma hRL2
          rw [hSome] at hVer10; dsimp -zeta only at hVer10
          obtain ⟨czTgt, _, hVer10⟩ := ex_bind_mf hVer10
          extract_lets -underBinder +onlyGivenNames jpCz at hVer10
          have hVer10cz : jpCz () = Except.ok fp := by
            cases czTgt <;> first | exact hVer10 | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer10
          dsimp -zeta only [jpCz] at hVer10cz
          obtain ⟨_, _, hVer10⟩ := ex_bind_mf hVer10cz
          have ⟨_, hVer10⟩ := ex_throw_ite hVer10
          obtain ⟨_, _, hVer10⟩ := ex_bind_mf hVer10
          have ⟨_, hVer10⟩ := ex_throw_ite hVer10
          obtain ⟨_, _, hVer10⟩ := ex_bind_mf hVer10
          have ⟨_, hVer10⟩ := ex_throw_ite hVer10
          obtain ⟨_, _, hVer10⟩ := ex_bind_mf hVer10
          have ⟨_, hVer10⟩ := ex_throw_ite hVer10
          obtain ⟨_, _, hVer10⟩ := ex_bind_mf hVer10
          have ⟨_, hVer10⟩ := ex_throw_ite hVer10
          obtain ⟨⟨ext, cov⟩, hExt, hVer10⟩ := ex_bind_mf hVer10
          cases tgt with
          | surface s =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hResDmaEx (beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2))).2.2.1 hsDst
              hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨d2.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov },
              fun _ hx => mem_toList_push_left hx, ?_, hVer10⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
            · dsimp only; rw [hBR]; exact Nat.le_refl _
            · dsimp only; rw [hBR]; omega
          | scratch sc =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hResDmaEx (beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2))).2.2.1 hsDst
              hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨d2.push { resource := .scratch, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov },
              fun _ hx => mem_toList_push_left hx, ?_, hVer10⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
            · dsimp only; rw [hBR]; exact Nat.le_refl _
            · dsimp only; rw [hBR]; omega
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨d3, hD23, hD3Cov, hVer11⟩ := hDram3
      dsimp -zeta only [jpD3] at hVer11
      -- Step 10: kernel stage, output stage, allowlist, pure fp
      obtain ⟨⟨⟩, _, hVer11⟩ := ex_bind_mf hVer11
      obtain ⟨⟨⟩, _, hVer11⟩ := ex_bind_mf hVer11
      -- Skip allowedPeRegs construction (let mut allowedPeRegs + ifs + vCheckAllowedRegs + pure)
      have hFpEq : fp.l2Accesses = l2_3 ∧ fp.dramAccesses = d3 := by
        extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer11
        have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by
          split at hVer11 <;> exact ⟨_, hVer11⟩
        obtain ⟨a1, hVer11⟩ := hAl1; dsimp -zeta only [jpAl1] at hVer11
        extract_lets -underBinder +onlyGivenNames jpAl2 at hVer11
        have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by
          split at hVer11
          · exact ⟨_, hVer11⟩
          · split at hVer11 <;> exact ⟨_, hVer11⟩
        obtain ⟨a2, hVer11⟩ := hAl2; dsimp -zeta only [jpAl2] at hVer11
        extract_lets -underBinder +onlyGivenNames jpAl3 at hVer11
        have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by
          split at hVer11 <;> exact ⟨_, hVer11⟩
        obtain ⟨a3, hVer11⟩ := hAl3; dsimp -zeta only [jpAl3] at hVer11
        extract_lets -underBinder +onlyGivenNames jpAl4 at hVer11
        have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by
          simp -zeta only [hTwo, ↓reduceIte] at hVer11
          split at hVer11 <;> exact ⟨_, hVer11⟩
        obtain ⟨a4, hVer11⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer11
        obtain ⟨⟨⟩, _, hPureFp⟩ := ex_bind_mf hVer11
        simp only [pure, Except.pure, Except.ok.injEq] at hPureFp
        subst hPureFp; exact ⟨rfl, rfl⟩
      rcases hFpEq with ⟨hFpL2, hFpD⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hEq; obtain ⟨a, ha, ht, hlo, hhi⟩ := hL2_1_res hEq
        exact ⟨a, hFpL2 ▸ hL2_23 _ (hL2_12 _ ha), ht, Or.inl rfl, hlo, hhi⟩
      · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD1Cov hNe
        exact ⟨a, hFpD ▸ hD23 _ (hD12 _ ha), hop, hres, hw, hlo, hhi⟩
      · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_1_stg r hr
        exact ⟨a, hFpL2 ▸ hL2_23 _ (hL2_12 _ ha), ht, Or.inr hw, hlo, hhi⟩
      · intro hEq; obtain ⟨a, ha, ht, hlo, hhi⟩ := hL2_2_res hEq
        exact ⟨a, hFpL2 ▸ hL2_23 _ ha, ht, Or.inl rfl, hlo, hhi⟩
      · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD2Cov hNe
        exact ⟨a, hFpD ▸ hD23 _ ha, hop, hres, hw, hlo, hhi⟩
      · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_2_stg r hr
        exact ⟨a, hFpL2 ▸ hL2_23 _ ha, ht, Or.inr hw, hlo, hhi⟩
      · intro hEq; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_3_res hEq
        exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩
      · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD3Cov hNe
        exact ⟨a, hFpD ▸ ha, hop, hres, hw, hlo, hhi⟩
      · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_3_stg r hr
        exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩
  | false =>
    simp only [hTwo, Bool.false_eq_true, ↓reduceIte] at hPe
    -- Peel `src2Cfg?` (twoSource = false → none)
    extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer1
    simp -zeta only [hTwo, Bool.false_eq_true, ↓reduceIte] at hVer1
    have hVer1' : jpS2Cfg none = Except.ok fp := by
      cases hFirst : (task.taskIndex == 0) with
      | true =>
        simp -zeta only [hFirst, ↓reduceIte] at hVer1
        obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
        exact hVer1
      | false =>
        simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVer1
        obtain ⟨⟨⟩, _, hVer1⟩ := ex_bind_mf hVer1
        obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
        exact hVer1
    dsimp -zeta only [jpS2Cfg] at hVer1'
    -- Peel `resCfg`
    obtain ⟨wResCfg, hResCfgW, hVer1'⟩ := ex_bind_mf hVer1'
    have hfResCfg := myRequireDecodedWrite_ok hResCfgW
    obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer1'⟩ := ex_bind_mf hVer1'
    obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
    -- Extract `decodeOneSrcOp` from `hPe`
    have hOneSrc : ∃ known f, decodeOneSrcOp info task.writes known false f = .ok op := by
      split at hPe
      · simp [unsupported] at hPe
      · cases hpo : task.writes.find? (fun w => w.byteAddr == regPeOp) with
        | none =>
          simp only [hpo] at hPe
          obtain ⟨inS, _, hPe⟩ := ex_bind_mf hPe
          obtain ⟨bi, _, hPe⟩ := ex_bind_mf hPe
          obtain ⟨sc, _, hPe⟩ := ex_bind_mf hPe
          have ⟨_, hPe⟩ := ex_ite_err hPe
          exact ⟨chainRegs, peF16Chain inS bi sc, hPe⟩
        | some w =>
          simp only [hpo] at hPe
          split at hPe
          · exact ⟨knownRegs, peF16Unary .abs, hPe⟩
          · split at hPe
            · exact ⟨knownRegs, peF16Unary .square, hPe⟩
            · simp [unsupported] at hPe
    obtain ⟨known, fFn, hOne⟩ := hOneSrc
    obtain ⟨_, c, h, w, th, src, dst, srcStage?, dstStage?, hDims, hTh, hSrc, hDst, hSS, hDS, rfl⟩ :=
      decodeOneSrcOp_extract hOne
    · have ⟨hc0, hh0, hw0⟩ := decodeDims_pos hDims
      have ⟨hsSrc, _⟩ := decodeSrcMemPort_props hSrc
      have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
      obtain ⟨wW', winU', wH', hinU', wC', hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, _⟩ :=
        decodeDims_extract hDims
      rw [hfWin] at hfW'; cases hfW'; rw [hOutW] at hWin'; cases hWin'
      rw [hfHin] at hfH'; cases hfH'; rw [hOutH] at hHin'; cases hHin'
      rw [hfCin] at hfC'; cases hfC'
      obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
      rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
      obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
      rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
      obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
      rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
      -- Step 5 (1-source broadcast skip)
      extract_lets -underBinder +onlyGivenNames jpBcast at hVer1'
      simp -zeta only [hTwo, Bool.false_eq_true, ↓reduceIte] at hVer1'
      extract_lets -underBinder +onlyGivenNames jpBcOpt at hVer1'
      have hVerBc : jpBcOpt () = Except.ok fp := by
        split at hVer1'
        · exact (ex_throw_ite hVer1').2
        · exact hVer1'
      clear hVer1'; dsimp -zeta only [jpBcOpt] at hVerBc; clear jpBcOpt
      obtain ⟨⟨⟩, _, hVerBc⟩ := ex_bind_mf hVerBc
      obtain ⟨_, hEqBc, hVerBc⟩ := ex_bind_mf hVerBc; cases hEqBc
      dsimp -zeta only [jpBcast] at hVerBc
      -- Step 6: resolve `src1DmaTarget?`, `src2DmaTarget?` (none), `resDmaTarget?`
      extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 jpS1Tgt at hVerBc
      obtain ⟨hS1IsL2, hVerBc⟩ := ex_ite_infer_cond hVerBc (b := (m1V == portModeL2)) (by
        obtain ⟨m1, hm1, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        rw [hm1V] at hm1; cases hm1
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        obtain ⟨_, _, hS1Cfg⟩ := ex_bind_mf hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
        cases hFirst : (task.taskIndex == 0) with
        | true =>
          simp only [hFirst, ↓reduceIte] at hS1Cfg
          have ⟨hNotL2, hS1Cfg⟩ := ex_throw_ite hS1Cfg
          have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
          cases hS1Cfg; exact hNotL2.symm
        | false =>
          simp only [hFirst, Bool.false_eq_true, ↓reduceIte] at hS1Cfg
          have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
          cases hm : (m1V == portModeL2) with
          | true =>
            simp only [hm, ↓reduceIte] at hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            cases hS1Cfg; exact rfl
          | false =>
            simp only [hm, Bool.false_eq_true, ↓reduceIte] at hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            have ⟨_, hS1Cfg⟩ := ex_throw_ite hS1Cfg
            cases hS1Cfg; exact rfl)
      have hS1TgtEx : ∃ s1Tgt,
          (m1V = portModeL2 → s1Tgt = none) ∧
          (m1V ≠ portModeL2 → ∃ slot tgt off, s1Tgt = some (slot, tgt, off) ∧
            resolveBarTarget info slot = .ok tgt ∧
            src.port.base = off ∧
            match tgt with
            | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
            | .scratch sc => src.target = .scratch sc.size.toNat
            | _ => False) ∧
          jpS1Tgt s1Tgt = Except.ok fp := by
        cases hL2 : (m1V == portModeL2) with
        | true =>
          simp -zeta only [hL2, ↓reduceIte] at hVerBc
          obtain ⟨⟨⟩, _, hVerBc⟩ := ex_bind_mf hVerBc
          obtain ⟨_, hP, hVerBc⟩ := ex_bind_mf hVerBc; cases hP
          have hEq := beq_iff_eq.mp hL2
          exact ⟨none, fun _ => rfl, fun hne => absurd hEq hne, hVerBc⟩
        | false =>
          simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVerBc
          obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVerBc⟩ := ex_bind_mf hVerBc
          obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
          have hNe := beq_eq_false_iff_ne.mp hL2
          obtain ⟨_, _, _, wLo', wHi', slot', tgt', hfLo', hfHi',
            hSLo', hSHi', hResT', hB1, hTgtMatch⟩ := hS1DmaEx hNe
          rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
          rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
          cases tgt with
          | surface s =>
            dsimp -zeta only at hVerBc
            have ⟨_, hVerBc⟩ := ex_throw_ite hVerBc
            have ⟨_, hVerBc⟩ := ex_throw_ite hVerBc
            have ⟨_, hVerBc⟩ := ex_throw_ite hVerBc
            obtain ⟨_, hP, hVerBc⟩ := ex_bind_mf hVerBc; cases hP
            exact ⟨some (slot, .surface s, off), fun heq => absurd heq hNe,
              fun _ => ⟨slot, .surface s, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩,
              hVerBc⟩
          | scratch sc =>
            dsimp -zeta only at hVerBc
            have ⟨_, hVerBc⟩ := ex_throw_ite hVerBc
            have ⟨_, hVerBc⟩ := ex_throw_ite hVerBc
            obtain ⟨_, hP, hVerBc⟩ := ex_bind_mf hVerBc; cases hP
            exact ⟨some (slot, .scratch sc, off), fun heq => absurd heq hNe,
              fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩,
              hVerBc⟩
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer2⟩ := hS1TgtEx
      dsimp -zeta only [jpS1Tgt] at hVer2
      -- `src2DmaTarget?` is `none` (match none, none)
      extract_lets -underBinder +onlyGivenNames jpS2Tgt at hVer2
      obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
      dsimp -zeta only [jpS2Tgt] at hVer2
      -- `resDmaTarget?`
      extract_lets -underBinder +onlyGivenNames jpResTgt at hVer2
      have hResTgtEx : ∃ rTgt,
          (resIsL2 = true → rTgt = none) ∧
          (resIsL2 = false → ∃ slot tgt off, rTgt = some (slot, tgt, off) ∧
            resolveBarTarget info slot = .ok tgt ∧
            dst.port.base = off ∧
            match tgt with
            | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
            | .scratch sc => dst.target = .scratch sc.size.toNat
            | _ => False) ∧
          jpResTgt rTgt = Except.ok fp := by
        cases hRL2 : resIsL2 with
        | true =>
          simp -zeta only [hRL2, ↓reduceIte] at hVer2
          obtain ⟨⟨⟩, _, hVer2⟩ := ex_bind_mf hVer2
          obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
          exact ⟨none, fun _ => rfl, (fun hc => by cases hc), hVer2⟩
        | false =>
          simp -zeta only [hRL2, Bool.false_eq_true, ↓reduceIte] at hVer2
          obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer2⟩ := ex_bind_mf hVer2
          obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
          have hNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
          obtain ⟨_, _, _, wLo', wHi', slot', tgt', hfLo', hfHi',
            hSLo', hSHi', hResT', hBR, hTgtMatch⟩ := hResDmaEx hNe
          rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
          rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
          cases tgt with
          | surface s =>
            dsimp -zeta only at hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            dsimp -zeta only at hVer2
            extract_lets -underBinder +onlyGivenNames jpA1 at hVer2
            have hVer2a : jpA1 () = Except.ok fp := by
              split at hVer2
              · exact (ex_throw_ite hVer2).2
              · exact hVer2
            dsimp -zeta only [jpA1] at hVer2a
            extract_lets -underBinder +onlyGivenNames jpA2 at hVer2a
            dsimp -zeta only [jpA2] at hVer2a
            obtain ⟨_, hP, hVer2a⟩ := ex_bind_mf hVer2a; cases hP
            exact ⟨some (slot, .surface s, off), (fun hc => by cases hc),
              fun _ => ⟨slot, .surface s, off, rfl, hResT, hBR.trans hOff.symm, hTgtMatch⟩,
              hVer2a⟩
          | scratch sc =>
            dsimp -zeta only at hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            have ⟨_, hVer2⟩ := ex_throw_ite hVer2
            obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
            exact ⟨some (slot, .scratch sc, off), (fun hc => by cases hc),
              fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hBR.trans hOff.symm, hTgtMatch⟩,
              hVer2⟩
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨resDmaTgt?, hResTgtL2, hResTgtDma, hVer3⟩ := hResTgtEx
      dsimp -zeta only [jpResTgt] at hVer3
      -- Step 7: skip PE arithmetic block
      extract_lets -underBinder +onlyGivenNames peOpW peBiasW peScaleW peInScaleW jpS7 at hVer3
      simp -zeta only [hTwo, Bool.false_eq_true, ↓reduceIte] at hVer3
      have hVer4 : jpS7 () = Except.ok fp := by
        cases hOp : peOpW with
        | some szw =>
          simp -zeta only [hOp] at hVer3
          have ⟨_, hVer3⟩ := ex_throw_ite hVer3
          exact (ex_throw_ite hVer3).2
        | none =>
          simp -zeta only [hOp] at hVer3
          exact (ex_throw_ite hVer3).2
      dsimp -zeta only [jpS7] at hVer4
      -- Step 8: L2 accesses (`src1`, `res`)
      extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer4
      obtain ⟨wSrc1Base, hS1BW, hVer4⟩ := ex_bind_mf hVer4
      obtain ⟨wSrc1Chs, hS1CW, hVer4⟩ := ex_bind_mf hVer4
      obtain ⟨wSrc1Row, hS1RW, hVer4⟩ := ex_bind_mf hVer4
      have hfS1B := myRequireDecodedWrite_ok hS1BW
      have hfS1C := myRequireDecodedWrite_ok hS1CW
      have hfS1R := myRequireDecodedWrite_ok hS1RW
      extract_lets -underBinder +onlyGivenNames s1L2B s1Chs s1Row jpL2_1 at hVer4
      have hVer4 := (ex_ite_infer_cond hVer4 hS1IsL2).2
      have hL2_1 : ∃ (l2_1 : Array VerifiedL2Access),
          (src.target = .l2 →
            ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.lo ≤ src.port.base ∧
              src.port.base + src.port.extent wCin.value.toNat outHU.toNat outWU.toNat ≤ a.hi) ∧
          (∀ r, srcStage? = some r →
            ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
          jpL2_1 () l2_1 = Except.ok fp := by
        cases hL2 : (m1V == portModeL2) with
        | true =>
          simp -zeta only [hL2, ↓reduceIte] at hVer4
          obtain ⟨⟨⟩, _, hVer4⟩ := ex_bind_mf hVer4
          have ⟨_, hVer4⟩ := ex_throw_ite hVer4
          have ⟨hRowEq, hVer4⟩ := ex_throw_ite hVer4
          have hModeL2 : m1V = portModeL2 := beq_iff_eq.mp hL2
          obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hS1L2Ex hModeL2
          rw [hfS1B] at hfB'; cases hfB'; rw [hfS1C] at hfC'; cases hfC'; rw [hfS1R] at hfR'; cases hfR'
          have hRowVal : wSrc1Row.value.toNat = wCin.value.toNat * (2 * alignUp outWU.toNat 8) :=
            bne_eq_false_iff_eq.mp hRowEq
          refine ⟨l2Accs0.push
            { lo := s1L2B
              hi := s1L2B + alignUp (outHU.toNat * (wCin.value.toNat * (2 * alignUp outWU.toNat 8))) 64
              isWrite := false, role := .src1L2 }, ?_, ?_, hVer4⟩
          · intro _
            refine ⟨_, mem_toList_push_right _ _, trivial, by simp [s1L2B, hB], ?_⟩
            rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [s1L2B]
          · intro r hr
            have hNone := (decodeSrcStage_props hSS).1 hTgtL2
            rw [hNone] at hr; cases hr
        | false =>
          simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer4
          obtain ⟨_, _, hVer4⟩ := ex_bind_mf hVer4
          obtain ⟨_, _, hVer4⟩ := ex_bind_mf hVer4
          have ⟨_, hVer4⟩ := ex_throw_ite_prop hVer4; dsimp -zeta only at hVer4
          have ⟨_, hVer4⟩ := ex_throw_ite hVer4
          have ⟨_, hVer4⟩ := ex_throw_ite hVer4
          have ⟨_, hVer4⟩ := ex_throw_ite hVer4
          have hModeNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
          have hTgtNe := (hS1DmaEx hModeNe).2.1
          refine ⟨l2Accs0.push
            { lo := s1L2B
              hi := s1L2B + (if outHU.toNat > 1 then thU.toNat else 1) * s1Row
              isWrite := true, role := .src1Stage }, ?_, ?_, hVer4⟩
          · intro hEq; exact absurd hEq hTgtNe
          · intro r hr
            obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
            rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
            refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [s1L2B, hLo], ?_⟩
            rw [hHi]; simp [s1L2B, s1Row]
      obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer5⟩ := hL2_1
      dsimp -zeta only [jpL2_1] at hVer5
      -- Skip src2 L2 (`none, none`)
      extract_lets -underBinder +onlyGivenNames jpL2_2 at hVer5
      dsimp -zeta only [jpL2_2] at hVer5
      -- res L2 access
      obtain ⟨wResBase, hResBW, hVer5⟩ := ex_bind_mf hVer5
      have hfResB := myRequireDecodedWrite_ok hResBW
      extract_lets -underBinder +onlyGivenNames resL2B jpL2_3 at hVer5
      have hL2_2 : ∃ (l2_2 : Array VerifiedL2Access),
          (∀ x ∈ l2_1.toList, x ∈ l2_2.toList) ∧
          (dst.target = .l2 →
            ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
              dst.port.base + dst.port.extent wCin.value.toNat outHU.toNat outWU.toNat ≤ a.hi) ∧
          (∀ r, dstStage? = some r →
            ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
          jpL2_3 () l2_2 = Except.ok fp := by
        cases hL2 : resIsL2 with
        | true =>
          simp -zeta only [hL2, ↓reduceIte] at hVer5
          obtain ⟨⟨⟩, _, hVer5⟩ := ex_bind_mf hVer5
          obtain ⟨wResChs, hRCW, hVer5⟩ := ex_bind_mf hVer5
          obtain ⟨wResRow, hRRW, hVer5⟩ := ex_bind_mf hVer5
          have hfRC := myRequireDecodedWrite_ok hRCW
          have hfRR := myRequireDecodedWrite_ok hRRW
          have ⟨_, hVer5⟩ := ex_throw_ite hVer5
          have ⟨hRowEq, hVer5⟩ := ex_throw_ite hVer5
          have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hL2)
          obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hResL2Ex hModeL2
          rw [hfResB] at hfB'; cases hfB'; rw [hfRC] at hfC'; cases hfC'; rw [hfRR] at hfR'; cases hfR'
          have hRowVal : wResRow.value.toNat = wCin.value.toNat * (2 * alignUp outWU.toNat 8) :=
            bne_eq_false_iff_eq.mp hRowEq
          refine ⟨l2_1.push { lo := resL2B,
                              hi := resL2B + alignUp (outHU.toNat * (wCin.value.toNat * (2 * alignUp outWU.toNat 8))) 64,
                              isWrite := true, role := .resL2 },
            fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
          · intro _
            refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hB], ?_⟩
            rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [resL2B]
          · intro r hr
            have hNone := (decodeResStage_props hDS).1 hTgtL2
            rw [hNone] at hr; cases hr
        | false =>
          simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer5
          have ⟨_, hVer5⟩ := ex_throw_ite hVer5
          have ⟨_, hVer5⟩ := ex_throw_ite hVer5
          have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2)
          have hTgtNe := (hResDmaEx hModeNe).2.1
          cases hDir : direct with
          | true =>
            simp -zeta only [hDir, ↓reduceIte] at hVer5
            obtain ⟨⟨⟩, _, hVer5⟩ := ex_bind_mf hVer5
            have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
            let expDrow := 2 * min (alignUp outWU.toNat 8) (max ((1 : Nat) <<< kU.toNat) 32)
            refine ⟨l2_1.push { lo := resL2B,
                                hi := resL2B + alignUp (max 2048 (min (wCin.value.toNat * expDrow * thU.toNat) (4 * expDrow * thU.toNat))) 64,
                                isWrite := true, role := .resStage },
              fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
            · intro hEq; exact absurd hEq hTgtNe
            · intro r hr
              obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
                decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
              rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
              rw [hfResB] at hfB'; cases hfB'
              obtain ⟨wPT', kU', hfPT', hK', hHi⟩ := hD1 hDir1
              rw [hfPt] at hfPT'; cases hfPT'; rw [hKU] at hK'; cases hK'
              refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
              rw [hHi]; simp [resL2B, expDrow]
          | false =>
            simp -zeta only [hDir, Bool.false_eq_true, ↓reduceIte] at hVer5
            obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
            obtain ⟨wResRow, hRRW, hVer5⟩ := ex_bind_mf hVer5
            obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
            obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
            have hfRR := myRequireDecodedWrite_ok hRRW
            have ⟨_, hVer5⟩ := ex_throw_ite_prop hVer5; dsimp -zeta only at hVer5
            have ⟨_, hVer5⟩ := ex_throw_ite hVer5
            have ⟨_, hVer5⟩ := ex_throw_ite hVer5
            have ⟨_, hVer5⟩ := ex_throw_ite hVer5
            have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hDir)
            refine ⟨l2_1.push { lo := resL2B,
                                hi := resL2B + thU.toNat * wResRow.value.toNat,
                                isWrite := true, role := .resStage },
              fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
            · intro hEq; exact absurd hEq hTgtNe
            · intro r hr
              obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩ :=
                decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
              rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
              rw [hfResB] at hfB'; cases hfB'
              obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
              rw [hfRR] at hfR'; cases hfR'
              refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
              rw [hHi]; simp [resL2B]
      obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer6⟩ := hL2_2
      dsimp -zeta only [jpL2_3] at hVer6
      obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6 -- vCheckTaskL2Accesses
      -- Step 9: DRAM accesses (`src1Dma`, `resDma`)
      extract_lets -underBinder +onlyGivenNames jpD1 at hVer6
      have hDram1 : ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
          (src.target ≠ .l2 →
            ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
              a.isWrite = false ∧ a.lo ≤ src.port.base ∧ src.port.base + src.port.extent wCin.value.toNat outHU.toNat outWU.toNat ≤ a.hi) ∧
          jpD1 () d1 sy1 = Except.ok fp := by
        by_cases hMode : m1V = portModeL2
        · have hNone := hS1TgtL2 hMode; rw [hNone] at hVer6
          exact ⟨dramAccs0, sync0, fun hne => absurd (hS1L2Ex hMode).1 hne, hVer6⟩
        · obtain ⟨slot, tgt, off, hSome, hResT, hB1, hTgtMatch⟩ := hS1TgtDma hMode
          rw [hSome] at hVer6; dsimp -zeta only at hVer6
          obtain ⟨⟨_, _⟩, _, hVer6⟩ := ex_bind_mf hVer6
          obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
          have ⟨_, hVer6⟩ := ex_throw_ite hVer6
          obtain ⟨⟨ext, _⟩, hExt, hVer6⟩ := ex_bind_mf hVer6
          cases tgt with
          | surface s =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hS1DmaEx hMode).2.2.1 hsSrc
              hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨dramAccs0.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := false, port := .src1Dma },
              _, ?_, hVer6⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
            · dsimp only; rw [hB1]; exact Nat.le_refl _
            · dsimp only; rw [hB1]; omega
          | scratch sc =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hS1DmaEx hMode).2.2.1 hsSrc
              hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨dramAccs0.push { resource := .scratch, lo := off, hi := off + ext, isWrite := false, port := .src1Dma },
              _, ?_, hVer6⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
            · dsimp only; rw [hB1]; exact Nat.le_refl _
            · dsimp only; rw [hB1]; omega
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨d1, sy1, hD1Cov, hVer7⟩ := hDram1
      dsimp -zeta only [jpD1] at hVer7
      -- Skip src2Dma (`none, none`)
      extract_lets -underBinder +onlyGivenNames jpD2 at hVer7
      dsimp -zeta only [jpD2] at hVer7
      -- resDma
      extract_lets -underBinder +onlyGivenNames jpD3 at hVer7
      have hDram2 : ∃ (d2 : Array VerifiedDramAccess),
          (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
          (dst.target ≠ .l2 →
            ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
              a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
              dst.port.base + dst.port.extent wCin.value.toNat outHU.toNat outWU.toNat ≤ a.hi) ∧
          jpD3 () d2 = Except.ok fp := by
        cases hRL2 : resIsL2 with
        | true =>
          have hNone := hResTgtL2 hRL2; rw [hNone] at hVer7
          have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hRL2)
          exact ⟨d1, fun _ hx => hx, fun hne => absurd (hResL2Ex hModeL2).1 hne, hVer7⟩
        | false =>
          obtain ⟨slot, tgt, off, hSome, hResT, hBR, hTgtMatch⟩ := hResTgtDma hRL2
          rw [hSome] at hVer7; dsimp -zeta only at hVer7
          obtain ⟨czTgt, _, hVer7⟩ := ex_bind_mf hVer7
          extract_lets -underBinder +onlyGivenNames jpCz at hVer7
          have hVer7cz : jpCz () = Except.ok fp := by
            cases czTgt <;> first | exact hVer7 | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer7
          dsimp -zeta only [jpCz] at hVer7cz
          obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7cz
          have ⟨_, hVer7⟩ := ex_throw_ite hVer7
          obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
          have ⟨_, hVer7⟩ := ex_throw_ite hVer7
          obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
          have ⟨_, hVer7⟩ := ex_throw_ite hVer7
          obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
          have ⟨_, hVer7⟩ := ex_throw_ite hVer7
          obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
          have ⟨_, hVer7⟩ := ex_throw_ite hVer7
          obtain ⟨⟨ext, cov⟩, hExt, hVer7⟩ := ex_bind_mf hVer7
          cases tgt with
          | surface s =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hResDmaEx (beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2))).2.2.1 hsDst
              hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨d1.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov },
              fun _ hx => mem_toList_push_left hx, ?_, hVer7⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
            · dsimp only; rw [hBR]; exact Nat.le_refl _
            · dsimp only; rw [hBR]; omega
          | scratch sc =>
            have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hResDmaEx (beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2))).2.2.1 hsDst
              hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
            refine ⟨d1.push { resource := .scratch, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov },
              fun _ hx => mem_toList_push_left hx, ?_, hVer7⟩
            intro _
            refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
            · dsimp only; rw [hBR]; exact Nat.le_refl _
            · dsimp only; rw [hBR]; omega
          | kernel _ => exact False.elim hTgtMatch
          | configZero => exact False.elim hTgtMatch
      obtain ⟨d2, hD12, hD2Cov, hVer8⟩ := hDram2
      dsimp -zeta only [jpD3] at hVer8
      obtain ⟨⟨⟩, _, hVer8⟩ := ex_bind_mf hVer8
      obtain ⟨⟨⟩, _, hVer8⟩ := ex_bind_mf hVer8
      have hFpEq : fp.l2Accesses = l2_2 ∧ fp.dramAccesses = d2 := by
        extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer8
        have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by
          split at hVer8 <;> exact ⟨_, hVer8⟩
        obtain ⟨a1, hVer8⟩ := hAl1; dsimp -zeta only [jpAl1] at hVer8
        extract_lets -underBinder +onlyGivenNames jpAl2 at hVer8
        have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by
          split at hVer8
          · exact ⟨_, hVer8⟩
          · split at hVer8 <;> exact ⟨_, hVer8⟩
        obtain ⟨a2, hVer8⟩ := hAl2; dsimp -zeta only [jpAl2] at hVer8
        extract_lets -underBinder +onlyGivenNames jpAl3 at hVer8
        have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by
          split at hVer8 <;> exact ⟨_, hVer8⟩
        obtain ⟨a3, hVer8⟩ := hAl3; dsimp -zeta only [jpAl3] at hVer8
        extract_lets -underBinder +onlyGivenNames jpAl4 at hVer8
        have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by
          simp -zeta only [hTwo, Bool.false_eq_true, ↓reduceIte] at hVer8
          extract_lets -underBinder +onlyGivenNames jpAl4a at hVer8
          have hAl4a : ∃ a, jpAl4a () a = Except.ok fp := by
            split at hVer8 <;> exact ⟨_, hVer8⟩
          obtain ⟨_, hVer8⟩ := hAl4a; dsimp -zeta only [jpAl4a] at hVer8
          cases hOp : peOpW with
          | some _ => simp -zeta only [hOp] at hVer8; exact ⟨_, hVer8⟩
          | none => simp -zeta only [hOp] at hVer8; exact ⟨_, hVer8⟩
        obtain ⟨a4, hVer8⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer8
        obtain ⟨⟨⟩, _, hPureFp⟩ := ex_bind_mf hVer8
        simp only [pure, Except.pure, Except.ok.injEq] at hPureFp
        subst hPureFp; exact ⟨rfl, rfl⟩
      rcases hFpEq with ⟨hFpL2, hFpD⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro hEq; obtain ⟨a, ha, ht, hlo, hhi⟩ := hL2_1_res hEq
        exact ⟨a, hFpL2 ▸ hL2_12 _ ha, ht, Or.inl rfl, hlo, hhi⟩
      · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD1Cov hNe
        exact ⟨a, hFpD ▸ hD12 _ ha, hop, hres, hw, hlo, hhi⟩
      · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_1_stg r hr
        exact ⟨a, hFpL2 ▸ hL2_12 _ ha, ht, Or.inr hw, hlo, hhi⟩
      · intro hEq; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_2_res hEq
        exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩
      · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD2Cov hNe
        exact ⟨a, hFpD ▸ ha, hop, hres, hw, hlo, hhi⟩
      · intro r hr; obtain ⟨a, ha, ht, hw, hlo, hhi⟩ := hL2_2_stg r hr
        exact ⟨a, hFpL2 ▸ ha, ht, Or.inr hw, hlo, hhi⟩

end Vane.Proofs.V2
