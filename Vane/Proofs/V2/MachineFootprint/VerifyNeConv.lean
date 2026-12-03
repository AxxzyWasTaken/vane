import Vane.Proofs.V2.MachineFootprint.VerifyCommon

/-!
# NE Conv Op-Family Footprint Containment (`verifyConvTaskMulti_footprint`)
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
theorem verifyConvTaskMulti_footprint
    {n t totalTasks taskId : Nat} {hpNe hpPe : Bool} {hwx : ByteArray} {info : HwxInfo}
    {task : DecodedTask} {kBytes? : Option ByteArray} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyConvTaskMulti n hpNe hpPe info task kBytes? = .ok fp)
    (hConv : decodeNeConvOp hwx info totalTasks taskId task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨_, cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, th, neCom, fU0, neTile, ocgU0, fatU0,
    isDw, kern, src, dst, srcStage?, dstStage?, hDims, hCfg, hTh, hNeCom, hFU0, hNeTile, hOcgU0, hFatU0,
    hDwIff, hSrc, hDst, hSS, hDS, rfl⟩ := decodeNeConvOp_extract hConv
  have ⟨hcin0, hhin0, _, hcout0, hhout0, _⟩ := decodeNeConvDims_pos hDims
  have ⟨hsSrc, _⟩ := decodeSrcMemPort_props hSrc
  have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
  unfold verifyConvTaskMulti at hVer
  obtain ⟨⟨vTaskId, _, h7⟩, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoDuplicateWrites
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoUnmodelledDmaRegs
  obtain ⟨wWin, hWinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHin, hHinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCin, hCinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wWout, hWoutW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHout, hHoutW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCout, hCoutW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wConvCfg, hConvCfgW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTH, hThW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wNeCommon, hNCW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wNeTile, hNTW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTargetCfg, _, hVer⟩ := ex_bind_mf hVer
  have hfWin := myRequireDecodedWrite_ok hWinW
  have hfHin := myRequireDecodedWrite_ok hHinW
  have hfCin := myRequireDecodedWrite_ok hCinW
  have hfWout := myRequireDecodedWrite_ok hWoutW
  have hfHout := myRequireDecodedWrite_ok hHoutW
  have hfCout := myRequireDecodedWrite_ok hCoutW
  have hfCC := myRequireDecodedWrite_ok hConvCfgW
  have hfTh := myRequireDecodedWrite_ok hThW
  have hfNC := myRequireDecodedWrite_ok hNCW
  have hfNT := myRequireDecodedWrite_ok hNTW
  obtain ⟨winU, hWinU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨hinU, hHinU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨woutU, hWoutU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨houtU, hHoutU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨thU, hThU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨kwU, hKwU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨khU, hKhU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨sxU, hSxU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨syU, hSyU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨plU, hPlU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨ptU, hPtU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- hx
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- vy
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- targetCfg
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- kind
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- shPref
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- shMin
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- shMax
  obtain ⟨fU, hFU, hVer⟩ := ex_bind_mf hVer -- F
  obtain ⟨wideU, _, hVer⟩ := ex_bind_mf hVer -- wide3x3
  have ⟨_, hVer⟩ := ex_throw_ite hVer; dsimp -zeta only at hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer; dsimp -zeta only at hVer
  have ⟨_, hVer⟩ := ex_throw_ite_prop hVer; dsimp -zeta only at hVer
  have ⟨_, hVer⟩ := ex_throw_ite_prop hVer; dsimp -zeta only at hVer
  obtain ⟨ocgU, hOcgU, hVer⟩ := ex_bind_mf hVer -- ocg
  obtain ⟨fatU, hFatU, hVer⟩ := ex_bind_mf hVer -- fat
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- wu
  have ⟨_, hVer⟩ := ex_throw_ite_prop hVer; dsimp -zeta only at hVer
  have ⟨_, hVer⟩ := ex_throw_ite_prop hVer; dsimp -zeta only at hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer; dsimp -zeta only at hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer; dsimp -zeta only at hVer -- stripW
  have ⟨_, hVer⟩ := ex_throw_ite hVer; dsimp -zeta only at hVer -- dims pos
  obtain ⟨wSrc1Cfg, hS1CfgW, hVer⟩ := ex_bind_mf hVer
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW
  obtain ⟨src1Cfg, hS1Cfg, hVer⟩ := ex_bind_mf hVer
  obtain ⟨m1V, hm1V⟩ : ∃ m1, decodeFieldChecked (portCfgMultiLayout "src1Cfg") wSrc1Cfg.value "mode" = .ok m1 := by
    obtain ⟨m1, hm1, _⟩ := ex_bind_mf hS1Cfg; exact ⟨m1, hm1⟩
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer
  have hVer1 : jpS2Cfg () = Except.ok fp := by
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp -zeta only [hFirst, ↓reduceIte] at hVer
      obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer
      exact (ex_throw_ite hVer).2
    | false =>
      simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVer
      obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer
      exact hVer
  dsimp -zeta only [jpS2Cfg] at hVer1
  obtain ⟨wResCfg, hResCfgW, hVer1⟩ := ex_bind_mf hVer1
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW
  obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
  -- Match all decoded dims/cfg/th/neCommon/neTile/ports
  obtain ⟨wW', winU', wH', hinU', wC', wWo', woutU', wHo', houtU', wCo',
    hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, hfWo', hWout', rfl, hfHo', hHout', rfl, hfCo', rfl⟩ :=
    decodeNeConvDims_extract hDims
  obtain ⟨wCfg', kwU', khU', sxU', syU', plU', ptU',
    hfCfg', hKw', rfl, hKh', rfl, hSx', rfl, hSy', rfl, hPl', rfl, hPt', rfl⟩ :=
    decodeNeConvCfg_extract hCfg
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  obtain ⟨wNC', hfNC', rfl⟩ := reg_eq_find hNeCom
  obtain ⟨wNT', hfNT', rfl⟩ := reg_eq_find hNeTile
  rw [hfWin] at hfW'; cases hfW'; rw [hWinU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHinU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'
  rw [hfWout] at hfWo'; cases hfWo'; rw [hWoutU] at hWout'; cases hWout'
  rw [hfHout] at hfHo'; cases hfHo'; rw [hHoutU] at hHout'; cases hHout'
  rw [hfCout] at hfCo'; cases hfCo'
  rw [hfCC] at hfCfg'; cases hfCfg'
  rw [hKwU] at hKw'; cases hKw'; rw [hKhU] at hKh'; cases hKh'
  rw [hSxU] at hSx'; cases hSx'; rw [hSyU] at hSy'; cases hSy'
  rw [hPlU] at hPl'; cases hPl'; rw [hPtU] at hPt'; cases hPt'
  rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  rw [hfNC] at hfNC'; cases hfNC'; rw [hFU] at hFU0; cases hFU0
  rw [hfNT] at hfNT'; cases hfNT'; rw [hOcgU] at hOcgU0; cases hOcgU0; rw [hFatU] at hFatU0; cases hFatU0
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  -- Step 5: resolve `(fullH, fullW, src1DmaTarget?)` and `resDmaTarget?`
  extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 jpS1Tgt at hVer1
  obtain ⟨hS1IsL2, hVer1⟩ := ex_ite_infer_cond hVer1 (b := (m1V == portModeL2)) (by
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
  have hS1TgtEx : ∃ fullH fullW s1Tgt,
      (m1V = portModeL2 → s1Tgt = none) ∧
      (m1V ≠ portModeL2 → ∃ slot tgt off, s1Tgt = some (slot, tgt, off) ∧
        resolveBarTarget info slot = .ok tgt ∧
        src.port.base = off ∧
        match tgt with
        | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
        | .scratch sc => src.target = .scratch sc.size.toNat
        | _ => False) ∧
      jpS1Tgt (fullH, fullW, s1Tgt) = Except.ok fp := by
    cases hL2 : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer1
      obtain ⟨⟨⟩, _, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
      have hEq := beq_iff_eq.mp hL2
      exact ⟨hinU.toNat, winU.toNat, none, fun _ => rfl, fun hne => absurd hEq hne, hVer1⟩
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer1
      obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
      have hNe := beq_eq_false_iff_ne.mp hL2
      obtain ⟨_, _, _, wLo', wHi', slot', tgt', hfLo', hfHi',
        hSLo', hSHi', hResT', hB1, hTgtMatch⟩ := hS1DmaEx hNe
      rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
      rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        dsimp -zeta only at hVer1
        extract_lets -underBinder +onlyGivenNames jpFh at hVer1
        have hFhEx : ∃ fh, jpFh fh = Except.ok fp := by
          split at hVer1
          · have ⟨_, hVer1⟩ := ex_throw_ite_prop hVer1; dsimp -zeta only at hVer1
            obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
            exact ⟨_, hVer1⟩
          · obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
            exact ⟨_, hVer1⟩
        obtain ⟨fh, hVer1⟩ := hFhEx
        dsimp -zeta only [jpFh] at hVer1
        obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
        exact ⟨fh, s.width.toNat, some (slot, .surface s, off), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .surface s, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩,
          hVer1⟩
      | scratch sc =>
        dsimp -zeta only at hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
        exact ⟨hinU.toNat, winU.toNat, some (slot, .scratch sc, off), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩,
          hVer1⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨fullH, fullW, src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer2⟩ := hS1TgtEx
  dsimp -zeta only [jpS1Tgt] at hVer2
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
        obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP
        exact ⟨some (slot, .surface s, off), (fun hc => by cases hc),
          fun _ => ⟨slot, .surface s, off, rfl, hResT, hBR.trans hOff.symm, hTgtMatch⟩,
          hVer2⟩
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
  -- Step 5b: skip `neCfg` checks
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- wNeCfg
  obtain ⟨wKind, _, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨wWidth, _, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨neCfgSparse, _, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- dynKern
  obtain ⟨hasZPBit, _, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- h17Flag
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3
  dsimp -zeta only at hVer3
  extract_lets -underBinder +onlyGivenNames jpTgt at hVer3
  have hVer3t : jpTgt () = Except.ok fp := by
    cases hTgt : info.target with
    | h16 =>
      simp -zeta only [hTgt] at hVer3
      exact (ex_throw_ite hVer3).2
    | h17 =>
      simp -zeta only [hTgt] at hVer3
      split at hVer3
      · exact (ex_throw_ite hVer3).2
      · extract_lets -underBinder +onlyGivenNames expH17 at hVer3
        exact (ex_throw_ite hVer3).2
  dsimp -zeta only [jpTgt] at hVer3t
  -- Step 6: geometry & `isDepthwise = isDw` & `winU.toNat ≤ fullW ∧ hinU.toNat ≤ fullH`
  have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t -- hx/vy
  have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t -- kh/kw
  have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t -- sx/sy
  dsimp -zeta only at hVer3t
  extract_lets -underBinder +onlyGivenNames is1x1 jpDw at hVer3t
  have hDwGeom : winU.toNat ≤ fullW ∧ hinU.toNat ≤ fullH ∧ jpDw isDw = Except.ok fp := by
    cases h11 : is1x1 with
    | true =>
      simp -zeta only [h11, ↓reduceIte] at hVer3t
      have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t -- pl/pt
      have ⟨hDimEq, hVer3t⟩ := ex_throw_ite hVer3t -- dims eq
      have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t -- wide3x3
      have ⟨hNoDw, hVer3t⟩ := ex_throw_ite hVer3t -- dwGroups omitted
      dsimp -zeta only at hVer3t
      have ⟨_, hVer3t⟩ := ex_throw_ite_prop hVer3t; dsimp -zeta only at hVer3t -- ocg
      have ⟨_, hVer3t⟩ := ex_throw_ite_prop hVer3t; dsimp -zeta only at hVer3t -- cout <= maxCout
      obtain ⟨_, hP, hVer3t⟩ := ex_bind_mf hVer3t; cases hP
      have hWinEq : winU.toNat = fullW := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDimEq; exact hDimEq.1.2
      have hHinEq : hinU.toNat = fullH := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hDimEq; exact hDimEq.2
      have hIsDwF : isDw = false := by
        cases hdw : isDw with
        | false => rfl
        | true =>
          have hSome := hDwIff.mp hdw
          have hFalse : (task.writes.find? (fun w => w.byteAddr == regDwGroups)).isSome = false := hNoDw
          rw [hFalse] at hSome; cases hSome
      rw [hIsDwF]
      exact ⟨by omega, by omega, hVer3t⟩
    | false =>
      simp -zeta only [h11, Bool.false_eq_true, ↓reduceIte] at hVer3t
      obtain ⟨⟨expWin, expHin⟩, hGeom, hVer3t⟩ := ex_bind_mf hVer3t
      have ⟨hWLe, hHLe⟩ := myVerifyConvGeometry_le hGeom
      extract_lets -underBinder +onlyGivenNames jpDwInner at hVer3t
      have hDwIn : jpDwInner isDw = Except.ok fp := by
        change (match task.writes.find? (fun w => w.byteAddr == regDwGroups) with | none => _ | some _ => _) = Except.ok fp at hVer3t
        cases hfind : task.writes.find? (fun w => w.byteAddr == regDwGroups) with
        | none =>
          rw [hfind] at hVer3t
          obtain ⟨_, hP, hVer3t⟩ := ex_bind_mf hVer3t; cases hP
          have hIsDwF : isDw = false := by
            cases hdw : isDw with
            | false => rfl
            | true => have hS := hDwIff.mp hdw; rw [hfind] at hS; cases hS
          rw [hIsDwF]; exact hVer3t
        | some wDw =>
          rw [hfind] at hVer3t
          obtain ⟨_, _, hVer3t⟩ := ex_bind_mf hVer3t
          have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t
          have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t
          obtain ⟨_, hP, hVer3t⟩ := ex_bind_mf hVer3t; cases hP
          have hIsDwT : isDw = true := hDwIff.mpr (by simp [hfind])
          rw [hIsDwT]; exact hVer3t
      dsimp -zeta only [jpDwInner] at hDwIn
      have ⟨hWinEq, hDwIn⟩ := ex_throw_ite hDwIn
      have ⟨hHinEq, hDwIn⟩ := ex_throw_ite hDwIn
      have hWEq : winU.toNat = expWin := by simpa using hWinEq
      have hHEq : hinU.toNat = expHin := by simpa using hHinEq
      dsimp -zeta only at hDwIn
      extract_lets -underBinder +onlyGivenNames jpDwChk at hDwIn
      have hDwOut : jpDwChk () = Except.ok fp := by
        cases isDw with
        | true => exact (ex_throw_ite hDwIn).2
        | false =>
          simp -zeta only [Bool.false_eq_true, ↓reduceIte] at hDwIn
          extract_lets -underBinder +onlyGivenNames prof maxOcg jpOcg at hDwIn
          have ⟨_, hDwIn⟩ := ex_throw_ite_prop hDwIn
          dsimp -zeta only [jpOcg] at hDwIn
          extract_lets -underBinder +onlyGivenNames singleCap multiRoundOk at hDwIn
          exact (ex_throw_ite hDwIn).2
      dsimp -zeta only [jpDwChk] at hDwOut
      obtain ⟨_, hP, hDwOut⟩ := ex_bind_mf hDwOut; cases hP
      exact ⟨by omega, by omega, hDwOut⟩
  obtain ⟨hWinLe, hHinLe, hVer4⟩ := hDwGeom
  dsimp -zeta only [jpDw] at hVer4
  have ⟨_, hVer4⟩ := ex_throw_ite hVer4 -- isSparse && sx==1 && sy==1
  dsimp -zeta only at hVer4
  extract_lets -underBinder +onlyGivenNames jpQuant at hVer4
  have hVer4q : jpQuant () = Except.ok fp := by
    split at hVer4
    · have ⟨_, hVer4⟩ := ex_throw_ite hVer4
      have ⟨_, hVer4⟩ := ex_throw_ite hVer4
      have ⟨_, hVer4⟩ := ex_throw_ite hVer4
      exact (ex_throw_ite hVer4).2
    · exact hVer4
  dsimp -zeta only [jpQuant] at hVer4q
  extract_lets -underBinder +onlyGivenNames jpWide at hVer4q
  have hVer4w : jpWide () = Except.ok fp := by
    split at hVer4q
    · have ⟨_, hVer4q⟩ := ex_throw_ite hVer4q
      have ⟨_, hVer4q⟩ := ex_throw_ite hVer4q
      have ⟨_, hVer4q⟩ := ex_throw_ite hVer4q
      have ⟨_, hVer4q⟩ := ex_throw_ite hVer4q
      dsimp -zeta only at hVer4q
      exact (ex_throw_ite_prop hVer4q).2
    · exact hVer4q
  dsimp -zeta only [jpWide] at hVer4w
  have ⟨_, hVer4w⟩ := ex_throw_ite hVer4w -- th range
  -- Step 7: L2 accesses (`src1`, `res`)
  dsimp -zeta only at hVer4w
  extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer4w
  obtain ⟨wSrc1Base, hS1BW, hVer4w⟩ := ex_bind_mf hVer4w
  obtain ⟨wSrc1Chs, hS1CW, hVer4w⟩ := ex_bind_mf hVer4w
  obtain ⟨wSrc1Row, hS1RW, hVer4w⟩ := ex_bind_mf hVer4w
  have hfS1B := myRequireDecodedWrite_ok hS1BW
  have hfS1C := myRequireDecodedWrite_ok hS1CW
  have hfS1R := myRequireDecodedWrite_ok hS1RW
  extract_lets -underBinder +onlyGivenNames s1L2B jpL2_1 at hVer4w
  have hVer4w := (ex_ite_infer_cond hVer4w hS1IsL2).2
  have hL2_1 : ∃ (l2_1 : Array VerifiedL2Access),
      (src.target = .l2 →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.lo ≤ src.port.base ∧
          src.port.base + src.port.extent wCin.value.toNat hinU.toNat winU.toNat ≤ a.hi) ∧
      (∀ r, srcStage? = some r →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      jpL2_1 () l2_1 = Except.ok fp := by
    cases hL2 : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer4w
      obtain ⟨⟨⟩, _, hVer4w⟩ := ex_bind_mf hVer4w
      have ⟨_, hVer4w⟩ := ex_throw_ite hVer4w
      have ⟨hRowEq, hVer4w⟩ := ex_throw_ite hVer4w
      have hModeL2 : m1V = portModeL2 := beq_iff_eq.mp hL2
      obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hS1L2Ex hModeL2
      rw [hfS1B] at hfB'; cases hfB'; rw [hfS1C] at hfC'; cases hfC'; rw [hfS1R] at hfR'; cases hfR'
      have hRowVal : wSrc1Row.value.toNat = wCin.value.toNat * (2 * alignUp winU.toNat 8) :=
        bne_eq_false_iff_eq.mp hRowEq
      refine ⟨l2Accs0.push
        { lo := s1L2B
          hi := s1L2B + alignUp (hinU.toNat * (wCin.value.toNat * (2 * alignUp winU.toNat 8))) 64
          isWrite := false, role := .src1L2 }, ?_, ?_, hVer4w⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, by simp [s1L2B, hB], ?_⟩
        rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [s1L2B]
      · intro r hr
        have hNone := (decodeNeConvSrcStage_props hSS).1 hTgtL2
        rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer4w
      obtain ⟨_, _, hVer4w⟩ := ex_bind_mf hVer4w
      obtain ⟨_, _, hVer4w⟩ := ex_bind_mf hVer4w
      have ⟨_, hVer4w⟩ := ex_throw_ite hVer4w
      have ⟨_, hVer4w⟩ := ex_throw_ite hVer4w
      have ⟨_, hVer4w⟩ := ex_throw_ite hVer4w
      have hModeNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
      have hTgtNe := (hS1DmaEx hModeNe).2.1
      refine ⟨l2Accs0.push
        { lo := s1L2B
          hi := s1L2B + convInRows khU.toNat kwU.toNat fullH syU.toNat sxU.toNat ptU.toNat houtU.toNat thU.toNat * wSrc1Row.value.toNat
          isWrite := true, role := .src1Stage }, ?_, ?_, hVer4w⟩
      · intro hEq; exact absurd hEq hTgtNe
      · intro r hr
        obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeNeConvSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
        rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
        have hMono := convInRows_mono (kh := khU.toNat) (kw := kwU.toNat) (sy := syU.toNat) (sx := sxU.toNat)
          (pt := ptU.toNat) (hout := houtU.toNat) (th := thU.toNat) hHinLe
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [s1L2B, hLo], ?_⟩
        rw [hHi]; dsimp only [s1L2B]; exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hMono) _
  obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer5⟩ := hL2_1
  dsimp -zeta only [jpL2_1] at hVer5
  obtain ⟨wResBase, hResBW, hVer5⟩ := ex_bind_mf hVer5
  have hfResB := myRequireDecodedWrite_ok hResBW
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_2 at hVer5
  have hL2_2 : ∃ (l2_2 : Array VerifiedL2Access),
      (∀ x ∈ l2_1.toList, x ∈ l2_2.toList) ∧
      (dst.target = .l2 →
        ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
          dst.port.base + dst.port.extent wCout.value.toNat houtU.toNat woutU.toNat ≤ a.hi) ∧
      (∀ r, dstStage? = some r →
        ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      jpL2_2 () l2_2 = Except.ok fp := by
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
      have hRowVal : wResRow.value.toNat = wCout.value.toNat * (2 * alignUp woutU.toNat 8) :=
        bne_eq_false_iff_eq.mp hRowEq
      refine ⟨l2_1.push
        { lo := resL2B
          hi := resL2B + alignUp (houtU.toNat * (wCout.value.toNat * (2 * alignUp woutU.toNat 8))) 64
          isWrite := true, role := .resL2 },
        fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hB], ?_⟩
        rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [resL2B]
      · intro r hr
        have hNone := (decodeNeConvResStage_props hDS).1 hTgtL2
        rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer5
      have ⟨_, hVer5⟩ := ex_throw_ite hVer5
      have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2)
      have hTgtNe := (hResDmaEx hModeNe).2.1
      cases hDir : direct with
      | true =>
        simp -zeta only [hDir, ↓reduceIte] at hVer5
        obtain ⟨⟨⟩, _, hVer5⟩ := ex_bind_mf hVer5
        have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
        refine ⟨l2_1.push
          { lo := resL2B
            hi := resL2B + ((1 : Nat) <<< (fU0.toNat + (if isDw then 0 else ocgU0.toNat) + fatU0.toNat)) * 512
            isWrite := true, role := .resStage },
          fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
        · intro hEq; exact absurd hEq hTgtNe
        · intro r hr
          obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
            decodeNeConvResStage_some_extract (hDS.trans (congrArg Except.ok hr))
          rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
          rw [hfResB] at hfB'; cases hfB'
          have hHi := hD1 hDir1
          refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
          rw [hHi]; simp [resL2B]
      | false =>
        simp -zeta only [hDir, Bool.false_eq_true, ↓reduceIte] at hVer5
        obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
        obtain ⟨wResRow, hRRW, hVer5⟩ := ex_bind_mf hVer5
        obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
        obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
        have hfRR := myRequireDecodedWrite_ok hRRW
        have ⟨_, hVer5⟩ := ex_throw_ite hVer5
        have ⟨_, hVer5⟩ := ex_throw_ite hVer5
        have ⟨_, hVer5⟩ := ex_throw_ite hVer5
        have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hDir)
        refine ⟨l2_1.push
          { lo := resL2B
            hi := resL2B + thU.toNat * wResRow.value.toNat
            isWrite := true, role := .resStage },
          fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
        · intro hEq; exact absurd hEq hTgtNe
        · intro r hr
          obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩ :=
            decodeNeConvResStage_some_extract (hDS.trans (congrArg Except.ok hr))
          rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
          rw [hfResB] at hfB'; cases hfB'
          obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
          rw [hfRR] at hfR'; cases hfR'
          refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
          rw [hHi]; simp [resL2B]
  obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer6⟩ := hL2_2
  dsimp -zeta only [jpL2_2] at hVer6
  obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6 -- vCheckTaskL2Accesses
  -- Steps 8 & 9: skip NE op/bias/scale/kernel chunk loop (yielding `dAfter9`)
  obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6 -- vVerifyKernelStageMulti
  obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6 -- wNeOp
  obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6 -- biasInKernelBit
  obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6 -- unscaledBits
  obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6 -- perLaneScaleBit
  obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6 -- reluBit
  obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6 -- lutBit
  obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6 -- base20Bit
  have ⟨_, hVer6⟩ := ex_throw_ite hVer6 -- base20
  have ⟨_, hVer6⟩ := ex_throw_ite hVer6 -- relu && lut
  have ⟨_, hVer6⟩ := ex_throw_ite hVer6 -- !isFp16 && hasLut
  dsimp -zeta only at hVer6
  extract_lets -underBinder +onlyGivenNames jpOpSc at hVer6
  have hVer6a : jpOpSc () = Except.ok fp := by
    split at hVer6
    · have ⟨_, hVer6⟩ := ex_throw_ite hVer6
      exact (ex_throw_ite hVer6).2
    · exact (ex_throw_ite hVer6).2
  dsimp -zeta only [jpOpSc] at hVer6a
  extract_lets -underBinder +onlyGivenNames sbMode jpSb at hVer6a
  have hVer6b : jpSb () = Except.ok fp := by
    split at hVer6a
    · split at hVer6a
      · obtain ⟨_, _, hVer6a⟩ := ex_bind_mf hVer6a
        obtain ⟨⟨⟩, _, hVer6a⟩ := ex_bind_mf hVer6a
        exact (ex_throw_ite hVer6a).2
      · exact (ex_throw_ite hVer6a).2
    · split at hVer6a
      · obtain ⟨_, _, hVer6a⟩ := ex_bind_mf hVer6a
        obtain ⟨_, _, hVer6a⟩ := ex_bind_mf hVer6a
        obtain ⟨_, _, hVer6a⟩ := ex_bind_mf hVer6a
        have ⟨_, hVer6a⟩ := ex_throw_ite hVer6a
        dsimp -zeta only at hVer6a
        split at hVer6a
        · have ⟨_, hVer6a⟩ := ex_throw_ite hVer6a
          exact (ex_throw_ite hVer6a).2
        · exact hVer6a
      · obtain ⟨_, _, hVer6a⟩ := ex_bind_mf hVer6a
        obtain ⟨_, _, hVer6a⟩ := ex_bind_mf hVer6a
        obtain ⟨_, _, hVer6a⟩ := ex_bind_mf hVer6a
        have ⟨_, hVer6a⟩ := ex_throw_ite_prop hVer6a; dsimp -zeta only at hVer6a
        have ⟨_, hVer6a⟩ := ex_throw_ite hVer6a
        dsimp -zeta only at hVer6a
        split at hVer6a
        · have ⟨_, hVer6a⟩ := ex_throw_ite hVer6a
          exact (ex_throw_ite hVer6a).2
        · exact hVer6a
  dsimp -zeta only [jpSb] at hVer6b
  obtain ⟨_, _, hVer6b⟩ := ex_bind_mf hVer6b -- wNeScale
  obtain ⟨_, _, hVer6b⟩ := ex_bind_mf hVer6b -- neScaleVal
  obtain ⟨_, _, hVer6b⟩ := ex_bind_mf hVer6b -- neScalePexp
  extract_lets -underBinder +onlyGivenNames jpNs at hVer6b
  have hVer6c : jpNs () = Except.ok fp := by
    split at hVer6b
    · have ⟨_, hVer6b⟩ := ex_throw_ite hVer6b
      exact (ex_throw_ite hVer6b).2
    · split at hVer6b
      · have ⟨_, hVer6b⟩ := ex_throw_ite hVer6b
        exact (ex_throw_ite hVer6b).2
      · split at hVer6b
        · have ⟨_, hVer6b⟩ := ex_throw_ite_prop hVer6b
          dsimp -zeta only at hVer6b
          split at hVer6b
          · exact (ex_throw_ite hVer6b).2
          · exact (ex_throw_ite hVer6b).2
        · exact hVer6b
  dsimp -zeta only [jpNs] at hVer6c
  -- Step 9: kernel base + expectedSlotMap loop + 16-slot chunk loop
  obtain ⟨⟨_, kTgt, _, _⟩, _, hVer6c⟩ := ex_bind_mf hVer6c
  extract_lets -underBinder +onlyGivenNames jpKSec at hVer6c
  have hKSec : ∃ kSec, jpKSec kSec = Except.ok fp := by
    cases kTgt with
    | kernel ks =>
      dsimp -zeta only at hVer6c
      obtain ⟨_, hP, hVer6c⟩ := ex_bind_mf hVer6c; cases hP
      exact ⟨ks, hVer6c⟩
    | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer6c
  obtain ⟨kSec, hVer6c⟩ := hKSec
  dsimp -zeta only [jpKSec] at hVer6c
  have ⟨_, hVer6c⟩ := ex_throw_ite hVer6c -- reloc
  have ⟨_, hVer6c⟩ := ex_throw_ite hVer6c -- groups * rep
  obtain ⟨expectedSlotMap, _, hVer6c⟩ := ex_bind_mf hVer6c -- for g in [:groups]
  obtain ⟨⟨dAfter9, activeChunks⟩, _, hVer6c⟩ := ex_bind_mf hVer6c -- for s in [:16]
  have ⟨_, hVer6c⟩ := ex_throw_ite hVer6c -- activeChunks == 0
  -- Step 10: DMA accesses (`src1Dma`, `resDma`)
  dsimp -zeta only at hVer6c
  extract_lets -underBinder +onlyGivenNames jpD1 at hVer6c
  have hDram1 : ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
      (src.target ≠ .l2 →
        ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
          a.isWrite = false ∧ a.lo ≤ src.port.base ∧ src.port.base + src.port.extent wCin.value.toNat hinU.toNat winU.toNat ≤ a.hi) ∧
      jpD1 () d1 sy1 = Except.ok fp := by
    by_cases hMode : m1V = portModeL2
    · have hNone := hS1TgtL2 hMode; rw [hNone] at hVer6c
      exact ⟨dAfter9, sync0, fun hne => absurd (hS1L2Ex hMode).1 hne, hVer6c⟩
    · obtain ⟨slot, tgt, off, hSome, hResT, hB1, hTgtMatch⟩ := hS1TgtDma hMode
      rw [hSome] at hVer6c; dsimp -zeta only at hVer6c
      obtain ⟨⟨_, _⟩, _, hVer6c⟩ := ex_bind_mf hVer6c
      obtain ⟨_, _, hVer6c⟩ := ex_bind_mf hVer6c
      have ⟨_, hVer6c⟩ := ex_throw_ite hVer6c
      obtain ⟨⟨ext, _⟩, hExt, hVer6c⟩ := ex_bind_mf hVer6c
      cases tgt with
      | surface s =>
        have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hS1DmaEx hMode).2.2.1 hsSrc
          hcin0 hhin0 (Nat.le_refl _) hHinLe hWinLe
        refine ⟨dAfter9.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := false, port := .src1Dma },
          _, ?_, hVer6c⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
        · dsimp only; rw [hB1]; exact Nat.le_refl _
        · dsimp only; rw [hB1]; omega
      | scratch sc =>
        have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hS1DmaEx hMode).2.2.1 hsSrc
          hcin0 hhin0 (Nat.le_refl _) hHinLe hWinLe
        refine ⟨dAfter9.push { resource := .scratch, lo := off, hi := off + ext, isWrite := false, port := .src1Dma },
          _, ?_, hVer6c⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
        · dsimp only; rw [hB1]; exact Nat.le_refl _
        · dsimp only; rw [hB1]; omega
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨d1, _, hD1Cov, hVer7⟩ := hDram1
  dsimp -zeta only [jpD1] at hVer7
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer7
  have hDram2 : ∃ (d2 : Array VerifiedDramAccess),
      (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
      (dst.target ≠ .l2 →
        ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
          a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
          dst.port.base + dst.port.extent wCout.value.toNat houtU.toNat woutU.toNat ≤ a.hi) ∧
      jpD2 () d2 = Except.ok fp := by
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
      obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
      obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
      have ⟨_, hVer7⟩ := ex_throw_ite hVer7
      have ⟨_, hVer7⟩ := ex_throw_ite hVer7
      have ⟨_, hVer7⟩ := ex_throw_ite hVer7
      obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
      have ⟨_, hVer7⟩ := ex_throw_ite hVer7
      obtain ⟨⟨ext, cov⟩, hExt, hVer7⟩ := ex_bind_mf hVer7
      cases tgt with
      | surface s =>
        have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hResDmaEx (beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2))).2.2.1 hsDst
          hcout0 hhout0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        refine ⟨d1.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov },
          fun _ hx => mem_toList_push_left hx, ?_, hVer7⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
        · dsimp only; rw [hBR]; exact Nat.le_refl _
        · dsimp only; rw [hBR]; omega
      | scratch sc =>
        have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hResDmaEx (beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2))).2.2.1 hsDst
          hcout0 hhout0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        refine ⟨d1.push { resource := .scratch, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov },
          fun _ hx => mem_toList_push_left hx, ?_, hVer7⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
        · dsimp only; rw [hBR]; exact Nat.le_refl _
        · dsimp only; rw [hBR]; omega
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨d2, hD12, hD2Cov, hVer8⟩ := hDram2
  dsimp -zeta only [jpD2] at hVer8
  obtain ⟨⟨⟩, _, hVer8⟩ := ex_bind_mf hVer8 -- vVerifyOutputStageMulti
  have hFpEq : fp.l2Accesses = l2_2 ∧ fp.dramAccesses = d2 := by
    extract_lets -underBinder +onlyGivenNames jpBatch at hVer8
    have hVer8b : jpBatch () = Except.ok fp := by
      split at hVer8
      · exact (ex_throw_ite hVer8).2
      · exact hVer8
    dsimp -zeta only [jpBatch] at hVer8b
    extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer8b
    have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by split at hVer8b <;> exact ⟨_, hVer8b⟩
    obtain ⟨_, hVer8b⟩ := hAl1; dsimp -zeta only [jpAl1] at hVer8b
    extract_lets -underBinder +onlyGivenNames jpAl2 at hVer8b
    have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by split at hVer8b <;> exact ⟨_, hVer8b⟩
    obtain ⟨_, hVer8b⟩ := hAl2; dsimp -zeta only [jpAl2] at hVer8b
    extract_lets -underBinder +onlyGivenNames jpAl3 at hVer8b
    have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by
      split at hVer8b
      · exact ⟨_, hVer8b⟩
      · split at hVer8b <;> exact ⟨_, hVer8b⟩
    obtain ⟨_, hVer8b⟩ := hAl3; dsimp -zeta only [jpAl3] at hVer8b
    extract_lets -underBinder +onlyGivenNames jpAl4 at hVer8b
    have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by split at hVer8b <;> exact ⟨_, hVer8b⟩
    obtain ⟨_, hVer8b⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer8b
    extract_lets -underBinder +onlyGivenNames jpAl5 at hVer8b
    have hAl5 : ∃ a, jpAl5 () a = Except.ok fp := by split at hVer8b <;> exact ⟨_, hVer8b⟩
    obtain ⟨_, hVer8b⟩ := hAl5; dsimp -zeta only [jpAl5] at hVer8b
    extract_lets -underBinder +onlyGivenNames jpAl6 at hVer8b
    have hAl6 : ∃ a, jpAl6 () a = Except.ok fp := by split at hVer8b <;> exact ⟨_, hVer8b⟩
    obtain ⟨_, hVer8b⟩ := hAl6; dsimp -zeta only [jpAl6] at hVer8b
    obtain ⟨_, _, hVer8b⟩ := ex_bind_mf hVer8b -- for s in [:16]
    obtain ⟨⟨⟩, _, hPureFp⟩ := ex_bind_mf hVer8b -- vCheckAllowedRegs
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
