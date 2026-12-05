import Vane.Proofs.V2.MachineFootprint.VerifyCommon

/-!
# NE Pool Op-Family Footprint Containment (`verifyNePoolTaskMulti_footprint`)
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

set_option maxHeartbeats 1200000 in
theorem verifyNePoolTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo}
    {task : DecodedTask} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyNePoolTaskMulti n hpNe hpPe info task = .ok fp)
    (hPool : decodeNePoolOp info task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨_, cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, th, kind,
    src, dst, srcStage?, dstStage?, hDims, hCfg, hTh, hSrc, hDst, hSS, hDS, rfl⟩ :=
    decodeNePoolOp_extract hPool
  have ⟨hcin0, hhin0, _, hcout0, hhout0, _, _⟩ := decodePePoolDims_pos hDims
  have ⟨hsSrc, _⟩ := decodeSrcMemPort_props hSrc
  have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
  unfold verifyNePoolTaskMulti at hVer
  obtain ⟨⟨vTaskId, ene, h7⟩, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoDuplicateWrites
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckOmitted
  obtain ⟨wDw, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- perGroupIn
  have ⟨_, hVer⟩ := ex_throw_ite hVer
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
  extract_lets -underBinder +onlyGivenNames jpBatch at hVer
  have hVerB : jpBatch () = Except.ok fp := by
    split at hVer
    · split at hVer
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer
      · exact hVer
    · exact hVer
  dsimp -zeta only [jpBatch] at hVerB
  obtain ⟨winU, hWinU, hVerB⟩ := ex_bind_mf hVerB
  obtain ⟨hinU, hHinU, hVerB⟩ := ex_bind_mf hVerB
  obtain ⟨woutU, hWoutU, hVerB⟩ := ex_bind_mf hVerB
  obtain ⟨houtU, hHoutU, hVerB⟩ := ex_bind_mf hVerB
  obtain ⟨thU, hThU, hVerB⟩ := ex_bind_mf hVerB
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- dims
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- th range
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- targetCfg
  obtain ⟨kwU, hKwU, hVerB⟩ := ex_bind_mf hVerB
  obtain ⟨khU, hKhU, hVerB⟩ := ex_bind_mf hVerB
  obtain ⟨sxU, hSxU, hVerB⟩ := ex_bind_mf hVerB
  obtain ⟨syU, hSyU, hVerB⟩ := ex_bind_mf hVerB
  obtain ⟨plU, hPlU, hVerB⟩ := ex_bind_mf hVerB
  obtain ⟨ptU, hPtU, hVerB⟩ := ex_bind_mf hVerB
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- hx
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- vy
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- hx/vy
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- kh/kw
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- sx/sy
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- pl/pt
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- kind
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- shPref
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- shMin
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- shMax
  obtain ⟨fU, hFU, hVerB⟩ := ex_bind_mf hVerB -- F
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- wide3x3
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- kind/wide3x3
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- shifts
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- ocg
  obtain ⟨fatU, hFatU, hVerB⟩ := ex_bind_mf hVerB -- fat
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- wu
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- ocg != 3
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- fat/wu
  have ⟨_, hVerB⟩ := ex_throw_ite hVerB -- stripW
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- wNeOp
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- wNeScale
  obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- neScaleVal
  extract_lets -underBinder +onlyGivenNames jpOp at hVerB
  have hOpEx : ∃ isMaxPool : Bool, jpOp isMaxPool = Except.ok fp := by
    split at hVerB
    · obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- wCmp
      have ⟨_, hVerB⟩ := ex_throw_ite hVerB
      obtain ⟨⟨⟩, _, hVerB⟩ := ex_bind_mf hVerB -- vCheckOmitted
      have ⟨_, hVerB⟩ := ex_throw_ite hVerB
      have ⟨_, hVerB⟩ := ex_throw_ite hVerB
      obtain ⟨b, hb, hVerB⟩ := ex_bind_mf hVerB; cases hb
      exact ⟨true, hVerB⟩
    · split at hVerB
      · obtain ⟨⟨⟩, _, hVerB⟩ := ex_bind_mf hVerB -- vCheckOmitted
        obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- wEn
        obtain ⟨_, _, hVerB⟩ := ex_bind_mf hVerB -- enable
        have ⟨_, hVerB⟩ := ex_throw_ite hVerB
        have ⟨_, hVerB⟩ := ex_throw_ite hVerB
        obtain ⟨b, hb, hVerB⟩ := ex_bind_mf hVerB; cases hb
        exact ⟨false, hVerB⟩
      · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVerB
  obtain ⟨isMaxPool, hVerOp⟩ := hOpEx
  dsimp -zeta only [jpOp] at hVerOp
  obtain ⟨wSrc1Cfg, hS1CfgW, hVerOp⟩ := ex_bind_mf hVerOp
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW
  obtain ⟨src1Cfg, hS1Cfg, hVerOp⟩ := ex_bind_mf hVerOp
  obtain ⟨m1V, hm1V⟩ : ∃ m1, decodeFieldChecked (portCfgMultiLayout "src1Cfg") wSrc1Cfg.value "mode" = .ok m1 := by
    obtain ⟨m1, hm1, _⟩ := ex_bind_mf hS1Cfg; exact ⟨m1, hm1⟩
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVerOp
  have hVer1 : jpS2Cfg () = Except.ok fp := by
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp -zeta only [hFirst, ↓reduceIte] at hVerOp
      obtain ⟨_, _, hVerOp⟩ := ex_bind_mf hVerOp
      exact (ex_throw_ite hVerOp).2
    | false =>
      simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVerOp
      obtain ⟨⟨⟩, _, hVerOp⟩ := ex_bind_mf hVerOp
      exact hVerOp
  dsimp -zeta only [jpS2Cfg] at hVer1
  obtain ⟨wResCfg, hResCfgW, hVer1⟩ := ex_bind_mf hVer1
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW
  obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
  -- Match decoded dims, cfg, th, ports
  obtain ⟨wW', winU', wH', hinU', wC', wWo', woutU', wHo', houtU', wCo',
    hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, hfWo', hWout', rfl, hfHo', hHout', rfl, hfCo', rfl⟩ :=
    decodePePoolDims_extract hDims
  obtain ⟨wCfg', kwU', khU', sxU', syU', plU', ptU',
    hfCfg', hKw', rfl, hKh', rfl, hSx', rfl, hSy', rfl, hPl', rfl, hPt', rfl⟩ :=
    decodePoolConvCfg_extract hCfg
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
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
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  -- Resolve `src1DmaTarget?`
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
  have hS1TgtEx : ∃ fullH fullW hasExact s1Tgt,
      (hasExact = false → fullH = hinU.toNat ∧ fullW = winU.toNat) ∧
      (m1V = portModeL2 → s1Tgt = none) ∧
      (m1V ≠ portModeL2 → ∃ slot tgt off, s1Tgt = some (slot, tgt, off) ∧
        resolveBarTarget info slot = .ok tgt ∧
        src.port.base = off ∧
        match tgt with
        | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
        | .scratch sc => src.target = .scratch sc.size.toNat
        | _ => False) ∧
      jpS1Tgt (fullH, fullW, hasExact, s1Tgt) = Except.ok fp := by
    cases hL2 : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer1
      obtain ⟨⟨⟩, _, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
      have hEq := beq_iff_eq.mp hL2
      exact ⟨hinU.toNat, winU.toNat, false, none, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun hne => absurd hEq hne, hVer1⟩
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
        obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
        exact ⟨s.height.toNat, s.width.toNat, true, some (slot, .surface s, off),
          (fun hc => by cases hc), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .surface s, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩,
          hVer1⟩
      | scratch sc =>
        dsimp -zeta only at hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
        exact ⟨hinU.toNat, winU.toNat, false, some (slot, .scratch sc, off),
          fun _ => ⟨rfl, rfl⟩, fun heq => absurd heq hNe,
          fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩,
          hVer1⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨fullH, fullW, hasExact, src1DmaTgt?, hExactF, hS1TgtL2, hS1TgtDma, hVer2⟩ := hS1TgtEx
  dsimp -zeta only [jpS1Tgt] at hVer2
  obtain ⟨⟨⟩, hGeomH, hVer2⟩ := ex_bind_mf hVer2
  obtain ⟨⟨⟩, hGeomW, hVer2⟩ := ex_bind_mf hVer2
  have hHinLe : hinU.toNat ≤ fullH := by
    cases hEx : hasExact with
    | true => exact myVerifyPoolAxisGeom_le hGeomH hEx
    | false => have := (hExactF hEx).1; omega
  have hWinLe : winU.toNat ≤ fullW := by
    cases hEx : hasExact with
    | true => exact myVerifyPoolAxisGeom_le hGeomW hEx
    | false => have := (hExactF hEx).2; omega
  -- Resolve `resDmaTarget?`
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
  -- L2 accesses (`src1`, `res`)
  extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer3
  obtain ⟨wSrc1Base, hS1BW, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨wSrc1Chs, hS1CW, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨wSrc1Row, hS1RW, hVer3⟩ := ex_bind_mf hVer3
  have hfS1B := myRequireDecodedWrite_ok hS1BW
  have hfS1C := myRequireDecodedWrite_ok hS1CW
  have hfS1R := myRequireDecodedWrite_ok hS1RW
  extract_lets -underBinder +onlyGivenNames s1L2B jpL2_1 at hVer3
  have hVer3 := (ex_ite_infer_cond hVer3 hS1IsL2).2
  have hL2_1 : ∃ (l2_1 : Array VerifiedL2Access),
      (src.target = .l2 →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.lo ≤ src.port.base ∧
          src.port.base + src.port.extent wCin.value.toNat hinU.toNat winU.toNat ≤ a.hi) ∧
      (∀ r, srcStage? = some r →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      jpL2_1 () l2_1 = Except.ok fp := by
    cases hL2 : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer3
      obtain ⟨⟨⟩, _, hVer3⟩ := ex_bind_mf hVer3
      have ⟨_, hVer3⟩ := ex_throw_ite hVer3
      have ⟨hRowEq, hVer3⟩ := ex_throw_ite hVer3
      have hModeL2 : m1V = portModeL2 := beq_iff_eq.mp hL2
      obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hS1L2Ex hModeL2
      rw [hfS1B] at hfB'; cases hfB'; rw [hfS1C] at hfC'; cases hfC'; rw [hfS1R] at hfR'; cases hfR'
      have hRowVal : wSrc1Row.value.toNat = wCin.value.toNat * wSrc1Chs.value.toNat :=
        bne_eq_false_iff_eq.mp hRowEq
      refine ⟨l2Accs0.push
        { lo := s1L2B
          hi := s1L2B + alignUp (hinU.toNat * (wCin.value.toNat * wSrc1Chs.value.toNat)) 64
          isWrite := false, role := .src1L2 }, ?_, ?_, hVer3⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, by simp [s1L2B, hB], ?_⟩
        rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [s1L2B]
      · intro r hr
        have hNone := (decodePoolSrcStage_props hSS).1 hTgtL2
        rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer3
      obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3
      obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3
      have ⟨_, hVer3⟩ := ex_throw_ite hVer3
      have ⟨_, hVer3⟩ := ex_throw_ite hVer3
      have ⟨_, hVer3⟩ := ex_throw_ite hVer3
      have hModeNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
      have hTgtNe := (hS1DmaEx hModeNe).2.1
      refine ⟨l2Accs0.push
        { lo := s1L2B
          hi := s1L2B + alignUp (myVPoolInRows hinU.toNat khU.toNat syU.toNat ptU.toNat houtU.toNat thU.toNat true * wSrc1Row.value.toNat) 64
          isWrite := true, role := .src1Stage }, ?_, ?_, hVer3⟩
      · intro hEq; exact absurd hEq hTgtNe
      · intro r hr
        obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodePoolSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
        rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [s1L2B, hLo], ?_⟩
        rw [hHi, poolInRows_eq_myVPoolInRows]
        dsimp only [s1L2B]
        exact Nat.add_le_add_left (alignUp64_ge_mf _) _
  obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer4⟩ := hL2_1
  dsimp -zeta only [jpL2_1] at hVer4
  obtain ⟨wResBase, hResBW, hVer4⟩ := ex_bind_mf hVer4
  have hfResB := myRequireDecodedWrite_ok hResBW
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_2 at hVer4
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
      simp -zeta only [hL2, ↓reduceIte] at hVer4
      obtain ⟨⟨⟩, _, hVer4⟩ := ex_bind_mf hVer4
      obtain ⟨wResChs, hRCW, hVer4⟩ := ex_bind_mf hVer4
      obtain ⟨wResRow, hRRW, hVer4⟩ := ex_bind_mf hVer4
      have hfRC := myRequireDecodedWrite_ok hRCW
      have hfRR := myRequireDecodedWrite_ok hRRW
      have ⟨_, hVer4⟩ := ex_throw_ite hVer4
      have ⟨hRowEq, hVer4⟩ := ex_throw_ite hVer4
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hL2)
      obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hResL2Ex hModeL2
      rw [hfResB] at hfB'; cases hfB'; rw [hfRC] at hfC'; cases hfC'; rw [hfRR] at hfR'; cases hfR'
      have hRowVal : wResRow.value.toNat = wCout.value.toNat * (2 * alignUp woutU.toNat 8) :=
        bne_eq_false_iff_eq.mp hRowEq
      refine ⟨l2_1.push
        { lo := resL2B
          hi := resL2B + alignUp (houtU.toNat * (wCout.value.toNat * (2 * alignUp woutU.toNat 8))) 64
          isWrite := true, role := .resL2 },
        fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer4⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hB], ?_⟩
        rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [resL2B]
      · intro r hr
        have hNone := (decodeResStage_props hDS).1 hTgtL2
        rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer4
      have ⟨_, hVer4⟩ := ex_throw_ite hVer4
      have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2)
      have hTgtNe := (hResDmaEx hModeNe).2.1
      cases hDir : direct with
      | true =>
        simp -zeta only [hDir, ↓reduceIte] at hVer4
        obtain ⟨⟨⟩, _, hVer4⟩ := ex_bind_mf hVer4
        have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
        refine ⟨l2_1.push
          { lo := resL2B
            hi := resL2B + ((1 : Nat) <<< (fU.toNat + fatU.toNat)) * 512
            isWrite := true, role := .resStage },
          fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer4⟩
        · intro hEq; exact absurd hEq hTgtNe
        · intro r hr
          obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
            decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
          rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
          rw [hfResB] at hfB'; cases hfB'
          obtain ⟨wNC', fU', wNT', fatU', hfNC', hF', hfNT', hFat', hHi⟩ := hD1 hDir1
          rw [hfNC] at hfNC'; cases hfNC'; rw [hFU] at hF'; cases hF'
          rw [hfNT] at hfNT'; cases hfNT'; rw [hFatU] at hFat'; cases hFat'
          refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
          rw [hHi]; simp [resL2B]
      | false =>
        simp -zeta only [hDir, Bool.false_eq_true, ↓reduceIte] at hVer4
        obtain ⟨_, _, hVer4⟩ := ex_bind_mf hVer4
        obtain ⟨wResRow, hRRW, hVer4⟩ := ex_bind_mf hVer4
        obtain ⟨_, _, hVer4⟩ := ex_bind_mf hVer4
        obtain ⟨_, _, hVer4⟩ := ex_bind_mf hVer4
        have hfRR := myRequireDecodedWrite_ok hRRW
        have ⟨_, hVer4⟩ := ex_throw_ite hVer4
        have ⟨_, hVer4⟩ := ex_throw_ite hVer4
        have ⟨_, hVer4⟩ := ex_throw_ite hVer4
        have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hDir)
        refine ⟨l2_1.push
          { lo := resL2B
            hi := resL2B + alignUp (thU.toNat * wResRow.value.toNat) 64
            isWrite := true, role := .resStage },
          fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer4⟩
        · intro hEq; exact absurd hEq hTgtNe
        · intro r hr
          obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩ :=
            decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
          rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
          rw [hfResB] at hfB'; cases hfB'
          obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
          rw [hfRR] at hfR'; cases hfR'
          refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
          rw [hHi]; dsimp only [resL2B]; exact Nat.add_le_add_left (alignUp64_ge_mf _) _
  obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer5⟩ := hL2_2
  dsimp -zeta only [jpL2_2] at hVer5
  obtain ⟨⟨⟩, _, hVer5⟩ := ex_bind_mf hVer5 -- vCheckTaskL2Accesses
  -- DRAM accesses (`src1Dma`, `resDma`)
  extract_lets -underBinder +onlyGivenNames jpD1 at hVer5
  have hDram1 : ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
      (src.target ≠ .l2 →
        ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
          a.isWrite = false ∧ a.lo ≤ src.port.base ∧ src.port.base + src.port.extent wCin.value.toNat hinU.toNat winU.toNat ≤ a.hi) ∧
      jpD1 () d1 sy1 = Except.ok fp := by
    by_cases hMode : m1V = portModeL2
    · have hNone := hS1TgtL2 hMode; rw [hNone] at hVer5
      exact ⟨dramAccs0, sync0, fun hne => absurd (hS1L2Ex hMode).1 hne, hVer5⟩
    · obtain ⟨slot, tgt, off, hSome, hResT, hB1, hTgtMatch⟩ := hS1TgtDma hMode
      rw [hSome] at hVer5; dsimp -zeta only at hVer5
      obtain ⟨⟨_, _⟩, _, hVer5⟩ := ex_bind_mf hVer5
      obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
      have ⟨_, hVer5⟩ := ex_throw_ite hVer5
      obtain ⟨⟨ext, _⟩, hExt, hVer5⟩ := ex_bind_mf hVer5
      cases tgt with
      | surface s =>
        have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hS1DmaEx hMode).2.2.1 hsSrc
          hcin0 hhin0 (Nat.le_refl _) hHinLe hWinLe
        refine ⟨dramAccs0.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := false, port := .src1Dma },
          _, ?_, hVer5⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
        · dsimp only; rw [hB1]; exact Nat.le_refl _
        · dsimp only; rw [hB1]; omega
      | scratch sc =>
        have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hS1DmaEx hMode).2.2.1 hsSrc
          hcin0 hhin0 (Nat.le_refl _) hHinLe hWinLe
        refine ⟨dramAccs0.push { resource := .scratch, lo := off, hi := off + ext, isWrite := false, port := .src1Dma },
          _, ?_, hVer5⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
        · dsimp only; rw [hB1]; exact Nat.le_refl _
        · dsimp only; rw [hB1]; omega
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨d1, _, hD1Cov, hVer6⟩ := hDram1
  dsimp -zeta only [jpD1] at hVer6
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer6
  have hDram2 : ∃ (d2 : Array VerifiedDramAccess),
      (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
      (dst.target ≠ .l2 →
        ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
          a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
          dst.port.base + dst.port.extent wCout.value.toNat houtU.toNat woutU.toNat ≤ a.hi) ∧
      jpD2 () d2 = Except.ok fp := by
    cases hRL2 : resIsL2 with
    | true =>
      have hNone := hResTgtL2 hRL2; rw [hNone] at hVer6
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hRL2)
      exact ⟨d1, fun _ hx => hx, fun hne => absurd (hResL2Ex hModeL2).1 hne, hVer6⟩
    | false =>
      obtain ⟨slot, tgt, off, hSome, hResT, hBR, hTgtMatch⟩ := hResTgtDma hRL2
      rw [hSome] at hVer6; dsimp -zeta only at hVer6
      obtain ⟨czTgt, _, hVer6⟩ := ex_bind_mf hVer6
      extract_lets -underBinder +onlyGivenNames jpCz at hVer6
      have hVer6cz : jpCz () = Except.ok fp := by
        cases czTgt <;> first | exact hVer6 | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer6
      dsimp -zeta only [jpCz] at hVer6cz
      obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6cz
      have ⟨_, hVer6⟩ := ex_throw_ite hVer6
      obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
      have ⟨_, hVer6⟩ := ex_throw_ite hVer6
      obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
      have ⟨_, hVer6⟩ := ex_throw_ite hVer6
      obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
      have ⟨_, hVer6⟩ := ex_throw_ite hVer6
      obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
      have ⟨_, hVer6⟩ := ex_throw_ite hVer6
      obtain ⟨⟨ext, cov⟩, hExt, hVer6⟩ := ex_bind_mf hVer6
      cases tgt with
      | surface s =>
        have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hResDmaEx (beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2))).2.2.1 hsDst
          hcout0 hhout0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        refine ⟨d1.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov },
          fun _ hx => mem_toList_push_left hx, ?_, hVer6⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
        · dsimp only; rw [hBR]; exact Nat.le_refl _
        · dsimp only; rw [hBR]; omega
      | scratch sc =>
        have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hResDmaEx (beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2))).2.2.1 hsDst
          hcout0 hhout0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        refine ⟨d1.push { resource := .scratch, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov },
          fun _ hx => mem_toList_push_left hx, ?_, hVer6⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
        · dsimp only; rw [hBR]; exact Nat.le_refl _
        · dsimp only; rw [hBR]; omega
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨d2, hD12, hD2Cov, hVer7⟩ := hDram2
  dsimp -zeta only [jpD2] at hVer7
  obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer7 -- vVerifyKernelStageMulti
  obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer7 -- vVerifyOutputStageMulti
  have hFpEq : fp.l2Accesses = l2_2 ∧ fp.dramAccesses = d2 := by
    extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer7
    have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl1; dsimp -zeta only [jpAl1] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl2 at hVer7
    have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl2; dsimp -zeta only [jpAl2] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl3 at hVer7
    have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl3; dsimp -zeta only [jpAl3] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl4 at hVer7
    have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by
      split at hVer7
      · exact ⟨_, hVer7⟩
      · split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl5 at hVer7
    have hAl5 : ∃ a, jpAl5 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl5; dsimp -zeta only [jpAl5] at hVer7
    obtain ⟨⟨⟩, _, hPureFp⟩ := ex_bind_mf hVer7 -- vCheckAllowedRegs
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
