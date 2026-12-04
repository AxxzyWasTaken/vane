import Vane.Proofs.V2.MachineFootprint.VerifyCommon

/-!
# PE Reduce Op-Family Footprint Containment (`verifyPeReduceTaskMulti_footprint`)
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

set_option maxHeartbeats 1600000 in
theorem verifyPeReduceTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo}
    {task : DecodedTask} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyPeReduceTaskMulti n hpNe hpPe info task = .ok fp)
    (hRed : decodePeReduceOp info task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨_, sN, sC, sH, sD, w, th, kind, src, dst, srcStage?, dstStage?,
    hDims, hTh, hSrc, hDst, hSSL2, hSSSome, hDSL2, hDSSome, rfl⟩ :=
    decodePeReduceOp_extract hRed
  unfold verifyPeReduceTaskMulti at hVer
  obtain ⟨⟨vTaskId, _, h7⟩, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoDuplicateWrites
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckOmitted
  obtain ⟨wWin, hWinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHin, hHinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCin, hCinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wDin, hDinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wBatchN, hBatchNW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wWout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wDout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTH, hThW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wPeCommon, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wPeTile, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTargetCfg, _, hVer⟩ := ex_bind_mf hVer
  have hfWin := myRequireDecodedWrite_ok hWinW
  have hfHin := myRequireDecodedWrite_ok hHinW
  have hfCin := myRequireDecodedWrite_ok hCinW
  have hfDin := myRequireDecodedWrite_ok hDinW
  have hfBatchN := myRequireDecodedWrite_ok hBatchNW
  have hfTh := myRequireDecodedWrite_ok hThW
  obtain ⟨winU, hWinU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨hinU, hHinU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨dinU, hDinU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨batchNU, hBatchNU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- wout
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- hout
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- dout
  obtain ⟨thU, hThU, hVer⟩ := ex_bind_mf hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- dims
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- out dims
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- targetCfg
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- peMode
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- peMode != reduce
  obtain ⟨kU, _, hVer⟩ := ex_bind_mf hVer -- k
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- m
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- k range
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- th range
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- m != expM
  dsimp -zeta only at hVer
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- validateWordBits
  extract_lets -underBinder +onlyGivenNames legalOp jpLeg at hVer
  have hVer : jpLeg () = Except.ok fp := by
    split at hVer
    · obtain ⟨_, hE, _⟩ := ex_bind_mf hVer; cases hE
    · exact hVer
  dsimp -zeta only [jpLeg] at hVer
  extract_lets -underBinder +onlyGivenNames cmpW jpCmp at hVer
  have hVerCmp : jpCmp () = Except.ok fp := by
    cases hcw : cmpW with
    | none =>
      simp -zeta only [hcw] at hVer
      split at hVer
      · split at hVer
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer
        · split at hVer
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer
          · exact hVer
      · split at hVer
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer
        · split at hVer
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer
          · exact hVer
    | some wc =>
      simp -zeta only [hcw] at hVer
      split at hVer
      · split at hVer
        · exact (ex_throw_ite hVer).2
        · split at hVer
          · exact (ex_throw_ite hVer).2
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer
      · split at hVer
        · exact (ex_throw_ite hVer).2
        · split at hVer
          · exact (ex_throw_ite hVer).2
          · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer
  dsimp -zeta only [jpCmp] at hVerCmp
  have ⟨_, hVerCmp⟩ := ex_throw_ite hVerCmp -- peEps
  have ⟨_, hVerCmp⟩ := ex_throw_ite hVerCmp -- peRedScale
  obtain ⟨wSrc1Cfg, hS1CfgW, hVerCmp⟩ := ex_bind_mf hVerCmp
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW
  obtain ⟨src1Cfg, hS1Cfg, hVerCmp⟩ := ex_bind_mf hVerCmp
  obtain ⟨m1V, hm1V⟩ : ∃ m1, decodeFieldChecked (portCfgMultiLayout "src1Cfg") wSrc1Cfg.value "mode" = .ok m1 := by
    obtain ⟨m1, hm1, _⟩ := ex_bind_mf hS1Cfg; exact ⟨m1, hm1⟩
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVerCmp
  have hVer1 : jpS2Cfg () = Except.ok fp := by
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp -zeta only [hFirst, ↓reduceIte] at hVerCmp
      obtain ⟨_, _, hVerCmp⟩ := ex_bind_mf hVerCmp
      exact (ex_throw_ite hVerCmp).2
    | false =>
      simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVerCmp
      obtain ⟨⟨⟩, _, hVerCmp⟩ := ex_bind_mf hVerCmp
      exact hVerCmp
  dsimp -zeta only [jpS2Cfg] at hVer1
  obtain ⟨wResCfg, hResCfgW, hVer1⟩ := ex_bind_mf hVer1
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW
  obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
  -- Match decoded dims, th, ports
  obtain ⟨wW', winU', wH', hinU', wC', wD', dinU', wN', batchNU',
    hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, hfD', hDin', rfl, hfN', hBatchN', rfl⟩ :=
    decodePeReduceDims_extract hDims
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  rw [hfWin] at hfW'; cases hfW'; rw [hWinU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHinU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'
  rw [hfDin] at hfD'; cases hfD'; rw [hDinU] at hDin'; cases hDin'
  rw [hfBatchN] at hfN'; cases hfN'; rw [hBatchNU] at hBatchN'; cases hBatchN'
  rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodePeRedSrcPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodePeRedDstPort_extract hDst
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
  have hS1TgtEx : ∃ s1Tgt,
      (m1V = portModeL2 → s1Tgt = none) ∧
      (m1V ≠ portModeL2 → ∃ slot tgt off, s1Tgt = some (slot, tgt, off) ∧
        resolveBarTarget info slot = .ok tgt ∧
        src.base = off ∧
        match tgt with
        | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
        | .scratch sc => src.target = .scratch sc.size.toNat
        | _ => False) ∧
      jpS1Tgt s1Tgt = Except.ok fp := by
    cases hL2 : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer1
      obtain ⟨⟨⟩, _, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
      have hEq := beq_iff_eq.mp hL2
      exact ⟨none, fun _ => rfl, fun hne => absurd hEq hne, hVer1⟩
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer1
      obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer1⟩ := ex_bind_mf hVer1
      obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
      have hNe := beq_eq_false_iff_ne.mp hL2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _,
        wLo', wHi', slot', tgt', hfLo', hfHi', hSLo', hSHi', hResT', hB1, hTgtMatch⟩ := hS1DmaEx hNe
      rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
      rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
        exact ⟨some (slot, .surface s, off), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .surface s, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩,
          hVer1⟩
      | scratch sc =>
        dsimp -zeta only at hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        have ⟨_, hVer1⟩ := ex_throw_ite hVer1
        obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP
        exact ⟨some (slot, .scratch sc, off), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩,
          hVer1⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer2⟩ := hS1TgtEx
  dsimp -zeta only [jpS1Tgt] at hVer2
  -- Resolve `resDmaTarget?`
  extract_lets -underBinder +onlyGivenNames jpResTgt at hVer2
  have hResTgtEx : ∃ rTgt,
      (resIsL2 = true → rTgt = none) ∧
      (resIsL2 = false → ∃ slot tgt off, rTgt = some (slot, tgt, off) ∧
        resolveBarTarget info slot = .ok tgt ∧
        dst.base = off ∧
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
      have ⟨_, hVer2⟩ := ex_throw_ite hVer2 -- !direct
      obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer2⟩ := ex_bind_mf hVer2
      obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
      have hNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
      obtain ⟨_, _, _, _, _, _, _,
        wLo', wHi', slot', tgt', hfLo', hfHi', hSLo', hSHi', hResT', hBR, hTgtMatch⟩ := hResDmaEx hNe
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
  have hfS1B := myRequireDecodedWrite_ok hS1BW
  extract_lets -underBinder +onlyGivenNames s1L2B jpL2_1 at hVer3
  have hVer3 := (ex_ite_infer_cond hVer3 hS1IsL2).2
  have hL2_1 : ∃ (l2_1 : Array VerifiedL2Access),
      (src.target = .l2 →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.lo ≤ src.base ∧
          src.base + src.extent batchNU.toNat wCin.value.toNat hinU.toNat dinU.toNat winU.toNat ≤ a.hi) ∧
      (∀ r, srcStage? = some r →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      jpL2_1 () l2_1 = Except.ok fp := by
    cases hL2 : (m1V == portModeL2) with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer3
      have hModeL2 : m1V = portModeL2 := beq_iff_eq.mp hL2
      obtain ⟨hTgtL2, hIsL2, wB', hfB', hB, hC1, hC0, hH1, hH0, hD1, hD0, hN1, hN0⟩ := hS1L2Ex hModeL2
      rw [hfS1B] at hfB'; cases hfB'
      obtain ⟨strC, hSC, hVer3⟩ := ex_bind_mf hVer3
      obtain ⟨strH, hSH, hVer3⟩ := ex_bind_mf hVer3
      obtain ⟨strD, hSD, hVer3⟩ := ex_bind_mf hVer3
      obtain ⟨strN, hSN, hVer3⟩ := ex_bind_mf hVer3
      have hEqC : src.cStride = strC := by
        by_cases h : wCin.value.toNat > 1
        · simp only [h, ↓reduceIte] at hSC
          obtain ⟨wr, hwr, hSC⟩ := ex_bind_mf hSC
          have ⟨_, hSC⟩ := ex_throw_ite hSC
          simp only [pure, Except.pure, Except.ok.injEq] at hSC; subst hSC
          obtain ⟨wx, hfwx, hval⟩ := hC1 h
          have hfwr := myRequireDecodedWrite_ok hwr
          rw [hfwr] at hfwx; cases hfwx; exact hval
        · simp only [h, ↓reduceIte] at hSC
          have ⟨_, hSC⟩ := ex_throw_ite hSC
          simp only [pure, Except.pure, Except.ok.injEq] at hSC; subst hSC
          exact hC0 (by omega)
      have hEqH : src.hStride = strH := by
        by_cases h : hinU.toNat > 1
        · simp only [h, ↓reduceIte] at hSH
          obtain ⟨wr, hwr, hSH⟩ := ex_bind_mf hSH
          have ⟨_, hSH⟩ := ex_throw_ite hSH
          simp only [pure, Except.pure, Except.ok.injEq] at hSH; subst hSH
          obtain ⟨wx, hfwx, hval⟩ := hH1 h
          have hfwr := myRequireDecodedWrite_ok hwr
          rw [hfwr] at hfwx; cases hfwx; exact hval
        · simp only [h, ↓reduceIte] at hSH
          have ⟨_, hSH⟩ := ex_throw_ite hSH
          simp only [pure, Except.pure, Except.ok.injEq] at hSH; subst hSH
          exact hH0 (by omega)
      have hEqD : src.dStride = strD := by
        by_cases h : dinU.toNat > 1
        · simp only [h, ↓reduceIte] at hSD
          obtain ⟨wr, hwr, hSD⟩ := ex_bind_mf hSD
          have ⟨_, hSD⟩ := ex_throw_ite hSD
          simp only [pure, Except.pure, Except.ok.injEq] at hSD; subst hSD
          obtain ⟨wx, hfwx, hval⟩ := hD1 h
          have hfwr := myRequireDecodedWrite_ok hwr
          rw [hfwr] at hfwx; cases hfwx; exact hval
        · simp only [h, ↓reduceIte] at hSD
          have ⟨_, hSD⟩ := ex_throw_ite hSD
          simp only [pure, Except.pure, Except.ok.injEq] at hSD; subst hSD
          exact hD0 (by omega)
      have hEqN : src.nStride = strN := by
        by_cases h : batchNU.toNat > 1
        · simp only [h, ↓reduceIte] at hSN
          obtain ⟨wr, hwr, hSN⟩ := ex_bind_mf hSN
          have ⟨_, hSN⟩ := ex_throw_ite hSN
          simp only [pure, Except.pure, Except.ok.injEq] at hSN; subst hSN
          obtain ⟨wx, hfwx, hval⟩ := hN1 h
          have hfwr := myRequireDecodedWrite_ok hwr
          rw [hfwr] at hfwx; cases hfwx; exact hval
        · simp only [h, ↓reduceIte] at hSN
          have ⟨_, hSN⟩ := ex_throw_ite hSN
          simp only [pure, Except.pure, Except.ok.injEq] at hSN; subst hSN
          exact hN0 (by omega)
      refine ⟨l2Accs0.push
        { lo := s1L2B
          hi := s1L2B + alignUp ((wCin.value.toNat - 1) * strC + (hinU.toNat - 1) * strH +
            (dinU.toNat - 1) * strD + (batchNU.toNat - 1) * strN + 2 * alignUp winU.toNat 8) 64
          isWrite := false, role := .src1L2 }, ?_, ?_, hVer3⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, by simp [s1L2B, hB], ?_⟩
        rw [PeRedSrcPort.extent, hIsL2, hB, hEqC, hEqH, hEqD, hEqN]; simp [s1L2B]
      · intro r hr
        have hNone := hSSL2 hTgtL2; rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer3
      obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- wSrc1Chs
      obtain ⟨wSrc1Row, hS1RW, hVer3⟩ := ex_bind_mf hVer3
      obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- wSrc1RowA
      obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- wSrc1RowB
      have hfS1R := myRequireDecodedWrite_ok hS1RW
      have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- chs
      have ⟨hRowEq, hVer3⟩ := ex_throw_ite hVer3 -- row
      have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- rowA
      have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- rowB
      have hRowVal : wSrc1Row.value.toNat =
          wCin.value.toNat * dinU.toNat * (2 * min (alignUp winU.toNat 8) (max ((1 : Nat) <<< kU.toNat) 32)) :=
        bne_eq_false_iff_eq.mp hRowEq
      have hModeNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
      have hTgtNe := (hS1DmaEx hModeNe).2.1
      refine ⟨l2Accs0.push
        { lo := s1L2B
          hi := s1L2B + alignUp (thU.toNat * (wCin.value.toNat * dinU.toNat * (2 * min (alignUp winU.toNat 8) (max ((1 : Nat) <<< kU.toNat) 32)))) 64
          isWrite := true, role := .src1Stage }, ?_, ?_, hVer3⟩
      · intro hEq; exact absurd hEq hTgtNe
      · intro r hr
        obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := hSSSome r hr
        rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [s1L2B, hLo], ?_⟩
        rw [hHi, hRowVal]; simp [s1L2B]
  obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer4⟩ := hL2_1
  dsimp -zeta only [jpL2_1] at hVer4
  obtain ⟨wResBase, hResBW, hVer4⟩ := ex_bind_mf hVer4
  have hfResB := myRequireDecodedWrite_ok hResBW
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_2 at hVer4
  have hL2_2 : ∃ (l2_2 : Array VerifiedL2Access),
      (∀ x ∈ l2_1.toList, x ∈ l2_2.toList) ∧
      (dst.target = .l2 →
        ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ dst.base ∧
          dst.base + dst.extent batchNU.toNat wCin.value.toNat ≤ a.hi) ∧
      (∀ r, dstStage? = some r →
        ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      jpL2_2 () l2_2 = Except.ok fp := by
    cases hL2 : resIsL2 with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer4
      obtain ⟨⟨⟩, _, hVer4⟩ := ex_bind_mf hVer4 -- vCheckOmitted
      extract_lets -underBinder +onlyGivenNames jpRC at hVer4
      have hVer4a : jpRC () = Except.ok fp := by
        split at hVer4
        · obtain ⟨_, _, hVer4⟩ := ex_bind_mf hVer4
          exact (ex_throw_ite hVer4).2
        · obtain ⟨⟨⟩, _, hVer4⟩ := ex_bind_mf hVer4; exact hVer4
      dsimp -zeta only [jpRC] at hVer4a
      extract_lets -underBinder +onlyGivenNames jpRN at hVer4a
      have hVer4b : jpRN () = Except.ok fp := by
        split at hVer4a
        · obtain ⟨_, _, hVer4a⟩ := ex_bind_mf hVer4a
          exact (ex_throw_ite hVer4a).2
        · obtain ⟨⟨⟩, _, hVer4a⟩ := ex_bind_mf hVer4a; exact hVer4a
      dsimp -zeta only [jpRN] at hVer4b
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hL2)
      obtain ⟨hTgtL2, hIsL2, wB', hfB', hB⟩ := hResL2Ex hModeL2
      rw [hfResB] at hfB'; cases hfB'
      refine ⟨l2_1.push
        { lo := resL2B
          hi := resL2B + alignUp (batchNU.toNat * wCin.value.toNat * 16) 64
          isWrite := true, role := .resL2 },
        fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer4b⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hB], ?_⟩
        rw [PeRedDstPort.extent, hIsL2, hB]; simp [resL2B]
      · intro r hr
        have hNone := hDSL2 hTgtL2; rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer4
      obtain ⟨⟨⟩, _, hVer4⟩ := ex_bind_mf hVer4 -- vCheckOmitted
      have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2)
      have hTgtNe := (hResDmaEx hModeNe).2.1
      refine ⟨l2_1.push
        { lo := resL2B
          hi := resL2B + 2048
          isWrite := true, role := .resStage },
        fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer4⟩
      · intro hEq; exact absurd hEq hTgtNe
      · intro r hr
        obtain ⟨_, wB', hfB', hLo, hHi⟩ := hDSSome r hr
        rw [hfResB] at hfB'; cases hfB'
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
        rw [hHi]; simp [resL2B]
  obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer5⟩ := hL2_2
  dsimp -zeta only [jpL2_2] at hVer5
  obtain ⟨⟨⟩, _, hVer5⟩ := ex_bind_mf hVer5 -- vCheckTaskL2Accesses
  -- DRAM accesses (`src1Dma`, `resDma`)
  extract_lets -underBinder +onlyGivenNames jpD1 at hVer5
  have hDram1 : ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
      (src.target ≠ .l2 →
        ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
          a.isWrite = false ∧ a.lo ≤ src.base ∧
          src.base + src.extent batchNU.toNat wCin.value.toNat hinU.toNat dinU.toNat winU.toNat ≤ a.hi) ∧
      jpD1 () d1 sy1 = Except.ok fp := by
    by_cases hMode : m1V = portModeL2
    · have hNone := hS1TgtL2 hMode; rw [hNone] at hVer5
      exact ⟨dramAccs0, sync0, fun hne => absurd (hS1L2Ex hMode).1 hne, hVer5⟩
    · obtain ⟨slot, tgt, off, hSome, hResT, hB1, hTgtMatch⟩ := hS1TgtDma hMode
      obtain ⟨_, _, hIsL2F, hH1, hH0, hC1, hC0, hD1, hD0, hN1, hN0, _⟩ := hS1DmaEx hMode
      rw [hSome] at hVer5; dsimp -zeta only at hVer5
      obtain ⟨⟨_, _⟩, _, hVer5⟩ := ex_bind_mf hVer5 -- vDecodeSrcDep
      obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5 -- wFmt
      have ⟨_, hVer5⟩ := ex_throw_ite hVer5 -- fmt
      have ⟨_, hVer5⟩ := ex_throw_ite hVer5 -- off % 64
      obtain ⟨dH, hDH, hVer5⟩ := ex_bind_mf hVer5
      obtain ⟨dC, hDC, hVer5⟩ := ex_bind_mf hVer5
      obtain ⟨dD, hDD, hVer5⟩ := ex_bind_mf hVer5
      obtain ⟨dN, hDN, hVer5⟩ := ex_bind_mf hVer5
      have ⟨_, hVer5⟩ := ex_throw_ite_prop hVer5 -- off + ext > cap
      have hEqH : src.hStride = dH := by
        by_cases h : hinU.toNat > 1
        · simp only [h, ↓reduceIte] at hDH
          obtain ⟨wr, hwr, hDH⟩ := ex_bind_mf hDH
          have ⟨_, hDH⟩ := ex_throw_ite hDH
          simp only [pure, Except.pure, Except.ok.injEq] at hDH; subst hDH
          obtain ⟨wx, hfwx, hval⟩ := hH1 h
          have hfwr := myRequireDecodedWrite_ok hwr
          rw [hfwr] at hfwx; cases hfwx; exact hval
        · simp only [h, ↓reduceIte] at hDH
          have ⟨_, hDH⟩ := ex_throw_ite hDH
          simp only [pure, Except.pure, Except.ok.injEq] at hDH; subst hDH
          exact hH0 (by omega)
      have hEqC : src.cStride = dC := by
        by_cases h : wCin.value.toNat > 1
        · simp only [h, ↓reduceIte] at hDC
          obtain ⟨wr, hwr, hDC⟩ := ex_bind_mf hDC
          have ⟨_, hDC⟩ := ex_throw_ite hDC
          simp only [pure, Except.pure, Except.ok.injEq] at hDC; subst hDC
          obtain ⟨wx, hfwx, hval⟩ := hC1 h
          have hfwr := myRequireDecodedWrite_ok hwr
          rw [hfwr] at hfwx; cases hfwx; exact hval
        · simp only [h, ↓reduceIte] at hDC
          have ⟨_, hDC⟩ := ex_throw_ite hDC
          simp only [pure, Except.pure, Except.ok.injEq] at hDC; subst hDC
          exact hC0 (by omega)
      have hEqD : src.dStride = dD := by
        by_cases h : dinU.toNat > 1
        · simp only [h, ↓reduceIte] at hDD
          obtain ⟨wr, hwr, hDD⟩ := ex_bind_mf hDD
          have ⟨_, hDD⟩ := ex_throw_ite hDD
          simp only [pure, Except.pure, Except.ok.injEq] at hDD; subst hDD
          obtain ⟨wx, hfwx, hval⟩ := hD1 h
          have hfwr := myRequireDecodedWrite_ok hwr
          rw [hfwr] at hfwx; cases hfwx; exact hval
        · simp only [h, ↓reduceIte] at hDD
          have ⟨_, hDD⟩ := ex_throw_ite hDD
          simp only [pure, Except.pure, Except.ok.injEq] at hDD; subst hDD
          exact hD0 (by omega)
      have hEqN : src.nStride = dN := by
        by_cases h : batchNU.toNat > 1
        · simp only [h, ↓reduceIte] at hDN
          obtain ⟨wr, hwr, hDN⟩ := ex_bind_mf hDN
          have ⟨_, hDN⟩ := ex_throw_ite hDN
          simp only [pure, Except.pure, Except.ok.injEq] at hDN; subst hDN
          obtain ⟨wx, hfwx, hval⟩ := hN1 h
          have hfwr := myRequireDecodedWrite_ok hwr
          rw [hfwr] at hfwx; cases hfwx; exact hval
        · simp only [h, ↓reduceIte] at hDN
          have ⟨_, hDN⟩ := ex_throw_ite hDN
          simp only [pure, Except.pure, Except.ok.injEq] at hDN; subst hDN
          exact hN0 (by omega)
      have hExtEq : src.extent batchNU.toNat wCin.value.toNat hinU.toNat dinU.toNat winU.toNat =
          (hinU.toNat - 1) * dH + (wCin.value.toNat - 1) * dC + (dinU.toNat - 1) * dD +
          (batchNU.toNat - 1) * dN + alignUp (2 * winU.toNat) 64 := by
        rw [PeRedSrcPort.extent, hIsL2F, hEqH, hEqC, hEqD, hEqN]; rfl
      cases tgt with
      | surface s =>
        refine ⟨dramAccs0.push
          { resource := mySurfRes info s, lo := off
            hi := off + ((hinU.toNat - 1) * dH + (wCin.value.toNat - 1) * dC +
              (dinU.toNat - 1) * dD + (batchNU.toNat - 1) * dN + alignUp (2 * winU.toNat) 64)
            isWrite := false, port := .src1Dma }, _, ?_, hVer5⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl,
          by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
        · dsimp only; rw [hB1]; exact Nat.le_refl _
        · dsimp only; rw [hB1, hExtEq]; exact Nat.le_refl _
      | scratch sc =>
        refine ⟨dramAccs0.push
          { resource := .scratch, lo := off
            hi := off + ((hinU.toNat - 1) * dH + (wCin.value.toNat - 1) * dC +
              (dinU.toNat - 1) * dD + (batchNU.toNat - 1) * dN + alignUp (2 * winU.toNat) 64)
            isWrite := false, port := .src1Dma }, _, ?_, hVer5⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
        · dsimp only; rw [hB1]; exact Nat.le_refl _
        · dsimp only; rw [hB1, hExtEq]; exact Nat.le_refl _
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨d1, _, hD1Cov, hVer6⟩ := hDram1
  dsimp -zeta only [jpD1] at hVer6
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer6
  have hDram2 : ∃ (d2 : Array VerifiedDramAccess),
      (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
      (dst.target ≠ .l2 →
        ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
          a.isWrite = true ∧ a.lo ≤ dst.base ∧
          dst.base + dst.extent batchNU.toNat wCin.value.toNat ≤ a.hi) ∧
      jpD2 () d2 = Except.ok fp := by
    cases hRL2 : resIsL2 with
    | true =>
      have hNone := hResTgtL2 hRL2; rw [hNone] at hVer6
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hRL2)
      exact ⟨d1, fun _ hx => hx, fun hne => absurd (hResL2Ex hModeL2).1 hne, hVer6⟩
    | false =>
      obtain ⟨slot, tgt, off, hSome, hResT, hBR, hTgtMatch⟩ := hResTgtDma hRL2
      have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
      obtain ⟨_, _, hIsL2F, hC1, hC0, hN1, hN0, _⟩ := hResDmaEx hModeNe
      rw [hSome] at hVer6; dsimp -zeta only at hVer6
      obtain ⟨czTgt, _, hVer6⟩ := ex_bind_mf hVer6
      extract_lets -underBinder +onlyGivenNames jpCz at hVer6
      have hVer6cz : jpCz () = Except.ok fp := by
        cases czTgt <;> first | exact hVer6 | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer6
      dsimp -zeta only [jpCz] at hVer6cz
      obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6cz -- wResDep
      have ⟨_, hVer6⟩ := ex_throw_ite hVer6 -- barSlot
      obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6 -- code
      have ⟨_, hVer6⟩ := ex_throw_ite hVer6
      obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6 -- task
      have ⟨_, hVer6⟩ := ex_throw_ite hVer6
      obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6 -- direct
      have ⟨_, hVer6⟩ := ex_throw_ite hVer6
      obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6 -- wResFmt
      have ⟨_, hVer6⟩ := ex_throw_ite hVer6
      have ⟨_, hVer6⟩ := ex_throw_ite hVer6 -- off % 64
      obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6 -- vCheckOmitted resDmaRowStride
      extract_lets -underBinder +onlyGivenNames jpOutC at hVer6
      have hOutCEx : ∃ outC, dst.cStride = outC ∧ jpOutC outC = Except.ok fp := by
        by_cases hgt : wCin.value.toNat > 1
        · simp -zeta only [hgt, ↓reduceIte] at hVer6
          obtain ⟨wr, hwr, hVer6⟩ := ex_bind_mf hVer6
          have hfwr := myRequireDecodedWrite_ok hwr
          have ⟨_, hVer6⟩ := ex_throw_ite hVer6
          obtain ⟨v, hv, hVer6⟩ := ex_bind_mf hVer6; cases hv
          obtain ⟨wx, hfwx, hval⟩ := hC1 hgt
          rw [hfwr] at hfwx; cases hfwx
          exact ⟨wr.value.toNat, hval, hVer6⟩
        · simp -zeta only [hgt, ↓reduceIte] at hVer6
          obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6
          obtain ⟨v, hv, hVer6⟩ := ex_bind_mf hVer6; cases hv
          exact ⟨0, hC0 (by omega), hVer6⟩
      obtain ⟨outC, hEqC, hVer6⟩ := hOutCEx
      dsimp -zeta only [jpOutC] at hVer6
      extract_lets -underBinder +onlyGivenNames jpOutN at hVer6
      have hOutNEx : ∃ outN, dst.nStride = outN ∧ jpOutN outN = Except.ok fp := by
        by_cases hgt : batchNU.toNat > 1
        · simp -zeta only [hgt, ↓reduceIte] at hVer6
          obtain ⟨wr, hwr, hVer6⟩ := ex_bind_mf hVer6
          have hfwr := myRequireDecodedWrite_ok hwr
          have ⟨_, hVer6⟩ := ex_throw_ite hVer6
          obtain ⟨v, hv, hVer6⟩ := ex_bind_mf hVer6; cases hv
          obtain ⟨wx, hfwx, hval⟩ := hN1 hgt
          rw [hfwr] at hfwx; cases hfwx
          exact ⟨wr.value.toNat, hval, hVer6⟩
        · simp -zeta only [hgt, ↓reduceIte] at hVer6
          obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6
          obtain ⟨v, hv, hVer6⟩ := ex_bind_mf hVer6; cases hv
          exact ⟨0, hN0 (by omega), hVer6⟩
      obtain ⟨outN, hEqN, hVer6⟩ := hOutNEx
      dsimp -zeta only [jpOutN] at hVer6
      have ⟨_, hVer6⟩ := ex_throw_ite_prop hVer6 -- off + ext > cap
      have hExtEq : dst.extent batchNU.toNat wCin.value.toNat =
          (wCin.value.toNat - 1) * outC + (batchNU.toNat - 1) * outN + 64 := by
        rw [PeRedDstPort.extent, hIsL2F, hEqC, hEqN]; rfl
      cases tgt with
      | surface s =>
        refine ⟨d1.push
          { resource := mySurfRes info s, lo := off
            hi := off + ((wCin.value.toNat - 1) * outC + (batchNU.toNat - 1) * outN + 64)
            isWrite := true, port := .resDma
            coverage := _ },
          fun _ hx => mem_toList_push_left hx, ?_, hVer6⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl,
          by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
        · dsimp only; rw [hBR]; exact Nat.le_refl _
        · dsimp only; rw [hBR, hExtEq]; exact Nat.le_refl _
      | scratch sc =>
        refine ⟨d1.push
          { resource := .scratch, lo := off
            hi := off + ((wCin.value.toNat - 1) * outC + (batchNU.toNat - 1) * outN + 64)
            isWrite := true, port := .resDma
            coverage := _ },
          fun _ hx => mem_toList_push_left hx, ?_, hVer6⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
        · dsimp only; rw [hBR]; exact Nat.le_refl _
        · dsimp only; rw [hBR, hExtEq]; exact Nat.le_refl _
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨d2, hD12, hD2Cov, hVer7⟩ := hDram2
  dsimp -zeta only [jpD2] at hVer7
  obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer7 -- vVerifyKernelStageMulti
  obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer7 -- vVerifyOutputStageMulti
  have hFpEq : fp.l2Accesses = l2_2 ∧ fp.dramAccesses = d2 := by
    extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer7
    have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by split at hVer7 <;> split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl1; dsimp -zeta only [jpAl1] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl2 at hVer7
    have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by split at hVer7 <;> split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl2; dsimp -zeta only [jpAl2] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl3 at hVer7
    have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by split at hVer7 <;> split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl3; dsimp -zeta only [jpAl3] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl4 at hVer7
    have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl5 at hVer7
    have hAl5 : ∃ a, jpAl5 () a = Except.ok fp := by
      split at hVer7
      · extract_lets -underBinder +onlyGivenNames jp1 at hVer7
        have h1 : ∃ a, jp1 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
        obtain ⟨_, hVer7⟩ := h1; dsimp -zeta only [jp1] at hVer7
        extract_lets -underBinder +onlyGivenNames jp2 at hVer7
        have h2 : ∃ a, jp2 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
        obtain ⟨_, hVer7⟩ := h2; dsimp -zeta only [jp2] at hVer7
        extract_lets -underBinder +onlyGivenNames jp3 at hVer7
        have h3 : ∃ a, jp3 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
        obtain ⟨_, hVer7⟩ := h3; dsimp -zeta only [jp3] at hVer7
        split at hVer7 <;> exact ⟨_, hVer7⟩
      · extract_lets -underBinder +onlyGivenNames _a jp1 at hVer7
        have h1 : ∃ a, jp1 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
        obtain ⟨_, hVer7⟩ := h1; dsimp -zeta only [jp1] at hVer7
        extract_lets -underBinder +onlyGivenNames jp2 at hVer7
        have h2 : ∃ a, jp2 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
        obtain ⟨_, hVer7⟩ := h2; dsimp -zeta only [jp2] at hVer7
        extract_lets -underBinder +onlyGivenNames jp3 at hVer7
        have h3 : ∃ a, jp3 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
        obtain ⟨_, hVer7⟩ := h3; dsimp -zeta only [jp3] at hVer7
        split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl5; dsimp -zeta only [jpAl5] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl6 at hVer7
    have hAl6 : ∃ a, jpAl6 () a = Except.ok fp := by
      split at hVer7
      · extract_lets -underBinder +onlyGivenNames jp1 at hVer7
        have h1 : ∃ a, jp1 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
        obtain ⟨_, hVer7⟩ := h1; dsimp -zeta only [jp1] at hVer7
        split at hVer7 <;> exact ⟨_, hVer7⟩
      · extract_lets -underBinder +onlyGivenNames _a jp1 at hVer7
        have h1 : ∃ a, jp1 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
        obtain ⟨_, hVer7⟩ := h1; dsimp -zeta only [jp1] at hVer7
        split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl6; dsimp -zeta only [jpAl6] at hVer7
    extract_lets -underBinder +onlyGivenNames jpAl7 at hVer7
    have hAl7 : ∃ a, jpAl7 () a = Except.ok fp := by split at hVer7 <;> exact ⟨_, hVer7⟩
    obtain ⟨_, hVer7⟩ := hAl7; dsimp -zeta only [jpAl7] at hVer7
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
