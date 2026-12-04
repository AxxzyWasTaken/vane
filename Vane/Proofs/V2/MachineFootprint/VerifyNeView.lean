import Vane.Proofs.V2.MachineFootprint.VerifyCommon

/-!
# NE View Op-Family Footprint Containment (`verifyNeViewTaskMulti_footprint`)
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
theorem verifyNeViewTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    {known : List Nat} {fFn : UInt16 → UInt16}
    (hVer : verifyNeViewTaskMulti n hpNe hpPe info task = .ok fp)
    (hOne : decodeOneSrcOp info task.writes known true fFn = .ok op)
    (hKnown : known = neActRegs ∨ known = neActLutRegs ∨ known = neActLutShiftRegs)
    (hNeCom : ∀ wNC, task.writes.find? (fun w => w.byteAddr == regNeCommon) = some wNC →
      ∃ fU, decodeFieldChecked neCommonLayout wNC.value "F" = .ok fU ∧
        decodeFieldChecked neCommonLayout wNC.value "wide3x3" = .ok 0) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨hKn, c, h, w, th, src, dst, srcStage?, dstStage?, hDims, hTh, hSrc, hDst, hSS, hDS, rfl⟩ :=
    decodeOneSrcOp_extract hOne
  have hDinNone : task.writes.find? (fun x => x.byteAddr == regDin) = none :=
    find_eq_none_of_known_regs hKn (by rcases hKnown with rfl | rfl | rfl <;> decide)
  have hDoutNone : task.writes.find? (fun x => x.byteAddr == regDout) = none :=
    find_eq_none_of_known_regs hKn (by rcases hKnown with rfl | rfl | rfl <;> decide)
  have hS1DNone : task.writes.find? (fun x => x.byteAddr == regSrc1DmaDStride) = none :=
    find_eq_none_of_known_regs hKn (by rcases hKnown with rfl | rfl | rfl <;> decide)
  have hS1NNone : task.writes.find? (fun x => x.byteAddr == regSrc1DmaNStride) = none :=
    find_eq_none_of_known_regs hKn (by rcases hKnown with rfl | rfl | rfl <;> decide)
  have hResDNone : task.writes.find? (fun x => x.byteAddr == regResDmaDStride) = none :=
    find_eq_none_of_known_regs hKn (by rcases hKnown with rfl | rfl | rfl <;> decide)
  have hResNNone : task.writes.find? (fun x => x.byteAddr == regResDmaNStride) = none :=
    find_eq_none_of_known_regs hKn (by rcases hKnown with rfl | rfl | rfl <;> decide)
  unfold verifyNeViewTaskMulti at hVer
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
  obtain ⟨wDw, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTH, hThW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wNeCommon, hNCW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wNeTile, hNTW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wTargetCfg, _, hVer⟩ := ex_bind_mf hVer
  have hfWin := myRequireDecodedWrite_ok hWinW
  have hfHin := myRequireDecodedWrite_ok hHinW
  have hfCin := myRequireDecodedWrite_ok hCinW
  have hfTh := myRequireDecodedWrite_ok hThW
  have hfNC := myRequireDecodedWrite_ok hNCW
  have hfNT := myRequireDecodedWrite_ok hNTW
  obtain ⟨wU, hWU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨hU, hHU, hVer⟩ := ex_bind_mf hVer
  obtain ⟨woutU, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨houtU, _, hVer⟩ := ex_bind_mf hVer
  -- `dIn` = 1, `dOut` = 1, `batchN` = 1
  extract_lets -underBinder +onlyGivenNames houtV coutV jpDin at hVer
  have hVer1 : jpDin 1 = Except.ok fp := by
    change (match task.writes.find? (fun x => x.byteAddr == regDin) with | some wd => _ | none => pure 1 >>= jpDin) = Except.ok fp at hVer
    rw [hDinNone] at hVer
    obtain ⟨_, hP, hVer⟩ := ex_bind_mf hVer; cases hP; exact hVer
  dsimp -zeta only [jpDin] at hVer1
  extract_lets -underBinder +onlyGivenNames jpDout at hVer1
  have hVer2 : jpDout 1 = Except.ok fp := by
    change (match task.writes.find? (fun x => x.byteAddr == regDout) with | some wd => _ | none => pure 1 >>= jpDout) = Except.ok fp at hVer1
    rw [hDoutNone] at hVer1
    obtain ⟨_, hP, hVer1⟩ := ex_bind_mf hVer1; cases hP; exact hVer1
  dsimp -zeta only [jpDout] at hVer2
  extract_lets -underBinder +onlyGivenNames jpBN at hVer2
  have hVer3 : jpBN 1 = Except.ok fp := by
    change (match task.writes.find? (fun x => x.byteAddr == regBatchN) with | some wn => _ | none => pure 1 >>= jpBN) = Except.ok fp at hVer2
    cases hbn : task.writes.find? (fun x => x.byteAddr == regBatchN) with
    | none =>
      rw [hbn] at hVer2
      obtain ⟨_, hP, hVer2⟩ := ex_bind_mf hVer2; cases hP; exact hVer2
    | some wn =>
      rw [hbn] at hVer2; dsimp -zeta only at hVer2
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hBatchOne⟩ := decodeDims_extract hDims
      have hVal1 := hBatchOne wn hbn
      rw [hVal1] at hVer2
      obtain ⟨u, hu, hVer2⟩ := ex_bind_mf hVer2
      have hu1 : u = 1 := by
        have h1 : decodeFieldChecked (dim16Layout "BatchN") 1 "val" = .ok 1 := rfl
        rw [h1] at hu; cases hu; rfl
      subst hu1
      simp only [pure, Except.pure, bind, Except.bind, show (1 : UInt32).toNat = 1 from rfl] at hVer2
      exact hVer2
  dsimp -zeta only [jpBN] at hVer3
  obtain ⟨thU, hThU, hVer3⟩ := ex_bind_mf hVer3
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- dims pos
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- out == in
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- th range
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- targetCfg
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- kind
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- shPref
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- shMin
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- shMax
  obtain ⟨fU, hFU, hVer3⟩ := ex_bind_mf hVer3 -- F
  obtain ⟨tOutU, hTOutU, hVer3⟩ := ex_bind_mf hVer3 -- transposeOut
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- transposeWideGroup
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- kind
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- shifts
  -- Prove `tOutU = 0` and `fU = fU_nc` via `neCommonLayout_implies_neViewCommon`
  obtain ⟨fUNc, hFUNc, hWide0⟩ := hNeCom wNeCommon hfNC
  obtain ⟨hTOut0, hFViewEq⟩ := neCommonLayout_implies_neViewCommon hFUNc hWide0
  rw [hTOut0] at hTOutU; cases hTOutU
  rw [hFViewEq] at hFU; cases hFU
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- gotCode
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- gotCode
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- tWideBit
  obtain ⟨ocgU, hOcgU, hVer3⟩ := ex_bind_mf hVer3 -- ocg
  obtain ⟨fatU, hFatU, hVer3⟩ := ex_bind_mf hVer3 -- fat
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- wu
  have ⟨hOcgEq0, hVer3⟩ := ex_throw_ite hVer3 -- ocg != expOcg
  have hOcg0 : ocgU.toNat = 0 := by simpa using hOcgEq0
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- fat/wu
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- stripW
  dsimp -zeta only at hVer3
  extract_lets -underBinder +onlyGivenNames jpTCW at hVer3
  have hVer3t : jpTCW () = Except.ok fp := by simpa using hVer3
  dsimp -zeta only [jpTCW] at hVer3t
  obtain ⟨_, _, hVer3t⟩ := ex_bind_mf hVer3t -- wNeOp
  have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t
  obtain ⟨_, _, hVer3t⟩ := ex_bind_mf hVer3t -- wNeScale
  have ⟨_, hVer3t⟩ := ex_throw_ite hVer3t
  obtain ⟨wSrc1Cfg, hS1CfgW, hVer3t⟩ := ex_bind_mf hVer3t
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW
  obtain ⟨src1Cfg, hS1Cfg, hVer3t⟩ := ex_bind_mf hVer3t
  obtain ⟨m1V, hm1V⟩ : ∃ m1, decodeFieldChecked (portCfgMultiLayout "src1Cfg") wSrc1Cfg.value "mode" = .ok m1 := by
    obtain ⟨m1, hm1, _⟩ := ex_bind_mf hS1Cfg; exact ⟨m1, hm1⟩
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer3t
  have hVer3s : jpS2Cfg () = Except.ok fp := by
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp -zeta only [hFirst, ↓reduceIte] at hVer3t
      obtain ⟨_, _, hVer3t⟩ := ex_bind_mf hVer3t
      exact (ex_throw_ite hVer3t).2
    | false =>
      simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVer3t
      obtain ⟨⟨⟩, _, hVer3t⟩ := ex_bind_mf hVer3t
      exact hVer3t
  dsimp -zeta only [jpS2Cfg] at hVer3s
  obtain ⟨wResCfg, hResCfgW, hVer3s⟩ := ex_bind_mf hVer3s
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW
  obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer3s⟩ := ex_bind_mf hVer3s
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
  -- Match dims/th/ports
  obtain ⟨wW', winU', wH', hinU', wC', hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, _⟩ :=
    decodeDims_extract hDims
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  rw [hfWin] at hfW'; cases hfW'; rw [hWU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'
  rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  -- Step 5: resolve `src1DmaTarget?`, `resDmaTarget?`
  extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 jpS1Tgt at hVer3s
  obtain ⟨hS1IsL2, hVer3s⟩ := ex_ite_infer_cond hVer3s (b := (m1V == portModeL2)) (by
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
      simp -zeta only [hL2, ↓reduceIte] at hVer3s
      have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
      obtain ⟨⟨⟩, _, hVer3s⟩ := ex_bind_mf hVer3s
      obtain ⟨_, hP, hVer3s⟩ := ex_bind_mf hVer3s; cases hP
      have hEq := beq_iff_eq.mp hL2
      exact ⟨none, fun _ => rfl, fun hne => absurd hEq hne, hVer3s⟩
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer3s
      obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer3s⟩ := ex_bind_mf hVer3s
      obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
      have hNe := beq_eq_false_iff_ne.mp hL2
      obtain ⟨_, _, _, wLo', wHi', slot', tgt', hfLo', hfHi',
        hSLo', hSHi', hResT', hB1, hTgtMatch⟩ := hS1DmaEx hNe
      rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
      rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer3s
        have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
        obtain ⟨_, hP, hVer3s⟩ := ex_bind_mf hVer3s; cases hP
        exact ⟨some (slot, .surface s, off), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .surface s, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩,
          hVer3s⟩
      | scratch sc =>
        dsimp -zeta only at hVer3s
        have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
        have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
        obtain ⟨_, hP, hVer3s⟩ := ex_bind_mf hVer3s; cases hP
        exact ⟨some (slot, .scratch sc, off), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩,
          hVer3s⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer4⟩ := hS1TgtEx
  dsimp -zeta only [jpS1Tgt] at hVer4
  extract_lets -underBinder +onlyGivenNames jpResTgt at hVer4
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
      simp -zeta only [hRL2, ↓reduceIte] at hVer4
      have ⟨_, hVer4⟩ := ex_throw_ite hVer4
      obtain ⟨⟨⟩, _, hVer4⟩ := ex_bind_mf hVer4
      obtain ⟨_, hP, hVer4⟩ := ex_bind_mf hVer4; cases hP
      exact ⟨none, fun _ => rfl, (fun hc => by cases hc), hVer4⟩
    | false =>
      simp -zeta only [hRL2, Bool.false_eq_true, ↓reduceIte] at hVer4
      obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer4⟩ := ex_bind_mf hVer4
      obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
      have hNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
      obtain ⟨_, _, _, wLo', wHi', slot', tgt', hfLo', hfHi',
        hSLo', hSHi', hResT', hBR, hTgtMatch⟩ := hResDmaEx hNe
      rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
      rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer4
        have ⟨_, hVer4⟩ := ex_throw_ite hVer4
        dsimp -zeta only at hVer4
        extract_lets -underBinder +onlyGivenNames jpA1 at hVer4
        have hVer4a : jpA1 () = Except.ok fp := by
          split at hVer4
          · exact (ex_throw_ite hVer4).2
          · exact hVer4
        dsimp -zeta only [jpA1] at hVer4a
        obtain ⟨_, hP, hVer4a⟩ := ex_bind_mf hVer4a; cases hP
        exact ⟨some (slot, .surface s, off), (fun hc => by cases hc),
          fun _ => ⟨slot, .surface s, off, rfl, hResT, hBR.trans hOff.symm, hTgtMatch⟩,
          hVer4a⟩
      | scratch sc =>
        dsimp -zeta only at hVer4
        have ⟨_, hVer4⟩ := ex_throw_ite hVer4
        have ⟨_, hVer4⟩ := ex_throw_ite hVer4
        obtain ⟨_, hP, hVer4⟩ := ex_bind_mf hVer4; cases hP
        exact ⟨some (slot, .scratch sc, off), (fun hc => by cases hc),
          fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hBR.trans hOff.symm, hTgtMatch⟩,
          hVer4⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨resDmaTgt?, hResTgtL2, hResTgtDma, hVer5⟩ := hResTgtEx
  dsimp -zeta only [jpResTgt] at hVer5
  -- Step 6: L2 accesses (`src1`, `res`)
  extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer5
  obtain ⟨wSrc1Base, hS1BW, hVer5⟩ := ex_bind_mf hVer5
  obtain ⟨wSrc1Chs, hS1CW, hVer5⟩ := ex_bind_mf hVer5
  obtain ⟨wSrc1Row, hS1RW, hVer5⟩ := ex_bind_mf hVer5
  have hfS1B := myRequireDecodedWrite_ok hS1BW
  have hfS1C := myRequireDecodedWrite_ok hS1CW
  have hfS1R := myRequireDecodedWrite_ok hS1RW
  extract_lets -underBinder +onlyGivenNames s1L2B jpL2_1 at hVer5
  have hVer5 := (ex_ite_infer_cond hVer5 hS1IsL2).2
  have hL2_1 : ∃ (l2_1 : Array VerifiedL2Access),
      (src.target = .l2 →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.lo ≤ src.port.base ∧
          src.port.base + src.port.extent wCin.value.toNat hU.toNat wU.toNat ≤ a.hi) ∧
      (∀ r, srcStage? = some r →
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
      have hRowVal : wSrc1Row.value.toNat = wCin.value.toNat * (2 * alignUp wU.toNat 8) :=
        bne_eq_false_iff_eq.mp hRowEq
      refine ⟨l2Accs0.push
        { lo := s1L2B
          hi := s1L2B + alignUp (hU.toNat * (wCin.value.toNat * (2 * alignUp wU.toNat 8))) 64
          isWrite := false, role := .src1L2 }, ?_, ?_, hVer5⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, by simp [s1L2B, hB], ?_⟩
        rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [s1L2B]
      · intro r hr
        have hNone := (decodeSrcStage_props hSS).1 hTgtL2
        rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer5
      obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
      obtain ⟨_, _, hVer5⟩ := ex_bind_mf hVer5
      have ⟨_, hVer5⟩ := ex_throw_ite hVer5
      have ⟨_, hVer5⟩ := ex_throw_ite hVer5
      have ⟨_, hVer5⟩ := ex_throw_ite hVer5
      have hModeNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
      have hTgtNe := (hS1DmaEx hModeNe).2.1
      refine ⟨l2Accs0.push
        { lo := s1L2B
          hi := s1L2B + thU.toNat * wSrc1Row.value.toNat
          isWrite := true, role := .src1Stage }, ?_, ?_, hVer5⟩
      · intro hEq; exact absurd hEq hTgtNe
      · intro r hr
        obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
        rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [s1L2B, hLo], ?_⟩
        rw [hHi]; simp [s1L2B]
  obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer6⟩ := hL2_1
  dsimp -zeta only [jpL2_1] at hVer6
  obtain ⟨wResBase, hResBW, hVer6⟩ := ex_bind_mf hVer6
  have hfResB := myRequireDecodedWrite_ok hResBW
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_2 at hVer6
  have hL2_2 : ∃ (l2_2 : Array VerifiedL2Access),
      (∀ x ∈ l2_1.toList, x ∈ l2_2.toList) ∧
      (dst.target = .l2 →
        ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
          dst.port.base + dst.port.extent wCin.value.toNat hU.toNat wU.toNat ≤ a.hi) ∧
      (∀ r, dstStage? = some r →
        ∃ a ∈ l2_2.toList, l2OpTouches (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      jpL2_2 () l2_2 = Except.ok fp := by
    cases hL2 : resIsL2 with
    | true =>
      simp -zeta only [hL2, ↓reduceIte] at hVer6
      obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6
      obtain ⟨wResChs, hRCW, hVer6⟩ := ex_bind_mf hVer6
      obtain ⟨wResRow, hRRW, hVer6⟩ := ex_bind_mf hVer6
      have hfRC := myRequireDecodedWrite_ok hRCW
      have hfRR := myRequireDecodedWrite_ok hRRW
      have ⟨_, hVer6⟩ := ex_throw_ite hVer6
      have ⟨hRowEq, hVer6⟩ := ex_throw_ite hVer6
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hL2)
      obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hResL2Ex hModeL2
      rw [hfResB] at hfB'; cases hfB'; rw [hfRC] at hfC'; cases hfC'; rw [hfRR] at hfR'; cases hfR'
      have hRowVal : wResRow.value.toNat = wCin.value.toNat * (2 * alignUp wU.toNat 8) :=
        bne_eq_false_iff_eq.mp hRowEq
      refine ⟨l2_1.push
        { lo := resL2B
          hi := resL2B + alignUp (hU.toNat * (wCin.value.toNat * (2 * alignUp wU.toNat 8))) 64
          isWrite := true, role := .resL2 },
        fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer6⟩
      · intro _
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hB], ?_⟩
        rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [resL2B]
      · intro r hr
        have hNone := (decodeResStage_props hDS).1 hTgtL2
        rw [hNone] at hr; cases hr
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer6
      have ⟨_, hVer6⟩ := ex_throw_ite hVer6
      have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2)
      have hTgtNe := (hResDmaEx hModeNe).2.1
      cases hDir : direct with
      | true =>
        simp -zeta only [hDir, ↓reduceIte] at hVer6
        obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6
        have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
        refine ⟨l2_1.push
          { lo := resL2B
            hi := resL2B + ((1 : Nat) <<< (fU.toNat + ocgU.toNat + fatU.toNat)) * 512
            isWrite := true, role := .resStage },
          fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer6⟩
        · intro hEq; exact absurd hEq hTgtNe
        · intro r hr
          obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
            decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
          rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
          rw [hfResB] at hfB'; cases hfB'
          obtain ⟨wNC', fU', wNT', fatU', hfNC', hF', hfNT', hFat', hHi⟩ := hD1 hDir1
          rw [hfNC] at hfNC'; cases hfNC'; rw [hFUNc] at hF'; cases hF'
          rw [hfNT] at hfNT'; cases hfNT'; rw [hFatU] at hFat'; cases hFat'
          refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
          rw [hHi, hOcg0]; simp [resL2B]
      | false =>
        simp -zeta only [hDir, Bool.false_eq_true, ↓reduceIte] at hVer6
        have ⟨_, hVer6⟩ := ex_throw_ite_prop hVer6 -- dOut > 1
        dsimp -zeta only at hVer6
        obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
        obtain ⟨wResRow, hRRW, hVer6⟩ := ex_bind_mf hVer6
        obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
        obtain ⟨_, _, hVer6⟩ := ex_bind_mf hVer6
        have hfRR := myRequireDecodedWrite_ok hRRW
        have ⟨_, hVer6⟩ := ex_throw_ite hVer6
        have ⟨_, hVer6⟩ := ex_throw_ite hVer6
        have ⟨_, hVer6⟩ := ex_throw_ite hVer6
        have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hDir)
        refine ⟨l2_1.push
          { lo := resL2B
            hi := resL2B + thU.toNat * wResRow.value.toNat
            isWrite := true, role := .resStage },
          fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer6⟩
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
  obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer7⟩ := hL2_2
  dsimp -zeta only [jpL2_2] at hVer7
  obtain ⟨⟨⟩, _, hVer7⟩ := ex_bind_mf hVer7 -- vCheckTaskL2Accesses
  -- Step 7: DMA accesses (`src1Dma`, `resDma`) with exact `ane_hx_dma_tile` bounds
  extract_lets -underBinder +onlyGivenNames chkStride jpD1 at hVer7
  have hChkSome : ∀ (dim addr : Nat) (nm dirLbl : String) (wr : DecodedWrite) (sv : Nat),
      task.writes.find? (fun x => x.byteAddr == addr) = some wr →
      chkStride dim addr nm dirLbl = .ok sv → sv = wr.value.toNat := by
    intro dim addr nm dirLbl wr sv hfind hchk
    change (match task.writes.find? (fun x => x.byteAddr == addr) with
      | some wr =>
        if wr.value.toNat % 64 != 0 then throw _
        else if dim > 1 && wr.value.toNat == 0 then throw _
        else pure wr.value.toNat
      | none => _) = Except.ok sv at hchk
    rw [hfind] at hchk; dsimp only at hchk
    split at hchk
    · simp [throw, throwThe, MonadExceptOf.throw] at hchk
    · split at hchk
      · simp [throw, throwThe, MonadExceptOf.throw] at hchk
      · simp only [pure, Except.pure, Except.ok.injEq] at hchk; exact hchk.symm
  have hChkNone1 : ∀ (addr : Nat) (nm dirLbl : String) (sv : Nat),
      task.writes.find? (fun x => x.byteAddr == addr) = none →
      chkStride 1 addr nm dirLbl = .ok sv → sv = 0 := by
    intro addr nm dirLbl sv hfind hchk
    change (match task.writes.find? (fun x => x.byteAddr == addr) with
      | some _ => _
      | none => _) = Except.ok sv at hchk
    rw [hfind] at hchk; dsimp only at hchk
    simp only [show ¬(1 > 1) by omega, ↓reduceIte,
      pure, Except.pure, bind, Except.bind, Except.ok.injEq] at hchk
    exact hchk.symm
  have hDram1 : ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
      (src.target ≠ .l2 →
        ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
          a.isWrite = false ∧ a.lo ≤ src.port.base ∧ src.port.base + src.port.extent wCin.value.toNat hU.toNat wU.toNat ≤ a.hi) ∧
      jpD1 () d1 sy1 = Except.ok fp := by
    by_cases hMode : m1V = portModeL2
    · have hNone := hS1TgtL2 hMode; rw [hNone] at hVer7
      exact ⟨dramAccs0, sync0, fun hne => absurd (hS1L2Ex hMode).1 hne, hVer7⟩
    · obtain ⟨slot, tgt, off, hSome, hResT, hB1, hTgtMatch⟩ := hS1TgtDma hMode
      rw [hSome] at hVer7; dsimp -zeta only at hVer7
      obtain ⟨⟨_, _⟩, _, hVer7⟩ := ex_bind_mf hVer7
      obtain ⟨_, _, hVer7⟩ := ex_bind_mf hVer7
      have ⟨_, hVer7⟩ := ex_throw_ite hVer7
      have ⟨hOffMod, hVer7⟩ := ex_throw_ite hVer7
      have hOff64 : off % 64 = 0 := bne_eq_false_iff_eq.mp hOffMod
      obtain ⟨inR, hInR, hVer7⟩ := ex_bind_mf hVer7
      obtain ⟨inP, hInP, hVer7⟩ := ex_bind_mf hVer7
      obtain ⟨inD, hInD, hVer7⟩ := ex_bind_mf hVer7
      obtain ⟨inN, hInN, hVer7⟩ := ex_bind_mf hVer7
      obtain ⟨hLay1, hRowS1, hPlS1⟩ := (hS1DmaEx hMode).2.2.1
      have hInRTerm : (hU.toNat - 1) * inR = (hU.toNat - 1) * src.port.rowStride := by
        cases hRw : task.writes.find? (fun x => x.byteAddr == regSrc1DmaRowStride) with
        | some wr => rw [hRw] at hRowS1; rw [hChkSome _ _ _ _ wr inR hRw hInR, hRowS1]
        | none => rw [hRw] at hRowS1; rw [hRowS1.1]; simp
      have hInPTerm : (wCin.value.toNat - 1) * inP = (wCin.value.toNat - 1) * src.port.chanStride := by
        cases hPl : task.writes.find? (fun x => x.byteAddr == regSrc1DmaPlaneStride) with
        | some wp => rw [hPl] at hPlS1; rw [hChkSome _ _ _ _ wp inP hPl hInP, hPlS1]
        | none => rw [hPl] at hPlS1; rw [hPlS1.1]; simp
      have hInDEq := hChkNone1 _ _ _ inD hS1DNone hInD
      have hInNEq := hChkNone1 _ _ _ inN hS1NNone hInN
      extract_lets -underBinder +onlyGivenNames rawInExt alignedInEnd jpInBnd at hVer7
      have ⟨_, hVer7⟩ := ex_throw_ite_prop hVer7
      dsimp -zeta only [jpInBnd] at hVer7
      have hEndEq : alignedInEnd =
          off + src.port.extent wCin.value.toNat hU.toNat wU.toNat := by
        change alignUp (off + (2 * wU.toNat + (hU.toNat - 1) * inR + (wCin.value.toNat - 1) * inP + (1 - 1) * inD + (1 - 1) * inN)) 64 = _
        rw [hInRTerm, hInPTerm, hInDEq, hInNEq, alignUp64_add_left hOff64, MemPort.extent, hLay1]
        simp
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer7
        refine ⟨dramAccs0.push
          { resource := mySurfRes info s, lo := off
            hi := alignedInEnd
            isWrite := false, port := .src1Dma }, _, ?_, hVer7⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
        · rw [hB1]; exact Nat.le_refl _
        · rw [hB1, hEndEq]; exact Nat.le_refl _
      | scratch sc =>
        dsimp -zeta only at hVer7
        refine ⟨dramAccs0.push
          { resource := .scratch, lo := off
            hi := alignedInEnd
            isWrite := false, port := .src1Dma }, _, ?_, hVer7⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
        · rw [hB1]; exact Nat.le_refl _
        · rw [hB1, hEndEq]; exact Nat.le_refl _
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨d1, _, hD1Cov, hVer8⟩ := hDram1
  dsimp -zeta only [jpD1] at hVer8
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer8
  have hDram2 : ∃ (d2 : Array VerifiedDramAccess),
      (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
      (dst.target ≠ .l2 →
        ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
          a.isWrite = true ∧ a.lo ≤ dst.port.base ∧ dst.port.base + dst.port.extent wCin.value.toNat hU.toNat wU.toNat ≤ a.hi) ∧
      jpD2 () d2 = Except.ok fp := by
    cases hRL2 : resIsL2 with
    | true =>
      have hNone := hResTgtL2 hRL2; rw [hNone] at hVer8
      have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hRL2)
      exact ⟨d1, fun _ hx => hx, fun hne => absurd (hResL2Ex hModeL2).1 hne, hVer8⟩
    | false =>
      obtain ⟨slot, tgt, off, hSome, hResT, hBR, hTgtMatch⟩ := hResTgtDma hRL2
      rw [hSome] at hVer8; dsimp -zeta only at hVer8
      obtain ⟨czTgt, _, hVer8⟩ := ex_bind_mf hVer8
      extract_lets -underBinder +onlyGivenNames jpCz at hVer8
      have hVer8cz : jpCz () = Except.ok fp := by
        cases czTgt <;> first | exact hVer8 | simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer8
      dsimp -zeta only [jpCz] at hVer8cz
      obtain ⟨_, _, hVer8⟩ := ex_bind_mf hVer8cz
      have ⟨_, hVer8⟩ := ex_throw_ite hVer8
      obtain ⟨_, _, hVer8⟩ := ex_bind_mf hVer8
      have ⟨_, hVer8⟩ := ex_throw_ite hVer8
      obtain ⟨_, _, hVer8⟩ := ex_bind_mf hVer8
      have ⟨_, hVer8⟩ := ex_throw_ite hVer8
      obtain ⟨_, _, hVer8⟩ := ex_bind_mf hVer8
      have ⟨_, hVer8⟩ := ex_throw_ite hVer8
      obtain ⟨_, _, hVer8⟩ := ex_bind_mf hVer8
      have ⟨_, hVer8⟩ := ex_throw_ite hVer8
      have ⟨hOffMod, hVer8⟩ := ex_throw_ite hVer8
      have hOff64 : off % 64 = 0 := bne_eq_false_iff_eq.mp hOffMod
      obtain ⟨outR, hOutR, hVer8⟩ := ex_bind_mf hVer8
      obtain ⟨outP, hOutP, hVer8⟩ := ex_bind_mf hVer8
      obtain ⟨outD, hOutD, hVer8⟩ := ex_bind_mf hVer8
      obtain ⟨outN, hOutN, hVer8⟩ := ex_bind_mf hVer8
      obtain ⟨hLayR, hRowSR, hPlSR⟩ := (hResDmaEx (beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2))).2.2.1
      have hOutRTerm : (hU.toNat - 1) * outR = (hU.toNat - 1) * dst.port.rowStride := by
        cases hRw : task.writes.find? (fun x => x.byteAddr == regResDmaRowStride) with
        | some wr => rw [hRw] at hRowSR; rw [hChkSome _ _ _ _ wr outR hRw hOutR, hRowSR]
        | none => rw [hRw] at hRowSR; rw [hRowSR.1]; simp
      have hOutPTerm : (wCin.value.toNat - 1) * outP = (wCin.value.toNat - 1) * dst.port.chanStride := by
        cases hPl : task.writes.find? (fun x => x.byteAddr == regResDmaPlaneStride) with
        | some wp => rw [hPl] at hPlSR; rw [hChkSome _ _ _ _ wp outP hPl hOutP, hPlSR]
        | none => rw [hPl] at hPlSR; rw [hPlSR.1]; simp
      have hOutDEq := hChkNone1 _ _ _ outD hResDNone hOutD
      have hOutNEq := hChkNone1 _ _ _ outN hResNNone hOutN
      extract_lets -underBinder +onlyGivenNames rawK alK jpK at hVer8
      have ⟨_, hVer8⟩ := ex_throw_ite_prop hVer8 -- kernel bound
      dsimp -zeta only [jpK] at hVer8
      extract_lets -underBinder +onlyGivenNames rawA alA jpA at hVer8
      have ⟨_, hVer8⟩ := ex_throw_ite_prop hVer8 -- actual bound
      dsimp -zeta only [jpA] at hVer8
      extract_lets -underBinder +onlyGivenNames outCov at hVer8
      have hEndEq : alA =
          off + dst.port.extent wCin.value.toNat hU.toNat wU.toNat := by
        change alignUp (off + (2 * wU.toNat + (hU.toNat - 1) * outR + (wCin.value.toNat - 1) * outP + (1 - 1) * outD + (1 - 1) * outN)) 64 = _
        rw [hOutRTerm, hOutPTerm, hOutDEq, hOutNEq, alignUp64_add_left hOff64, MemPort.extent, hLayR]
        simp
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer8
        refine ⟨d1.push
          { resource := mySurfRes info s, lo := off
            hi := alA
            isWrite := true, port := .resDma
            coverage := outCov },
          fun _ hx => mem_toList_push_left hx, ?_, hVer8⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
        · rw [hBR]; exact Nat.le_refl _
        · rw [hBR, hEndEq]; exact Nat.le_refl _
      | scratch sc =>
        dsimp -zeta only at hVer8
        refine ⟨d1.push
          { resource := .scratch, lo := off
            hi := alA
            isWrite := true, port := .resDma
            coverage := outCov },
          fun _ hx => mem_toList_push_left hx, ?_, hVer8⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; rfl, rfl, ?_, ?_⟩
        · rw [hBR]; exact Nat.le_refl _
        · rw [hBR, hEndEq]; exact Nat.le_refl _
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨d2, hD12, hD2Cov, hVer9⟩ := hDram2
  dsimp -zeta only [jpD2] at hVer9
  obtain ⟨⟨⟩, _, hVer9⟩ := ex_bind_mf hVer9 -- vVerifyKernelStageMulti
  obtain ⟨⟨⟩, _, hVer9⟩ := ex_bind_mf hVer9 -- vVerifyOutputStageMulti
  have hFpEq : fp.l2Accesses = l2_2 ∧ fp.dramAccesses = d2 := by
    extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer9
    have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hAl1; dsimp -zeta only [jpAl1] at hVer9
    extract_lets -underBinder +onlyGivenNames jpAl2 at hVer9
    have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hAl2; dsimp -zeta only [jpAl2] at hVer9
    extract_lets -underBinder +onlyGivenNames jpAl3 at hVer9
    have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by
      split at hVer9
      · exact ⟨_, hVer9⟩
      · split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hAl3; dsimp -zeta only [jpAl3] at hVer9
    extract_lets -underBinder +onlyGivenNames jpAl4 at hVer9
    have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by split at hVer9 <;> exact ⟨_, hVer9⟩
    obtain ⟨_, hVer9⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer9
    obtain ⟨⟨⟩, _, hPureFp⟩ := ex_bind_mf hVer9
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
