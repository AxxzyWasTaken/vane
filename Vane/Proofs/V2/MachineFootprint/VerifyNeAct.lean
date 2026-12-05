import Vane.Proofs.V2.MachineFootprint.VerifyCommon

/-!
# NE Activation Op-Family Footprint Containment (`verifyNeActTaskMulti_footprint`)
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

set_option maxHeartbeats 600000 in
theorem verifyNeActTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {kBytes? : Option ByteArray} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    {known : List Nat} {fFn : UInt16 → UInt16}
    (hVer : verifyNeActTaskMulti n hpNe hpPe info task kBytes? = .ok fp)
    (hOne : decodeOneSrcOp info task.writes known true fFn = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  obtain ⟨_, c, h, w, th, src, dst, srcStage?, dstStage?, hDims, hTh, hSrc, hDst, hSS, hDS, rfl⟩ :=
    decodeOneSrcOp_extract hOne
  have ⟨hc0, hh0, _⟩ := decodeDims_pos hDims
  have ⟨hsSrc, _⟩ := decodeSrcMemPort_props hSrc
  have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
  unfold verifyNeActTaskMulti at hVer
  obtain ⟨⟨taskId, _, h7⟩, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨⟨⟩, _, hVer⟩ := ex_bind_mf hVer -- vCheckNoDuplicateWrites
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- convCfg omitted
  obtain ⟨wDw, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨_, _, hVer⟩ := ex_bind_mf hVer -- perGroupIn
  have ⟨_, hVer⟩ := ex_throw_ite hVer -- perGroupIn == 1
  obtain ⟨wWin, hWinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHin, hHinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCin, hCinW, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wWout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wHout, _, hVer⟩ := ex_bind_mf hVer
  obtain ⟨wCout, _, hVer⟩ := ex_bind_mf hVer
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
  extract_lets -underBinder +onlyGivenNames jpBatch at hVer
  have hVer1 : jpBatch () = Except.ok fp := by
    split at hVer
    · exact (ex_throw_ite hVer).2
    · exact hVer
  dsimp -zeta only [jpBatch] at hVer1
  obtain ⟨wU, hWU, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨hU, hHU, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨woutU, _, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨houtU, _, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨thU, hThU, hVer1⟩ := ex_bind_mf hVer1
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- dims pos
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- out == in
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- th range
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- targetCfg
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- kind
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- shPref
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- shMin
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- shMax
  obtain ⟨fU, hFU, hVer1⟩ := ex_bind_mf hVer1 -- F
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- wide3x3
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- kind/wide3x3
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- shifts
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- ocg
  obtain ⟨fatU, hFatU, hVer1⟩ := ex_bind_mf hVer1 -- fat
  obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1 -- wu
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- ocg == 0
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- fat/wu
  have ⟨_, hVer1⟩ := ex_throw_ite hVer1 -- stripW
  obtain ⟨wSrc1Cfg, hS1CfgW, hVer1⟩ := ex_bind_mf hVer1
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW
  obtain ⟨src1Cfg, hS1Cfg, hVer1⟩ := ex_bind_mf hVer1
  obtain ⟨m1V, hm1V⟩ : ∃ m1, decodeFieldChecked (portCfgMultiLayout "src1Cfg") wSrc1Cfg.value "mode" = .ok m1 := by
    obtain ⟨m1, hm1, _⟩ := ex_bind_mf hS1Cfg; exact ⟨m1, hm1⟩
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer1
  have hVer1b : jpS2Cfg () = Except.ok fp := by
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp -zeta only [hFirst, ↓reduceIte] at hVer1
      obtain ⟨_, _, hVer1⟩ := ex_bind_mf hVer1
      exact (ex_throw_ite hVer1).2
    | false =>
      simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVer1
      obtain ⟨⟨⟩, _, hVer1⟩ := ex_bind_mf hVer1
      exact hVer1
  dsimp -zeta only [jpS2Cfg] at hVer1b
  obtain ⟨wResCfg, hResCfgW, hVer1b⟩ := ex_bind_mf hVer1b
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW
  obtain ⟨⟨resIsL2, direct⟩, hResCfg, hVer1b⟩ := ex_bind_mf hVer1b
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
  -- Match dims, th, ports
  obtain ⟨wW', winU', wH', hinU', wC', hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, _⟩ :=
    decodeDims_extract hDims
  rw [hfWin] at hfW'; cases hfW'; rw [hWU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  -- Step 5: resolve `src1DmaTarget?`, `resDmaTarget?`
  extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 jpS1Tgt at hVer1b
  obtain ⟨hS1IsL2, hVer1b⟩ := ex_ite_infer_cond hVer1b (b := (m1V == portModeL2)) (by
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
      simp -zeta only [hL2, ↓reduceIte] at hVer1b
      obtain ⟨⟨⟩, _, hVer1b⟩ := ex_bind_mf hVer1b
      obtain ⟨_, hP, hVer1b⟩ := ex_bind_mf hVer1b; cases hP
      have hEq := beq_iff_eq.mp hL2
      exact ⟨none, fun _ => rfl, fun hne => absurd hEq hne, hVer1b⟩
    | false =>
      simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer1b
      obtain ⟨⟨slot, tgt, off, _⟩, hBp, hVer1b⟩ := ex_bind_mf hVer1b
      obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := myResolveBasePair_ok hBp
      have hNe := beq_eq_false_iff_ne.mp hL2
      obtain ⟨_, _, _, wLo', wHi', slot', tgt', hfLo', hfHi',
        hSLo', hSHi', hResT', hB1, hTgtMatch⟩ := hS1DmaEx hNe
      rw [hfLo] at hfLo'; cases hfLo'; rw [hfHi] at hfHi'; cases hfHi'
      rw [hSLo] at hSLo'; cases hSLo'; rw [hResT] at hResT'; cases hResT'
      cases tgt with
      | surface s =>
        dsimp -zeta only at hVer1b
        have ⟨_, hVer1b⟩ := ex_throw_ite hVer1b
        have ⟨_, hVer1b⟩ := ex_throw_ite hVer1b
        have ⟨_, hVer1b⟩ := ex_throw_ite hVer1b
        obtain ⟨_, hP, hVer1b⟩ := ex_bind_mf hVer1b; cases hP
        exact ⟨some (slot, .surface s, off), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .surface s, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩,
          hVer1b⟩
      | scratch sc =>
        dsimp -zeta only at hVer1b
        have ⟨_, hVer1b⟩ := ex_throw_ite hVer1b
        have ⟨_, hVer1b⟩ := ex_throw_ite hVer1b
        obtain ⟨_, hP, hVer1b⟩ := ex_bind_mf hVer1b; cases hP
        exact ⟨some (slot, .scratch sc, off), fun heq => absurd heq hNe,
          fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hB1.trans hOff.symm, hTgtMatch⟩,
          hVer1b⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch
  obtain ⟨src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer2⟩ := hS1TgtEx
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
  -- Step 6: skip NE act mode, input shift, kernelStage, standalone LUT (yielding `d0`)
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- wNeOp
  obtain ⟨noShiftBit, _, hVer3⟩ := ex_bind_mf hVer3
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- reluBit
  obtain ⟨lutBit, _, hVer3⟩ := ex_bind_mf hVer3
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- relu && lut
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- wNeScale
  obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3 -- neScaleVal
  have ⟨_, hVer3⟩ := ex_throw_ite hVer3 -- !hasLut && neScaleVal != 1.0
  dsimp -zeta only at hVer3
  extract_lets -underBinder +onlyGivenNames jpShift at hVer3
  have hVer3s : jpShift () = Except.ok fp := by
    cases hNS : (noShiftBit == 0) with
    | true =>
      simp -zeta only [hNS, ↓reduceIte] at hVer3
      have ⟨_, hVer3⟩ := ex_throw_ite hVer3
      obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3
      obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3
      have ⟨_, hVer3⟩ := ex_throw_ite hVer3
      obtain ⟨_, _, hVer3⟩ := ex_bind_mf hVer3
      obtain ⟨⟨⟩, _, hVer3⟩ := ex_bind_mf hVer3
      exact hVer3
    | false =>
      simp -zeta only [hNS, Bool.false_eq_true, ↓reduceIte] at hVer3
      obtain ⟨⟨⟩, _, hVer3⟩ := ex_bind_mf hVer3
      exact hVer3
  dsimp -zeta only [jpShift] at hVer3s
  obtain ⟨⟨⟩, _, hVer3s⟩ := ex_bind_mf hVer3s -- vVerifyKernelStageMulti
  extract_lets -underBinder +onlyGivenNames jpLut at hVer3s
  have hLutEx : ∃ d0 : Array VerifiedDramAccess, jpLut () d0 = Except.ok fp := by
    cases hL : (lutBit == 1) with
    | true =>
      simp -zeta only [hL, ↓reduceIte] at hVer3s
      obtain ⟨_, _, hVer3s⟩ := ex_bind_mf hVer3s -- wNeCfg
      have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
      obtain ⟨_, _, hVer3s⟩ := ex_bind_mf hVer3s -- wLutCfg
      obtain ⟨_, _, hVer3s⟩ := ex_bind_mf hVer3s -- lEn
      obtain ⟨_, _, hVer3s⟩ := ex_bind_mf hVer3s -- lOn20
      obtain ⟨_, _, hVer3s⟩ := ex_bind_mf hVer3s -- lTask
      have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
      obtain ⟨_, _, hVer3s⟩ := ex_bind_mf hVer3s -- wLutSize
      have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s
      obtain ⟨⟨_, lutTgt, _, _⟩, _, hVer3s⟩ := ex_bind_mf hVer3s -- resolveBasePair
      extract_lets -underBinder +onlyGivenNames jpKSec at hVer3s
      have hKSec : ∃ kSec, jpKSec kSec = Except.ok fp := by
        cases lutTgt with
        | kernel ks =>
          dsimp -zeta only at hVer3s
          obtain ⟨_, hP, hVer3s⟩ := ex_bind_mf hVer3s; cases hP
          exact ⟨ks, hVer3s⟩
        | _ => simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer3s
      obtain ⟨kSec, hVer3s⟩ := hKSec
      dsimp -zeta only [jpKSec] at hVer3s
      have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s -- reloc
      dsimp -zeta only at hVer3s
      have ⟨_, hVer3s⟩ := ex_throw_ite hVer3s -- % 64
      dsimp -zeta only at hVer3s
      have ⟨_, hVer3s⟩ := ex_throw_ite_prop hVer3s -- <= kSec.size
      dsimp -zeta only at hVer3s
      extract_lets -underBinder +onlyGivenNames jpKb at hVer3s
      have hKb : jpKb () = Except.ok fp := by
        cases kBytes? with
        | none => exact hVer3s
        | some kb =>
          dsimp -zeta only at hVer3s
          obtain ⟨⟨⟩, _, hVer3s⟩ := ex_bind_mf hVer3s
          exact hVer3s
      dsimp -zeta only [jpKb] at hKb
      exact ⟨_, hKb⟩
    | false =>
      simp -zeta only [hL, Bool.false_eq_true, ↓reduceIte] at hVer3s
      obtain ⟨⟨⟩, _, hVer3s⟩ := ex_bind_mf hVer3s
      exact ⟨dramAccs0, hVer3s⟩
  obtain ⟨d0, hVer4⟩ := hLutEx
  dsimp -zeta only [jpLut] at hVer4
  -- Step 7: L2 accesses (`src1`, `res`)
  extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer4
  obtain ⟨wSrc1Base, hS1BW, hVer4⟩ := ex_bind_mf hVer4
  obtain ⟨wSrc1Chs, hS1CW, hVer4⟩ := ex_bind_mf hVer4
  obtain ⟨wSrc1Row, hS1RW, hVer4⟩ := ex_bind_mf hVer4
  have hfS1B := myRequireDecodedWrite_ok hS1BW
  have hfS1C := myRequireDecodedWrite_ok hS1CW
  have hfS1R := myRequireDecodedWrite_ok hS1RW
  extract_lets -underBinder +onlyGivenNames s1L2B jpL2_1 at hVer4
  have hVer4 := (ex_ite_infer_cond hVer4 hS1IsL2).2
  have hL2_1 : ∃ (l2_1 : Array VerifiedL2Access),
      (src.target = .l2 →
        ∃ a ∈ l2_1.toList, l2OpTouches (.s1 t) a ∧ a.lo ≤ src.port.base ∧
          src.port.base + src.port.extent wCin.value.toNat hU.toNat wU.toNat ≤ a.hi) ∧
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
      have hRowVal : wSrc1Row.value.toNat = wCin.value.toNat * (2 * alignUp wU.toNat 8) :=
        bne_eq_false_iff_eq.mp hRowEq
      refine ⟨l2Accs0.push
        { lo := s1L2B
          hi := s1L2B + alignUp (hU.toNat * (wCin.value.toNat * (2 * alignUp wU.toNat 8))) 64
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
      have ⟨_, hVer4⟩ := ex_throw_ite hVer4
      have ⟨_, hVer4⟩ := ex_throw_ite hVer4
      have ⟨_, hVer4⟩ := ex_throw_ite hVer4
      have hModeNe : m1V ≠ portModeL2 := beq_eq_false_iff_ne.mp hL2
      have hTgtNe := (hS1DmaEx hModeNe).2.1
      refine ⟨l2Accs0.push
        { lo := s1L2B
          hi := s1L2B + thU.toNat * wSrc1Row.value.toNat
          isWrite := true, role := .src1Stage }, ?_, ?_, hVer4⟩
      · intro hEq; exact absurd hEq hTgtNe
      · intro r hr
        obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
        rw [hfS1B] at hfB'; cases hfB'; rw [hfS1R] at hfR'; cases hfR'
        refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [s1L2B, hLo], ?_⟩
        rw [hHi]; simp [s1L2B]
  obtain ⟨l2_1, hL2_1_res, hL2_1_stg, hVer5⟩ := hL2_1
  dsimp -zeta only [jpL2_1] at hVer5
  obtain ⟨wResBase, hResBW, hVer5⟩ := ex_bind_mf hVer5
  have hfResB := myRequireDecodedWrite_ok hResBW
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_2 at hVer5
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
      have hRowVal : wResRow.value.toNat = wCin.value.toNat * (2 * alignUp wU.toNat 8) :=
        bne_eq_false_iff_eq.mp hRowEq
      refine ⟨l2_1.push
        { lo := resL2B
          hi := resL2B + alignUp (hU.toNat * (wCin.value.toNat * (2 * alignUp wU.toNat 8))) 64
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
      have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2)
      have hTgtNe := (hResDmaEx hModeNe).2.1
      cases hDir : direct with
      | true =>
        simp -zeta only [hDir, ↓reduceIte] at hVer5
        obtain ⟨⟨⟩, _, hVer5⟩ := ex_bind_mf hVer5
        have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
        refine ⟨l2_1.push
          { lo := resL2B
            hi := resL2B + ((1 : Nat) <<< (fU.toNat + fatU.toNat)) * 512
            isWrite := true, role := .resStage },
          fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer5⟩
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
            decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
          rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
          rw [hfResB] at hfB'; cases hfB'
          obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
          rw [hfRR] at hfR'; cases hfR'
          refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [resL2B, hLo], ?_⟩
          rw [hHi]; simp [resL2B]
  obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer6⟩ := hL2_2
  dsimp -zeta only [jpL2_2] at hVer6
  obtain ⟨⟨⟩, _, hVer6⟩ := ex_bind_mf hVer6 -- vCheckTaskL2Accesses
  -- Step 8: DMA accesses (`src1Dma`, `resDma`)
  extract_lets -underBinder +onlyGivenNames jpD1 at hVer6
  have hDram1 : ∃ (d1 : Array VerifiedDramAccess) (sy1 : TaskSyncInfo),
      (src.target ≠ .l2 →
        ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
          a.isWrite = false ∧ a.lo ≤ src.port.base ∧ src.port.base + src.port.extent wCin.value.toNat hU.toNat wU.toNat ≤ a.hi) ∧
      jpD1 () d1 sy1 = Except.ok fp := by
    by_cases hMode : m1V = portModeL2
    · have hNone := hS1TgtL2 hMode; rw [hNone] at hVer6
      exact ⟨d0, sync0, fun hne => absurd (hS1L2Ex hMode).1 hne, hVer6⟩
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
        refine ⟨d0.push { resource := mySurfRes info s, lo := off, hi := off + ext, isWrite := false, port := .src1Dma },
          _, ?_, hVer6⟩
        intro _
        refine ⟨_, mem_toList_push_right _ _, rfl, by rw [hTgtMatch]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩, rfl, ?_, ?_⟩
        · dsimp only; rw [hB1]; exact Nat.le_refl _
        · dsimp only; rw [hB1]; omega
      | scratch sc =>
        have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hS1DmaEx hMode).2.2.1 hsSrc
          hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        refine ⟨d0.push { resource := .scratch, lo := off, hi := off + ext, isWrite := false, port := .src1Dma },
          _, ?_, hVer6⟩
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
          dst.port.base + dst.port.extent wCin.value.toNat hU.toNat wU.toNat ≤ a.hi) ∧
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
  dsimp -zeta only [jpD2] at hVer8
  obtain ⟨⟨⟩, _, hVer8⟩ := ex_bind_mf hVer8 -- vVerifyOutputStageMulti
  have hFpEq : fp.l2Accesses = l2_2 ∧ fp.dramAccesses = d2 := by
    extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer8
    have hAl1 : ∃ a, jpAl1 () a = Except.ok fp := by split at hVer8 <;> exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl1; dsimp -zeta only [jpAl1] at hVer8
    extract_lets -underBinder +onlyGivenNames jpAl2 at hVer8
    have hAl2 : ∃ a, jpAl2 () a = Except.ok fp := by split at hVer8 <;> exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl2; dsimp -zeta only [jpAl2] at hVer8
    extract_lets -underBinder +onlyGivenNames jpAl3 at hVer8
    have hAl3 : ∃ a, jpAl3 () a = Except.ok fp := by
      split at hVer8
      · exact ⟨_, hVer8⟩
      · split at hVer8 <;> exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl3; dsimp -zeta only [jpAl3] at hVer8
    extract_lets -underBinder +onlyGivenNames jpAl4 at hVer8
    have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by
      split at hVer8
      · exact ⟨_, hVer8⟩
      · split at hVer8 <;> exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer8
    extract_lets -underBinder +onlyGivenNames jpAl5 at hVer8
    have hAl5 : ∃ a, jpAl5 () a = Except.ok fp := by split at hVer8 <;> exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl5; dsimp -zeta only [jpAl5] at hVer8
    extract_lets -underBinder +onlyGivenNames jpAl6 at hVer8
    have hAl6 : ∃ a, jpAl6 () a = Except.ok fp := by split at hVer8 <;> exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl6; dsimp -zeta only [jpAl6] at hVer8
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
