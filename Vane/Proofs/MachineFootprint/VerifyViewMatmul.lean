module

public import Vane.Proofs.MachineFootprint.Common
import Vane.Proofs.MachineFootprint.VerifyCommon
import all Vane.Verify

public section

/-!
# NE View & NE MatMul Verifier/Decoder Extraction Helpers

Extraction lemmas used exclusively by `VerifyNeView` and `VerifyNeMatmul`.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

-- ============================================================================
-- 1. Shared Helpers (`vDecodeOptDim16_ok`, `forIn_range_push_ok`)
-- ============================================================================

/-- Elimination lemma for `Vane.Verify.vDecodeOptDim16`. -/
theorem vDecodeOptDim16_ok {ws : Array DecodedWrite} {addr v : Nat} {name : String}
    (h : vDecodeOptDim16 ws addr name = .ok v) :
    (ws.find? (fun x => x.byteAddr == addr) = none → v = 1) ∧
    (∀ w, ws.find? (fun x => x.byteAddr == addr) = some w →
      ∃ u, decodeFieldChecked (dim16Layout name) w.value "val" = .ok u ∧ v = u.toNat) := by
  unfold vDecodeOptDim16 at h
  change (match ws.find? (fun x => x.byteAddr == addr) with | some _ => _ | none => _) = Except.ok v at h
  cases hf : ws.find? (fun x => x.byteAddr == addr) with
  | none =>
    rw [hf] at h; cases h
    exact ⟨fun _ => rfl, fun _ h' => by cases h'⟩
  | some w =>
    rw [hf] at h; dsimp only at h
    obtain ⟨u, hu, hP⟩ := ex_bind_mf h; cases hP
    exact ⟨(by intro h'; cases h'), fun w' h' => by cases h'; exact ⟨u, hu, rfl⟩⟩

private theorem forIn_list_push_ok {α : Type} (f : Nat → α) :
    ∀ (l : List Nat) (d0 d1 : Array α),
      (forIn l d0 fun bIdx acc =>
        (pure (ForInStep.yield (acc.push (f bIdx))) : Except String (ForInStep (Array α)))) = .ok d1 →
      (∀ x ∈ d0.toList, x ∈ d1.toList) ∧ (∀ j ∈ l, f j ∈ d1.toList)
  | [], d0, d1, h => by
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact ⟨fun _ hx => hx, fun _ hj => by cases hj⟩
  | i :: rest, d0, d1, h => by
    simp only [List.forIn_cons, pure, Except.pure, bind, Except.bind] at h
    obtain ⟨hOld, hNew⟩ := forIn_list_push_ok f rest (d0.push (f i)) d1 h
    refine ⟨fun x hx => hOld x (mem_toList_push_left hx), fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj'
    · exact hOld (f j) (mem_toList_push_right d0 (f j))
    · exact hNew j hj'

theorem forIn_range_push_ok {α : Type} {b : Nat} {d0 d1 : Array α} {f : Nat → α}
    (h : (forIn ([:b] : Std.Legacy.Range) d0 fun bIdx acc =>
      (pure (ForInStep.yield (acc.push (f bIdx))) : Except String (ForInStep (Array α)))) = .ok d1) :
    (∀ x ∈ d0.toList, x ∈ d1.toList) ∧ (∀ bIdx < b, f bIdx ∈ d1.toList) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  obtain ⟨hOld, hNew⟩ := forIn_list_push_ok f _ d0 d1 h
  refine ⟨hOld, fun bIdx hlt => hNew bIdx ?_⟩
  rw [List.mem_range']
  refine ⟨bIdx, ?_, by simp⟩
  simp only [Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one]
  exact hlt

private theorem decode_opt_dim16_jp {ws : Array DecodedWrite} {addr : Nat} {name : String}
    {α : Type} {jp : Nat → Except String α} {r : α}
    (h : (match ws.find? (fun x => x.byteAddr == addr) with
      | some w => do
        let u ← decodeFieldChecked (dim16Layout name) w.value "val"
        let v ← pure u.toNat
        jp v
      | none => do
        let v ← pure 1
        jp v) = .ok r) :
    ∃ v,
      (ws.find? (fun x => x.byteAddr == addr) = none → v = 1) ∧
      (∀ w, ws.find? (fun x => x.byteAddr == addr) = some w →
        ∃ u, decodeFieldChecked (dim16Layout name) w.value "val" = .ok u ∧ v = u.toNat) ∧
      jp v = .ok r := by
  cases hf : ws.find? (fun x => x.byteAddr == addr) with
  | none =>
    rw [hf] at h; dsimp only at h
    obtain ⟨v, hP, h⟩ := ex_bind_mf h; cases hP
    exact ⟨1, (fun _ => rfl), (fun _ h' => by cases h'), h⟩
  | some w =>
    rw [hf] at h; dsimp only at h
    obtain ⟨u, v, hu, hP, h⟩ := ex_bind_2 h; cases hP
    exact ⟨u.toNat, (fun h' => by cases h'), (fun w' h' => by cases h'; exact ⟨u, hu, rfl⟩), h⟩

-- ============================================================================
-- 2. NE View Extraction Helpers
-- ============================================================================

theorem decodeNeViewDims_extract {ws : Array DecodedWrite} {batchN c h w : Nat}
    (hOk : decodeNeViewDims ws = .ok (batchN, c, h, w)) :
    ∃ wWin winU wHin hinU wCin,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧
      w = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHin) = some wHin ∧
      decodeFieldChecked (dim16Layout "Hin") wHin.value "val" = .ok hinU ∧
      h = hinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧
      c = wCin.value.toNat ∧
      (∀ wd, ws.find? (fun x => x.byteAddr == regDin) = some wd →
        ∃ u, decodeFieldChecked (dim16Layout "Din") wd.value "val" = .ok u ∧ u.toNat = 1) ∧
      (∀ wd, ws.find? (fun x => x.byteAddr == regDout) = some wd →
        ∃ u, decodeFieldChecked (dim16Layout "Dout") wd.value "val" = .ok u ∧ u.toNat = 1) ∧
      (ws.find? (fun x => x.byteAddr == regBatchN) = none → batchN = 1) ∧
      (∀ wn, ws.find? (fun x => x.byteAddr == regBatchN) = some wn →
        ∃ bnU, decodeFieldChecked (dim16Layout "BatchN") wn.value "val" = .ok bnU ∧ batchN = bnU.toNat) := by
  unfold decodeNeViewDims at hOk
  obtain ⟨vW, winU, vH, hinU, vC, _, hW, hWin, hH, hHin, hC, _, hOk⟩ := ex_bind_6 hOk
  obtain ⟨woutU, _, houtU, vCout, _, _, _, _, hOk⟩ := ex_bind_4 hOk
  extract_lets -underBinder +onlyGivenNames jpDIn at hOk
  obtain ⟨dIn, _, hDInSome, hOk⟩ := decode_opt_dim16_jp hOk
  dsimp -zeta only [jpDIn] at hOk
  extract_lets -underBinder +onlyGivenNames jpDOut at hOk
  obtain ⟨dOut, _, hDOutSome, hOk⟩ := decode_opt_dim16_jp hOk
  dsimp -zeta only [jpDOut] at hOk
  extract_lets -underBinder +onlyGivenNames jpBn at hOk
  obtain ⟨bn, hBnNone, hBnSome, hOk⟩ := decode_opt_dim16_jp hOk
  dsimp -zeta only [jpBn] at hOk
  have ⟨hD1, _, _, hOk⟩ := ex_ite_err_3 hOk
  cases hOk
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hD1
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW
  obtain ⟨wHin, hfHin, rfl⟩ := reg_eq_find hH
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC
  exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl,
    (fun wd hwd => let ⟨u, hu, heq⟩ := hDInSome wd hwd; ⟨u, hu, heq.symm.trans hD1.1⟩),
    (fun wd hwd => let ⟨u, hu, heq⟩ := hDOutSome wd hwd; ⟨u, hu, heq.symm.trans hD1.2⟩),
    hBnNone, hBnSome⟩

theorem decodeNeViewCtrl_extract {target : Target} {ws : Array DecodedWrite} {c w : Nat}
    {ctrl : NeViewCtrl} (hOk : decodeNeViewCtrl target ws c w = .ok ctrl) :
    ∃ wNC wNT fU tOutU ocgU fatU wuU,
      ws.find? (fun x => x.byteAddr == regNeCommon) = some wNC ∧
      decodeFieldChecked neViewCommonLayout wNC.value "F" = .ok fU ∧
      ctrl.f = fU.toNat ∧
      decodeFieldChecked neViewCommonLayout wNC.value "transposeOut" = .ok tOutU ∧
      ctrl.transposeCW = (tOutU.toNat == 1) ∧
      ws.find? (fun x => x.byteAddr == regNeTile) = some wNT ∧
      decodeFieldChecked neTileLayout wNT.value "ocg" = .ok ocgU ∧
      ctrl.ocg = ocgU.toNat ∧
      decodeFieldChecked neTileLayout wNT.value "fat" = .ok fatU ∧
      ctrl.fat = fatU.toNat ∧
      decodeFieldChecked neTileLayout wNT.value "WU" = .ok wuU ∧
      ctrl.wu = wuU.toNat := by
  unfold decodeNeViewCtrl at hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨vNC, _, _, _, _, fU, hNC, _, _, _, _, hFU, hOk⟩ := ex_bind_6 hOk
  obtain ⟨wNC, hfNC, rfl⟩ := reg_eq_find hNC
  obtain ⟨tOutU, _, hTOutU, _, hOk⟩ := ex_bind_2 hOk
  have ⟨_, _, hOk⟩ := ex_ite_err_2 hOk
  obtain ⟨_, _, _, _, hOk⟩ := ex_bind_2 hOk
  have ⟨_, _, hOk⟩ := ex_ite_err_2 hOk
  obtain ⟨vNT, ocgU, fatU, wuU, hNT, hOcgU, hFatU, hWuU, hOk⟩ := ex_bind_4 hOk
  obtain ⟨wNT, hfNT, rfl⟩ := reg_eq_find hNT
  have ⟨_, _, hOk⟩ := ex_ite_err_2 hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  dsimp -zeta only at hOk
  extract_lets -underBinder +onlyGivenNames jpT at hOk
  have hOk1 : jpT () = .ok ctrl := by
    split at hOk
    · split at hOk
      · simp [bind, Except.bind] at hOk
      · dsimp only at hOk
        split at hOk
        · simp [bind, Except.bind] at hOk
        · split at hOk
          · simp [bind, Except.bind] at hOk
          · exact hOk
    · exact hOk
  dsimp -zeta only [jpT] at hOk1
  obtain ⟨_, _, hOk1⟩ := ex_bind_mf hOk1
  have ⟨_, hOk1⟩ := ex_ite_err hOk1
  obtain ⟨_, _, hOk1⟩ := ex_bind_mf hOk1
  have ⟨_, hOk1⟩ := ex_ite_err hOk1
  cases hOk1
  exact ⟨wNC, wNT, fU, tOutU, ocgU, fatU, wuU, hfNC, hFU, rfl, hTOutU, rfl, hfNT, hOcgU, rfl, hFatU, rfl, hWuU, rfl⟩

private theorem decodeNeViewDmaStride_extract {ws : Array DecodedWrite} {dim addr sv : Nat}
    {nm dirLbl : String}
    (hOk : decodeNeViewDmaStride ws dim addr nm dirLbl = .ok sv) :
    sv % 64 = 0 ∧
    (∀ wr, ws.find? (fun x => x.byteAddr == addr) = some wr → sv = wr.value.toNat) ∧
    (ws.find? (fun x => x.byteAddr == addr) = none → sv = 0) := by
  unfold decodeNeViewDmaStride at hOk
  cases hf : ws.find? (fun x => x.byteAddr == addr) with
  | none =>
    rw [hf] at hOk; dsimp only at hOk
    split at hOk
    · cases hOk
    · cases hOk
      exact ⟨rfl, (fun _ h => by cases h), fun _ => rfl⟩
  | some wr =>
    rw [hf] at hOk; dsimp only at hOk
    split at hOk
    · cases hOk
    · rename_i hMod
      split at hOk
      · cases hOk
      · cases hOk
        exact ⟨by simpa [bne_iff_ne] using hMod, (fun wr' h => by cases h; rfl), (fun h => by cases h)⟩

theorem vCheckNeViewDmaStride_eq
    {ws : Array DecodedWrite} {dim addr sv sv' : Nat} {nm dirLbl prefixMsg : String}
    (hChk : vCheckNeViewDmaStride ws dim addr nm dirLbl prefixMsg = .ok sv)
    (hDec : decodeNeViewDmaStride ws dim addr nm dirLbl = .ok sv') :
    sv = sv' := by
  obtain ⟨_, hSome, hNone⟩ := decodeNeViewDmaStride_extract hDec
  unfold vCheckNeViewDmaStride at hChk
  change (match ws.find? (fun x => x.byteAddr == addr) with | some _ => _ | none => _) = Except.ok sv at hChk
  cases hf : ws.find? (fun x => x.byteAddr == addr) with
  | some wr =>
    rw [hf] at hChk; dsimp only at hChk
    have ⟨_, _, hP⟩ := ex_throw_ite_2 hChk
    cases hP
    exact (hSome wr hf).symm
  | none =>
    rw [hf] at hChk; dsimp only at hChk
    have ⟨_, hP⟩ := ex_throw_ite_prop hChk
    cases hP
    exact (hNone hf).symm

theorem decodeNeViewSrcPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {src : NeViewSrcPort}
    (hOk : decodeNeViewSrcPort info ws batchN c h w = .ok src) :
    ∃ cfgW mode,
      ws.find? (fun x => x.byteAddr == regSrc1Cfg) = some cfgW ∧
      decodeFieldChecked (portCfgMultiLayout "src1Cfg") cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        src.target = .l2 ∧ src.isL2 = true ∧
        ∃ wB wR,
          ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧
          ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR ∧
          src.base = wB.value.toNat ∧ src.hStride = wR.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ src.target ≠ .l2 ∧ src.isL2 = false ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun x => x.byteAddr == regSrc1BaseLo) = some wLo ∧
          ws.find? (fun x => x.byteAddr == regSrc1BaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          src.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
          decodeNeViewDmaStride ws h regSrc1DmaRowStride "src1DmaRowStride" "input DMA" = .ok src.hStride ∧
          decodeNeViewDmaStride ws c regSrc1DmaPlaneStride "src1DmaPlaneStride" "input DMA" = .ok src.cStride ∧
          decodeNeViewDmaStride ws batchN regSrc1DmaNStride "src1DmaNStride" "input DMA" = .ok src.nStride ∧
          match tgt with
          | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
          | .scratch sc => src.target = .scratch sc.size.toNat
          | _ => False) := by
  unfold decodeNeViewSrcPort at hOk
  obtain ⟨vCfg, mode, _, hCfg, hMode, _, hOk⟩ := ex_bind_3 hOk
  obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
  have ⟨_, hOk⟩ := ex_ite_err hOk
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2Eq
    have hL2B : (mode == portModeL2) = true := beq_iff_eq.mpr hL2Eq
    simp -zeta only [hL2B, ↓reduceIte] at hOk
    have ⟨_, _, hOk⟩ := ex_ite_err_2 hOk
    obtain ⟨vB, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    have ⟨_, hOk⟩ := ex_ite_err hOk
    obtain ⟨_, vR, _, hR, hOk⟩ := ex_bind_2 hOk
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    have ⟨_, _, hOk⟩ := ex_ite_err_2 hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err hOk
    cases hOk
    exact ⟨rfl, rfl, wB, wR, hfB, hfR, rfl, rfl⟩
  · intro hNe
    have hL2F : (mode == portModeL2) = false := beq_eq_false_iff_ne.mpr hNe
    simp -zeta only [hL2F, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hDma : (mode == portModeDma) with
    | false => simp only [hDma, Bool.false_eq_true, ↓reduceIte, unsupported] at hOk; cases hOk
    | true =>
      simp -zeta only [hDma, ↓reduceIte] at hOk
      have hDmaEq : mode = portModeDma := beq_iff_eq.mp hDma
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      cases hLo : ws.find? (fun x => x.byteAddr == regSrc1BaseLo) with
      | none => rw [hLo] at hOk; cases hOk
      | some wLo =>
        rw [hLo] at hOk; dsimp -zeta only at hOk
        cases hHi : ws.find? (fun x => x.byteAddr == regSrc1BaseHi) with
        | none => rw [hHi] at hOk; cases hOk
        | some wHi =>
          rw [hHi] at hOk; dsimp -zeta only at hOk
          cases hSl : wLo.barSlot with
          | none => rw [hSl] at hOk; cases hOk
          | some slot =>
            rw [hSl] at hOk; dsimp -zeta only at hOk
            have ⟨hHiSl, _, hOk⟩ := ex_ite_err_2 hOk
            have hHiSlEq : wHi.barSlot = some slot := bne_eq_false_iff_eq.mp hHiSl
            obtain ⟨hSt, cSt, _, nSt, tgt, hHSt, hCSt, _, hNSt, hRes, hOk⟩ := ex_bind_5 hOk
            cases tgt with
            | surface s =>
              dsimp only [unsupported] at hOk
              have ⟨_, hOk⟩ := ex_ite_err hOk
              have ⟨_, hOk⟩ := ex_ite_prop_err hOk
              cases hOk
              exact ⟨hDmaEq, (by intro h; cases h), rfl, wLo, wHi, slot, .surface s,
                rfl, rfl, hSl, hHiSlEq, hRes, rfl, hHSt, hCSt, hNSt, rfl⟩
            | scratch sc =>
              dsimp only [unsupported] at hOk
              have ⟨_, hOk⟩ := ex_ite_err hOk
              have ⟨_, hOk⟩ := ex_ite_prop_err hOk
              cases hOk
              exact ⟨hDmaEq, (by intro h; cases h), rfl, wLo, wHi, slot, .scratch sc,
                rfl, rfl, hSl, hHiSlEq, hRes, rfl, hHSt, hCSt, hNSt, rfl⟩
            | kernel _ => dsimp only [unsupported] at hOk; cases hOk
            | configZero => cases hOk

theorem decodeNeViewDstPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {batchN c h w : Nat} {transposeCW : Bool} {dst : NeViewDstPort}
    (hOk : decodeNeViewDstPort info ws batchN c h w transposeCW = .ok dst) :
    let outC := if transposeCW then w else c
    ∃ cfgW mode,
      ws.find? (fun x => x.byteAddr == regResCfg) = some cfgW ∧
      decodeFieldChecked resCfgMultiLayout cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        dst.target = .l2 ∧ dst.isL2 = true ∧ transposeCW = false ∧
        ∃ wB wR,
          ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧
          ws.find? (fun x => x.byteAddr == regResRowStride) = some wR ∧
          dst.base = wB.value.toNat ∧ dst.hStride = wR.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ dst.target ≠ .l2 ∧ dst.isL2 = false ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun x => x.byteAddr == regResBaseLo) = some wLo ∧
          ws.find? (fun x => x.byteAddr == regResBaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          dst.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
          decodeNeViewDmaStride ws h regResDmaRowStride "resDmaRowStride" "output DMA" = .ok dst.hStride ∧
          decodeNeViewDmaStride ws outC regResDmaPlaneStride "resDmaPlaneStride" "output DMA" = .ok dst.cStride ∧
          decodeNeViewDmaStride ws batchN regResDmaNStride "resDmaNStride" "output DMA" = .ok dst.nStride ∧
          match tgt with
          | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
          | .scratch sc => dst.target = .scratch sc.size.toNat
          | _ => False) := by
  intro outC
  unfold decodeNeViewDstPort at hOk
  obtain ⟨vCfg, mode, _, hCfg, hMode, _, hOk⟩ := ex_bind_3 hOk
  obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
  have ⟨_, hOk⟩ := ex_ite_err hOk
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2Eq
    have hL2B : (mode == portModeL2) = true := beq_iff_eq.mpr hL2Eq
    simp -zeta only [hL2B, ↓reduceIte] at hOk
    have ⟨hTcwOrBn, _, hOk⟩ := ex_ite_err_2 hOk
    have hTcwF : transposeCW = false := (Bool.or_eq_false_iff.mp hTcwOrBn).1
    obtain ⟨vB, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    have ⟨_, hOk⟩ := ex_ite_err hOk
    obtain ⟨_, vR, _, hR, hOk⟩ := ex_bind_2 hOk
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    have ⟨_, _, hOk⟩ := ex_ite_err_2 hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err hOk
    cases hOk
    exact ⟨rfl, rfl, hTcwF, wB, wR, hfB, hfR, rfl, rfl⟩
  · intro hNe
    have hL2F : (mode == portModeL2) = false := beq_eq_false_iff_ne.mpr hNe
    simp -zeta only [hL2F, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hDma : (mode == portModeDma) with
    | false => simp only [hDma, Bool.false_eq_true, ↓reduceIte, unsupported] at hOk; cases hOk
    | true =>
      simp -zeta only [hDma, ↓reduceIte] at hOk
      have hDmaEq : mode = portModeDma := beq_iff_eq.mp hDma
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      cases hLo : ws.find? (fun x => x.byteAddr == regResBaseLo) with
      | none => rw [hLo] at hOk; cases hOk
      | some wLo =>
        rw [hLo] at hOk; dsimp -zeta only at hOk
        cases hHi : ws.find? (fun x => x.byteAddr == regResBaseHi) with
        | none => rw [hHi] at hOk; cases hOk
        | some wHi =>
          rw [hHi] at hOk; dsimp -zeta only at hOk
          cases hSl : wLo.barSlot with
          | none => rw [hSl] at hOk; cases hOk
          | some slot =>
            rw [hSl] at hOk; dsimp -zeta only at hOk
            have ⟨hHiSl, _, hOk⟩ := ex_ite_err_2 hOk
            have hHiSlEq : wHi.barSlot = some slot := bne_eq_false_iff_eq.mp hHiSl
            obtain ⟨hSt, cSt, _, nSt, hHSt, hCSt, _, hNSt, hOk⟩ := ex_bind_4 hOk
            have hOutCEq : (if transposeCW = true then (c, w) else (w, c)).2 = outC := by
              cases transposeCW <;> rfl
            rw [hOutCEq] at hCSt
            extract_lets -underBinder +onlyGivenNames rowW at hOk
            cases hOrd : neViewFindAxisOrder rowW
                batchN nSt (if transposeCW = true then (c, w) else (w, c)).2 cSt h hSt with
            | none => rw [hOrd] at hOk; cases hOk
            | some ord =>
              rw [hOrd] at hOk; dsimp -zeta only at hOk
              obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
              cases tgt with
              | surface s =>
                dsimp only [unsupported] at hOk
                have ⟨_, hOk⟩ := ex_ite_err hOk
                have ⟨_, hOk⟩ := ex_ite_prop_err hOk
                have ⟨_, hOk⟩ := ex_ite_prop_err hOk
                cases hOk
                exact ⟨hDmaEq, (by intro h; cases h), rfl, wLo, wHi, slot, .surface s,
                  rfl, rfl, hSl, hHiSlEq, hRes, rfl, hHSt, hCSt, hNSt, rfl⟩
              | scratch sc =>
                dsimp only [unsupported] at hOk
                have ⟨_, hOk⟩ := ex_ite_err hOk
                have ⟨_, hOk⟩ := ex_ite_prop_err hOk
                have ⟨_, hOk⟩ := ex_ite_prop_err hOk
                cases hOk
                exact ⟨hDmaEq, (by intro h; cases h), rfl, wLo, wHi, slot, .scratch sc,
                  rfl, rfl, hSl, hHiSlEq, hRes, rfl, hHSt, hCSt, hNSt, rfl⟩
              | kernel _ => dsimp only [unsupported] at hOk; cases hOk
              | configZero => cases hOk

theorem decodeNeViewSrcStage_some_extract {ws : Array DecodedWrite} {src : NeViewSrcPort}
    {c w th : Nat} {ctrl : NeViewCtrl} {r : L2Range}
    (hOk : decodeNeViewSrcStage ws src c w th ctrl = .ok (some r)) :
    src.target ≠ .l2 ∧
    ∃ wB wR,
      ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧
      ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR ∧
      r.lo = wB.value.toNat ∧ r.hi = r.lo + th * wR.value.toNat := by
  unfold decodeNeViewSrcStage at hOk
  cases ht : src.target with
  | l2 => rw [ht] at hOk; cases hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    rw [ht] at hOk
    obtain ⟨vB, _, vR, _, _, hB, _, hR, _, _, hOk⟩ := ex_bind_5 hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    have ⟨_, _, _, hOk⟩ := ex_ite_err_3 hOk
    obtain ⟨r', hSr, hMap⟩ := ex_bind_mf hOk
    cases hMap
    have hR' := checkStageRange_ok hSr; subst hR'
    exact ⟨(by intro h; cases h), wB, wR, hfB, hfR, rfl, rfl⟩

theorem decodeNeViewDstStage_some_extract {target : Target} {ws : Array DecodedWrite}
    {dst : NeViewDstPort} {c w th : Nat} {ctrl : NeViewCtrl} {r : L2Range}
    (hOk : decodeNeViewDstStage target ws dst c w th ctrl = .ok (some r)) :
    dst.target ≠ .l2 ∧
    ∃ wCfg dirU wB,
      ws.find? (fun x => x.byteAddr == regResCfg) = some wCfg ∧
      decodeFieldChecked resCfgMultiLayout wCfg.value "direct" = .ok dirU ∧
      ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧
      r.lo = wB.value.toNat ∧
      (dirU = 1 → r.hi = r.lo + neDirectResBytes ctrl.f ctrl.fat ctrl.wu ctrl.ocg) ∧
      (dirU ≠ 1 → ∃ wR, ws.find? (fun x => x.byteAddr == regResRowStride) = some wR ∧
        r.hi = r.lo + th * wR.value.toNat) := by
  unfold decodeNeViewDstStage at hOk
  cases ht : dst.target with
  | l2 => rw [ht] at hOk; cases hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    rw [ht] at hOk
    obtain ⟨vCfg, dirU, hCfg, hDir, hOk⟩ := ex_bind_2 hOk
    obtain ⟨wCfg, hfCfg, rfl⟩ := reg_eq_find hCfg
    have ⟨_, hOk⟩ := ex_ite_err hOk
    obtain ⟨vB, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    cases hD : (dirU == 1) with
    | true =>
      simp only [hD, ↓reduceIte] at hOk
      obtain ⟨r', hSr, hMap⟩ := ex_bind_mf hOk
      cases hMap
      have hR' := checkStageRange_ok hSr; subst hR'
      exact ⟨(by intro h; cases h), wCfg, dirU, wB, hfCfg, hDir, hfB, rfl, fun _ => rfl,
        fun hne => absurd (beq_iff_eq.mp hD) hne⟩
    | false =>
      simp only [hD, Bool.false_eq_true, ↓reduceIte] at hOk
      obtain ⟨_, vR, _, _, _, hR, _, _, hOk⟩ := ex_bind_4 hOk
      obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
      have ⟨_, _, _, hOk⟩ := ex_ite_err_3 hOk
      obtain ⟨r', hSr, hMap⟩ := ex_bind_mf hOk
      cases hMap
      have hR' := checkStageRange_ok hSr; subst hR'
      exact ⟨(by intro h; cases h), wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
        fun h1 => Bool.noConfusion (hD.symm.trans (beq_iff_eq.mpr h1)),
        fun _ => ⟨wR, hfR, rfl⟩⟩

theorem decodeNeViewOp_extract {info : HwxInfo} {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodeNeViewOp info ws = .ok op) :
    ∃ batchN c h w th ctrl src dst srcStage? dstStage?,
      decodeNeViewDims ws = .ok (batchN, c, h, w) ∧
      decodeTh ws h = .ok th ∧
      decodeNeViewCtrl info.target ws c w = .ok ctrl ∧
      decodeNeViewSrcPort info ws batchN c h w = .ok src ∧
      decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW = .ok dst ∧
      decodeNeViewSrcStage ws src c w th ctrl = .ok srcStage? ∧
      decodeNeViewDstStage info.target ws dst c w th ctrl = .ok dstStage? ∧
      op = .neView batchN c h w ctrl.transposeCW src dst srcStage? dstStage? := by
  unfold decodeNeViewOp at hOk
  extract_lets -underBinder +onlyGivenNames jpKn at hOk
  have hOk0 : jpKn () = .ok op := by
    cases hkn : ws.find? (fun w => !neViewRegs.contains w.byteAddr) with
    | some w => rw [hkn] at hOk; simp [unsupported, bind, Except.bind] at hOk
    | none => rw [hkn] at hOk; exact hOk
  dsimp -zeta only [jpKn] at hOk0
  obtain ⟨⟨batchN, c, h, w⟩, th, ctrl, hDims, hTh, hCtrl, hOk0⟩ := ex_bind_3 hOk0
  extract_lets -underBinder +onlyGivenNames jpS2 at hOk0
  have hOk1 : jpS2 () = .ok op := by
    cases hs2 : ws.find? (fun x => x.byteAddr == regSrc2Cfg) with
    | none => rw [hs2] at hOk0; exact hOk0
    | some s2 => rw [hs2] at hOk0; exact (ex_ite_err hOk0).2
  dsimp -zeta only [jpS2] at hOk1
  obtain ⟨src, dst, ⟨⟩, srcStage?, dstStage?, ⟨⟩, hSrc, hDst, _, hSS, hDS, _, hPure⟩ := ex_bind_6 hOk1
  cases hPure
  exact ⟨batchN, c, h, w, th, ctrl, src, dst, srcStage?, dstStage?,
    hDims, hTh, hCtrl, hSrc, hDst, hSS, hDS, rfl⟩

-- ============================================================================
-- 3. NE MatMul Extraction Helpers
-- ============================================================================

theorem decodeNeMatmulDims_extract {ws : Array DecodedWrite} {b m k n : Nat}
    (hOk : decodeNeMatmulDims ws = .ok (b, m, k, n)) :
    ∃ wWin winU wCin wCout,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧
      n = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧
      k = wCin.value.toNat ∧
      ws.find? (fun x => x.byteAddr == regCout) = some wCout ∧
      m = wCout.value.toNat ∧
      (ws.find? (fun x => x.byteAddr == regBatchN) = none → b = 1) ∧
      (∀ wB, ws.find? (fun x => x.byteAddr == regBatchN) = some wB →
        ∃ bU, decodeFieldChecked (dim16Layout "BatchN") wB.value "val" = .ok bU ∧ b = bU.toNat) := by
  unfold decodeNeMatmulDims at hOk
  obtain ⟨vW, winU, _, _, vC, _, hW, hWin, _, _, hC, _, hOk⟩ := ex_bind_6 hOk
  obtain ⟨_, _, _, vCo, _, _, _, _, _, hCo, _, _, hOk⟩ := ex_bind_6 hOk
  extract_lets -underBinder +onlyGivenNames th jpBn at hOk
  obtain ⟨bn, hBnNone, hBnSome, hOk⟩ := decode_opt_dim16_jp hOk
  dsimp -zeta only [jpBn] at hOk
  have ⟨_, _, _, hOk⟩ := ex_ite_err_3 hOk
  have ⟨_, hOk⟩ := ex_ite_prop_err hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  cases hOk
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC
  obtain ⟨wCout, hfCout, rfl⟩ := reg_eq_find hCo
  exact ⟨wWin, winU, wCin, wCout, hfWin, hWin, rfl, hfCin, rfl, hfCout, rfl, hBnNone, hBnSome⟩

theorem decodeNeMatmulCtrl_extract {target : Target} {ws : Array DecodedWrite}
    {taskId : Nat} {isLast : Bool} {b m n : Nat} {ctrl : NeMatmulCtrl}
    (hOk : decodeNeMatmulCtrl target ws taskId isLast b m n = .ok ctrl) :
    ∃ wNC wNT fU fatU wuU,
      ws.find? (fun x => x.byteAddr == regNeCommon) = some wNC ∧
      decodeFieldChecked neMatmulCommonLayout wNC.value "F" = .ok fU ∧
      ctrl.f = fU.toNat ∧
      ws.find? (fun x => x.byteAddr == regNeTile) = some wNT ∧
      decodeFieldChecked neTileLayout wNT.value "fat" = .ok fatU ∧
      ctrl.fat = fatU.toNat ∧
      decodeFieldChecked neTileLayout wNT.value "WU" = .ok wuU ∧
      ctrl.wu = wuU.toNat := by
  unfold decodeNeMatmulCtrl at hOk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hOk⟩ := ex_bind_6 hOk
  obtain ⟨_, _, _, _, _, _, hOk⟩ := ex_bind_3 hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨vNC, _, _, _, _, fU, hNC, _, _, _, _, hFU, hOk⟩ := ex_bind_6 hOk
  obtain ⟨wNC, hfNC, rfl⟩ := reg_eq_find hNC
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, _, _, hOk⟩ := ex_ite_err_3 hOk
  obtain ⟨vNT, _, fatU, wuU, hNT, _, hFatU, hWuU, hOk⟩ := ex_bind_4 hOk
  obtain ⟨wNT, hfNT, rfl⟩ := reg_eq_find hNT
  have ⟨_, _, _, hOk⟩ := ex_ite_err_3 hOk
  have ⟨_, hOk⟩ := ex_ite_prop_err hOk
  obtain ⟨_, _, _, _, hOk⟩ := ex_bind_2 hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, _, _, hOk⟩ := ex_bind_2 hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hOk⟩ := ex_bind_6 hOk
  obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
  have ⟨_, _, _, _, hOk⟩ := ex_ite_err_4 hOk
  cases hOk
  exact ⟨wNC, wNT, fU, fatU, wuU, hfNC, hFU, rfl, hfNT, hFatU, rfl, hWuU, rfl⟩

theorem decodeNeMatmulKernPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {taskId : Nat} {isLast : Bool} {b m k : Nat} {kern : NeMatmulKernPort}
    (hOk : decodeNeMatmulKernPort info ws taskId isLast b m k = .ok kern) :
    neMatmulKernStridesOk kern b m k ∧
    ∃ wLo wHi slot tgt,
      ws.find? (fun x => x.byteAddr == regKernelBaseLo) = some wLo ∧
      ws.find? (fun x => x.byteAddr == regKernelBaseHi) = some wHi ∧
      wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
      resolveBarTarget info slot = .ok tgt ∧
      kern.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
      kern.chunkSize = alignUp (2 * k) 64 ∧
      (b > 1 → ∃ wBs, ws.find? (fun x => x.byteAddr == regKernelBatchStride) = some wBs ∧
        kern.batchStride = wBs.value.toNat) ∧
      (¬(b > 1) → kern.batchStride = m * kern.chunkSize) ∧
      match tgt with
      | .surface s => kern.target = .inputSurf s.sect.addr s.span.toNat
      | .scratch sc => kern.target = .scratch sc.size.toNat
      | _ => False := by
  have hStr := (decodeNeMatmulKernPort_props hOk).1
  refine ⟨hStr, ?_⟩
  unfold decodeNeMatmulKernPort at hOk
  cases hLo : ws.find? (fun x => x.byteAddr == regKernelBaseLo) with
  | none => rw [hLo] at hOk; cases hOk
  | some wLo =>
    rw [hLo] at hOk; dsimp -zeta only at hOk
    cases hHi : ws.find? (fun x => x.byteAddr == regKernelBaseHi) with
    | none => rw [hHi] at hOk; cases hOk
    | some wHi =>
      rw [hHi] at hOk; dsimp -zeta only at hOk
      cases hSl : wLo.barSlot with
      | none => rw [hSl] at hOk; cases hOk
      | some slot =>
        rw [hSl] at hOk; dsimp -zeta only at hOk
        extract_lets -underBinder +onlyGivenNames jpSlot at hOk
        have ⟨hHiSl, hOk⟩ := ex_ite_err hOk
        have hHiSlEq : wHi.barSlot = some slot := bne_eq_false_iff_eq.mp hHiSl
        dsimp -zeta only [jpSlot] at hOk
        extract_lets -underBinder +onlyGivenNames kOff jpOff at hOk
        have ⟨_, hOk⟩ := ex_ite_err hOk
        dsimp -zeta only [jpOff] at hOk
        obtain ⟨tgt, hRes, hOk⟩ := ex_bind_mf hOk
        extract_lets -underBinder +onlyGivenNames jpTgt at hOk
        have hTgtEx : ∃ produced kTgt kCap,
            (match tgt with
             | .surface s => kTgt = .inputSurf s.sect.addr s.span.toNat
             | .scratch sc => kTgt = .scratch sc.size.toNat
             | _ => False) ∧
            jpTgt (produced, kTgt, kCap) = .ok kern := by
          cases tgt with
          | surface s =>
            dsimp -zeta only at hOk
            have ⟨_, hOk⟩ := ex_ite_err hOk
            obtain ⟨⟨_, _, _⟩, hP, hOk⟩ := ex_bind_mf hOk; cases hP
            exact ⟨_, _, _, rfl, hOk⟩
          | scratch sc =>
            dsimp -zeta only at hOk
            have ⟨_, hOk⟩ := ex_ite_err hOk
            obtain ⟨⟨_, _, _⟩, hP, hOk⟩ := ex_bind_mf hOk; cases hP
            exact ⟨_, _, _, rfl, hOk⟩
          | kernel _ => obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
          | configZero => obtain ⟨_, hE, _⟩ := ex_bind_mf hOk; cases hE
        obtain ⟨produced, kTgt, kCap, hTgtSpec, hOk⟩ := hTgtEx
        dsimp -zeta only [jpTgt] at hOk
        extract_lets -underBinder +onlyGivenNames chunkSize jpCs at hOk
        have ⟨_, hOk⟩ := ex_ite_err hOk
        dsimp -zeta only [jpCs] at hOk
        extract_lets -underBinder +onlyGivenNames jpBatch at hOk
        have hBatchEx : ∃ kBatchSt,
            (b > 1 → ∃ wBs, ws.find? (fun x => x.byteAddr == regKernelBatchStride) = some wBs ∧
              kBatchSt = wBs.value.toNat) ∧
            (¬(b > 1) → kBatchSt = m * alignUp (2 * k) 64) ∧
            jpBatch kBatchSt = .ok kern := by
          by_cases hbGt : b > 1
          · simp only [hbGt, ↓reduceIte] at hOk
            obtain ⟨vBs, hBs, hOk⟩ := ex_bind_mf hOk
            obtain ⟨wBs, hfBs, rfl⟩ := reg_eq_find hBs
            have ⟨_, hOk⟩ := ex_ite_err hOk
            obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
            exact ⟨wBs.value.toNat, fun _ => ⟨wBs, hfBs, rfl⟩, fun h => absurd hbGt h, hOk⟩
          · simp only [hbGt, ↓reduceIte] at hOk
            have ⟨_, hOk⟩ := ex_ite_err hOk
            obtain ⟨_, hP, hOk⟩ := ex_bind_mf hOk; cases hP
            exact ⟨m * alignUp (2 * k) 64, fun h => absurd h hbGt, fun _ => rfl, hOk⟩
        obtain ⟨kBatchSt, hB1, hB0, hOk⟩ := hBatchEx
        dsimp -zeta only [jpBatch] at hOk
        extract_lets -underBinder +onlyGivenNames jpRnd at hOk
        have hOk1 : jpRnd () = .ok kern := by
          by_cases hmb : m * b > 1
          · simp only [hmb, ↓reduceIte] at hOk
            obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
            exact (ex_ite_err hOk).2
          · simp only [hmb, ↓reduceIte] at hOk
            exact (ex_ite_err hOk).2
        dsimp -zeta only [jpRnd] at hOk1
        obtain ⟨⟨⟩, _, hOk1⟩ := ex_bind_mf hOk1
        have ⟨_, hOk1⟩ := ex_ite_prop_err hOk1
        cases hOk1
        exact ⟨wLo, wHi, slot, tgt, rfl, rfl, hSl, hHiSlEq, hRes, rfl, rfl,
          hB1, hB0, by cases tgt <;> exact hTgtSpec⟩

theorem decodeNeMatmulSrcPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {b k n : Nat} {src : NeMatmulSrcPort}
    (hOk : decodeNeMatmulSrcPort info ws b k n = .ok src) :
    ∃ cfgW mode,
      ws.find? (fun x => x.byteAddr == regSrc1Cfg) = some cfgW ∧
      decodeFieldChecked (portCfgMultiLayout "src1Cfg") cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        src.target = .l2 ∧ src.isL2 = true ∧
        ∃ wB, ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧ src.base = wB.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ src.target ≠ .l2 ∧ src.isL2 = false ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun x => x.byteAddr == regSrc1BaseLo) = some wLo ∧
          ws.find? (fun x => x.byteAddr == regSrc1BaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          src.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
          (match ws.find? (fun x => x.byteAddr == regSrc1DmaPlaneStride) with
           | some wp => src.kStride = wp.value.toNat
           | none => src.kStride = alignUp (2 * n) 64) ∧
          (match ws.find? (fun x => x.byteAddr == regSrc1DmaNStride) with
           | some wn => src.nStride = wn.value.toNat
           | none => src.nStride = k * src.kStride) ∧
          match tgt with
          | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
          | .scratch sc => src.target = .scratch sc.size.toNat
          | _ => False) := by
  unfold decodeNeMatmulSrcPort at hOk
  obtain ⟨vCfg, mode, _, hCfg, hMode, _, hOk⟩ := ex_bind_3 hOk
  obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
  have ⟨_, hOk⟩ := ex_ite_err hOk
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2Eq
    have hL2B : (mode == portModeL2) = true := beq_iff_eq.mpr hL2Eq
    simp -zeta only [hL2B, ↓reduceIte] at hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err hOk
    obtain ⟨vB, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    have ⟨_, hOk⟩ := ex_ite_err hOk
    dsimp -zeta only at hOk
    extract_lets -underBinder +onlyGivenNames expChs expBatch l2Bytes jpChs at hOk
    have hOk1 : jpChs () = .ok src := by
      cases hC : ws.find? (fun x => x.byteAddr == regSrc1ChanStride) with
      | some wChs => rw [hC] at hOk; exact (ex_ite_err hOk).2
      | none => rw [hC] at hOk; exact (ex_ite_prop_err hOk).2
    dsimp -zeta only [jpChs] at hOk1
    extract_lets -underBinder +onlyGivenNames jpRow at hOk1
    have hOk2 : jpRow () = .ok src := by
      cases hR : ws.find? (fun x => x.byteAddr == regSrc1RowStride) with
      | some wR => rw [hR] at hOk1; exact (ex_ite_err hOk1).2
      | none => rw [hR] at hOk1; exact hOk1
    dsimp -zeta only [jpRow] at hOk2
    have ⟨_, _, hOk2⟩ := ex_ite_err_2 hOk2
    have ⟨_, hOk2⟩ := ex_ite_prop_err hOk2
    cases hOk2
    exact ⟨rfl, rfl, wB, hfB, rfl⟩
  · intro hNe
    have hL2F : (mode == portModeL2) = false := beq_eq_false_iff_ne.mpr hNe
    simp -zeta only [hL2F, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hDma : (mode == portModeDma) with
    | false => simp only [hDma, Bool.false_eq_true, ↓reduceIte, unsupported] at hOk; cases hOk
    | true =>
      simp -zeta only [hDma, ↓reduceIte] at hOk
      have hDmaEq : mode = portModeDma := beq_iff_eq.mp hDma
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      extract_lets -underBinder +onlyGivenNames jpFmt at hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      dsimp -zeta only [jpFmt] at hOk
      cases hLo : ws.find? (fun x => x.byteAddr == regSrc1BaseLo) with
      | none => rw [hLo] at hOk; cases hOk
      | some wLo =>
        rw [hLo] at hOk; dsimp -zeta only at hOk
        cases hHi : ws.find? (fun x => x.byteAddr == regSrc1BaseHi) with
        | none => rw [hHi] at hOk; cases hOk
        | some wHi =>
          rw [hHi] at hOk; dsimp -zeta only at hOk
          cases hSl : wLo.barSlot with
          | none => rw [hSl] at hOk; cases hOk
          | some slot =>
            rw [hSl] at hOk; dsimp -zeta only at hOk
            extract_lets -underBinder +onlyGivenNames jpSlot at hOk
            have ⟨hHiSl, hOk⟩ := ex_ite_err hOk
            have hHiSlEq : wHi.barSlot = some slot := bne_eq_false_iff_eq.mp hHiSl
            dsimp -zeta only [jpSlot] at hOk
            extract_lets -underBinder +onlyGivenNames base jpBase at hOk
            have ⟨_, hOk⟩ := ex_ite_err hOk
            dsimp -zeta only [jpBase] at hOk
            extract_lets -underBinder +onlyGivenNames rowBN jpWr at hOk
            have hOk1 : jpWr () = .ok src := by
              cases hWr : ws.find? (fun x => x.byteAddr == regSrc1DmaRowStride) with
              | none => rw [hWr] at hOk; exact hOk
              | some wr => rw [hWr] at hOk; exact (ex_ite_err hOk).2
            dsimp -zeta only [jpWr] at hOk1
            extract_lets -underBinder +onlyGivenNames jpPl at hOk1
            have hPlEx : ∃ inPl,
                (match ws.find? (fun x => x.byteAddr == regSrc1DmaPlaneStride) with
                 | some wp => inPl = wp.value.toNat
                 | none => inPl = alignUp (2 * n) 64) ∧
                jpPl inPl = .ok src := by
              cases hWp : ws.find? (fun x => x.byteAddr == regSrc1DmaPlaneStride) with
              | none =>
                rw [hWp] at hOk1; dsimp -zeta only at hOk1
                split at hOk1
                · obtain ⟨_, hE, _⟩ := ex_bind_mf hOk1; cases hE
                · obtain ⟨_, hP, hOk1⟩ := ex_bind_mf hOk1; cases hP
                  exact ⟨alignUp (2 * n) 64, rfl, hOk1⟩
              | some wp =>
                rw [hWp] at hOk1; dsimp only at hOk1
                split at hOk1
                · obtain ⟨_, hE, _⟩ := ex_bind_mf hOk1; cases hE
                · obtain ⟨_, hP, hOk1⟩ := ex_bind_mf hOk1; cases hP
                  exact ⟨wp.value.toNat, rfl, hOk1⟩
            obtain ⟨inPl, hPlSpec, hOk1⟩ := hPlEx
            dsimp -zeta only [jpPl] at hOk1
            extract_lets -underBinder +onlyGivenNames jpN at hOk1
            have hNEx : ∃ inN,
                (match ws.find? (fun x => x.byteAddr == regSrc1DmaNStride) with
                 | some wn => inN = wn.value.toNat
                 | none => inN = k * inPl) ∧
                jpN inN = .ok src := by
              cases hWn : ws.find? (fun x => x.byteAddr == regSrc1DmaNStride) with
              | none =>
                rw [hWn] at hOk1; dsimp -zeta only at hOk1
                split at hOk1
                · obtain ⟨_, hE, _⟩ := ex_bind_mf hOk1; cases hE
                · obtain ⟨_, hP, hOk1⟩ := ex_bind_mf hOk1; cases hP
                  exact ⟨k * inPl, rfl, hOk1⟩
              | some wn =>
                rw [hWn] at hOk1; dsimp only at hOk1
                split at hOk1
                · obtain ⟨_, hE, _⟩ := ex_bind_mf hOk1; cases hE
                · obtain ⟨_, hP, hOk1⟩ := ex_bind_mf hOk1; cases hP
                  exact ⟨wn.value.toNat, rfl, hOk1⟩
            obtain ⟨inN, hNSpec, hOk1⟩ := hNEx
            dsimp -zeta only [jpN] at hOk1
            obtain ⟨tgt, hRes, hOk1⟩ := ex_bind_mf hOk1
            cases tgt with
            | surface s =>
              dsimp -zeta only at hOk1
              have ⟨_, _, hOk1⟩ := ex_ite_err_2 hOk1
              have ⟨_, hOk1⟩ := ex_ite_prop_err hOk1
              cases hOk1
              exact ⟨hDmaEq, (by intro h; cases h), rfl, wLo, wHi, slot, .surface s,
                rfl, rfl, hSl, hHiSlEq, hRes, rfl, hPlSpec, hNSpec, rfl⟩
            | scratch sc =>
              dsimp -zeta only at hOk1
              have ⟨_, hOk1⟩ := ex_ite_err hOk1
              have ⟨_, hOk1⟩ := ex_ite_prop_err hOk1
              cases hOk1
              exact ⟨hDmaEq, (by intro h; cases h), rfl, wLo, wHi, slot, .scratch sc,
                rfl, rfl, hSl, hHiSlEq, hRes, rfl, hPlSpec, hNSpec, rfl⟩
            | kernel _ => cases hOk1
            | configZero => cases hOk1

theorem decodeNeMatmulDstPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {b m n : Nat} {dst : NeMatmulDstPort}
    (hOk : decodeNeMatmulDstPort info ws b m n = .ok dst) :
    neMatmulDstStridesOk dst b m n ∧
    ∃ cfgW mode,
      ws.find? (fun x => x.byteAddr == regResCfg) = some cfgW ∧
      decodeFieldChecked resCfgMultiLayout cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        dst.target = .l2 ∧ dst.isL2 = true ∧
        ∃ wB, ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧ dst.base = wB.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ dst.target ≠ .l2 ∧ dst.isL2 = false ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun x => x.byteAddr == regResBaseLo) = some wLo ∧
          ws.find? (fun x => x.byteAddr == regResBaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          dst.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
          (match ws.find? (fun x => x.byteAddr == regResDmaPlaneStride) with
           | some wp => dst.mStride = wp.value.toNat
           | none => dst.mStride = alignUp (2 * n) 64) ∧
          (match ws.find? (fun x => x.byteAddr == regResDmaNStride) with
           | some wn => dst.nStride = wn.value.toNat
           | none => dst.nStride = m * dst.mStride) ∧
          match tgt with
          | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
          | .scratch sc => dst.target = .scratch sc.size.toNat
          | _ => False) := by
  have hStr := (decodeNeMatmulDstPort_props hOk).1
  refine ⟨hStr, ?_⟩
  unfold decodeNeMatmulDstPort at hOk
  obtain ⟨vCfg, mode, _, hCfg, hMode, _, hOk⟩ := ex_bind_3 hOk
  obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
  have ⟨_, hOk⟩ := ex_ite_err hOk
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2Eq
    have hL2B : (mode == portModeL2) = true := beq_iff_eq.mpr hL2Eq
    simp -zeta only [hL2B, ↓reduceIte] at hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err hOk
    obtain ⟨vB, hB, hOk⟩ := ex_bind_mf hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    have ⟨_, hOk⟩ := ex_ite_err hOk
    dsimp -zeta only at hOk
    extract_lets -underBinder +onlyGivenNames expChs expBatch l2Bytes jpChs at hOk
    have hOk1 : jpChs () = .ok dst := by
      cases hC : ws.find? (fun x => x.byteAddr == regResChanStride) with
      | some wChs => rw [hC] at hOk; exact (ex_ite_err hOk).2
      | none => rw [hC] at hOk; exact (ex_ite_prop_err hOk).2
    dsimp -zeta only [jpChs] at hOk1
    extract_lets -underBinder +onlyGivenNames jpRow at hOk1
    have hOk2 : jpRow () = .ok dst := by
      cases hR : ws.find? (fun x => x.byteAddr == regResRowStride) with
      | some wR => rw [hR] at hOk1; exact (ex_ite_err hOk1).2
      | none => rw [hR] at hOk1; exact hOk1
    dsimp -zeta only [jpRow] at hOk2
    have ⟨_, _, hOk2⟩ := ex_ite_err_2 hOk2
    have ⟨_, hOk2⟩ := ex_ite_prop_err hOk2
    cases hOk2
    exact ⟨rfl, rfl, wB, hfB, rfl⟩
  · intro hNe
    have hL2F : (mode == portModeL2) = false := beq_eq_false_iff_ne.mpr hNe
    simp -zeta only [hL2F, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hDma : (mode == portModeDma) with
    | false => simp only [hDma, Bool.false_eq_true, ↓reduceIte, unsupported] at hOk; cases hOk
    | true =>
      simp -zeta only [hDma, ↓reduceIte] at hOk
      have hDmaEq : mode = portModeDma := beq_iff_eq.mp hDma
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      extract_lets -underBinder +onlyGivenNames jpFmt at hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      dsimp -zeta only [jpFmt] at hOk
      cases hLo : ws.find? (fun x => x.byteAddr == regResBaseLo) with
      | none => rw [hLo] at hOk; cases hOk
      | some wLo =>
        rw [hLo] at hOk; dsimp -zeta only at hOk
        cases hHi : ws.find? (fun x => x.byteAddr == regResBaseHi) with
        | none => rw [hHi] at hOk; cases hOk
        | some wHi =>
          rw [hHi] at hOk; dsimp -zeta only at hOk
          cases hSl : wLo.barSlot with
          | none => rw [hSl] at hOk; cases hOk
          | some slot =>
            rw [hSl] at hOk; dsimp -zeta only at hOk
            extract_lets -underBinder +onlyGivenNames jpSlot at hOk
            have ⟨hHiSl, hOk⟩ := ex_ite_err hOk
            have hHiSlEq : wHi.barSlot = some slot := bne_eq_false_iff_eq.mp hHiSl
            dsimp -zeta only [jpSlot] at hOk
            extract_lets -underBinder +onlyGivenNames base jpBase at hOk
            have ⟨_, hOk⟩ := ex_ite_err hOk
            dsimp -zeta only [jpBase] at hOk
            extract_lets -underBinder +onlyGivenNames rowBN jpWr at hOk
            have hOk1 : jpWr () = .ok dst := by
              cases hWr : ws.find? (fun x => x.byteAddr == regResDmaRowStride) with
              | none => rw [hWr] at hOk; exact hOk
              | some wr => rw [hWr] at hOk; exact (ex_ite_err hOk).2
            dsimp -zeta only [jpWr] at hOk1
            extract_lets -underBinder +onlyGivenNames jpPl at hOk1
            have hPlEx : ∃ outPl,
                (match ws.find? (fun x => x.byteAddr == regResDmaPlaneStride) with
                 | some wp => outPl = wp.value.toNat
                 | none => outPl = alignUp (2 * n) 64) ∧
                jpPl outPl = .ok dst := by
              cases hWp : ws.find? (fun x => x.byteAddr == regResDmaPlaneStride) with
              | none =>
                rw [hWp] at hOk1; dsimp -zeta only at hOk1
                split at hOk1
                · obtain ⟨_, hE, _⟩ := ex_bind_mf hOk1; cases hE
                · obtain ⟨_, hP, hOk1⟩ := ex_bind_mf hOk1; cases hP
                  exact ⟨alignUp (2 * n) 64, rfl, hOk1⟩
              | some wp =>
                rw [hWp] at hOk1; dsimp only at hOk1
                split at hOk1
                · obtain ⟨_, hE, _⟩ := ex_bind_mf hOk1; cases hE
                · obtain ⟨_, hP, hOk1⟩ := ex_bind_mf hOk1; cases hP
                  exact ⟨wp.value.toNat, rfl, hOk1⟩
            obtain ⟨outPl, hPlSpec, hOk1⟩ := hPlEx
            dsimp -zeta only [jpPl] at hOk1
            extract_lets -underBinder +onlyGivenNames jpN at hOk1
            have hNEx : ∃ outN,
                (match ws.find? (fun x => x.byteAddr == regResDmaNStride) with
                 | some wn => outN = wn.value.toNat
                 | none => outN = m * outPl) ∧
                jpN outN = .ok dst := by
              cases hWn : ws.find? (fun x => x.byteAddr == regResDmaNStride) with
              | none =>
                rw [hWn] at hOk1; dsimp -zeta only at hOk1
                split at hOk1
                · obtain ⟨_, hE, _⟩ := ex_bind_mf hOk1; cases hE
                · obtain ⟨_, hP, hOk1⟩ := ex_bind_mf hOk1; cases hP
                  exact ⟨m * outPl, rfl, hOk1⟩
              | some wn =>
                rw [hWn] at hOk1; dsimp only at hOk1
                split at hOk1
                · obtain ⟨_, hE, _⟩ := ex_bind_mf hOk1; cases hE
                · obtain ⟨_, hP, hOk1⟩ := ex_bind_mf hOk1; cases hP
                  exact ⟨wn.value.toNat, rfl, hOk1⟩
            obtain ⟨outN, hNSpec, hOk1⟩ := hNEx
            dsimp -zeta only [jpN] at hOk1
            obtain ⟨tgt, hRes, hOk1⟩ := ex_bind_mf hOk1
            cases tgt with
            | surface s =>
              dsimp -zeta only at hOk1
              have ⟨_, _, hOk1⟩ := ex_ite_err_2 hOk1
              have ⟨_, hOk1⟩ := ex_ite_prop_err hOk1
              cases hOk1
              exact ⟨hDmaEq, (by intro h; cases h), rfl, wLo, wHi, slot, .surface s,
                rfl, rfl, hSl, hHiSlEq, hRes, rfl, hPlSpec, hNSpec, rfl⟩
            | scratch sc =>
              dsimp -zeta only at hOk1
              have ⟨_, hOk1⟩ := ex_ite_err hOk1
              have ⟨_, hOk1⟩ := ex_ite_prop_err hOk1
              cases hOk1
              exact ⟨hDmaEq, (by intro h; cases h), rfl, wLo, wHi, slot, .scratch sc,
                rfl, rfl, hSl, hHiSlEq, hRes, rfl, hPlSpec, hNSpec, rfl⟩
            | kernel _ => cases hOk1
            | configZero => cases hOk1

theorem decodeNeMatmulSrcStage_some_extract {ws : Array DecodedWrite} {src : NeMatmulSrcPort}
    {k n stripW : Nat} {r : L2Range}
    (hOk : decodeNeMatmulSrcStage ws src k n stripW = .ok (some r)) :
    src.target ≠ .l2 ∧
    ∃ wB wR,
      ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB ∧
      ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR ∧
      r.lo = wB.value.toNat ∧ r.hi = r.lo + wR.value.toNat := by
  unfold decodeNeMatmulSrcStage at hOk
  cases ht : src.target with
  | l2 => rw [ht] at hOk; cases hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    rw [ht] at hOk
    obtain ⟨vB, _, vR, _, _, hB, _, hR, _, _, hOk⟩ := ex_bind_5 hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    have ⟨_, _, _, hOk⟩ := ex_ite_err_3 hOk
    obtain ⟨r', hSr, hMap⟩ := ex_bind_mf hOk
    cases hMap
    have hR' := checkStageRange_ok hSr; subst hR'
    exact ⟨(by intro h; cases h), wB, wR, hfB, hfR, rfl, rfl⟩

theorem decodeNeMatmulDstStage_some_extract {target : Target} {ws : Array DecodedWrite}
    {dst : NeMatmulDstPort} {m n : Nat} {ctrl : NeMatmulCtrl} {r : L2Range}
    (hOk : decodeNeMatmulDstStage target ws dst m n ctrl = .ok (some r)) :
    dst.target ≠ .l2 ∧
    ∃ wCfg dirU wB,
      ws.find? (fun x => x.byteAddr == regResCfg) = some wCfg ∧
      decodeFieldChecked resCfgMultiLayout wCfg.value "direct" = .ok dirU ∧
      ws.find? (fun x => x.byteAddr == regResBase) = some wB ∧
      r.lo = wB.value.toNat ∧
      (dirU = 1 → r.hi = r.lo + neDirectResBytes ctrl.f ctrl.fat ctrl.wu 0) ∧
      (dirU ≠ 1 → ∃ wR, ws.find? (fun x => x.byteAddr == regResRowStride) = some wR ∧
        r.hi = r.lo + wR.value.toNat) := by
  unfold decodeNeMatmulDstStage at hOk
  cases ht : dst.target with
  | l2 => rw [ht] at hOk; cases hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    rw [ht] at hOk
    obtain ⟨vCfg, dirU, hCfg, hDir, hOk⟩ := ex_bind_2 hOk
    obtain ⟨wCfg, hfCfg, rfl⟩ := reg_eq_find hCfg
    have ⟨hNotDirF, _, hOk⟩ := ex_ite_err_2 hOk
    have hD : (dirU == 1) = true := by
      cases hc : (dirU == 1) <;> simp [hc] at hNotDirF ⊢
    obtain ⟨vB, r', hB, hSr, hMap⟩ := ex_bind_2 hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    cases hMap
    have hR' := checkStageRange_ok hSr; subst hR'
    exact ⟨(by intro h; cases h), wCfg, dirU, wB, hfCfg, hDir, hfB, rfl, fun _ => rfl,
      fun hne => absurd (beq_iff_eq.mp hD) hne⟩

theorem decodeNeMatmulOp_extract {info : HwxInfo} {totalTasks taskId : Nat}
    {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodeNeMatmulOp info totalTasks taskId ws = .ok op) :
    let isLast := taskId + 1 == totalTasks
    ∃ b m k n ctrl kern src dst srcStage? dstStage?,
      decodeNeMatmulDims ws = .ok (b, m, k, n) ∧
      decodeNeMatmulCtrl info.target ws taskId isLast b m n = .ok ctrl ∧
      decodeNeMatmulKernPort info ws taskId isLast b m k = .ok kern ∧
      decodeNeMatmulSrcPort info ws b k n = .ok src ∧
      decodeNeMatmulDstPort info ws b m n = .ok dst ∧
      decodeNeMatmulSrcStage ws src k n ctrl.stripW = .ok srcStage? ∧
      decodeNeMatmulDstStage info.target ws dst m n ctrl = .ok dstStage? ∧
      op = .neMatmul b m k n ctrl.scaleBits kern src dst srcStage? dstStage? := by
  intro isLast
  unfold decodeNeMatmulOp at hOk
  extract_lets -underBinder +onlyGivenNames jpKn at hOk
  have hOk0 : jpKn () = .ok op := by
    cases hkn : ws.find? (fun w => !neMatmulRegs.contains w.byteAddr) with
    | some w => rw [hkn] at hOk; simp [unsupported, bind, Except.bind] at hOk
    | none => rw [hkn] at hOk; exact hOk
  dsimp -zeta only [jpKn] at hOk0
  extract_lets -underBinder +onlyGivenNames jpRel at hOk0
  have hOk1 : jpRel () = .ok op := by
    cases hrel : ws.find? (fun w => info.relocPatchOffsets.contains w.payloadOffset.toUInt32) with
    | some w => rw [hrel] at hOk0; simp [bind, Except.bind] at hOk0
    | none => rw [hrel] at hOk0; exact hOk0
  dsimp -zeta only [jpRel] at hOk1
  obtain ⟨⟨b, m, k, n⟩, ctrl, hDims, hCtrl, hOk1⟩ := ex_bind_2 hOk1
  extract_lets -underBinder +onlyGivenNames jpS2 at hOk1
  have hOk2 : jpS2 () = .ok op := by
    cases hs2 : ws.find? (fun x => x.byteAddr == regSrc2Cfg) with
    | none => rw [hs2] at hOk1; exact hOk1
    | some s2 => rw [hs2] at hOk1; exact (ex_ite_err hOk1).2
  dsimp -zeta only [jpS2] at hOk2
  obtain ⟨kern, src, dst, ⟨⟩, srcStage?, dstStage?, hKern, hSrc, hDst, _, hSS, hDS, hOk2⟩ := ex_bind_6 hOk2
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hOk2
  cases hPure
  exact ⟨b, m, k, n, ctrl, kern, src, dst, srcStage?, dstStage?,
    hDims, hCtrl, hKern, hSrc, hDst, hSS, hDS, rfl⟩

/-- Soundness extraction for `Vane.Verify.vVerifyNeMatmulL2Resident`. -/
theorem vVerifyNeMatmulL2Resident_ok {ws : Array DecodedWrite} {b c n : Nat}
    {baseAddr chsAddr rowAddr rowAAddr rowBAddr : Nat}
    {baseName chsName rowName rowAName rowBName dimName l2Reason prefixMsg : String}
    {isWrite : Bool} {role : L2AccessRole} {acc : VerifiedL2Access}
    (hOk : vVerifyNeMatmulL2Resident ws b c n baseAddr chsAddr rowAddr rowAAddr rowBAddr
            baseName chsName rowName rowAName rowBName dimName l2Reason prefixMsg isWrite role = .ok acc) :
    ∃ wBase,
      ws.find? (fun x => x.byteAddr == baseAddr) = some wBase ∧
      acc = { lo := wBase.value.toNat
              hi := wBase.value.toNat + alignUp (b * (c * (2 * alignUp n 8))) 64
              isWrite := isWrite, role := role } := by
  unfold vVerifyNeMatmulL2Resident at hOk
  obtain ⟨wBase, hBW, hOk⟩ := ex_bind_mf hOk
  extract_lets -underBinder +onlyGivenNames l2B expChs expBatch l2Bytes jpChs at hOk
  have h1 : jpChs () = .ok acc := by
    split at hOk
    · exact (ex_throw_ite hOk).2
    · exact (ex_throw_ite_prop hOk).2
  dsimp -zeta only [jpChs] at h1
  extract_lets -underBinder +onlyGivenNames jpRow at h1
  have h2 : jpRow () = .ok acc := by
    split at h1
    · exact (ex_throw_ite h1).2
    · exact h1
  dsimp -zeta only [jpRow] at h2
  obtain ⟨⟨⟩, _, hP⟩ := ex_bind_mf h2
  cases hP
  exact ⟨wBase, myRequireDecodedWrite_ok hBW, rfl⟩

/-- Elimination lemma for `Vane.Verify.vVerifyNeMatmulDmaStrides`. -/
theorem vVerifyNeMatmulDmaStrides_ok
    {ws : Array DecodedWrite} {b outerDim n off cap nAlign : Nat}
    {rowAddr planeAddr nAddr : Nat}
    {rowName planeName nName outerName dirLbl lbl prefixMsg : String}
    {planeSt nSt ext : Nat}
    (hOk : vVerifyNeMatmulDmaStrides ws b outerDim n off cap nAlign
            rowAddr planeAddr nAddr rowName planeName nName outerName dirLbl lbl prefixMsg =
          .ok (planeSt, nSt, ext)) :
    (match ws.find? (fun x => x.byteAddr == planeAddr) with
     | some wp => planeSt = wp.value.toNat
     | none => planeSt = alignUp (2 * n) 64) ∧
    (match ws.find? (fun x => x.byteAddr == nAddr) with
     | some wn => nSt = wn.value.toNat
     | none => nSt = outerDim * planeSt) ∧
    ext = (if b > 1 then (b - 1) * nSt else 0) + (outerDim - 1) * planeSt + alignUp (2 * n) 64 := by
  unfold vVerifyNeMatmulDmaStrides at hOk
  have ⟨_, hOk⟩ := ex_throw_ite hOk
  dsimp -zeta only at hOk
  extract_lets -underBinder +onlyGivenNames rowBN jpR at hOk
  have h1 : jpR () = .ok (planeSt, nSt, ext) := by
    split at hOk
    · exact (ex_throw_ite hOk).2
    · exact hOk
  dsimp -zeta only [jpR] at h1
  extract_lets -underBinder +onlyGivenNames jpPl at h1
  have hPl : ∃ ps,
      (match ws.find? (fun x => x.byteAddr == planeAddr) with
       | some wp => ps = wp.value.toNat
       | none => ps = alignUp (2 * n) 64) ∧
      jpPl ps = .ok (planeSt, nSt, ext) := by
    change (match ws.find? (fun x => x.byteAddr == planeAddr) with | some _ => _ | none => _) = _ at h1
    cases hf : ws.find? (fun x => x.byteAddr == planeAddr) with
    | some wp =>
      rw [hf] at h1; dsimp only at h1
      have ⟨_, h1⟩ := ex_throw_ite h1
      obtain ⟨_, hP, h1⟩ := ex_bind_mf h1; cases hP
      exact ⟨wp.value.toNat, rfl, h1⟩
    | none =>
      rw [hf] at h1; dsimp only at h1
      have ⟨_, h1⟩ := ex_throw_ite_prop h1
      obtain ⟨_, hP, h1⟩ := ex_bind_mf h1; cases hP
      exact ⟨alignUp (2 * n) 64, rfl, h1⟩
  obtain ⟨ps, hPsM, h2⟩ := hPl
  dsimp -zeta only [jpPl] at h2
  extract_lets -underBinder +onlyGivenNames jpN at h2
  have hN : ∃ ns,
      (match ws.find? (fun x => x.byteAddr == nAddr) with
       | some wn => ns = wn.value.toNat
       | none => ns = outerDim * ps) ∧
      jpN ns = .ok (planeSt, nSt, ext) := by
    change (match ws.find? (fun x => x.byteAddr == nAddr) with | some _ => _ | none => _) = _ at h2
    cases hf : ws.find? (fun x => x.byteAddr == nAddr) with
    | some wn =>
      rw [hf] at h2; dsimp only at h2
      have ⟨_, h2⟩ := ex_throw_ite h2
      obtain ⟨_, hP, h2⟩ := ex_bind_mf h2; cases hP
      exact ⟨wn.value.toNat, rfl, h2⟩
    | none =>
      rw [hf] at h2; dsimp only at h2
      have ⟨_, h2⟩ := ex_throw_ite_prop h2
      obtain ⟨_, hP, h2⟩ := ex_bind_mf h2; cases hP
      exact ⟨outerDim * ps, rfl, h2⟩
  obtain ⟨ns, hNsM, h3⟩ := hN
  dsimp -zeta only [jpN] at h3
  have ⟨_, hP⟩ := ex_throw_ite_prop h3
  cases hP
  exact ⟨hPsM, hNsM, rfl⟩

end Vane.Proofs
