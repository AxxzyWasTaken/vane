module

public import Vane.Proofs.MachineFootprint.Common
public import Vane.Proofs.MachineFootprint.VerifyCommon
import all Vane.Verify
import Vane.Proofs.ProofHelpers
import Vane.Proofs.WordLayout

public section

/-!
# Standard 3D-DMA, `MemRegion`, Stage-Bound, and Control Phase Extractors

Shared phase-extraction lemmas for the six standard `MemRegion` / 3D-DMA op families
(`VerifyNeAct`, `VerifyNeChannelReduce`, `VerifyNeConv`, `VerifyNePool`, `VerifyPe`,
`VerifyPePool`). Not imported by `VerifyNeView`, `VerifyNeMatmul`, `VerifyPeReduce`,
`Refinement`, or `DonatedConcurrent`.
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
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

-- ============================================================================
-- 1. 3D DMA Strides, Bounds, and `MemRegion` Port Extraction
-- ============================================================================

private def myVerifyDmaStridesAndBounds
    (writes : Array DecodedWrite) (c h w baseOff cap : Nat) (isSurface : Bool)
    (rowAddr planeAddr : Nat) (rowName planeName dirLabel targetLabel prefixMsg : String) :
    Except String (Nat × WriteCoverage) := do
  if baseOff % 64 != 0 then
    throw s!"{prefixMsg}: {dirLabel} {targetLabel} base offset {toHex baseOff} is not {64}-byte aligned"
  let rowStride ← match writes.find? (fun w => w.byteAddr == rowAddr) with
    | some wr =>
      let rs := wr.value.toNat
      if rs < 2 * w || rs % 64 != 0 then
        throw s!"{prefixMsg}: {dirLabel} row stride {rowName} ({rs}) must be >= {2 * w} and {64}-byte aligned"
      pure rs
    | none =>
      if h == 1 then pure (alignUp (2 * w) 64)
      else throw s!"{prefixMsg}: missing required register {rowName} ({toHex rowAddr}) for H={h} > 1"
  let planeStride ← match writes.find? (fun w => w.byteAddr == planeAddr) with
    | some wp =>
      let ps := wp.value.toNat
      if ps < h * rowStride || ps % 64 != 0 then
        throw s!"{prefixMsg}: {dirLabel} plane stride {planeName} ({ps}) must be >= H * rowStride ({h * rowStride}) and {64}-byte aligned"
      pure ps
    | none =>
      if c == 1 then pure (h * rowStride)
      else throw s!"{prefixMsg}: missing required register {planeName} ({toHex planeAddr}) for C={c} > 1"
  let extent := if c == 0 || h == 0 then 0 else (c - 1) * planeStride + h * rowStride
  if extent == 0 || baseOff + extent > cap then
    throw s!"{prefixMsg}: {dirLabel} range [{toHex baseOff}, {toHex (baseOff + extent)}) exceeds {targetLabel} capacity {cap}"
  if isSurface && c > 1 && planeStride > 0 && (baseOff % planeStride) + h * rowStride > planeStride then
    throw s!"{prefixMsg}: {dirLabel} {targetLabel} plane bleed: (baseOff % planeStride) ({toHex (baseOff % planeStride)}) + H * rowStride ({h * rowStride}) > planeStride ({planeStride})"
  let cov := classifyStridedWriteCoverage 1 1 c h w baseOff 0 0 planeStride rowStride
  pure (extent, cov)

/-- Spec matching `decodeDmaMemPort`'s row/plane stride semantics (explicit register or `h = 1` / `c = 1` default). -/
@[expose] def DmaPortSpec (ws : Array DecodedWrite) (rowAddr planeAddr c h w : Nat) (p : MemPort) : Prop :=
  p.layout = .chw ∧
  (match ws.find? (fun x => x.byteAddr == rowAddr) with
   | some wr => p.rowStride = wr.value.toNat
   | none => h = 1 ∧ p.rowStride = alignUp (2 * w) 64) ∧
  (match ws.find? (fun x => x.byteAddr == planeAddr) with
   | some wp => p.chanStride = wp.value.toNat
   | none => c = 1 ∧ p.chanStride = h * p.rowStride)

private theorem myVerifyDmaStridesAndBounds_extent_ge
    {ws : Array DecodedWrite} {c h w cV hV wV baseOff cap : Nat} {isSurface : Bool}
    {rowAddr planeAddr : Nat} {rowName planeName dirLabel targetLabel prefixMsg : String}
    {ext : Nat} {cov : WriteCoverage} {p : MemPort}
    (hVer : myVerifyDmaStridesAndBounds ws cV hV wV baseOff cap isSurface
      rowAddr planeAddr rowName planeName dirLabel targetLabel prefixMsg = .ok (ext, cov))
    (hPort : DmaPortSpec ws rowAddr planeAddr c h w p)
    (hStr : mfPortStridesOk p c h w)
    (hc0 : 0 < c) (hh0 : 0 < h)
    (hcLe : c ≤ cV) (hhLe : h ≤ hV) (hwLe : w ≤ wV) :
    p.extent c h w ≤ ext := by
  rcases hPort with ⟨hLay, hRowSpec, hPlaneSpec⟩
  unfold mfPortStridesOk at hStr
  rw [hLay] at hStr
  rcases hStr with ⟨_, hRowDvd, hPlaneDvd, hRowGe, _⟩
  unfold myVerifyDmaStridesAndBounds at hVer
  have ⟨_, hVer⟩ := ex_throw_ite hVer
  dsimp -zeta only at hVer
  extract_lets -underBinder +onlyGivenNames jpRow at hVer
  have hRowStep : ∃ rs : Nat,
      rs % 64 = 0 ∧ 2 * w + (h - 1) * p.rowStride ≤ hV * rs ∧ jpRow rs = .ok (ext, cov) := by
    cases hRow : ws.find? (fun x => x.byteAddr == rowAddr) with
    | some wr =>
      rw [hRow] at hRowSpec hVer
      have ⟨_, hVer1⟩ := ex_throw_ite hVer
      obtain ⟨rs, hRsEq, hVer1⟩ := ex_bind_mf hVer1
      cases hRsEq
      have h1 : 2 * w + (h - 1) * p.rowStride ≤ h * p.rowStride :=
        (ProofHelpers.add_pred_mul hh0) ▸ Nat.add_le_add_right hRowGe _
      have h2 : h * p.rowStride ≤ hV * p.rowStride := Nat.mul_le_mul_right _ hhLe
      exact ⟨wr.value.toNat, hRowSpec ▸ hRowDvd, hRowSpec ▸ Nat.le_trans h1 h2, hVer1⟩
    | none =>
      rw [hRow] at hRowSpec hVer
      rcases hRowSpec with ⟨hh1, _⟩
      dsimp -zeta only at hVer
      cases hhV1 : (hV == 1) with
      | true =>
        simp only [hhV1, ↓reduceIte] at hVer
        obtain ⟨rs, hRsEq, hVer1⟩ := ex_bind_mf hVer
        cases hRsEq
        have hhV : hV = 1 := beq_iff_eq.mp hhV1
        refine ⟨alignUp (2 * wV) 64, alignUp_dvd_64 _, ?_, hVer1⟩
        rw [hh1, hhV]; simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero, Nat.one_mul]
        exact Nat.le_trans (Nat.mul_le_mul_left 2 hwLe) (alignUp_ge (2 * wV) 64)
      | false => simp [hhV1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer
  obtain ⟨rs, hRs64, hRowBound, hVer1⟩ := hRowStep
  dsimp -zeta only [jpRow] at hVer1
  extract_lets -underBinder +onlyGivenNames jpPlane at hVer1
  have hPlaneStep : ∃ ps : Nat,
      ps % 64 = 0 ∧ (c - 1) * p.chanStride ≤ (cV - 1) * ps ∧ jpPlane ps = .ok (ext, cov) := by
    cases hPlane : ws.find? (fun x => x.byteAddr == planeAddr) with
    | some wp =>
      rw [hPlane] at hPlaneSpec hVer1
      have ⟨_, hVer2⟩ := ex_throw_ite hVer1
      obtain ⟨ps, hPsEq, hVer2⟩ := ex_bind_mf hVer2
      cases hPsEq
      exact ⟨wp.value.toNat, hPlaneSpec ▸ hPlaneDvd,
        hPlaneSpec ▸ Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hcLe 1), hVer2⟩
    | none =>
      rw [hPlane] at hPlaneSpec hVer1
      rcases hPlaneSpec with ⟨hc1, _⟩
      dsimp -zeta only at hVer1
      cases hcV1 : (cV == 1) with
      | true =>
        simp only [hcV1, ↓reduceIte] at hVer1
        obtain ⟨ps, hPsEq, hVer2⟩ := ex_bind_mf hVer1
        cases hPsEq
        refine ⟨hV * rs, ProofHelpers.mul_mod_zero_of_right hRs64, ?_, hVer2⟩
        rw [hc1]; simp
      | false => simp [hcV1, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer1
  obtain ⟨ps, hPs64, hPlaneBound, hVer2⟩ := hPlaneStep
  dsimp -zeta only [jpPlane] at hVer2
  have ⟨_, _, hVer⟩ := ex_throw_ite_2 hVer2
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hVer
  have hExtEq : ext = (cV - 1) * ps + hV * rs := by
    have hcNe : cV ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le hc0 hcLe)
    have hhNe : hV ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le hh0 hhLe)
    have h0 : (cV == 0 || hV == 0) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      exact ⟨hcNe, hhNe⟩
    rw [h0] at hVer; exact hVer.1.symm
  have hRawLe : 2 * w + (h - 1) * p.rowStride + (c - 1) * p.chanStride ≤
      (cV - 1) * ps + hV * rs :=
    Nat.add_comm ((cV - 1) * ps) (hV * rs) ▸ Nat.add_le_add hRowBound hPlaneBound
  have hDvd : ((cV - 1) * ps + hV * rs) % 64 = 0 :=
    ProofHelpers.add_mod_zero_of_both
      (ProofHelpers.mul_mod_zero_of_right hPs64)
      (ProofHelpers.mul_mod_zero_of_right hRs64)
  rw [MemPort.extent, hLay, hExtEq]
  exact alignUp_le_of_le_dvd hRawLe hDvd

private theorem decodeDmaMemPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {loAddr hiAddr dmaRowAddr dmaPlaneAddr c h w : Nat} {dir : SurfaceDirection} {label : String} {r : MemRegion}
    (hOk : decodeDmaMemPort info ws loAddr hiAddr dmaRowAddr dmaPlaneAddr dir c h w label = .ok r) :
    r.target ≠ .l2 ∧ DmaPortSpec ws dmaRowAddr dmaPlaneAddr c h w r.port ∧
    ∃ wLo wHi slot tgt,
      ws.find? (fun x => x.byteAddr == loAddr) = some wLo ∧
      ws.find? (fun x => x.byteAddr == hiAddr) = some wHi ∧
      wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
      resolveBarTarget info slot = .ok tgt ∧
      r.port.base = (wHi.value.toNat <<< 32) ||| wLo.value.toNat ∧
      match tgt with
      | .surface s => r.target = (match dir with | .input => .inputSurf s.sect.addr s.span.toNat | .output => .outputSurf s.sect.addr s.span.toNat)
      | .scratch sc => r.target = .scratch sc.size.toNat
      | _ => False := by
  unfold decodeDmaMemPort at hOk
  cases hfLo : ws.find? (fun x => x.byteAddr == loAddr) with
  | none => simp [hfLo] at hOk
  | some wLo =>
    rw [hfLo] at hOk; dsimp -zeta only at hOk
    cases hfHi : ws.find? (fun x => x.byteAddr == hiAddr) with
    | none => simp [hfHi] at hOk
    | some wHi =>
      rw [hfHi] at hOk; dsimp -zeta only at hOk
      cases hSLo : wLo.barSlot with
      | none => simp [hSLo] at hOk
      | some slot =>
        rw [hSLo] at hOk; dsimp -zeta only at hOk
        extract_lets -underBinder +onlyGivenNames jpSlot at hOk
        have ⟨hSHiNe, hOk⟩ := ex_ite_err hOk
        have hSHi : wHi.barSlot = some slot := by simpa using hSHiNe
        dsimp -zeta only [jpSlot] at hOk
        extract_lets -underBinder +onlyGivenNames jpRow at hOk
        have hRowEx : ∃ row,
            (match ws.find? (fun x => x.byteAddr == dmaRowAddr) with
             | some wr => row = wr.value.toNat
             | none => h = 1 ∧ row = alignUp (2 * w) 64) ∧
            jpRow row = .ok r := by
          cases hRw : ws.find? (fun x => x.byteAddr == dmaRowAddr) with
          | none =>
            rw [hRw] at hOk; dsimp -zeta only at hOk
            split at hOk
            · rename_i hh1
              obtain ⟨row, hP, hOk⟩ := ex_bind_mf hOk; cases hP
              exact ⟨alignUp (2 * w) 64, ⟨beq_iff_eq.mp hh1, rfl⟩, hOk⟩
            · cases hOk
          | some wr =>
            rw [hRw] at hOk
            obtain ⟨row, hP, hOk⟩ := ex_bind_mf hOk; cases hP
            exact ⟨wr.value.toNat, rfl, hOk⟩
        obtain ⟨row, hRowSpec, hOk⟩ := hRowEx
        dsimp -zeta only [jpRow] at hOk
        extract_lets -underBinder +onlyGivenNames jpPlane at hOk
        have hPlaneEx : ∃ plane,
            (match ws.find? (fun x => x.byteAddr == dmaPlaneAddr) with
             | some wp => plane = wp.value.toNat
             | none => c = 1 ∧ plane = h * row) ∧
            jpPlane plane = .ok r := by
          cases hPl : ws.find? (fun x => x.byteAddr == dmaPlaneAddr) with
          | none =>
            rw [hPl] at hOk; dsimp -zeta only at hOk
            split at hOk
            · rename_i hc1
              obtain ⟨plane, hP, hOk⟩ := ex_bind_mf hOk; cases hP
              exact ⟨h * row, ⟨beq_iff_eq.mp hc1, rfl⟩, hOk⟩
            · cases hOk
          | some wp =>
            rw [hPl] at hOk
            obtain ⟨plane, hP, hOk⟩ := ex_bind_mf hOk; cases hP
            exact ⟨wp.value.toNat, rfl, hOk⟩
        obtain ⟨plane, hPlaneSpec, hOk⟩ := hPlaneEx
        dsimp -zeta only [jpPlane] at hOk
        obtain ⟨⟨⟩, tgt, _, hRes, hOk⟩ := ex_bind_2 hOk
        cases tgt with
        | surface s =>
          dsimp -zeta only at hOk
          have ⟨_, hOk⟩ := ex_ite_err hOk
          have ⟨_, hOk⟩ := ex_ite_prop_err hOk
          cases hOk
          exact ⟨(by cases dir <;> simp), ⟨rfl, hRowSpec, hPlaneSpec⟩,
            wLo, wHi, slot, .surface s, rfl, rfl, hSLo, hSHi, hRes, rfl, by cases dir <;> rfl⟩
        | scratch sc =>
          dsimp -zeta only at hOk
          have ⟨_, hOk⟩ := ex_ite_err hOk
          have ⟨_, hOk⟩ := ex_ite_prop_err hOk
          cases hOk
          exact ⟨(fun hc => by cases hc), ⟨rfl, hRowSpec, hPlaneSpec⟩,
            wLo, wHi, slot, .scratch sc, rfl, rfl, hSLo, hSHi, hRes, rfl, rfl⟩
        | kernel _ => cases hOk
        | configZero => cases hOk

theorem decodeSrcMemPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {cfgAddr : Nat} {cfgName : String}
    {l2BaseAddr l2ChanAddr l2RowAddr fmtAddr loAddr hiAddr dmaRowAddr dmaPlaneAddr : Nat}
    {c h w : Nat} {label : String} {r : MemRegion}
    (hOk : decodeSrcMemPort info ws cfgAddr cfgName l2BaseAddr l2ChanAddr l2RowAddr
      fmtAddr loAddr hiAddr dmaRowAddr dmaPlaneAddr c h w label = .ok r) :
    ∃ cfgW mode,
      ws.find? (fun w => w.byteAddr == cfgAddr) = some cfgW ∧
      decodeFieldChecked (portCfgMultiLayout cfgName) cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        r.target = .l2 ∧ r.port.layout = .hcw ∧
        ∃ wB wC wR,
          ws.find? (fun w => w.byteAddr == l2BaseAddr) = some wB ∧
          ws.find? (fun w => w.byteAddr == l2ChanAddr) = some wC ∧
          ws.find? (fun w => w.byteAddr == l2RowAddr) = some wR ∧
          r.port.base = wB.value.toNat ∧
          r.port.chanStride = wC.value.toNat ∧
          r.port.rowStride = wR.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ r.target ≠ .l2 ∧ DmaPortSpec ws dmaRowAddr dmaPlaneAddr c h w r.port ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun w => w.byteAddr == loAddr) = some wLo ∧
          ws.find? (fun w => w.byteAddr == hiAddr) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          r.port.base = (wHi.value.toNat <<< 32) ||| wLo.value.toNat ∧
          match tgt with
          | .surface s => r.target = .inputSurf s.sect.addr s.span.toNat
          | .scratch sc => r.target = .scratch sc.size.toNat
          | _ => False) := by
  unfold decodeSrcMemPort at hOk
  obtain ⟨cfgVal, mode, _, hCfg, hMode, _, hOk⟩ := ex_bind_3 hOk
  obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
  have ⟨_, hOk⟩ := ex_ite_err hOk
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2; subst hL2
    simp only [BEq.refl, ↓reduceIte] at hOk
    obtain ⟨bV, cV, rV, ⟨⟩, hB, hC, hR, _, hOk⟩ := ex_bind_4 hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err hOk
    cases hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    obtain ⟨wC, hfC, rfl⟩ := reg_eq_find hC
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    exact ⟨rfl, rfl, wB, wC, wR, hfB, hfC, hfR, rfl, rfl, rfl⟩
  · intro hNe
    have hL2F : (mode == portModeL2) = false := beq_eq_false_iff_ne.mpr hNe
    simp only [hL2F, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hDma : mode = portModeDma
    · subst hDma
      simp only [BEq.refl, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      exact ⟨rfl, decodeDmaMemPort_extract hOk⟩
    · have hDmaF : (mode == portModeDma) = false := beq_eq_false_iff_ne.mpr hDma
      simp [hDmaF, unsupported] at hOk

theorem decodeResMemPort_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {c h w : Nat} {label : String} {r : MemRegion}
    (hOk : decodeResMemPort info ws c h w label = .ok r) :
    ∃ cfgW mode,
      ws.find? (fun w => w.byteAddr == regResCfg) = some cfgW ∧
      decodeFieldChecked resCfgMultiLayout cfgW.value "mode" = .ok mode ∧
      (mode = portModeL2 →
        r.target = .l2 ∧ r.port.layout = .hcw ∧
        ∃ wB wC wR,
          ws.find? (fun w => w.byteAddr == regResBase) = some wB ∧
          ws.find? (fun w => w.byteAddr == regResChanStride) = some wC ∧
          ws.find? (fun w => w.byteAddr == regResRowStride) = some wR ∧
          r.port.base = wB.value.toNat ∧
          r.port.chanStride = wC.value.toNat ∧
          r.port.rowStride = wR.value.toNat) ∧
      (mode ≠ portModeL2 →
        mode = portModeDma ∧ r.target ≠ .l2 ∧ DmaPortSpec ws regResDmaRowStride regResDmaPlaneStride c h w r.port ∧
        ∃ wLo wHi slot tgt,
          ws.find? (fun w => w.byteAddr == regResBaseLo) = some wLo ∧
          ws.find? (fun w => w.byteAddr == regResBaseHi) = some wHi ∧
          wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
          resolveBarTarget info slot = .ok tgt ∧
          r.port.base = (wHi.value.toNat <<< 32) ||| wLo.value.toNat ∧
          match tgt with
          | .surface s => r.target = .outputSurf s.sect.addr s.span.toNat
          | .scratch sc => r.target = .scratch sc.size.toNat
          | _ => False) := by
  unfold decodeResMemPort at hOk
  obtain ⟨cfgVal, mode, _, hCfg, hMode, _, hOk⟩ := ex_bind_3 hOk
  obtain ⟨cfgW, hfCfg, rfl⟩ := reg_eq_find hCfg
  have ⟨_, hOk⟩ := ex_ite_err hOk
  refine ⟨cfgW, mode, hfCfg, hMode, ?_, ?_⟩
  · intro hL2; subst hL2
    simp only [BEq.refl, ↓reduceIte] at hOk
    obtain ⟨bV, cV, rV, ⟨⟩, hB, hC, hR, _, hOk⟩ := ex_bind_4 hOk
    have ⟨_, hOk⟩ := ex_ite_prop_err hOk
    cases hOk
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    obtain ⟨wC, hfC, rfl⟩ := reg_eq_find hC
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    exact ⟨rfl, rfl, wB, wC, wR, hfB, hfC, hfR, rfl, rfl, rfl⟩
  · intro hNe
    have hL2F : (mode == portModeL2) = false := beq_eq_false_iff_ne.mpr hNe
    simp only [hL2F, Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases hDma : mode = portModeDma
    · subst hDma
      simp only [BEq.refl, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := ex_bind_mf hOk
      have ⟨_, hOk⟩ := ex_ite_err hOk
      exact ⟨rfl, decodeDmaMemPort_extract hOk⟩
    · have hDmaF : (mode == portModeDma) = false := beq_eq_false_iff_ne.mpr hDma
      simp [hDmaF, unsupported] at hOk

-- ============================================================================
-- 2. Stage Extraction & Standard Op Decoders
-- ============================================================================

theorem decodeSrcStage_some_extract {ws : Array DecodedWrite} {isNeAct : Bool}
    {src : MemRegion} {sh th l2BaseAddr l2RowAddr : Nat} {label : String} {r : L2Range}
    (hOk : decodeSrcStage ws isNeAct src sh th l2BaseAddr l2RowAddr label = .ok (some r)) :
    src.target ≠ .l2 ∧
    ∃ wB wR,
      ws.find? (fun w => w.byteAddr == l2BaseAddr) = some wB ∧
      ws.find? (fun w => w.byteAddr == l2RowAddr) = some wR ∧
      r.lo = wB.value.toNat ∧
      r.hi = wB.value.toNat + (if isNeAct then th else if sh > 1 then th else 1) * wR.value.toNat := by
  unfold decodeSrcStage at hOk
  cases ht : src.target with
  | l2 => simp [ht, pure, Except.pure] at hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    simp only [ht] at hOk
    obtain ⟨bV, rV, hB, hR, hOk⟩ := ex_bind_2 hOk
    obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
    cases hEq
    have hR0 := checkStageRange_ok hChk; subst hR0
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
    exact ⟨(by intro hc; cases hc), wB, wR, hfB, hfR, rfl, rfl⟩

private theorem decodeResStage_some_extract {ws : Array DecodedWrite} {isNeAct : Bool}
    {dst : MemRegion} {c w th : Nat} {label : String} {r : L2Range}
    (hOk : decodeResStage ws isNeAct dst c w th label = .ok (some r)) :
    dst.target ≠ .l2 ∧
    ∃ wCfg directU wB,
      ws.find? (fun w => w.byteAddr == regResCfg) = some wCfg ∧
      decodeFieldChecked resCfgMultiLayout wCfg.value "direct" = .ok directU ∧
      ws.find? (fun w => w.byteAddr == regResBase) = some wB ∧
      r.lo = wB.value.toNat ∧
      (directU = 1 →
        if isNeAct then
          ∃ wNC fU wNT fatU wuU,
            ws.find? (fun w => w.byteAddr == regNeCommon) = some wNC ∧
            decodeFieldChecked neCommonLayout wNC.value "F" = .ok fU ∧
            ws.find? (fun w => w.byteAddr == regNeTile) = some wNT ∧
            decodeFieldChecked neTileLayout wNT.value "fat" = .ok fatU ∧
            decodeFieldChecked neTileLayout wNT.value "WU" = .ok wuU ∧
            r.hi = wB.value.toNat + neDirectResBytes fU.toNat fatU.toNat wuU.toNat 0
        else
          ∃ wPT kU,
            ws.find? (fun w => w.byteAddr == regPeTile) = some wPT ∧
            decodeFieldChecked peTileLayout wPT.value "k" = .ok kU ∧
            let stripW := (1 : Nat) <<< kU.toNat
            let expDrow := 2 * min (alignUp w 8) (max stripW 32)
            r.hi = wB.value.toNat + alignUp (max 2048 (min (c * expDrow * th) (4 * expDrow * th))) 64) ∧
      (directU ≠ 1 →
        ∃ wR, ws.find? (fun w => w.byteAddr == regResRowStride) = some wR ∧
          r.hi = wB.value.toNat + th * wR.value.toNat) := by
  unfold decodeResStage at hOk
  cases ht : dst.target with
  | l2 => simp [ht, pure, Except.pure] at hOk
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    simp only [ht] at hOk
    obtain ⟨cfgV, dirU, bV, hCfg, hDir, hB, hOk⟩ := ex_bind_3 hOk
    obtain ⟨wCfg, hfCfg, rfl⟩ := reg_eq_find hCfg
    obtain ⟨wB, hfB, rfl⟩ := reg_eq_find hB
    cases hD : (dirU == 1) with
    | true =>
      have hD1 : dirU = 1 := by simpa using hD
      simp only [hD, ↓reduceIte] at hOk
      cases isNeAct with
      | true =>
        simp only [↓reduceIte] at hOk
        obtain ⟨ncV, fU, ntV, fatU, wuU, hNC, hF, hNT, hFat, hWu, hOk⟩ := ex_bind_5 hOk
        obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
        cases hEq
        have hR0 := checkStageRange_ok hChk; subst hR0
        obtain ⟨wNC, hfNC, rfl⟩ := reg_eq_find hNC
        obtain ⟨wNT, hfNT, rfl⟩ := reg_eq_find hNT
        exact ⟨(by intro hc; cases hc), wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
          fun _ => ⟨wNC, fU, wNT, fatU, wuU, hfNC, hF, hfNT, hFat, hWu, rfl⟩, fun hNe => absurd hD1 hNe⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hOk
        obtain ⟨ptV, kU, hPT, hK, hOk⟩ := ex_bind_2 hOk
        obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
        cases hEq
        have hR0 := checkStageRange_ok hChk; subst hR0
        obtain ⟨wPT, hfPT, rfl⟩ := reg_eq_find hPT
        exact ⟨(by intro hc; cases hc), wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
          fun _ => ⟨wPT, kU, hfPT, hK, rfl⟩, fun hNe => absurd hD1 hNe⟩
    | false =>
      have hDNe : dirU ≠ 1 := by simpa using hD
      simp only [hD, Bool.false_eq_true, ↓reduceIte] at hOk
      obtain ⟨rV, hR, hOk⟩ := ex_bind_mf hOk
      obtain ⟨r0, hChk, hEq⟩ := ex_map_ok hOk
      cases hEq
      have hR0 := checkStageRange_ok hChk; subst hR0
      obtain ⟨wR, hfR, rfl⟩ := reg_eq_find hR
      exact ⟨(by intro hc; cases hc), wCfg, dirU, wB, hfCfg, hDir, hfB, rfl,
        fun hEq1 => absurd hEq1 hDNe, fun _ => ⟨wR, hfR, rfl⟩⟩

private theorem decodeDims_extract {ws : Array DecodedWrite} {c h w : Nat}
    (hOk : decodeDims ws = .ok (c, h, w)) :
    ∃ wWin winU wHin hinU wCin,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧
      w = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHin) = some wHin ∧
      decodeFieldChecked (dim16Layout "Hin") wHin.value "val" = .ok hinU ∧
      h = hinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧
      c = wCin.value.toNat := by
  unfold decodeDims at hOk
  obtain ⟨wW, winU, wH, hinU, cV, _, hW, hWin, hH, hHin, hC, _, hOk⟩ := ex_bind_6 hOk
  obtain ⟨_, _, _, _, _, _, _, _, hOk⟩ := ex_bind_4 hOk
  have ⟨_, _, hOk⟩ := ex_ite_err_2 hOk
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW
  obtain ⟨wHin, hfHin, rfl⟩ := reg_eq_find hH
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC
  cases hb : ws.find? (fun x => x.byteAddr == regBatchN) with
  | none =>
    simp only [hb, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl⟩
    exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl⟩
  | some wb =>
    simp only [hb] at hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl⟩
    exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl⟩

theorem decodeOneSrcOp_extract {info : HwxInfo} {ws : Array DecodedWrite}
    {known : List Nat} {isNeAct : Bool} {f : UInt16 → UInt16} {op : DecodedTaskOp}
    (hOk : decodeOneSrcOp info ws known isNeAct f = .ok op) :
    ws.find? (fun w => !known.contains w.byteAddr) = none ∧
    ∃ c h w th src dst srcStage? dstStage?,
      decodeDims ws = .ok (c, h, w) ∧
      decodeTh ws h = .ok th ∧
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        c h w "source port" = .ok src ∧
      decodeResMemPort info ws c h w "result port" = .ok dst ∧
      decodeSrcStage ws isNeAct src h th regSrc1Base regSrc1RowStride "source port" = .ok srcStage? ∧
      decodeResStage ws isNeAct dst c w th "result port" = .ok dstStage? ∧
      op = .oneSrc c h w src dst srcStage? dstStage? f := by
  unfold decodeOneSrcOp at hOk
  extract_lets -underBinder +onlyGivenNames jpKn at hOk
  have hKnNone : ws.find? (fun w => !known.contains w.byteAddr) = none ∧ jpKn () = .ok op := by
    cases hkn : ws.find? (fun w => !known.contains w.byteAddr) with
    | some w => rw [hkn] at hOk; simp [unsupported, bind, Except.bind] at hOk
    | none => rw [hkn] at hOk; exact ⟨rfl, hOk⟩
  obtain ⟨hKn, hOk⟩ := hKnNone
  dsimp -zeta only [jpKn] at hOk
  obtain ⟨⟨c, h, w⟩, th, hDims, hTh, hOk⟩ := ex_bind_2 hOk
  extract_lets -underBinder +onlyGivenNames jpS2 at hOk
  have hOk1 : jpS2 () = .ok op := by
    cases hs2 : ws.find? (fun x => x.byteAddr == regSrc2Cfg) with
    | none => rw [hs2] at hOk; exact hOk
    | some s2 => rw [hs2] at hOk; exact (ex_ite_err hOk).2
  dsimp -zeta only [jpS2] at hOk1
  obtain ⟨src, dst, ⟨⟩, srcStage?, dstStage?, ⟨⟩, hSrc, hDst, _, hSS, hDS, _, hPure⟩ := ex_bind_6 hOk1
  cases hPure
  exact ⟨hKn, c, h, w, th, src, dst, srcStage?, dstStage?, hDims, hTh, hSrc, hDst, hSS, hDS, rfl⟩

theorem decodeTwoSrcOp_extract {info : HwxInfo} {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodeTwoSrcOp info ws = .ok op) :
    ws.find? (fun w => !binaryRegs.contains w.byteAddr) = none ∧
    ∃ bop c h w th bcast c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage?,
      decodeDims ws = .ok (c, h, w) ∧
      decodeTh ws h = .ok th ∧
      reg ws regPeBcast "peBcast" = .ok bcast ∧
      srcDims bcast "src1" c h w = .ok (c1, h1, w1) ∧
      srcDims bcast "src2" c h w = .ok (c2, h2, w2) ∧
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        c1 h1 w1 "source 1 port" = .ok src1 ∧
      decodeSrcMemPort info ws regSrc2Cfg "src2Cfg"
        regSrc2Base regSrc2ChanStride regSrc2RowStride
        regSrc2Fmt regSrc2BaseLo regSrc2BaseHi regSrc2DmaRowStride regSrc2DmaPlaneStride
        c2 h2 w2 "source 2 port" = .ok src2 ∧
      decodeResMemPort info ws c h w "result port" = .ok dst ∧
      decodeSrcStage ws false src1 h1 th regSrc1Base regSrc1RowStride "source 1 port" = .ok src1Stage? ∧
      decodeSrcStage ws false src2 h2 th regSrc2Base regSrc2RowStride "source 2 port" = .ok src2Stage? ∧
      decodeResStage ws false dst c w th "result port" = .ok dstStage? ∧
      op = .twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? bop := by
  unfold decodeTwoSrcOp at hOk
  extract_lets -underBinder +onlyGivenNames jpOp at hOk
  have hOpEx : ∃ bop, jpOp bop = .ok op := by
    cases hf : ws.find? (fun x => x.byteAddr == regPeOp) with
    | none => simp [hf, bind, Except.bind] at hOk
    | some w =>
      simp only [hf] at hOk
      cases hb : BinaryOp.ofWord? w.value with
      | none => simp [hb, unsupported, bind, Except.bind] at hOk
      | some bop =>
        simp only [hb] at hOk
        obtain ⟨b, hbEq, hOk⟩ := ex_bind_mf hOk
        cases hbEq; exact ⟨bop, hOk⟩
  obtain ⟨bop, hOk⟩ := hOpEx
  dsimp -zeta only [jpOp] at hOk
  extract_lets -underBinder +onlyGivenNames jpKn at hOk
  have hKnEx : ws.find? (fun w => !binaryRegs.contains w.byteAddr) = none ∧ jpKn () = .ok op := by
    cases hkn : ws.find? (fun w => !binaryRegs.contains w.byteAddr) with
    | some w => rw [hkn] at hOk; simp [unsupported, bind, Except.bind] at hOk
    | none => rw [hkn] at hOk; exact ⟨rfl, hOk⟩
  obtain ⟨hKn, hOk⟩ := hKnEx
  dsimp -zeta only [jpKn] at hOk
  obtain ⟨⟨c, h, w⟩, th, bcast, ⟨c1, h1, w1⟩, ⟨c2, h2, w2⟩, src1, hDims, hTh, hBcast, hD1, hD2, hSrc1, hOk⟩ :=
    ex_bind_6 hOk
  obtain ⟨src2, dst, ⟨⟩, ⟨⟩, src1Stage?, src2Stage?, hSrc2, hDst, _, _, hSS1, hSS2, hOk⟩ := ex_bind_6 hOk
  obtain ⟨dstStage?, ⟨⟩, hDS, _, hPure⟩ := ex_bind_2 hOk
  cases hPure
  exact ⟨hKn, bop, c, h, w, th, bcast, c1, h1, w1, c2, h2, w2, src1, src2, dst, src1Stage?, src2Stage?, dstStage?,
    hDims, hTh, hBcast, hD1, hD2, hSrc1, hSrc2, hDst, hSS1, hSS2, hDS, rfl⟩

theorem decodeNeChannelReduceDims_extract {ws : Array DecodedWrite}
    {cin h w : Nat}
    (hOk : decodeNeChannelReduceDims ws = .ok (cin, h, w)) :
    ∃ wWin winU wHin hinU wCin,
      ws.find? (fun x => x.byteAddr == regWin) = some wWin ∧
      decodeFieldChecked (dim16Layout "Win") wWin.value "val" = .ok winU ∧ w = winU.toNat ∧
      ws.find? (fun x => x.byteAddr == regHin) = some wHin ∧
      decodeFieldChecked (dim16Layout "Hin") wHin.value "val" = .ok hinU ∧ h = hinU.toNat ∧
      ws.find? (fun x => x.byteAddr == regCin) = some wCin ∧ cin = wCin.value.toNat := by
  unfold decodeNeChannelReduceDims at hOk
  obtain ⟨vW, winU, vH, hinU, vC, _, hW, hWin, hH, hHin, hC, _, hOk⟩ := ex_bind_6 hOk
  obtain ⟨_, _, _, _, _, _, _, _, hOk⟩ := ex_bind_4 hOk
  have ⟨_, _, _, hOk⟩ := ex_ite_err_3 hOk
  obtain ⟨wWin, hfWin, rfl⟩ := reg_eq_find hW
  obtain ⟨wHin, hfHin, rfl⟩ := reg_eq_find hH
  obtain ⟨wCin, hfCin, rfl⟩ := reg_eq_find hC
  cases hb : ws.find? (fun x => x.byteAddr == regBatchN) with
  | none =>
    simp only [hb, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl⟩
    exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl⟩
  | some wb =>
    simp only [hb] at hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hOk
    rcases hOk with ⟨rfl, rfl, rfl⟩
    exact ⟨wWin, winU, wHin, hinU, wCin, hfWin, hWin, rfl, hfHin, hHin, rfl, hfCin, rfl⟩

theorem decodeNeChannelReduceOp_extract {info : HwxInfo}
    {ws : Array DecodedWrite} {op : DecodedTaskOp}
    (hOk : decodeNeChannelReduceOp info ws = .ok op) :
    ws.find? (fun w => !neChannelReduceRegs.contains w.byteAddr) = none ∧
    ∃ cin h w th kind src dst srcStage? dstStage?,
      decodeNeChannelReduceDims ws = .ok (cin, h, w) ∧
      decodeTh ws h = .ok th ∧
      decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
        regSrc1Base regSrc1ChanStride regSrc1RowStride
        regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
        cin h w "source port" = .ok src ∧
      decodeResMemPort info ws 1 h w "result port" = .ok dst ∧
      decodeSrcStage ws true src h th regSrc1Base regSrc1RowStride "source port" = .ok srcStage? ∧
      decodeResStage ws true dst 1 w th "result port" = .ok dstStage? ∧
      op = .neChannelReduce cin h w kind src dst srcStage? dstStage? := by
  unfold decodeNeChannelReduceOp at hOk
  extract_lets -underBinder +onlyGivenNames jpKn at hOk
  have hKnEx : ws.find? (fun w => !neChannelReduceRegs.contains w.byteAddr) = none ∧ jpKn () = .ok op := by
    cases hkn : ws.find? (fun w => !neChannelReduceRegs.contains w.byteAddr) with
    | some w => rw [hkn] at hOk; simp [unsupported, bind, Except.bind] at hOk
    | none => rw [hkn] at hOk; exact ⟨rfl, hOk⟩
  obtain ⟨hKn, hOk⟩ := hKnEx
  dsimp -zeta only [jpKn] at hOk
  obtain ⟨⟨cin, h, w⟩, _, hDims, _, hOk⟩ := ex_bind_2 hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, _, _, hOk⟩ := ex_bind_2 hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, _, _, _, _, hOk⟩ := ex_bind_3 hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨_, _, _, _, hOk⟩ := ex_bind_2 hOk
  have ⟨_, hOk⟩ := ex_ite_err hOk
  obtain ⟨th, hTh, hOk⟩ := ex_bind_mf hOk
  extract_lets -underBinder +onlyGivenNames jpS2 at hOk
  have hOk1 : jpS2 () = .ok op := by
    cases hs2 : ws.find? (fun x => x.byteAddr == regSrc2Cfg) with
    | none => rw [hs2] at hOk; exact hOk
    | some s2 => rw [hs2] at hOk; exact (ex_ite_err hOk).2
  dsimp -zeta only [jpS2] at hOk1
  obtain ⟨kind, src, dst, ⟨⟩, srcStage?, dstStage?, _, hSrc, hDst, _, hSS, hDS, hOk1⟩ := ex_bind_6 hOk1
  obtain ⟨⟨⟩, _, hPure⟩ := ex_bind_mf hOk1
  cases hPure
  exact ⟨hKn, cin, h, w, th, kind, src, dst, srcStage?, dstStage?,
    hDims, hTh, hSrc, hDst, hSS, hDS, rfl⟩

-- ============================================================================
-- 3. Control, Dimension-Match, 3D-DMA Append, and L2 Coverage Phases
-- ============================================================================

theorem vDecodeCommonDims_match_dims {ws : Array DecodedWrite} {d : DecodedCommonDims}
    {c h w th : Nat}
    (hV : vDecodeCommonDims ws = .ok d)
    (hDims : decodeDims ws = .ok (c, h, w))
    (hTh : decodeTh ws h = .ok th) :
    c = d.cin ∧ h = d.hin ∧ w = d.win ∧ th = d.th := by
  obtain ⟨wWin, winU, wHin, hinU, wCin, _, _, _, _, _, wTH, thU,
    hfWin, hWinU, hdW, hfHin, hHinU, hdH, hfCin, hdC, _, _, _, _, _, _, _, _, hfTh, hThU, hdTh⟩ :=
    vDecodeCommonDims_ok hV
  obtain ⟨wW', winU', wH', hinU', wC', hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl⟩ :=
    decodeDims_extract hDims
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  rw [hfWin] at hfW'; cases hfW'; rw [hWinU] at hWin'; cases hWin'
  rw [hfHin] at hfH'; cases hfH'; rw [hHinU] at hHin'; cases hHin'
  rw [hfCin] at hfC'; cases hfC'
  rw [hfTh] at hfT'; cases hfT'; rw [hThU] at hThU'; cases hThU'
  exact ⟨hdC.symm, hdH.symm, hdW.symm, hdTh.symm⟩

/-- Elimination lemma for `Vane.Verify.vDecodeNeCtrl`. -/
theorem vDecodeNeCtrl_ok {target : Target} {ws : Array DecodedWrite}
    {logNE maxShMax : Nat} {allowWide3x3 : Bool} {reqOcg? : Option Nat} {prefixMsg : String}
    {ctrl : DecodedNeCtrl}
    (h : vDecodeNeCtrl target ws logNE maxShMax allowWide3x3 reqOcg? prefixMsg = .ok ctrl) :
    ∃ wNC wNT fU ocgU fatU wuU,
      ws.find? (fun x => x.byteAddr == regNeCommon) = some wNC ∧
      decodeFieldChecked neCommonLayout wNC.value "F" = .ok fU ∧ ctrl.f = fU.toNat ∧
      ws.find? (fun x => x.byteAddr == regNeTile) = some wNT ∧
      decodeFieldChecked neTileLayout wNT.value "ocg" = .ok ocgU ∧ ctrl.ocg = ocgU.toNat ∧
      decodeFieldChecked neTileLayout wNT.value "fat" = .ok fatU ∧ ctrl.fat = fatU.toNat ∧
      decodeFieldChecked neTileLayout wNT.value "WU" = .ok wuU ∧ ctrl.wu = wuU.toNat := by
  unfold vDecodeNeCtrl at h
  obtain ⟨_, wNC, wNT, _, hNCW, hNTW, h⟩ := ex_bind_3 h
  have ⟨_, h⟩ := ex_throw_ite h
  obtain ⟨_, _, _, _, fU, _, _, _, _, _, hFU, _, h⟩ := ex_bind_6 h
  have ⟨_, _, _, h⟩ := ex_throw_ite_3 h
  obtain ⟨ocgU, fatU, wuU, hOcgU, hFatU, hWuU, h⟩ := ex_bind_3 h
  extract_lets -underBinder +onlyGivenNames wuV jpOcg at h
  have h1 : jpOcg () = Except.ok ctrl := by
    cases reqOcg? with
    | none => exact h
    | some _ => exact (ex_throw_ite h).2
  dsimp -zeta only [jpOcg] at h1
  have ⟨_, h1⟩ := ex_throw_ite_prop h1; dsimp -zeta only at h1
  have ⟨_, h1⟩ := ex_throw_ite_prop h1; dsimp -zeta only at h1
  have ⟨_, _, hP⟩ := ex_throw_ite_2 h1
  cases hP
  exact ⟨wNC, wNT, fU, ocgU, fatU, wuU, myRequireDecodedWrite_ok hNCW, hFU, rfl,
    myRequireDecodedWrite_ok hNTW, hOcgU, rfl, hFatU, rfl, hWuU, rfl⟩

/-- Elimination lemma for `Vane.Verify.vDecodePeCtrl`. -/
theorem vDecodePeCtrl_ok {ws : Array DecodedWrite} {allowedModes : Array UInt32}
    {prefixMsg : String} {peMode : UInt32} {k m : Nat}
    (h : vDecodePeCtrl ws allowedModes prefixMsg = .ok (peMode, k, m)) :
    ∃ wPc wPt kU,
      ws.find? (fun x => x.byteAddr == regPeCommon) = some wPc ∧
      decodeFieldChecked peCommonLayout wPc.value "mode" = .ok peMode ∧
      ws.find? (fun x => x.byteAddr == regPeTile) = some wPt ∧
      decodeFieldChecked peTileLayout wPt.value "k" = .ok kU ∧ k = kU.toNat := by
  unfold vDecodePeCtrl at h
  obtain ⟨wPc, wPt, _, hPcW, hPtW, _, h⟩ := ex_bind_3 h
  have ⟨_, h⟩ := ex_throw_ite h
  obtain ⟨pm, hPm, h⟩ := ex_bind_mf h
  have ⟨_, h⟩ := ex_throw_ite h
  obtain ⟨kU, _, hKU, _, hP⟩ := ex_bind_2 h
  cases hP
  exact ⟨wPc, wPt, kU, myRequireDecodedWrite_ok hPcW, hPm, myRequireDecodedWrite_ok hPtW, hKU, rfl⟩

private theorem vVerifySrcDma3D_ok
    {info : HwxInfo} {ws : Array DecodedWrite} {tgt : BarTarget}
    {c h w off depAddr cfgAddr fmtAddr rowAddr planeAddr : Nat}
    {depName cfgName fmtName rowName planeName : String}
    {port : DramAccessPort} {taskId : Nat} {isFirst : Bool} {prefixMsg : String}
    {dk dd : Nat} {acc : VerifiedDramAccess}
    (hOk : vVerifySrcDma3D info ws tgt c h w off depAddr cfgAddr fmtAddr rowAddr planeAddr
            depName cfgName fmtName rowName planeName port taskId isFirst prefixMsg = .ok (dk, dd, acc)) :
    ∃ ext cov,
      myVerifyDmaStridesAndBounds ws c h w off (vDmaTargetInfo info tgt).2.1 (vDmaTargetInfo info tgt).2.2.1
        rowAddr planeAddr rowName planeName "input DMA" (vDmaTargetInfo info tgt).2.2.2 prefixMsg = .ok (ext, cov) ∧
      acc = { resource := (vDmaTargetInfo info tgt).1, lo := off, hi := off + ext, isWrite := false, port := port } := by
  unfold vVerifySrcDma3D at hOk
  obtain ⟨⟨dk', dd', resId, cap, isSurf, lbl⟩, ⟨ext, cov⟩, hHdr, hExt, hP⟩ := ex_bind_2 hOk
  have hInfo := vVerifySrcDmaHeader_ok hHdr
  cases hP
  have h1 : resId = (vDmaTargetInfo info tgt).1 := congrArg Prod.fst hInfo
  have h2 : cap = (vDmaTargetInfo info tgt).2.1 := congrArg (fun x => x.2.1) hInfo
  have h3 : isSurf = (vDmaTargetInfo info tgt).2.2.1 := congrArg (fun x => x.2.2.1) hInfo
  have h4 : lbl = (vDmaTargetInfo info tgt).2.2.2 := congrArg (fun x => x.2.2.2) hInfo
  subst h1; subst h2; subst h3; subst h4
  exact ⟨ext, cov, hExt, rfl⟩

private theorem vVerifyResDma3D_ok
    {info : HwxInfo} {ws : Array DecodedWrite} {tgt : BarTarget}
    {c h w off taskId : Nat} {direct : Bool} {prefixMsg : String}
    {acc : VerifiedDramAccess}
    (hOk : vVerifyResDma3D info ws tgt c h w off taskId direct prefixMsg = .ok acc) :
    ∃ ext cov,
      myVerifyDmaStridesAndBounds ws c h w off (vDmaTargetInfo info tgt).2.1 (vDmaTargetInfo info tgt).2.2.1
        regResDmaRowStride regResDmaPlaneStride "resDmaRowStride" "resDmaPlaneStride" "output DMA" (vDmaTargetInfo info tgt).2.2.2 prefixMsg = .ok (ext, cov) ∧
      acc = { resource := (vDmaTargetInfo info tgt).1, lo := off, hi := off + ext, isWrite := true, port := .resDma, coverage := cov } := by
  unfold vVerifyResDma3D at hOk
  obtain ⟨⟨resId, cap, isSurf, lbl⟩, ⟨ext, cov⟩, hHdr, hExt, hP⟩ := ex_bind_2 hOk
  have hInfo := vVerifyResDmaHeader_ok hHdr
  cases hP
  have h1 : resId = (vDmaTargetInfo info tgt).1 := congrArg Prod.fst hInfo
  have h2 : cap = (vDmaTargetInfo info tgt).2.1 := congrArg (fun x => x.2.1) hInfo
  have h3 : isSurf = (vDmaTargetInfo info tgt).2.2.1 := congrArg (fun x => x.2.2.1) hInfo
  have h4 : lbl = (vDmaTargetInfo info tgt).2.2.2 := congrArg (fun x => x.2.2.2) hInfo
  subst h1; subst h2; subst h3; subst h4
  exact ⟨ext, cov, hExt, rfl⟩

private theorem vAppendSrcDma3D_core
    {info : HwxInfo} {ws : Array DecodedWrite} {t c h w cV hV wV : Nat}
    {depAddr cfgAddr fmtAddr rowAddr planeAddr taskId : Nat}
    {depName cfgName fmtName rowName planeName prefixMsg : String}
    {port : DramAccessPort} {op : MicroOp} {isFirst : Bool}
    {src : MemRegion} {d0 : Array VerifiedDramAccess}
    {slot : UInt8} {tgt : BarTarget} {off dk dd : Nat} {acc : VerifiedDramAccess}
    (hResT : resolveBarTarget info slot = .ok tgt)
    (hB1 : src.port.base = off)
    (hTgtMatch : match (generalizing := false) tgt with
      | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
      | .scratch sc => src.target = .scratch sc.size.toNat
      | _ => False)
    (hPort : DmaPortSpec ws rowAddr planeAddr c h w src.port)
    (hStr : mfPortStridesOk src.port c h w)
    (hc0 : 0 < c) (hh0 : 0 < h) (hcLe : c ≤ cV) (hhLe : h ≤ hV) (hwLe : w ≤ wV)
    (hAcc : vVerifySrcDma3D info ws tgt cV hV wV off
      depAddr cfgAddr fmtAddr rowAddr planeAddr
      depName cfgName fmtName rowName planeName port taskId isFirst prefixMsg = .ok (dk, dd, acc))
    (hOp : ∀ res lo hi, op = dramAccessOp t { resource := res, lo := lo, hi := hi, isWrite := false, port := port } := by intro _ _ _; rfl) :
    (∀ x ∈ d0.toList, x ∈ (d0.push acc).toList) ∧
    (src.target ≠ .l2 →
      ∃ a ∈ (d0.push acc).toList, op = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
        a.isWrite = false ∧ a.lo ≤ src.port.base ∧ src.port.base + src.port.extent c h w ≤ a.hi) := by
  obtain ⟨ext, cov, hExt, rfl⟩ := vVerifySrcDma3D_ok hAcc
  have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt hPort hStr hc0 hh0 hcLe hhLe hwLe
  cases tgt with
  | surface s =>
    refine ⟨fun _ hx => mem_toList_push_left hx, fun _ => ?_⟩
    refine ⟨_, mem_toList_push_right _ _, hOp _ _ _,
      by dsimp only; rw [hTgtMatch, vDmaTargetInfo_surface_res]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩,
      rfl, by dsimp only; rw [hB1]; exact Nat.le_refl _, by dsimp only; rw [hB1]; exact Nat.add_le_add_left hExtGe _⟩
  | scratch sc =>
    refine ⟨fun _ hx => mem_toList_push_left hx, fun _ => ?_⟩
    refine ⟨_, mem_toList_push_right _ _, hOp _ _ _,
      by dsimp only; rw [hTgtMatch, vDmaTargetInfo_scratch_res]; rfl,
      rfl, by dsimp only; rw [hB1]; exact Nat.le_refl _, by dsimp only; rw [hB1]; exact Nat.add_le_add_left hExtGe _⟩
  | kernel _ => exact False.elim hTgtMatch
  | configZero => exact False.elim hTgtMatch

/-- Soundness extraction for `Vane.Verify.vAppendSrc1Dma3D`. -/
theorem vAppendSrc1Dma3D_ok
    {info : HwxInfo} {ws : Array DecodedWrite} {t c h w cV hV wV taskId : Nat}
    {isFirst : Bool} {prefixMsg : String} {mV : UInt32} {src : MemRegion}
    {d0 d1 : Array VerifiedDramAccess} {sy0 sy1 : TaskSyncInfo}
    {src1DmaTgt? : Option (UInt8 × BarTarget × Nat)}
    (hL2Ex : mV = portModeL2 → src.target = .l2)
    (hTgtL2 : mV = portModeL2 → src1DmaTgt? = none)
    (hTgtDma : mV ≠ portModeL2 → ∃ slot tgt off, src1DmaTgt? = some (slot, tgt, off) ∧
      resolveBarTarget info slot = .ok tgt ∧ src.port.base = off ∧
      match tgt with
      | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
      | .scratch sc => src.target = .scratch sc.size.toNat
      | _ => False)
    (hPort : mV ≠ portModeL2 → DmaPortSpec ws regSrc1DmaRowStride regSrc1DmaPlaneStride c h w src.port)
    (hStr : mfPortStridesOk src.port c h w)
    (hc0 : 0 < c) (hh0 : 0 < h) (hcLe : c ≤ cV) (hhLe : h ≤ hV) (hwLe : w ≤ wV)
    (hOk : vAppendSrc1Dma3D info ws src1DmaTgt? cV hV wV taskId isFirst prefixMsg d0 sy0 = .ok (d1, sy1)) :
    (∀ x ∈ d0.toList, x ∈ d1.toList) ∧
    (src.target ≠ .l2 →
      ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
        a.isWrite = false ∧ a.lo ≤ src.port.base ∧ src.port.base + src.port.extent c h w ≤ a.hi) := by
  unfold vAppendSrc1Dma3D at hOk
  by_cases hMode : mV = portModeL2
  · cases src1DmaTgt? with
    | none => cases hOk; exact ⟨fun _ hx => hx, fun hne => absurd (hL2Ex hMode) hne⟩
    | some _ => cases hTgtL2 hMode
  · obtain ⟨slot, tgt, off, hSome, hResT, hB1, hTgtMatch⟩ := hTgtDma hMode
    cases src1DmaTgt? with
    | none => cases hSome
    | some _ =>
      cases hSome; dsimp -zeta only at hOk
      obtain ⟨⟨dk, dd, acc⟩, hAcc, hP⟩ := ex_bind_mf hOk; cases hP
      exact vAppendSrcDma3D_core hResT hB1 hTgtMatch (hPort hMode) hStr hc0 hh0 hcLe hhLe hwLe hAcc

/-- Soundness extraction for `Vane.Verify.vAppendSrc2Dma3D`. -/
theorem vAppendSrc2Dma3D_ok
    {info : HwxInfo} {ws : Array DecodedWrite} {t c h w cV hV wV taskId : Nat}
    {isFirst : Bool} {prefixMsg : String} {mV : UInt32} {src : MemRegion}
    {d0 d1 : Array VerifiedDramAccess} {sy0 sy1 : TaskSyncInfo}
    {src2DmaTgt? : Option (UInt8 × BarTarget × Nat)}
    (hL2Ex : mV = portModeL2 → src.target = .l2)
    (hTgtL2 : mV = portModeL2 → src2DmaTgt? = none)
    (hTgtDma : mV ≠ portModeL2 → ∃ slot tgt off, src2DmaTgt? = some (slot, tgt, off) ∧
      resolveBarTarget info slot = .ok tgt ∧ src.port.base = off ∧
      match tgt with
      | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
      | .scratch sc => src.target = .scratch sc.size.toNat
      | _ => False)
    (hPort : mV ≠ portModeL2 → DmaPortSpec ws regSrc2DmaRowStride regSrc2DmaPlaneStride c h w src.port)
    (hStr : mfPortStridesOk src.port c h w)
    (hc0 : 0 < c) (hh0 : 0 < h) (hcLe : c ≤ cV) (hhLe : h ≤ hV) (hwLe : w ≤ wV)
    (hOk : vAppendSrc2Dma3D info ws src2DmaTgt? cV hV wV taskId isFirst prefixMsg d0 sy0 = .ok (d1, sy1)) :
    (∀ x ∈ d0.toList, x ∈ d1.toList) ∧
    (src.target ≠ .l2 →
      ∃ a ∈ d1.toList, (.s2 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
        a.isWrite = false ∧ a.lo ≤ src.port.base ∧ src.port.base + src.port.extent c h w ≤ a.hi) := by
  unfold vAppendSrc2Dma3D at hOk
  by_cases hMode : mV = portModeL2
  · cases src2DmaTgt? with
    | none => cases hOk; exact ⟨fun _ hx => hx, fun hne => absurd (hL2Ex hMode) hne⟩
    | some _ => cases hTgtL2 hMode
  · obtain ⟨slot, tgt, off, hSome, hResT, hB1, hTgtMatch⟩ := hTgtDma hMode
    cases src2DmaTgt? with
    | none => cases hSome
    | some _ =>
      cases hSome; dsimp -zeta only at hOk
      obtain ⟨⟨dk, dd, acc⟩, hAcc, hP⟩ := ex_bind_mf hOk; cases hP
      exact vAppendSrcDma3D_core hResT hB1 hTgtMatch (hPort hMode) hStr hc0 hh0 hcLe hhLe hwLe hAcc

/-- Soundness extraction for `Vane.Verify.vAppendResDma3D`. -/
theorem vAppendResDma3D_ok
    {info : HwxInfo} {ws : Array DecodedWrite} {t c h w taskId : Nat}
    {resIsL2 direct : Bool} {prefixMsg : String}
    {mResV : UInt32} {dst : MemRegion} {d1 d2 : Array VerifiedDramAccess}
    {resDmaTgt? : Option (UInt8 × BarTarget × Nat)}
    (hResIsL2 : resIsL2 = (mResV == portModeL2))
    (hL2Ex : mResV = portModeL2 → dst.target = .l2)
    (hTgtL2 : resIsL2 = true → resDmaTgt? = none)
    (hTgtDma : resIsL2 = false → ∃ slot tgt off, resDmaTgt? = some (slot, tgt, off) ∧
      resolveBarTarget info slot = .ok tgt ∧ dst.port.base = off ∧
      match tgt with
      | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
      | .scratch sc => dst.target = .scratch sc.size.toNat
      | _ => False)
    (hPort : mResV ≠ portModeL2 → DmaPortSpec ws regResDmaRowStride regResDmaPlaneStride c h w dst.port)
    (hStr : mfPortStridesOk dst.port c h w)
    (hc0 : 0 < c) (hh0 : 0 < h)
    (hOk : vAppendResDma3D info ws resDmaTgt? c h w taskId direct prefixMsg d1 = .ok d2) :
    (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
    (dst.target ≠ .l2 →
      ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
        a.isWrite = true ∧ a.lo ≤ dst.port.base ∧ dst.port.base + dst.port.extent c h w ≤ a.hi) := by
  unfold vAppendResDma3D at hOk
  cases hRL2 : resIsL2 with
  | true =>
    have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hRL2)
    cases resDmaTgt? with
    | none => cases hOk; exact ⟨fun _ hx => hx, fun hne => absurd (hL2Ex hModeL2) hne⟩
    | some _ => cases hTgtL2 hRL2
  | false =>
    obtain ⟨slot, tgt, off, hSome, hResT, hBR, hTgtMatch⟩ := hTgtDma hRL2
    have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2)
    cases resDmaTgt? with
    | none => cases hSome
    | some v =>
      cases hSome; dsimp -zeta only at hOk
      obtain ⟨acc, hAcc, hP⟩ := ex_bind_mf hOk
      cases hP
      obtain ⟨ext, cov, hExt, rfl⟩ := vVerifyResDma3D_ok hAcc
      have hExtGe := myVerifyDmaStridesAndBounds_extent_ge hExt (hPort hModeNe) hStr hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      cases tgt with
      | surface s =>
        refine ⟨fun _ hx => mem_toList_push_left hx, fun _ => ?_⟩
        refine ⟨_, mem_toList_push_right _ _, rfl,
          by dsimp only; rw [hTgtMatch, vDmaTargetInfo_surface_res]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩,
          rfl, by dsimp only; rw [hBR]; exact Nat.le_refl _, by dsimp only; rw [hBR]; exact Nat.add_le_add_left hExtGe _⟩
      | scratch sc =>
        refine ⟨fun _ hx => mem_toList_push_left hx, fun _ => ?_⟩
        refine ⟨_, mem_toList_push_right _ _, rfl,
          by dsimp only; rw [hTgtMatch, vDmaTargetInfo_scratch_res]; rfl,
          rfl, by dsimp only; rw [hBR]; exact Nat.le_refl _, by dsimp only; rw [hBR]; exact Nat.add_le_add_left hExtGe _⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch

/-- Stage-range bound for `decodeSrcStage` (unaligned staging extent). -/
theorem decodeSrcStage_l2_bounds {ws : Array DecodedWrite} {src : MemRegion} {h th : Nat}
    {srcStage? : Option L2Range} {wB wR : DecodedWrite}
    (hfB : ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB)
    (hfR : ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR)
    (hSS : decodeSrcStage ws true src h th regSrc1Base regSrc1RowStride "source port" = .ok srcStage?) :
    ∀ r, srcStage? = some r → r.lo = wB.value.toNat ∧ r.hi ≤ wB.value.toNat + th * wR.value.toNat := by
  intro r hr
  obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
  rw [hfB] at hfB'; cases hfB'; rw [hfR] at hfR'; cases hfR'
  exact ⟨hLo, by rw [hHi]; simp⟩

/-- Stage-range bound for `decodeSrcStage` (64-byte aligned staging extent). -/
theorem decodeSrcStage_l2_bounds_align64 {ws : Array DecodedWrite} {src : MemRegion} {h th : Nat}
    {srcStage? : Option L2Range} {wB wR : DecodedWrite}
    (hfB : ws.find? (fun x => x.byteAddr == regSrc1Base) = some wB)
    (hfR : ws.find? (fun x => x.byteAddr == regSrc1RowStride) = some wR)
    (hSS : decodeSrcStage ws true src h th regSrc1Base regSrc1RowStride "source port" = .ok srcStage?) :
    ∀ r, srcStage? = some r → r.lo = wB.value.toNat ∧ r.hi ≤ wB.value.toNat + alignUp (th * wR.value.toNat) 64 := by
  intro r hr
  obtain ⟨hLo, hHi⟩ := decodeSrcStage_l2_bounds hfB hfR hSS r hr
  exact ⟨hLo, Nat.le_trans hHi (Nat.add_le_add_left (alignUp64_ge_mf _) _)⟩

/-- Direct-mode result stage-range bound for NE `decodeResStage`. -/
theorem decodeResStage_l2_ne_dir_bounds {ws : Array DecodedWrite} {dst : MemRegion} {c w th : Nat}
    {dstStage? : Option L2Range} {wResCfg wResBase wNC wNT : DecodedWrite} {dirU fU fatU wuU : UInt32}
    (hfResCfg : ws.find? (fun x => x.byteAddr == regResCfg) = some wResCfg)
    (hDirU : decodeFieldChecked resCfgMultiLayout wResCfg.value "direct" = .ok dirU)
    (hfResB : ws.find? (fun x => x.byteAddr == regResBase) = some wResBase)
    (hfNC : ws.find? (fun x => x.byteAddr == regNeCommon) = some wNC)
    (hFU : decodeFieldChecked neCommonLayout wNC.value "F" = .ok fU)
    (hfNT : ws.find? (fun x => x.byteAddr == regNeTile) = some wNT)
    (hFatU : decodeFieldChecked neTileLayout wNT.value "fat" = .ok fatU)
    (hWuU : decodeFieldChecked neTileLayout wNT.value "WU" = .ok wuU)
    (hDS : decodeResStage ws true dst c w th "result port" = .ok dstStage?) :
    dirU = 1 → ∀ r, dstStage? = some r →
      r.lo = wResBase.value.toNat ∧ r.hi ≤ wResBase.value.toNat + neDirectResBytes fU.toNat fatU.toNat wuU.toNat 0 := by
  intro hDir1 r hr
  obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
    decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
  rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
  rw [hfResB] at hfB'; cases hfB'
  obtain ⟨wNC', fU', wNT', fatU', wuU', hfNC', hF', hfNT', hFat', hWu', hHi⟩ := hD1 hDir1
  rw [hfNC] at hfNC'; cases hfNC'; rw [hFU] at hF'; cases hF'
  rw [hfNT] at hfNT'; cases hfNT'; rw [hFatU] at hFat'; cases hFat'
  rw [hWuU] at hWu'; cases hWu'
  exact ⟨hLo, by rw [hHi]; simp⟩

/-- Direct-mode result stage-range bound for PE `decodeResStage`. -/
theorem decodeResStage_l2_pe_dir_bounds {ws : Array DecodedWrite} {dst : MemRegion} {c w th : Nat}
    {dstStage? : Option L2Range} {wResCfg wResBase wPT : DecodedWrite} {dirU kU : UInt32}
    (hfResCfg : ws.find? (fun x => x.byteAddr == regResCfg) = some wResCfg)
    (hDirU : decodeFieldChecked resCfgMultiLayout wResCfg.value "direct" = .ok dirU)
    (hfResB : ws.find? (fun x => x.byteAddr == regResBase) = some wResBase)
    (hfPT : ws.find? (fun x => x.byteAddr == regPeTile) = some wPT)
    (hKU : decodeFieldChecked peTileLayout wPT.value "k" = .ok kU)
    (hDS : decodeResStage ws false dst c w th "result port" = .ok dstStage?) :
    dirU = 1 → ∀ r, dstStage? = some r →
      let expDrow := 2 * min (alignUp w 8) (max ((1 : Nat) <<< kU.toNat) 32)
      r.lo = wResBase.value.toNat ∧
      r.hi ≤ wResBase.value.toNat + alignUp (max 2048 (min (c * expDrow * th) (4 * expDrow * th))) 64 := by
  intro hDir1 r hr
  obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
    decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
  rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
  rw [hfResB] at hfB'; cases hfB'
  obtain ⟨wPT', kU', hfPT', hK', hHi⟩ := hD1 hDir1
  rw [hfPT] at hfPT'; cases hfPT'; rw [hKU] at hK'; cases hK'
  exact ⟨hLo, by rw [hHi]; simp⟩

/-- Non-direct result stage-range bound for `decodeResStage` (unaligned staging extent). -/
theorem decodeResStage_l2_nondir_bounds {ws : Array DecodedWrite} {isNe : Bool} {dst : MemRegion}
    {c w th : Nat} {dstStage? : Option L2Range} {wResCfg wResBase : DecodedWrite} {dirU : UInt32}
    (hfResCfg : ws.find? (fun x => x.byteAddr == regResCfg) = some wResCfg)
    (hDirU : decodeFieldChecked resCfgMultiLayout wResCfg.value "direct" = .ok dirU)
    (hfResB : ws.find? (fun x => x.byteAddr == regResBase) = some wResBase)
    (hDS : decodeResStage ws isNe dst c w th "result port" = .ok dstStage?) :
    dirU ≠ 1 → ∀ r wResRow, dstStage? = some r →
      ws.find? (fun w => w.byteAddr == regResRowStride) = some wResRow →
      r.lo = wResBase.value.toNat ∧ r.hi ≤ wResBase.value.toNat + th * wResRow.value.toNat := by
  intro hDirNe1 r wResRow hr hfRR
  obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩ :=
    decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
  rw [hfResCfg] at hfCfg'; cases hfCfg'; rw [hDirU] at hDir'; cases hDir'
  rw [hfResB] at hfB'; cases hfB'
  obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
  rw [hfRR] at hfR'; cases hfR'
  exact ⟨hLo, by rw [hHi]; simp⟩

/-- Non-direct result stage-range bound for `decodeResStage` (64-byte aligned staging extent). -/
theorem decodeResStage_l2_nondir_bounds_align64 {ws : Array DecodedWrite} {isNe : Bool} {dst : MemRegion}
    {c w th : Nat} {dstStage? : Option L2Range} {wResCfg wResBase : DecodedWrite} {dirU : UInt32}
    (hfResCfg : ws.find? (fun x => x.byteAddr == regResCfg) = some wResCfg)
    (hDirU : decodeFieldChecked resCfgMultiLayout wResCfg.value "direct" = .ok dirU)
    (hfResB : ws.find? (fun x => x.byteAddr == regResBase) = some wResBase)
    (hDS : decodeResStage ws isNe dst c w th "result port" = .ok dstStage?) :
    dirU ≠ 1 → ∀ r wResRow, dstStage? = some r →
      ws.find? (fun w => w.byteAddr == regResRowStride) = some wResRow →
      r.lo = wResBase.value.toNat ∧ r.hi ≤ wResBase.value.toNat + alignUp (th * wResRow.value.toNat) 64 := by
  intro hDirNe1 r wResRow hr hfRR
  obtain ⟨hLo, hHi⟩ := decodeResStage_l2_nondir_bounds hfResCfg hDirU hfResB hDS hDirNe1 r wResRow hr hfRR
  exact ⟨hLo, Nat.le_trans hHi (Nat.add_le_add_left (alignUp64_ge_mf _) _)⟩

/-- Standard `MemRegion` L2-resident and staging coverage from `vVerifySrcL2Port`. -/
theorem vVerifySrcL2Port_mem_cov
    {ws : Array DecodedWrite} {isL2 alignStage64 : Bool}
    {c h w expStgChs expRowA expRowB stageRows : Nat}
    {baseAddr chsAddr rowAddr rowAAddr rowBAddr : Nat}
    {baseName chsName rowName rowAName rowBName l2Reason prefixMsg stgChsDetail : String}
    {roleL2 roleStg : L2AccessRole} {opT : MicroOp} {minAntiHang? : Option Nat}
    {mV : UInt32} {src : MemRegion} {srcStage? : Option L2Range} {acc : VerifiedL2Access}
    (hOk : vVerifySrcL2Port ws isL2 false alignStage64 c h w expStgChs expRowA expRowB stageRows
            baseAddr chsAddr rowAddr rowAAddr rowBAddr
            baseName chsName rowName rowAName rowBName l2Reason prefixMsg
            roleL2 roleStg minAntiHang? stgChsDetail = .ok acc)
    (hIsL2 : isL2 = (mV == portModeL2))
    (hTouchL2 : ∀ lo hi, l2OpTouches #[] opT { lo := lo, hi := hi, isWrite := false, role := roleL2 })
    (hTouchStg : ∀ lo hi, l2OpTouches #[] opT { lo := lo, hi := hi, isWrite := true, role := roleStg })
    (hL2Ex : mV = portModeL2 →
      src.target = .l2 ∧ src.port.layout = .hcw ∧
      ∃ wB wC wR,
        ws.find? (fun w => w.byteAddr == baseAddr) = some wB ∧
        ws.find? (fun w => w.byteAddr == chsAddr) = some wC ∧
        ws.find? (fun w => w.byteAddr == rowAddr) = some wR ∧
        src.port.base = wB.value.toNat ∧
        src.port.chanStride = wC.value.toNat ∧
        src.port.rowStride = wR.value.toNat)
    (hDmaNe : mV ≠ portModeL2 → src.target ≠ .l2)
    (hStgNone : src.target = .l2 → srcStage? = none)
    (hStgSome : ∀ wB wR r,
      ws.find? (fun x => x.byteAddr == baseAddr) = some wB →
      ws.find? (fun x => x.byteAddr == rowAddr) = some wR →
      srcStage? = some r →
      r.lo = wB.value.toNat ∧
      r.hi ≤ wB.value.toNat + (if alignStage64 then alignUp (stageRows * wR.value.toNat) 64 else stageRows * wR.value.toNat)) :
    (src.target = .l2 →
      l2OpTouches #[] opT acc ∧ acc.lo ≤ src.port.base ∧
        src.port.base + src.port.extent c h w ≤ acc.hi) ∧
    (∀ r, srcStage? = some r →
      l2OpTouches #[] opT acc ∧ acc.isWrite = true ∧ acc.lo ≤ r.lo ∧ r.hi ≤ acc.hi) := by
  obtain ⟨wB, wC, wR, hfB, hfC, hfR, hL2Branch, hStgBranch⟩ := vVerifySrcL2Port_ok hOk
  cases hL : isL2 with
  | true =>
    have hAccEq := (hL2Branch hL).2
    have hModeL2 : mV = portModeL2 := beq_iff_eq.mp (hIsL2.symm.trans hL)
    obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hL2Ex hModeL2
    rw [hfB] at hfB'; cases hfB'; rw [hfC] at hfC'; cases hfC'; rw [hfR] at hfR'; cases hfR'
    rw [hAccEq]
    refine ⟨fun _ => ⟨hTouchL2 _ _, by simp [hB], ?_⟩, fun r hr => ?_⟩
    · rw [MemPort.extent, hLay, hB, hR]; exact Nat.le_refl _
    · rw [hStgNone hTgtL2] at hr; cases hr
  | false =>
    have hAccEq := hStgBranch hL
    have hModeNe : mV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hIsL2.symm.trans hL)
    have hTgtNe := hDmaNe hModeNe
    rw [hAccEq]
    refine ⟨fun hEq => absurd hEq hTgtNe, fun r hr => ?_⟩
    obtain ⟨hLo, hHi⟩ := hStgSome wB wR r hfB hfR hr
    exact ⟨hTouchStg _ _, rfl, by simp [hLo], hHi⟩

/-- Standard `MemRegion` L2-resident and staging coverage from `vVerifyResL2Port`. -/
theorem vVerifyResL2Port_mem_cov
    {ws : Array DecodedWrite} {t : Nat}
    {resIsL2 direct expDirect exactDirect alignStage64 checkDirectFloor : Bool}
    {cL2 hL2 wL2 cStg expStgChs directBytes stageRows : Nat}
    {l2Reason prefixMsg directLabel : String}
    {mResV dirU : UInt32} {dst : MemRegion} {dstStage? : Option L2Range} {acc : VerifiedL2Access}
    (hOk : vVerifyResL2Port ws resIsL2 direct expDirect exactDirect false alignStage64
            cL2 hL2 wL2 cStg expStgChs directBytes stageRows
            l2Reason prefixMsg checkDirectFloor directLabel = .ok acc)
    (hResIsL2 : resIsL2 = (mResV == portModeL2))
    (hDirectEq : direct = (dirU == 1))
    (hResL2Ex : mResV = portModeL2 →
      dst.target = .l2 ∧ dst.port.layout = .hcw ∧
      ∃ wB wC wR,
        ws.find? (fun w => w.byteAddr == regResBase) = some wB ∧
        ws.find? (fun w => w.byteAddr == regResChanStride) = some wC ∧
        ws.find? (fun w => w.byteAddr == regResRowStride) = some wR ∧
        dst.port.base = wB.value.toNat ∧
        dst.port.chanStride = wC.value.toNat ∧
        dst.port.rowStride = wR.value.toNat)
    (hResDmaNe : mResV ≠ portModeL2 → dst.target ≠ .l2)
    (hStgNone : dst.target = .l2 → dstStage? = none)
    (hStgDir : ∀ wB, ws.find? (fun x => x.byteAddr == regResBase) = some wB →
      dirU = 1 → ∀ r, dstStage? = some r →
        r.lo = wB.value.toNat ∧ r.hi ≤ wB.value.toNat + directBytes)
    (hStgNonDir : ∀ wB wR, ws.find? (fun x => x.byteAddr == regResBase) = some wB →
      ws.find? (fun x => x.byteAddr == regResRowStride) = some wR →
      dirU ≠ 1 → ∀ r, dstStage? = some r →
        r.lo = wB.value.toNat ∧
        r.hi ≤ wB.value.toNat + (if alignStage64 then alignUp (stageRows * wR.value.toNat) 64 else stageRows * wR.value.toNat)) :
    (dst.target = .l2 →
      l2OpTouches #[] (.c t) acc ∧ acc.isWrite = true ∧ acc.lo ≤ dst.port.base ∧
        dst.port.base + dst.port.extent cL2 hL2 wL2 ≤ acc.hi) ∧
    (∀ r, dstStage? = some r →
      l2OpTouches #[] (.c t) acc ∧ acc.isWrite = true ∧ acc.lo ≤ r.lo ∧ r.hi ≤ acc.hi) := by
  obtain ⟨wB, hfB, hL2B, hDirB, hNonDirB⟩ := vVerifyResL2Port_ok hOk
  cases hL : resIsL2 with
  | true =>
    obtain ⟨wC, wR, hfC, hfR, _, hAccEq⟩ := hL2B hL
    have hModeL2 : mResV = portModeL2 := beq_iff_eq.mp (hResIsL2.symm.trans hL)
    obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hResL2Ex hModeL2
    rw [hfB] at hfB'; cases hfB'; rw [hfC] at hfC'; cases hfC'; rw [hfR] at hfR'; cases hfR'
    rw [hAccEq]
    refine ⟨fun _ => ⟨trivial, rfl, by simp [hB], ?_⟩, fun r hr => ?_⟩
    · rw [MemPort.extent, hLay, hB, hR]; exact Nat.le_refl _
    · rw [hStgNone hTgtL2] at hr; cases hr
  | false =>
    have hModeNe : mResV ≠ portModeL2 := beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL)
    have hTgtNe := hResDmaNe hModeNe
    cases hD : direct with
    | true =>
      have hAccEq := hDirB hL hD
      have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hD)
      rw [hAccEq]
      refine ⟨fun hEq => absurd hEq hTgtNe, fun r hr => ?_⟩
      obtain ⟨hLo, hHi⟩ := hStgDir wB hfB hDir1 r hr
      exact ⟨trivial, rfl, by simp [hLo], hHi⟩
    | false =>
      obtain ⟨wR, hfR, hAccEq⟩ := hNonDirB hL hD
      have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hD)
      rw [hAccEq]
      refine ⟨fun hEq => absurd hEq hTgtNe, fun r hr => ?_⟩
      obtain ⟨hLo, hHi⟩ := hStgNonDir wB wR hfB hfR hDirNe1 r hr
      exact ⟨trivial, rfl, by simp [hLo], hHi⟩

/-- Assemble standard 1-source `src`/`dst` footprint containment from 2-element `l2Accesses = #[a1, a2]`
    and 2-step `dramAccesses` (`d1 ⊆ d2`). -/
theorem pair_l2_dram_footprint_mk
    {a1 a2 : VerifiedL2Access} {d1 d2 : Array VerifiedDramAccess}
    {info : HwxInfo} {t : Nat}
    {src dst : MemRegion} {cS hS wS cD hD wD : Nat}
    {srcStage? dstStage? : Option L2Range}
    {fp : VerifiedTaskFootprint}
    (hL2Eq : fp.l2Accesses = #[a1, a2])
    (hDEq : fp.dramAccesses = d2)
    (hD12 : ∀ x ∈ d1.toList, x ∈ d2.toList)
    (hL2_1 :
      (src.target = .l2 → l2OpTouches #[] (.s1 t) a1 ∧ a1.lo ≤ src.port.base ∧ src.port.base + src.port.extent cS hS wS ≤ a1.hi) ∧
      (∀ r, srcStage? = some r → l2OpTouches #[] (.s1 t) a1 ∧ a1.isWrite = true ∧ a1.lo ≤ r.lo ∧ r.hi ≤ a1.hi))
    (hL2_2 :
      (dst.target = .l2 → l2OpTouches #[] (.c t) a2 ∧ a2.isWrite = true ∧ a2.lo ≤ dst.port.base ∧ dst.port.base + dst.port.extent cD hD wD ≤ a2.hi) ∧
      (∀ r, dstStage? = some r → l2OpTouches #[] (.c t) a2 ∧ a2.isWrite = true ∧ a2.lo ≤ r.lo ∧ r.hi ≤ a2.hi))
    (hD1 : src.target ≠ .l2 →
      ∃ a ∈ d1.toList, (.s1 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
        a.isWrite = false ∧ a.lo ≤ src.port.base ∧ src.port.base + src.port.extent cS hS wS ≤ a.hi)
    (hD2 : dst.target ≠ .l2 →
      ∃ a ∈ d2.toList, (.r t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) dst.target a.resource ∧
        a.isWrite = true ∧ a.lo ≤ dst.port.base ∧ dst.port.base + dst.port.extent cD hD wD ≤ a.hi) :
    (src.target = .l2 → L2Covered fp (.s1 t) false src.port.base (src.port.base + src.port.extent cS hS wS)) ∧
    (src.target ≠ .l2 → DramCovered info (mySurfRes info) fp t (.s1 t) false src.target src.port.base (src.port.base + src.port.extent cS hS wS)) ∧
    (∀ r, srcStage? = some r → L2Covered fp (.s1 t) true r.lo r.hi) ∧
    (dst.target = .l2 → L2Covered fp (.c t) true dst.port.base (dst.port.base + dst.port.extent cD hD wD)) ∧
    (dst.target ≠ .l2 → DramCovered info (mySurfRes info) fp t (.r t) true dst.target dst.port.base (dst.port.base + dst.port.extent cD hD wD)) ∧
    (∀ r, dstStage? = some r → L2Covered fp (.c t) true r.lo r.hi) := by
  have ha1 : a1 ∈ fp.l2Accesses.toList := by rw [hL2Eq]; exact List.Mem.head _
  have ha2 : a2 ∈ fp.l2Accesses.toList := by rw [hL2Eq]; exact List.Mem.tail _ (List.Mem.head _)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hEq; obtain ⟨ht, hlo, hhi⟩ := hL2_1.1 hEq
    exact ⟨a1, ha1, ht, Or.inl rfl, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD1 hNe
    exact ⟨a, hDEq ▸ hD12 _ ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; obtain ⟨ht, hw, hlo, hhi⟩ := hL2_1.2 r hr
    exact ⟨a1, ha1, ht, Or.inr hw, hlo, hhi⟩
  · intro hEq; obtain ⟨ht, hw, hlo, hhi⟩ := hL2_2.1 hEq
    exact ⟨a2, ha2, ht, Or.inr hw, hlo, hhi⟩
  · intro hNe; obtain ⟨a, ha, hop, hres, hw, hlo, hhi⟩ := hD2 hNe
    exact ⟨a, hDEq ▸ ha, hop, hres, hw, hlo, hhi⟩
  · intro r hr; obtain ⟨ht, hw, hlo, hhi⟩ := hL2_2.2 r hr
    exact ⟨a2, ha2, ht, Or.inr hw, hlo, hhi⟩

end Vane.Proofs
