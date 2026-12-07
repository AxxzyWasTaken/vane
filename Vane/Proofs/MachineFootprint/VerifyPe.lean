module

public import Vane.Proofs.MachineFootprint.VerifyCommon
import all Vane.Verify
import Vane.Proofs.ProofHelpers

public section

/-!
# PE Op-Family Footprint Containment (`verifyPeTaskMulti_footprint`)
-/

namespace Vane.Proofs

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
open Vane.Proofs.ProofHelpers

private theorem pe_l2_src_step
    {ws : Array DecodedWrite} {c h w th : Nat}
    {baseAddr chsAddr rowAddr : Nat} {lbl : String}
    {mV : UInt32} {src : MemRegion} {srcStage? : Option L2Range}
    {wBase wChs wRow : DecodedWrite}
    {roleL2 roleStg : L2AccessRole} {opT : MicroOp}
    {l2In : Array VerifiedL2Access}
    {l2B sRow : Nat}
    {mL2B : Except String Unit} {mStg1 mStg2 : Except String DecodedWrite}
    {cL2_1 : Bool} {eL2_1 eL2_2 : String}
    {pStg1 : Prop} [Decidable pStg1] {eStg1 : String}
    {cStg2 cStg3 cStg4 : DecodedWrite → DecodedWrite → Bool}
    {eStg2 eStg3 eStg4 : DecodedWrite → DecodedWrite → String}
    {k : Unit → Array VerifiedL2Access → Except String VerifiedTaskFootprint}
    {fp : VerifiedTaskFootprint}
    (hTouchL2 : ∀ lo hi, l2OpTouches #[] opT { lo := lo, hi := hi, isWrite := false, role := roleL2 })
    (hTouchStg : ∀ lo hi, l2OpTouches #[] opT { lo := lo, hi := hi, isWrite := true, role := roleStg })
    (hfB : ws.find? (fun x => x.byteAddr == baseAddr) = some wBase)
    (hfC : ws.find? (fun x => x.byteAddr == chsAddr) = some wChs)
    (hfR : ws.find? (fun x => x.byteAddr == rowAddr) = some wRow)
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
    (hSS : decodeSrcStage ws false src h th baseAddr rowAddr lbl = .ok srcStage?)
    (hVer :
      (if (mV == portModeL2) = true then do
         let _ ← mL2B
         if cL2_1 then throw eL2_1
         if sRow != c * (2 * alignUp w 8) then throw eL2_2
         k () (l2In.push
           { lo := l2B
             hi := l2B + alignUp (h * (c * (2 * alignUp w 8))) 64
             isWrite := false, role := roleL2 })
       else do
         let w1 ← mStg1
         let w2 ← mStg2
         if pStg1 then throw eStg1
         if cStg2 w1 w2 then throw (eStg2 w1 w2)
         if cStg3 w1 w2 then throw (eStg3 w1 w2)
         if cStg4 w1 w2 then throw (eStg4 w1 w2)
         k () (l2In.push
           { lo := l2B
             hi := l2B + (if h > 1 then th else 1) * sRow
             isWrite := true, role := roleStg })) = .ok fp)
    (hL2B : l2B = wBase.value.toNat := by rfl)
    (hSRow : sRow = wRow.value.toNat := by rfl) :
    ∃ (l2Out : Array VerifiedL2Access),
      (∀ x ∈ l2In.toList, x ∈ l2Out.toList) ∧
      (src.target = .l2 →
        ∃ a ∈ l2Out.toList, l2OpTouches #[] opT a ∧ a.lo ≤ src.port.base ∧
          src.port.base + src.port.extent c h w ≤ a.hi) ∧
      (∀ r, srcStage? = some r →
        ∃ a ∈ l2Out.toList, l2OpTouches #[] opT a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      k () l2Out = .ok fp := by
  cases hL2 : (mV == portModeL2) with
  | true =>
    simp -zeta only [hL2, ↓reduceIte] at hVer
    obtain ⟨⟨⟩, _, hVer⟩ := except_bind_ok hVer
    have ⟨_, hRowEq, hVer⟩ := except_ite_throw_2 hVer
    obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ := hL2Ex (beq_iff_eq.mp hL2)
    cases some_eq_of_eq_some hfB hfB'
    cases some_eq_of_eq_some hfC hfC'
    cases some_eq_of_eq_some hfR hfR'
    have hRowVal : wRow.value.toNat = c * (2 * alignUp w 8) := by
      rw [← hSRow]; exact bne_eq_false_iff_eq.mp hRowEq
    refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer⟩
    · intro _
      refine ⟨_, mem_toList_push_right _ _, hTouchL2 _ _, by simp [hL2B, hB], ?_⟩
      rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [hL2B]
    · intro r hr
      have hNone := (decodeSrcStage_props hSS).1 hTgtL2
      rw [hNone] at hr; cases hr
  | false =>
    simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer
    obtain ⟨_, _, _, _, hVer⟩ := except_bind_2 hVer
    have ⟨_, hVer⟩ := except_ite_prop_throw_ok hVer; dsimp -zeta only at hVer
    have ⟨_, _, _, hVer⟩ := except_ite_throw_3 hVer
    have hTgtNe := hDmaNe (beq_eq_false_iff_ne.mp hL2)
    refine ⟨_, fun _ hx => mem_toList_push_left hx, fun hEq => absurd hEq hTgtNe, ?_, hVer⟩
    intro r hr
    obtain ⟨_, wB', wR', hfB', hfR', hLo, hHi⟩ := decodeSrcStage_some_extract (hSS.trans (congrArg Except.ok hr))
    cases some_eq_of_eq_some hfB hfB'
    cases some_eq_of_eq_some hfR hfR'
    refine ⟨_, mem_toList_push_right _ _, hTouchStg _ _, rfl, by simp [hL2B, hLo], ?_⟩
    rw [hHi]; simp [hL2B, hSRow]

private theorem pe_l2_res_step
    {ws : Array DecodedWrite} {t c h w th : Nat}
    {resIsL2 direct : Bool} {mResV dirU kU : UInt32}
    {dst : MemRegion} {dstStage? : Option L2Range}
    {wResCfg wResBase wPeTile : DecodedWrite}
    {l2In : Array VerifiedL2Access} {resL2B : Nat}
    {mL2B : Except String Unit} {mResChs mResRow : Except String DecodedWrite}
    {cL2_1 : DecodedWrite → DecodedWrite → Bool} {eL2_1 eL2_2 : DecodedWrite → DecodedWrite → String}
    {cDma0 cDma1 : Bool} {eDma0 eDma1 : String}
    {mDirB : Except String Unit}
    {mND1 mND2 mND3 mND4 : Except String DecodedWrite}
    {pND0 : DecodedWrite → DecodedWrite → DecodedWrite → DecodedWrite → Prop}
    [∀ a b c d, Decidable (pND0 a b c d)]
    {cND1 cND2 cND3 : DecodedWrite → DecodedWrite → DecodedWrite → DecodedWrite → Bool}
    {eND0 eND1 eND2 eND3 : DecodedWrite → DecodedWrite → DecodedWrite → DecodedWrite → String}
    {kCont : Unit → Array VerifiedL2Access → Except String VerifiedTaskFootprint}
    {fp : VerifiedTaskFootprint}
    (hResIsL2 : resIsL2 = (mResV == portModeL2))
    (hDirectEq : direct = (dirU == 1))
    (hfResCfg : ws.find? (fun x => x.byteAddr == regResCfg) = some wResCfg)
    (hDirU : decodeFieldChecked resCfgMultiLayout wResCfg.value "direct" = .ok dirU)
    (hfResB : ws.find? (fun x => x.byteAddr == regResBase) = some wResBase)
    (hfPt : ws.find? (fun x => x.byteAddr == regPeTile) = some wPeTile)
    (hKU : decodeFieldChecked peTileLayout wPeTile.value "k" = .ok kU)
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
    (hDS : decodeResStage ws false dst c w th "result port" = .ok dstStage?)
    (hVer :
      (if resIsL2 = true then do
         let _ ← mL2B
         let wResChs ← mResChs
         let wResRow ← mResRow
         if cL2_1 wResChs wResRow then throw (eL2_1 wResChs wResRow)
         if wResRow.value.toNat != c * (2 * alignUp w 8) then throw (eL2_2 wResChs wResRow)
         kCont () (l2In.push
           { lo := resL2B
             hi := resL2B + alignUp (h * (c * (2 * alignUp w 8))) 64
             isWrite := true, role := .resL2 })
       else do
         if cDma0 then throw eDma0
         if cDma1 then throw eDma1
         let expDrow := 2 * min (alignUp w 8) (max ((1 : Nat) <<< kU.toNat) 32)
         if direct = true then do
           let _ ← mDirB
           kCont () (l2In.push
             { lo := resL2B
               hi := resL2B + alignUp (max 2048 (min (c * expDrow * th) (4 * expDrow * th))) 64
               isWrite := true, role := .resStage })
         else do
           let w1 ← mND1
           let wResRow ← mND2
           let w3 ← mND3
           let w4 ← mND4
           if pND0 w1 wResRow w3 w4 then throw (eND0 w1 wResRow w3 w4)
           if cND1 w1 wResRow w3 w4 then throw (eND1 w1 wResRow w3 w4)
           if cND2 w1 wResRow w3 w4 then throw (eND2 w1 wResRow w3 w4)
           if cND3 w1 wResRow w3 w4 then throw (eND3 w1 wResRow w3 w4)
           kCont () (l2In.push
             { lo := resL2B
               hi := resL2B + th * wResRow.value.toNat
               isWrite := true, role := .resStage })) = .ok fp)
    (hmResChs : ∀ x, mResChs = .ok x → ws.find? (fun w => w.byteAddr == regResChanStride) = some x)
    (hmResRow : ∀ x, mResRow = .ok x → ws.find? (fun w => w.byteAddr == regResRowStride) = some x)
    (hmND2 : ∀ x, mND2 = .ok x → ws.find? (fun w => w.byteAddr == regResRowStride) = some x)
    (hResL2B : resL2B = wResBase.value.toNat := by rfl) :
    ∃ (l2Out : Array VerifiedL2Access),
      (∀ x ∈ l2In.toList, x ∈ l2Out.toList) ∧
      (dst.target = .l2 →
        ∃ a ∈ l2Out.toList, l2OpTouches #[] (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ dst.port.base ∧
          dst.port.base + dst.port.extent c h w ≤ a.hi) ∧
      (∀ r, dstStage? = some r →
        ∃ a ∈ l2Out.toList, l2OpTouches #[] (.c t) a ∧ a.isWrite = true ∧ a.lo ≤ r.lo ∧ r.hi ≤ a.hi) ∧
      kCont () l2Out = .ok fp := by
  cases hL2 : resIsL2 with
  | true =>
    simp -zeta only [hL2, ↓reduceIte] at hVer
    obtain ⟨⟨⟩, wResChs, wResRow, _, hRCW, hRRW, hVer⟩ := except_bind_3 hVer
    have ⟨_, hRowEq, hVer⟩ := except_ite_throw_2 hVer
    obtain ⟨hTgtL2, hLay, wB', wC', wR', hfB', hfC', hfR', hB, _, hR⟩ :=
      hResL2Ex (beq_iff_eq.mp (hResIsL2.symm.trans hL2))
    cases some_eq_of_eq_some hfResB hfB'
    cases some_eq_of_eq_some (hmResChs wResChs hRCW) hfC'
    cases some_eq_of_eq_some (hmResRow wResRow hRRW) hfR'
    have hRowVal : wResRow.value.toNat = c * (2 * alignUp w 8) := bne_eq_false_iff_eq.mp hRowEq
    refine ⟨_, fun _ hx => mem_toList_push_left hx, ?_, ?_, hVer⟩
    · intro _
      refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [hResL2B, hB], ?_⟩
      rw [MemPort.extent, hLay, hB, hR, hRowVal]; simp [hResL2B]
    · intro r hr
      have hNone := (decodeResStage_props hDS).1 hTgtL2
      rw [hNone] at hr; cases hr
  | false =>
    simp -zeta only [hL2, Bool.false_eq_true, ↓reduceIte] at hVer
    have ⟨_, _, hVer⟩ := except_ite_throw_2 hVer
    have hTgtNe := hResDmaNe (beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hL2))
    cases hDir : direct with
    | true =>
      simp -zeta only [hDir, ↓reduceIte] at hVer
      obtain ⟨⟨⟩, _, hVer⟩ := except_bind_ok hVer
      have hDir1 : dirU = 1 := beq_iff_eq.mp (hDirectEq.symm.trans hDir)
      refine ⟨_, fun _ hx => mem_toList_push_left hx, fun hEq => absurd hEq hTgtNe, ?_, hVer⟩
      intro r hr
      obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, hD1, _⟩ :=
        decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
      cases some_eq_of_eq_some hfResCfg hfCfg'
      cases ok_eq_of_eq_ok hDirU hDir'
      cases some_eq_of_eq_some hfResB hfB'
      obtain ⟨wPT', kU', hfPT', hK', hHi⟩ := hD1 hDir1
      cases some_eq_of_eq_some hfPt hfPT'
      cases ok_eq_of_eq_ok hKU hK'
      refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [hResL2B, hLo], ?_⟩
      rw [hHi]; simp [hResL2B]
    | false =>
      simp -zeta only [hDir, Bool.false_eq_true, ↓reduceIte] at hVer
      obtain ⟨_, wResRow, _, _, _, hRRW, _, _, hVer⟩ := except_bind_4 hVer
      have hfRR := hmND2 wResRow hRRW
      have ⟨_, hVer⟩ := except_ite_prop_throw_ok hVer; dsimp -zeta only at hVer
      have ⟨_, _, _, hVer⟩ := except_ite_throw_3 hVer
      have hDirNe1 : dirU ≠ 1 := beq_eq_false_iff_ne.mp (hDirectEq.symm.trans hDir)
      refine ⟨_, fun _ hx => mem_toList_push_left hx, fun hEq => absurd hEq hTgtNe, ?_, hVer⟩
      intro r hr
      obtain ⟨_, wCfg', dirU', wB', hfCfg', hDir', hfB', hLo, _, hDNe⟩ :=
        decodeResStage_some_extract (hDS.trans (congrArg Except.ok hr))
      cases some_eq_of_eq_some hfResCfg hfCfg'
      cases ok_eq_of_eq_ok hDirU hDir'
      cases some_eq_of_eq_some hfResB hfB'
      obtain ⟨wR', hfR', hHi⟩ := hDNe hDirNe1
      cases some_eq_of_eq_some hfRR hfR'
      refine ⟨_, mem_toList_push_right _ _, trivial, rfl, by simp [hResL2B, hLo], ?_⟩
      rw [hHi]; simp [hResL2B]

private theorem pe_dram_src2_step
    {info : HwxInfo} {t c h w : Nat}
    {mV : UInt32} {src : MemRegion} {d1 : Array VerifiedDramAccess} {sy1 : TaskSyncInfo}
    {src2DmaTgt? : Option (UInt8 × BarTarget × Nat)}
    {mDep : Except String (Nat × Nat)}
    {mFmt : Except String DecodedWrite}
    {fmtCond : DecodedWrite → Bool} {fmtErr : DecodedWrite → String}
    {resOf : BarTarget → BarResource}
    {mExt : Nat → Nat → Nat → BarTarget → Nat → Except String (Nat × WriteCoverage)}
    {mkSy : Nat × Nat → TaskSyncInfo}
    {k : Unit → Array VerifiedDramAccess → TaskSyncInfo → Except String VerifiedTaskFootprint}
    {fp : VerifiedTaskFootprint}
    (hL2Ex : mV = portModeL2 → src.target = .l2)
    (hTgtL2 : mV = portModeL2 → src2DmaTgt? = none)
    (hTgtDma : mV ≠ portModeL2 → ∃ slot tgt off, src2DmaTgt? = some (slot, tgt, off) ∧
      resolveBarTarget info slot = .ok tgt ∧ src.port.base = off ∧
      match tgt with
      | .surface s => src.target = .inputSurf s.sect.addr s.span.toNat
      | .scratch sc => src.target = .scratch sc.size.toNat
      | _ => False)
    (hVer :
      (if let (some (s2C, s2H, s2W), some (_, tgt, off)) := ((some (c, h, w) : Option (Nat × Nat × Nat)), src2DmaTgt?) then do
         let dep ← mDep
         let sy2 := mkSy dep
         let wFmt ← mFmt
         if fmtCond wFmt then throw (fmtErr wFmt)
         let extPair ← mExt s2C s2H s2W tgt off
         k () (d1.push { resource := resOf tgt, lo := off, hi := off + extPair.1, isWrite := false, port := .src2Dma })
           sy2
       else k () d1 sy1) = .ok fp)
    (hExtOk : mV ≠ portModeL2 → ∀ tgt off ext cov,
      mExt c h w tgt off = .ok (ext, cov) → src.port.extent c h w ≤ ext)
    (hResSurf : ∀ s, resOf (.surface s) = mySurfRes info s := by intro _; rfl)
    (hResSc : ∀ sc, resOf (.scratch sc) = .scratch := by intro _; rfl) :
    ∃ (d2 : Array VerifiedDramAccess) (sy2 : TaskSyncInfo),
      (∀ x ∈ d1.toList, x ∈ d2.toList) ∧
      (src.target ≠ .l2 →
        ∃ a ∈ d2.toList, (.s2 t) = dramAccessOp t a ∧ MemTargetRes info (mySurfRes info) src.target a.resource ∧
          a.isWrite = false ∧ a.lo ≤ src.port.base ∧ src.port.base + src.port.extent c h w ≤ a.hi) ∧
      k () d2 sy2 = .ok fp := by
  by_cases hMode : mV = portModeL2
  · cases src2DmaTgt? with
    | none => exact ⟨d1, sy1, fun _ hx => hx, fun hne => absurd (hL2Ex hMode) hne, hVer⟩
    | some _ => cases hTgtL2 hMode
  · obtain ⟨slot, tgt, off, hSome, hResT, hB2, hTgtMatch⟩ := hTgtDma hMode
    cases src2DmaTgt? with
    | none => cases hSome
    | some v =>
      cases hSome; dsimp -zeta only at hVer
      obtain ⟨_, _, _, _, hVer⟩ := except_bind_2 hVer
      have ⟨_, hVer⟩ := except_ite_throw_ok hVer
      obtain ⟨⟨ext, cov⟩, hExt, hVer⟩ := except_bind_ok hVer
      have hExtGe := hExtOk hMode tgt off ext cov hExt
      cases tgt with
      | surface s =>
        refine ⟨_, _, fun _ hx => mem_toList_push_left hx, fun _ => ?_, hVer⟩
        refine ⟨_, mem_toList_push_right _ _, rfl,
          by dsimp only; rw [hTgtMatch, hResSurf s]; exact ⟨s, resolveBarTarget_surface_find hResT, rfl⟩,
          rfl, by dsimp only; rw [hB2]; exact Nat.le_refl _, by dsimp only; rw [hB2]; omega⟩
      | scratch sc =>
        refine ⟨_, _, fun _ hx => mem_toList_push_left hx, fun _ => ?_, hVer⟩
        refine ⟨_, mem_toList_push_right _ _, rfl, by dsimp only; rw [hTgtMatch, hResSc sc]; rfl,
          rfl, by dsimp only; rw [hB2]; exact Nat.le_refl _, by dsimp only; rw [hB2]; omega⟩
      | kernel _ => exact False.elim hTgtMatch
      | configZero => exact False.elim hTgtMatch

/-- Unified `resDmaTarget?` resolution step shared by both 2-source and 1-source PE tasks,
parameterized over the surface-branch alias-check tail `mAlias`. -/
private theorem pe_resTgt_step
    {info : HwxInfo} {ws : Array DecodedWrite} {mResV : UInt32} {resIsL2 : Bool}
    {dst : MemRegion} {fp : VerifiedTaskFootprint}
    {mOmit : Except String Unit}
    {mBp : Except String (UInt8 × BarTarget × Nat × Nat)}
    {sC1 sC2 sC3 : ValidatedSurface → Bool}
    {sE1 sE2 sE3 : (UInt8 × BarTarget × Nat × Nat) → ValidatedSurface → String}
    {mAlias : (UInt8 × BarTarget × Nat × Nat) → Except String VerifiedTaskFootprint}
    {scC1 scC2 : (UInt8 × BarTarget × Nat × Nat) → Bool}
    {scE1 scE2 othE : (UInt8 × BarTarget × Nat × Nat) → String}
    {k : Option (UInt8 × BarTarget × Nat) → Except String VerifiedTaskFootprint}
    (hResIsL2 : resIsL2 = (mResV == portModeL2))
    (hResDma : mResV ≠ portModeL2 →
      ∃ wLo wHi slot tgt,
        ws.find? (fun w => w.byteAddr == regResBaseLo) = some wLo ∧
        ws.find? (fun w => w.byteAddr == regResBaseHi) = some wHi ∧
        wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
        resolveBarTarget info slot = .ok tgt ∧
        dst.port.base = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) ∧
        match tgt with
        | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
        | .scratch sc => dst.target = .scratch sc.size.toNat
        | _ => False)
    (hVer :
      (if resIsL2 then do
         mOmit
         let r ← (pure none : Except String (Option (UInt8 × BarTarget × Nat)))
         k r
       else do
         let x ← mBp
         match x.2.1 with
         | .surface s =>
           if sC1 s then throw (sE1 x s)
           if sC2 s then throw (sE2 x s)
           if sC3 s then throw (sE3 x s)
           mAlias x
         | .scratch _ =>
           if scC1 x then throw (scE1 x)
           if scC2 x then throw (scE2 x)
           let r ← (pure (some (x.1, x.2.1, x.2.2.1)) : Except String (Option (UInt8 × BarTarget × Nat)))
           k r
         | _ =>
           let r ← (throw (othE x) : Except String (Option (UInt8 × BarTarget × Nat)))
           k r) = .ok fp)
    (hAlias : ∀ x, mAlias x = .ok fp → k (some (x.1, x.2.1, x.2.2.1)) = .ok fp)
    (hBpOk : ∀ slot tgt off hi, mBp = .ok (slot, tgt, off, hi) →
      ∃ wLo wHi,
        ws.find? (fun w => w.byteAddr == regResBaseLo) = some wLo ∧
        ws.find? (fun w => w.byteAddr == regResBaseHi) = some wHi ∧
        wLo.barSlot = some slot ∧ wHi.barSlot = some slot ∧
        resolveBarTarget info slot = .ok tgt ∧
        off = ((wHi.value.toNat <<< 32) ||| wLo.value.toNat)) :
    ∃ rTgt,
      (resIsL2 = true → rTgt = none) ∧
      (resIsL2 = false → ∃ slot tgt off, rTgt = some (slot, tgt, off) ∧
        resolveBarTarget info slot = .ok tgt ∧
        dst.port.base = off ∧
        match tgt with
        | .surface s => dst.target = .outputSurf s.sect.addr s.span.toNat
        | .scratch sc => dst.target = .scratch sc.size.toNat
        | _ => False) ∧
      k rTgt = .ok fp := by
  cases hRL2 : resIsL2 with
  | true =>
    simp -zeta only [hRL2, ↓reduceIte] at hVer
    obtain ⟨⟨⟩, _, hVer⟩ := except_bind_ok hVer
    exact ⟨none, fun _ => rfl, (fun hc => by cases hc), except_bind_pure_ok hVer⟩
  | false =>
    simp -zeta only [hRL2, Bool.false_eq_true, ↓reduceIte] at hVer
    obtain ⟨⟨slot, tgt, off, hi⟩, hBp, hVer⟩ := except_bind_ok hVer
    obtain ⟨wLo, wHi, hfLo, hfHi, hSLo, hSHi, hResT, hOff⟩ := hBpOk slot tgt off hi hBp
    obtain ⟨wLo', wHi', slot', tgt', hfLo', hfHi', hSLo', hSHi', hResT', hBR, hTgtMatch⟩ :=
      hResDma (beq_eq_false_iff_ne.mp (hResIsL2.symm.trans hRL2))
    cases some_eq_of_eq_some hfLo hfLo'
    cases some_eq_of_eq_some hfHi hfHi'
    cases some_eq_of_eq_some hSLo hSLo'
    cases ok_eq_of_eq_ok hResT hResT'
    cases tgt with
    | surface s =>
      dsimp -zeta only at hVer
      have ⟨_, hVer⟩ := except_ite_throw_ok hVer
      have ⟨_, hVer⟩ := except_ite_throw_ok hVer
      have ⟨_, hVer⟩ := except_ite_throw_ok hVer
      exact ⟨some (slot, .surface s, off), (fun hc => by cases hc),
        fun _ => ⟨slot, .surface s, off, rfl, hResT, hBR.trans hOff.symm, hTgtMatch⟩,
        hAlias (slot, .surface s, off, hi) hVer⟩
    | scratch sc =>
      dsimp -zeta only at hVer
      have ⟨_, _, hVer⟩ := except_ite_throw_2 hVer
      exact ⟨some (slot, .scratch sc, off), (fun hc => by cases hc),
        fun _ => ⟨slot, .scratch sc, off, rfl, hResT, hBR.trans hOff.symm, hTgtMatch⟩,
        except_bind_pure_ok hVer⟩
    | kernel _ => exact False.elim hTgtMatch
    | configZero => exact False.elim hTgtMatch

private theorem srcDims_eq_of_bcast {bcastWord : UInt32} {pfx : String}
    {c h w c' h' w' : Nat} {bC bH bW : UInt32}
    (hD : srcDims bcastWord pfx c h w = .ok (c', h', w'))
    (hC : decodeFieldChecked peBcastLayout bcastWord (pfx ++ "C") = .ok bC)
    (hH : decodeFieldChecked peBcastLayout bcastWord (pfx ++ "H") = .ok bH)
    (hW : decodeFieldChecked peBcastLayout bcastWord (pfx ++ "W") = .ok bW) :
    c' = (if bC == 1 then 1 else c) ∧
    h' = (if bH == 1 then 1 else h) ∧
    w' = (if bW == 1 then 1 else w) := by
  unfold srcDims at hD
  obtain ⟨fc, fh, fw, hFc, hFh, hFw, hPure⟩ := except_bind_3 hD
  cases ok_eq_of_eq_ok hC hFc
  cases ok_eq_of_eq_ok hH hFh
  cases ok_eq_of_eq_ok hW hFw
  have hEq := except_pure_ok hPure
  injection hEq with h1 h23
  injection h23 with h2 h3
  exact ⟨h1.symm, h2.symm, h3.symm⟩

private theorem verifyPeTaskMulti_footprint_twoSrc
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyPeTaskMulti n hpNe hpPe info task = .ok fp)
    (hTwoOp : decodeTwoSrcOp info task.writes = .ok op)
    (hModeTwo : ∃ wPc, task.writes.find? (fun w => w.byteAddr == regPeCommon) = some wPc ∧
      decodeFieldChecked peCommonLayout wPc.value "mode" = .ok peCommonTwoSrcValue) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  unfold verifyPeTaskMulti at hVer
  obtain ⟨⟨taskId, _, h7⟩, ⟨⟩, ⟨⟩, ⟨⟩, _, _, _, _, hVer⟩ := except_bind_4 hVer
  obtain ⟨wWin, wHin, wCin, wWout, wHout, hWinW, hHinW, hCinW, _, _, hVer⟩ := except_bind_5 hVer
  obtain ⟨wCout, wTH, wPeCommon, wPeTile, wTargetCfg, _, hThW, hPcW, hPtW, _, hVer⟩ := except_bind_5 hVer
  have hfWin := myRequireDecodedWrite_ok hWinW
  have hfHin := myRequireDecodedWrite_ok hHinW
  have hfCin := myRequireDecodedWrite_ok hCinW
  have hfTh := myRequireDecodedWrite_ok hThW
  have hfPc := myRequireDecodedWrite_ok hPcW
  have hfPt := myRequireDecodedWrite_ok hPtW
  clear hWinW hHinW hCinW hThW hPcW hPtW
  extract_lets -underBinder +onlyGivenNames jpBatch at hVer
  have hVer1 : jpBatch () = Except.ok fp := by
    split at hVer
    · exact (except_ite_throw_ok hVer).2
    · exact hVer
  clear hVer; dsimp -zeta only [jpBatch] at hVer1; clear jpBatch
  obtain ⟨outWU, outHU, woutU, houtU, thU, hOutW, hOutH, _, _, hThU, hVer1⟩ := except_bind_5 hVer1
  have ⟨_, _, _, hVer1⟩ := except_ite_throw_3 hVer1
  obtain ⟨peMode, hPeMode, hVer1⟩ := except_bind_ok hVer1
  have ⟨_, hVer1⟩ := except_ite_throw_ok hVer1
  obtain ⟨kU, mU, hKU, _, hVer1⟩ := except_bind_2 hVer1
  have ⟨_, _, _, hVer1⟩ := except_ite_throw_3 hVer1
  obtain ⟨wSrc1Cfg, src1Cfg, hS1CfgW, hS1Cfg, hVer1⟩ := except_bind_2 hVer1
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW; clear hS1CfgW
  obtain ⟨m1V, _, _, _, _, hm1V, hS1CfgEq⟩ := myDecodeSrcPortCfgGen_eq hS1Cfg
  clear hS1Cfg
  obtain ⟨wPc', hfPc', hPM'⟩ := hModeTwo
  cases some_eq_of_eq_some hfPc hfPc'
  cases ok_eq_of_eq_ok hPeMode hPM'
  have hTwo : (peCommonTwoSrcValue == peCommonTwoSrcValue) = true := beq_self_eq_true _
  clear hfPc hPeMode
  -- Peel `src2Cfg?` (twoSource = true)
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer1
  simp -zeta only [hTwo, ↓reduceIte] at hVer1
  obtain ⟨wSrc2Cfg, s2Opt, hS2CfgW, hS2Opt, hVer1⟩ := except_bind_2 hVer1
  have hfS2Cfg := myRequireDecodedWrite_ok hS2CfgW; clear hS2CfgW
  obtain ⟨s2Cfg, hS2Cfg, rfl⟩ := except_map_ok hS2Opt
  obtain ⟨m2V, _, _, _, _, hm2V, hS2CfgEq⟩ := myDecodeSrcPortCfgGen_eq hS2Cfg
  clear hS2Opt hS2Cfg
  dsimp -zeta only [jpS2Cfg] at hVer1; try clear jpS2Cfg
  -- Peel `resCfg`
  obtain ⟨wResCfg, ⟨resIsL2, direct⟩, hResCfgW, hResCfg, hVer1⟩ := except_bind_2 hVer1
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW; clear hResCfgW
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
  clear hResCfg
  -- Decode `hTwoOp`
  obtain ⟨_, bop, c, h, w, th, bcast, c1, h1, w1, c2, h2, w2, src1, src2, dst, src1Stage?, src2Stage?, dstStage?,
    hDims, hTh, hBcast, hD1, hD2, hSrc1, hSrc2, hDst, hSS1, hSS2, hDS, rfl⟩ := decodeTwoSrcOp_extract hTwoOp
  have ⟨hc0, hh0, hw0⟩ := decodeDims_pos hDims
  have ⟨hc1c, hh1c, hw1c⟩ := srcDims_cases hD1
  have ⟨hc2c, hh2c, hw2c⟩ := srcDims_cases hD2
  have hc1p : 0 < c1 := by rcases hc1c with rfl | rfl <;> omega
  have hh1p : 0 < h1 := by rcases hh1c with rfl | rfl <;> omega
  have hc2p : 0 < c2 := by rcases hc2c with rfl | rfl <;> omega
  have hh2p : 0 < h2 := by rcases hh2c with rfl | rfl <;> omega
  have ⟨hsSrc1, _⟩ := decodeSrcMemPort_props hSrc1
  have ⟨hsSrc2, _⟩ := decodeSrcMemPort_props hSrc2
  have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
  obtain ⟨wW', winU', wH', hinU', wC', hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, _⟩ := decodeDims_extract hDims
  cases some_eq_of_eq_some hfWin hfW'; cases ok_eq_of_eq_ok hOutW hWin'
  cases some_eq_of_eq_some hfHin hfH'; cases ok_eq_of_eq_ok hOutH hHin'
  cases some_eq_of_eq_some hfCin hfC'
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  cases some_eq_of_eq_some hfTh hfT'; cases ok_eq_of_eq_ok hThU hThU'
  obtain ⟨wBc, hfBc, rfl⟩ := reg_eq_find hBcast
  clear hDims hTh hBcast hfWin hOutW hfHin hOutH hfCin hfTh hThU hc1c hh1c hw1c hc2c hh2c hw2c
  -- Step 5 (broadcast)
  extract_lets -underBinder +onlyGivenNames jpBcast at hVer1
  simp -zeta only [hTwo, ↓reduceIte] at hVer1
  extract_lets -underBinder +onlyGivenNames bcastWord at hVer1
  have hBcastEq : bcastWord = wBc.value := by
    change (match task.writes.find? (fun w => w.byteAddr == regPeBcast) with | some wb => wb.value | none => 0) = wBc.value
    rw [hfBc]
  rw [hBcastEq] at hVer1; clear bcastWord hBcastEq hfBc
  obtain ⟨b1W, b1H, b1C, b2W, b2H, b2C, hB1W, hB1H, hB1C, hB2W, hB2H, hB2C, hVer1⟩ := except_bind_6 hVer1
  have ⟨_, hVer1⟩ := except_ite_throw_ok hVer1
  have ⟨_, hVer1⟩ := except_ite_throw_ok hVer1
  dsimp -zeta only at hVer1
  extract_lets -underBinder +onlyGivenNames c1v h1v w1v c2v h2v w2v jpBc1 at hVer1
  have hVerBc1 : jpBc1 () = Except.ok fp := except_ite_throw2_guard_ok (k := jpBc1) hVer1
  clear hVer1; dsimp -zeta only [jpBc1] at hVerBc1; clear jpBc1
  extract_lets -underBinder +onlyGivenNames jpBc2 at hVerBc1
  have hVerBc2 : jpBc2 () = Except.ok fp := except_ite_throw2_guard_ok (k := jpBc2) hVerBc1
  clear hVerBc1; dsimp -zeta only [jpBc2] at hVerBc2; clear jpBc2
  have hVerBc2 := except_bind_pure_ok hVerBc2
  dsimp -zeta only [jpBcast, c1v, h1v, w1v, c2v, h2v, w2v] at hVerBc2
  obtain ⟨rfl, rfl, rfl⟩ := srcDims_eq_of_bcast hD1 hB1C hB1H hB1W
  obtain ⟨rfl, rfl, rfl⟩ := srcDims_eq_of_bcast hD2 hB2C hB2H hB2W
  clear hB1C hB1H hB1W hB2C hB2H hB2W
  -- Extract ports
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc1
  cases some_eq_of_eq_some hfS1Cfg hfC1'; cases ok_eq_of_eq_ok hm1V hm1'
  obtain ⟨cfgW2', m2', hfC2', hm2', hS2L2Ex, hS2DmaEx⟩ := decodeSrcMemPort_extract hSrc2
  cases some_eq_of_eq_some hfS2Cfg hfC2'; cases ok_eq_of_eq_ok hm2V hm2'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  cases some_eq_of_eq_some hfResCfg hfCR'; cases ok_eq_of_eq_ok hmResV hmR'
  clear hSrc1 hSrc2 hDst hfS1Cfg hm1V hfS2Cfg hm2V hmResV
  -- Step 6: resolve `src1DmaTarget?`, `src2DmaTarget?`, `resDmaTarget?`
  extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 jpS1Tgt at hVerBc2
  obtain ⟨hS1IsL2, hVerBc2⟩ := ex_ite_infer_cond hVerBc2 (b := (m1V == portModeL2)) (by subst hS1CfgEq; rfl)
  obtain ⟨src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer2⟩ :=
    vResolveDmaTarget32_step (isOut := false) (loAddr := regSrc1BaseLo) (hiAddr := regSrc1BaseHi) (k := jpS1Tgt)
      rfl (fun hne => (hS1DmaEx hne).2.2.2) hVerBc2 (by intro _ _ _ _ h; exact myResolveBasePair_ok h)
  dsimp -zeta only [jpS1Tgt] at hVer2; clear hVerBc2; try clear jpS1Tgt
  extract_lets -underBinder +onlyGivenNames jpS2Tgt at hVer2
  obtain ⟨hS2IsL2, hVer2⟩ := ex_ite_infer_cond hVer2 (b := (m2V == portModeL2)) (by subst hS2CfgEq; rfl)
  obtain ⟨src2DmaTgt?, hS2TgtL2, hS2TgtDma, hVer3⟩ :=
    vResolveDmaTarget32_step (isOut := false) (loAddr := regSrc2BaseLo) (hiAddr := regSrc2BaseHi) (k := jpS2Tgt)
      rfl (fun hne => (hS2DmaEx hne).2.2.2) hVer2 (by intro _ _ _ _ h; exact myResolveBasePair_ok h)
  dsimp -zeta only [jpS2Tgt] at hVer3; clear hVer2; try clear jpS2Tgt
  extract_lets -underBinder +onlyGivenNames jpResTgt at hVer3
  obtain ⟨resDmaTgt?, hResTgtL2, hResTgtDma, hVer4⟩ :=
    pe_resTgt_step (k := jpResTgt) hResIsL2 (fun hne => (hResDmaEx hne).2.2.2) hVer3
      (fun _ hS => by
        split at hS
        · have ⟨_, hS⟩ := except_ite_throw_ok hS
          dsimp -zeta only at hS
          split at hS
          · exact except_bind_pure_ok (except_ite_throw_ok hS).2
          · exact except_bind_pure_ok hS
        · dsimp -zeta only at hS
          split at hS
          · exact except_bind_pure_ok (except_ite_throw_ok hS).2
          · exact except_bind_pure_ok hS)
      (by intro _ _ _ _ h; exact myResolveBasePair_ok h)
  dsimp -zeta only [jpResTgt] at hVer4; clear hVer3; try clear jpResTgt
  -- Step 7: skip PE arithmetic block
  extract_lets -underBinder +onlyGivenNames peOpW peBiasW peScaleW peInScaleW jpS7 at hVer4
  simp -zeta only [hTwo, ↓reduceIte] at hVer4
  have hVer5 : jpS7 () = Except.ok fp := by
    cases hOp : peOpW with
    | some _ => simp -zeta only [hOp] at hVer4; exact (except_ite_throw_2 hVer4).2.2
    | none => simp -zeta only [hOp] at hVer4; simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hVer4
  dsimp -zeta only [jpS7] at hVer5; clear hVer4; try clear peOpW peBiasW peScaleW peInScaleW; try clear jpS7
  -- Step 8: L2 accesses (`src1`, `src2`, `res`)
  extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer5
  obtain ⟨wSrc1Base, wSrc1Chs, wSrc1Row, hS1BW, hS1CW, hS1RW, hVer5⟩ := except_bind_3 hVer5
  have hfS1B := myRequireDecodedWrite_ok hS1BW
  have hfS1C := myRequireDecodedWrite_ok hS1CW
  have hfS1R := myRequireDecodedWrite_ok hS1RW
  clear hS1BW hS1CW hS1RW
  extract_lets -underBinder +onlyGivenNames s1L2B s1Chs s1Row jpL2_1 at hVer5
  have hVer5 := (ex_ite_infer_cond hVer5 hS1IsL2).2
  obtain ⟨l2_1, _, hL2_1_res, hL2_1_stg, hVer6⟩ :=
    pe_l2_src_step
      (c := if b1C == 1 then 1 else wCin.value.toNat)
      (h := if b1H == 1 then 1 else outHU.toNat)
      (w := if b1W == 1 then 1 else outWU.toNat)
      (th := thU.toNat) (roleL2 := .src1L2) (roleStg := .src1Stage) (opT := .s1 t) (k := jpL2_1)
      (fun _ _ => trivial) (fun _ _ => trivial)
      hfS1B hfS1C hfS1R hS1L2Ex (fun hne => (hS1DmaEx hne).2.1) hSS1 hVer5
  dsimp -zeta only [jpL2_1] at hVer6; clear hVer5; try clear s1L2B s1Chs s1Row l2Accs0 hfS1B hfS1C hfS1R hSS1 jpL2_1
  extract_lets -underBinder +onlyGivenNames jpL2_2 at hVer6
  obtain ⟨wSrc2Base, wSrc2Chs, wSrc2Row, hS2BW, hS2CW, hS2RW, hVer6⟩ := except_bind_3 hVer6
  have hfS2B := myRequireDecodedWrite_ok hS2BW
  have hfS2C := myRequireDecodedWrite_ok hS2CW
  have hfS2R := myRequireDecodedWrite_ok hS2RW
  clear hS2BW hS2CW hS2RW
  extract_lets -underBinder +onlyGivenNames s2L2B s2Chs s2Row at hVer6
  have hVer6 := (ex_ite_infer_cond hVer6 hS2IsL2).2
  obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer7⟩ :=
    pe_l2_src_step
      (c := if b2C == 1 then 1 else wCin.value.toNat)
      (h := if b2H == 1 then 1 else outHU.toNat)
      (w := if b2W == 1 then 1 else outWU.toNat)
      (th := thU.toNat) (roleL2 := .src2L2) (roleStg := .src2Stage) (opT := .s2 t) (k := jpL2_2)
      (fun _ _ => trivial) (fun _ _ => trivial)
      hfS2B hfS2C hfS2R hS2L2Ex (fun hne => (hS2DmaEx hne).2.1) hSS2 hVer6
  dsimp -zeta only [jpL2_2] at hVer7; clear hVer6; try clear s2L2B s2Chs s2Row hfS2B hfS2C hfS2R hSS2 jpL2_2
  obtain ⟨wResBase, hResBW, hVer7⟩ := except_bind_ok hVer7
  have hfResB := myRequireDecodedWrite_ok hResBW; clear hResBW
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_3 at hVer7
  obtain ⟨l2_3, hL2_23, hL2_3_res, hL2_3_stg, hVer8⟩ :=
    pe_l2_res_step (t := t) (c := wCin.value.toNat) (h := outHU.toNat) (w := outWU.toNat) (th := thU.toNat)
      (kCont := jpL2_3) hResIsL2 hDirectEq hfResCfg hDirU hfResB hfPt hKU
      hResL2Ex (fun hne => (hResDmaEx hne).2.1) hDS hVer7
      (by intro _ h; exact myRequireDecodedWrite_ok h)
      (by intro _ h; exact myRequireDecodedWrite_ok h)
      (by intro _ h; exact myRequireDecodedWrite_ok h)
  dsimp -zeta only [jpL2_3] at hVer8; clear hVer7; try clear resL2B hfResCfg hDirU hfResB hfPt hKU hDS jpL2_3
  obtain ⟨⟨⟩, _, hVer8⟩ := except_bind_ok hVer8
  -- Step 9: DRAM accesses (`src1Dma`, `src2Dma`, `resDma`)
  extract_lets -underBinder +onlyGivenNames jpD1 at hVer8
  obtain ⟨d1, sy1, _, hD1Cov, hVer9⟩ :=
    vDramSrc1MemPort_step (t := t)
      (c := if b1C == 1 then 1 else wCin.value.toNat)
      (h := if b1H == 1 then 1 else outHU.toNat)
      (w := if b1W == 1 then 1 else outWU.toNat) (k := jpD1)
      (fun h => (hS1L2Ex h).1)
      (fun h => hS1TgtL2 (beq_iff_eq.mpr h))
      (fun h => hS1TgtDma (beq_eq_false_iff_ne.mpr h)) hVer8
      (by intro h _ _ _ _ hExt; exact myVerifyDmaStridesAndBounds_extent_ge hExt (hS1DmaEx h).2.2.1 hsSrc1 hc1p hh1p (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
  dsimp -zeta only [jpD1] at hVer9; clear hVer8; try clear dramAccs0 sync0 src1DmaTgt? hS1TgtL2 hS1TgtDma hS1L2Ex hS1DmaEx jpD1
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer9
  obtain ⟨d2, sy2, hD12, hD2Cov, hVer10⟩ :=
    pe_dram_src2_step (t := t)
      (c := if b2C == 1 then 1 else wCin.value.toNat)
      (h := if b2H == 1 then 1 else outHU.toNat)
      (w := if b2W == 1 then 1 else outWU.toNat) (k := jpD2)
      (fun h => (hS2L2Ex h).1)
      (fun h => hS2TgtL2 (beq_iff_eq.mpr h))
      (fun h => hS2TgtDma (beq_eq_false_iff_ne.mpr h)) hVer9
      (by intro h _ _ _ _ hExt; exact myVerifyDmaStridesAndBounds_extent_ge hExt (hS2DmaEx h).2.2.1 hsSrc2 hc2p hh2p (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
  dsimp -zeta only [jpD2] at hVer10; clear hVer9; try clear src2DmaTgt? hS2TgtL2 hS2TgtDma hS2L2Ex hS2DmaEx jpD2
  extract_lets -underBinder +onlyGivenNames jpD3 at hVer10
  obtain ⟨d3, hD23, hD3Cov, hVer11⟩ :=
    vDramResMemPort5_step (t := t) (c := wCin.value.toNat) (h := outHU.toNat) (w := outWU.toNat) (k := jpD3)
      hResIsL2 (fun h => (hResL2Ex h).1) hResTgtL2 hResTgtDma hVer10
      (by intro h _ _ _ _ hExt; exact myVerifyDmaStridesAndBounds_extent_ge hExt (hResDmaEx h).2.2.1 hsDst hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
  dsimp -zeta only [jpD3] at hVer11; clear hVer10; try clear resDmaTgt? hResTgtL2 hResTgtDma hResL2Ex hResDmaEx jpD3
  obtain ⟨⟨⟩, ⟨⟩, _, _, hVer11⟩ := except_bind_2 hVer11
  have hFpEq : fp.l2Accesses = l2_3 ∧ fp.dramAccesses = d3 := by
    extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer11
    obtain ⟨_, hVer11⟩ := except_ite_state_ok (k := jpAl1) hVer11; dsimp -zeta only [jpAl1] at hVer11
    extract_lets -underBinder +onlyGivenNames jpAl2 at hVer11
    obtain ⟨_, hVer11⟩ := except_ite2_state_ok (k := jpAl2) hVer11; dsimp -zeta only [jpAl2] at hVer11
    extract_lets -underBinder +onlyGivenNames jpAl3 at hVer11
    obtain ⟨_, hVer11⟩ := except_ite_state_ok (k := jpAl3) hVer11; dsimp -zeta only [jpAl3] at hVer11
    extract_lets -underBinder +onlyGivenNames jpAl4 at hVer11
    simp -zeta only [hTwo, ↓reduceIte] at hVer11
    obtain ⟨_, hVer11⟩ := except_ite_state_ok (k := jpAl4) hVer11; dsimp -zeta only [jpAl4] at hVer11
    obtain ⟨⟨⟩, _, hPureFp⟩ := except_bind_ok hVer11
    cases except_pure_ok hPureFp; exact ⟨rfl, rfl⟩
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

private theorem verifyPeTaskMulti_footprint_oneSrc
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo} {task : DecodedTask}
    {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    {known : List Nat} {fFn : UInt16 → UInt16}
    (hVer : verifyPeTaskMulti n hpNe hpPe info task = .ok fp)
    (hOne : decodeOneSrcOp info task.writes known false fFn = .ok op)
    (hModeNotTwo : ∃ wPc peMode, task.writes.find? (fun w => w.byteAddr == regPeCommon) = some wPc ∧
      decodeFieldChecked peCommonLayout wPc.value "mode" = .ok peMode ∧
      (peMode == peCommonTwoSrcValue) = false) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  unfold verifyPeTaskMulti at hVer
  obtain ⟨⟨taskId, _, h7⟩, ⟨⟩, ⟨⟩, ⟨⟩, _, _, _, _, hVer⟩ := except_bind_4 hVer
  obtain ⟨wWin, wHin, wCin, wWout, wHout, hWinW, hHinW, hCinW, _, _, hVer⟩ := except_bind_5 hVer
  obtain ⟨wCout, wTH, wPeCommon, wPeTile, wTargetCfg, _, hThW, hPcW, hPtW, _, hVer⟩ := except_bind_5 hVer
  have hfWin := myRequireDecodedWrite_ok hWinW
  have hfHin := myRequireDecodedWrite_ok hHinW
  have hfCin := myRequireDecodedWrite_ok hCinW
  have hfTh := myRequireDecodedWrite_ok hThW
  have hfPc := myRequireDecodedWrite_ok hPcW
  have hfPt := myRequireDecodedWrite_ok hPtW
  clear hWinW hHinW hCinW hThW hPcW hPtW
  extract_lets -underBinder +onlyGivenNames jpBatch at hVer
  have hVer1 : jpBatch () = Except.ok fp := by
    split at hVer
    · exact (except_ite_throw_ok hVer).2
    · exact hVer
  clear hVer; dsimp -zeta only [jpBatch] at hVer1; clear jpBatch
  obtain ⟨outWU, outHU, woutU, houtU, thU, hOutW, hOutH, _, _, hThU, hVer1⟩ := except_bind_5 hVer1
  have ⟨_, _, _, hVer1⟩ := except_ite_throw_3 hVer1
  obtain ⟨peMode, hPeMode, hVer1⟩ := except_bind_ok hVer1
  have ⟨_, hVer1⟩ := except_ite_throw_ok hVer1
  obtain ⟨kU, mU, hKU, _, hVer1⟩ := except_bind_2 hVer1
  have ⟨_, _, _, hVer1⟩ := except_ite_throw_3 hVer1
  obtain ⟨wSrc1Cfg, src1Cfg, hS1CfgW, hS1Cfg, hVer1⟩ := except_bind_2 hVer1
  have hfS1Cfg := myRequireDecodedWrite_ok hS1CfgW; clear hS1CfgW
  obtain ⟨m1V, _, _, _, _, hm1V, hS1CfgEq⟩ := myDecodeSrcPortCfgGen_eq hS1Cfg
  clear hS1Cfg
  obtain ⟨wPc', pm', hfPc', hPM', hTwo⟩ := hModeNotTwo
  cases some_eq_of_eq_some hfPc hfPc'
  cases ok_eq_of_eq_ok hPeMode hPM'
  clear hfPc hPeMode
  -- Peel `src2Cfg?` (twoSource = false → none)
  extract_lets -underBinder +onlyGivenNames jpS2Cfg at hVer1
  simp -zeta only [hTwo, Bool.false_eq_true, ↓reduceIte] at hVer1
  have hVer1' : jpS2Cfg none = Except.ok fp := by
    cases hFirst : (task.taskIndex == 0) with
    | true =>
      simp -zeta only [hFirst, ↓reduceIte] at hVer1
      obtain ⟨_, _, hVer1⟩ := except_bind_ok hVer1
      exact except_bind_pure_ok (except_ite_throw_ok hVer1).2
    | false =>
      simp -zeta only [hFirst, Bool.false_eq_true, ↓reduceIte] at hVer1
      obtain ⟨⟨⟩, _, hVer1⟩ := except_bind_ok hVer1
      exact except_bind_pure_ok hVer1
  dsimp -zeta only [jpS2Cfg] at hVer1'; clear hVer1; try clear jpS2Cfg
  obtain ⟨wResCfg, ⟨resIsL2, direct⟩, hResCfgW, hResCfg, hVer1'⟩ := except_bind_2 hVer1'
  have hfResCfg := myRequireDecodedWrite_ok hResCfgW; clear hResCfgW
  obtain ⟨mResV, dirU, hmResV, hDirU, hResIsL2, hDirectEq⟩ := myDecodeResPortCfg_ok hResCfg
  clear hResCfg
  obtain ⟨_, c, h, w, th, src, dst, srcStage?, dstStage?, hDims, hTh, hSrc, hDst, hSS, hDS, rfl⟩ :=
    decodeOneSrcOp_extract hOne
  have ⟨hc0, hh0, hw0⟩ := decodeDims_pos hDims
  have ⟨hsSrc, _⟩ := decodeSrcMemPort_props hSrc
  have ⟨hsDst, _⟩ := decodeResMemPort_props hDst
  obtain ⟨wW', winU', wH', hinU', wC', hfW', hWin', rfl, hfH', hHin', rfl, hfC', rfl, _⟩ := decodeDims_extract hDims
  cases some_eq_of_eq_some hfWin hfW'; cases ok_eq_of_eq_ok hOutW hWin'
  cases some_eq_of_eq_some hfHin hfH'; cases ok_eq_of_eq_ok hOutH hHin'
  cases some_eq_of_eq_some hfCin hfC'
  obtain ⟨wT', thU', hfT', hThU', rfl⟩ := decodeTh_extract hTh
  cases some_eq_of_eq_some hfTh hfT'; cases ok_eq_of_eq_ok hThU hThU'
  obtain ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩ := decodeSrcMemPort_extract hSrc
  cases some_eq_of_eq_some hfS1Cfg hfC1'; cases ok_eq_of_eq_ok hm1V hm1'
  obtain ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩ := decodeResMemPort_extract hDst
  cases some_eq_of_eq_some hfResCfg hfCR'; cases ok_eq_of_eq_ok hmResV hmR'
  clear hDims hTh hSrc hDst hfWin hOutW hfHin hOutH hfCin hfTh hThU hfS1Cfg hm1V hmResV
  -- Step 5 (1-source broadcast skip)
  extract_lets -underBinder +onlyGivenNames jpBcast at hVer1'
  simp -zeta only [hTwo, Bool.false_eq_true, ↓reduceIte] at hVer1'
  extract_lets -underBinder +onlyGivenNames jpBcOpt at hVer1'
  have hVerBc : jpBcOpt () = Except.ok fp := by
    split at hVer1'
    · exact (except_ite_throw_ok hVer1').2
    · exact hVer1'
  clear hVer1'; dsimp -zeta only [jpBcOpt] at hVerBc; clear jpBcOpt
  obtain ⟨⟨⟩, _, hVerBc⟩ := except_bind_ok hVerBc
  have hVerBc := except_bind_pure_ok hVerBc
  dsimp -zeta only [jpBcast] at hVerBc; try clear jpBcast
  -- Step 6: resolve `src1DmaTarget?`, `src2DmaTarget?` (none), `resDmaTarget?`
  extract_lets -underBinder +onlyGivenNames dramAccs0 sync0 jpS1Tgt at hVerBc
  obtain ⟨hS1IsL2, hVerBc⟩ := ex_ite_infer_cond hVerBc (b := (m1V == portModeL2)) (by subst hS1CfgEq; rfl)
  obtain ⟨src1DmaTgt?, hS1TgtL2, hS1TgtDma, hVer2⟩ :=
    vResolveDmaTarget32_step (isOut := false) (loAddr := regSrc1BaseLo) (hiAddr := regSrc1BaseHi) (k := jpS1Tgt)
      rfl (fun hne => (hS1DmaEx hne).2.2.2) hVerBc (by intro _ _ _ _ h; exact myResolveBasePair_ok h)
  dsimp -zeta only [jpS1Tgt] at hVer2; clear hVerBc; try clear jpS1Tgt
  extract_lets -underBinder +onlyGivenNames jpS2Tgt at hVer2
  obtain ⟨_, hP, hVer2⟩ := except_bind_ok hVer2; cases hP
  dsimp -zeta only [jpS2Tgt] at hVer2; try clear jpS2Tgt
  extract_lets -underBinder +onlyGivenNames jpResTgt at hVer2
  obtain ⟨resDmaTgt?, hResTgtL2, hResTgtDma, hVer3⟩ :=
    pe_resTgt_step (k := jpResTgt) hResIsL2 (fun hne => (hResDmaEx hne).2.2.2) hVer2
      (fun _ hS => by
        split at hS
        · exact except_bind_pure_ok (except_ite_throw_ok hS).2
        · exact except_bind_pure_ok hS)
      (by intro _ _ _ _ h; exact myResolveBasePair_ok h)
  dsimp -zeta only [jpResTgt] at hVer3; clear hVer2; try clear jpResTgt
  -- Step 7: skip PE arithmetic block
  extract_lets -underBinder +onlyGivenNames peOpW peBiasW peScaleW peInScaleW jpS7 at hVer3
  simp -zeta only [hTwo, Bool.false_eq_true, ↓reduceIte] at hVer3
  have hVer4 : jpS7 () = Except.ok fp := by
    cases hOp : peOpW with
    | some _ => simp -zeta only [hOp] at hVer3; exact (except_ite_throw_2 hVer3).2.2
    | none => simp -zeta only [hOp] at hVer3; exact (except_ite_throw_ok hVer3).2
  dsimp -zeta only [jpS7] at hVer4; clear hVer3; try clear peBiasW peScaleW peInScaleW jpS7
  -- Step 8: L2 accesses (`src1`, `res`)
  extract_lets -underBinder +onlyGivenNames l2Accs0 at hVer4
  obtain ⟨wSrc1Base, wSrc1Chs, wSrc1Row, hS1BW, hS1CW, hS1RW, hVer4⟩ := except_bind_3 hVer4
  have hfS1B := myRequireDecodedWrite_ok hS1BW
  have hfS1C := myRequireDecodedWrite_ok hS1CW
  have hfS1R := myRequireDecodedWrite_ok hS1RW
  clear hS1BW hS1CW hS1RW
  extract_lets -underBinder +onlyGivenNames s1L2B s1Chs s1Row jpL2_1 at hVer4
  have hVer4 := (ex_ite_infer_cond hVer4 hS1IsL2).2
  obtain ⟨l2_1, _, hL2_1_res, hL2_1_stg, hVer5⟩ :=
    pe_l2_src_step (c := wCin.value.toNat) (h := outHU.toNat) (w := outWU.toNat) (th := thU.toNat)
      (roleL2 := .src1L2) (roleStg := .src1Stage) (opT := .s1 t) (k := jpL2_1)
      (fun _ _ => trivial) (fun _ _ => trivial)
      hfS1B hfS1C hfS1R hS1L2Ex (fun hne => (hS1DmaEx hne).2.1) hSS hVer4
  dsimp -zeta only [jpL2_1] at hVer5; clear hVer4; try clear s1L2B s1Chs s1Row l2Accs0 hfS1B hfS1C hfS1R hSS jpL2_1
  extract_lets -underBinder +onlyGivenNames jpL2_2 at hVer5
  dsimp -zeta only [jpL2_2] at hVer5; clear jpL2_2
  obtain ⟨wResBase, hResBW, hVer5⟩ := except_bind_ok hVer5
  have hfResB := myRequireDecodedWrite_ok hResBW; clear hResBW
  extract_lets -underBinder +onlyGivenNames resL2B jpL2_3 at hVer5
  obtain ⟨l2_2, hL2_12, hL2_2_res, hL2_2_stg, hVer6⟩ :=
    pe_l2_res_step (t := t) (c := wCin.value.toNat) (h := outHU.toNat) (w := outWU.toNat) (th := thU.toNat)
      (kCont := jpL2_3) hResIsL2 hDirectEq hfResCfg hDirU hfResB hfPt hKU
      hResL2Ex (fun hne => (hResDmaEx hne).2.1) hDS hVer5
      (by intro _ h; exact myRequireDecodedWrite_ok h)
      (by intro _ h; exact myRequireDecodedWrite_ok h)
      (by intro _ h; exact myRequireDecodedWrite_ok h)
  dsimp -zeta only [jpL2_3] at hVer6; clear hVer5; try clear resL2B hfResCfg hDirU hfResB hfPt hKU hDS jpL2_3
  obtain ⟨⟨⟩, _, hVer6⟩ := except_bind_ok hVer6
  -- Step 9: DRAM accesses (`src1Dma`, `resDma`)
  extract_lets -underBinder +onlyGivenNames jpD1 at hVer6
  obtain ⟨d1, sy1, _, hD1Cov, hVer7⟩ :=
    vDramSrc1MemPort_step (t := t) (c := wCin.value.toNat) (h := outHU.toNat) (w := outWU.toNat) (k := jpD1)
      (fun h => (hS1L2Ex h).1)
      (fun h => hS1TgtL2 (beq_iff_eq.mpr h))
      (fun h => hS1TgtDma (beq_eq_false_iff_ne.mpr h)) hVer6
      (by intro h _ _ _ _ hExt; exact myVerifyDmaStridesAndBounds_extent_ge hExt (hS1DmaEx h).2.2.1 hsSrc hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
  dsimp -zeta only [jpD1] at hVer7; clear hVer6; try clear dramAccs0 sync0 src1DmaTgt? hS1TgtL2 hS1TgtDma hS1L2Ex hS1DmaEx jpD1
  extract_lets -underBinder +onlyGivenNames jpD2 at hVer7
  dsimp -zeta only [jpD2] at hVer7; clear jpD2
  extract_lets -underBinder +onlyGivenNames jpD3 at hVer7
  obtain ⟨d2, hD12, hD2Cov, hVer8⟩ :=
    vDramResMemPort5_step (t := t) (c := wCin.value.toNat) (h := outHU.toNat) (w := outWU.toNat) (k := jpD3)
      hResIsL2 (fun h => (hResL2Ex h).1) hResTgtL2 hResTgtDma hVer7
      (by intro h _ _ _ _ hExt; exact myVerifyDmaStridesAndBounds_extent_ge hExt (hResDmaEx h).2.2.1 hsDst hc0 hh0 (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _))
  dsimp -zeta only [jpD3] at hVer8; clear hVer7; try clear resDmaTgt? hResTgtL2 hResTgtDma hResL2Ex hResDmaEx jpD3
  obtain ⟨⟨⟩, ⟨⟩, _, _, hVer8⟩ := except_bind_2 hVer8
  have hFpEq : fp.l2Accesses = l2_2 ∧ fp.dramAccesses = d2 := by
    extract_lets -underBinder +onlyGivenNames allow0 jpAl1 at hVer8
    obtain ⟨_, hVer8⟩ := except_ite_state_ok (k := jpAl1) hVer8; dsimp -zeta only [jpAl1] at hVer8
    extract_lets -underBinder +onlyGivenNames jpAl2 at hVer8
    obtain ⟨_, hVer8⟩ := except_ite2_state_ok (k := jpAl2) hVer8; dsimp -zeta only [jpAl2] at hVer8
    extract_lets -underBinder +onlyGivenNames jpAl3 at hVer8
    obtain ⟨_, hVer8⟩ := except_ite_state_ok (k := jpAl3) hVer8; dsimp -zeta only [jpAl3] at hVer8
    extract_lets -underBinder +onlyGivenNames jpAl4 at hVer8
    have hAl4 : ∃ a, jpAl4 () a = Except.ok fp := by
      simp -zeta only [hTwo, Bool.false_eq_true, ↓reduceIte] at hVer8
      extract_lets -underBinder +onlyGivenNames jpAl4a at hVer8
      obtain ⟨_, hVer8⟩ := except_ite_state_ok (k := jpAl4a) hVer8; dsimp -zeta only [jpAl4a] at hVer8
      cases hOp : peOpW with
      | some _ => simp -zeta only [hOp] at hVer8; exact ⟨_, hVer8⟩
      | none => simp -zeta only [hOp] at hVer8; exact ⟨_, hVer8⟩
    obtain ⟨_, hVer8⟩ := hAl4; dsimp -zeta only [jpAl4] at hVer8
    obtain ⟨⟨⟩, _, hPureFp⟩ := except_bind_ok hVer8
    cases except_pure_ok hPureFp; exact ⟨rfl, rfl⟩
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
  obtain ⟨pcV, peMode, hPcReg, hPeMode, hPe⟩ := except_bind_2 hPe
  obtain ⟨wPc, hfPc, rfl⟩ := reg_eq_find hPcReg
  cases hTwo : (peMode == peCommonTwoSrcValue) with
  | true =>
    simp only [hTwo, ↓reduceIte] at hPe
    cases beq_iff_eq.mp hTwo
    exact verifyPeTaskMulti_footprint_twoSrc hVer hPe ⟨wPc, hfPc, hPeMode⟩
  | false =>
    simp only [hTwo, Bool.false_eq_true, ↓reduceIte] at hPe
    have hOneSrc : ∃ known f, decodeOneSrcOp info task.writes known false f = .ok op := by
      split at hPe
      · simp [unsupported] at hPe
      · cases hpo : task.writes.find? (fun w => w.byteAddr == regPeOp) with
        | none =>
          simp only [hpo] at hPe
          obtain ⟨inS, bi, sc, _, _, _, hPe⟩ := except_bind_3 hPe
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
    exact verifyPeTaskMulti_footprint_oneSrc hVer hOne ⟨wPc, peMode, hfPc, hPeMode, hTwo⟩

end Vane.Proofs
