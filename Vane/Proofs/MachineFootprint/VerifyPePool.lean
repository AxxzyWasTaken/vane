module

public import Vane.Proofs.MachineFootprint.Common
public import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.MachineFootprint.VerifyConvPool
import Vane.Proofs.MachineFootprint.VerifyPhases
import all Vane.Verify

public section

/-!
# PE Pool Op-Family Footprint Containment (`verifyPePoolTaskMulti_footprint`)
-/

namespace Vane.Proofs

open Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify Vane.Spec Vane.Spec.Machine Vane.Spec.MachineMicroOp

private theorem ebind {α β : Type} {x : Except String α} {f : α → Except String β} {r : β} {P : Prop}
    (h : (x >>= f) = .ok r) (k : ∀ a, x = .ok a → f a = .ok r → P) : P := by
  cases x with | error _ => cases h | ok a => exact k a rfl h

private theorem ebind_ {α β : Type} {x : Except String α} {f : α → Except String β} {r : β} {P : Prop}
    (h : (x >>= f) = .ok r) (k : ∀ a, f a = .ok r → P) : P := by
  cases x with | error _ => cases h | ok a => exact k a h

private theorem eite_ {α : Type} {c : Bool} {e : String} {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (if c = true then throw e >>= f else f ()) = .ok r) (k : f () = .ok r → P) : P := by
  cases c with | true => cases h | false => exact k h

private theorem ebind5_ {α1 α2 α3 α4 α5 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {f : α1 → α2 → α3 → α4 → α5 → Except String β} {r : β} {P : Prop}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => m4 a1 a2 a3 >>= fun a4 => m5 a1 a2 a3 a4 >>= fun a5 => f a1 a2 a3 a4 a5) = .ok r)
    (k : ∀ a1 a2 a3 a4 a5, m5 a1 a2 a3 a4 = .ok a5 → f a1 a2 a3 a4 a5 = .ok r → P) : P :=
  ebind_ h fun a1 h => ebind_ h fun a2 h => ebind_ h fun a3 h => ebind_ h fun a4 h => ebind h fun a5 h5 hf => k a1 a2 a3 a4 a5 h5 hf

private theorem ebind6 {α1 α2 α3 α4 α5 α6 β : Type}
    {m1 : Except String α1} {m2 : α1 → Except String α2} {m3 : α1 → α2 → Except String α3}
    {m4 : α1 → α2 → α3 → Except String α4} {m5 : α1 → α2 → α3 → α4 → Except String α5}
    {m6 : α1 → α2 → α3 → α4 → α5 → Except String α6}
    {f : α1 → α2 → α3 → α4 → α5 → α6 → Except String β} {r : β} {P : Prop}
    (h : (m1 >>= fun a1 => m2 a1 >>= fun a2 => m3 a1 a2 >>= fun a3 => m4 a1 a2 a3 >>= fun a4 => m5 a1 a2 a3 a4 >>= fun a5 => m6 a1 a2 a3 a4 a5 >>= fun a6 => f a1 a2 a3 a4 a5 a6) = .ok r)
    (k : ∀ a1 a2 a3 a4 a5 a6, m1 = .ok a1 → m2 a1 = .ok a2 → m3 a1 a2 = .ok a3 → m4 a1 a2 a3 = .ok a4 → m5 a1 a2 a3 a4 = .ok a5 → m6 a1 a2 a3 a4 a5 = .ok a6 → f a1 a2 a3 a4 a5 a6 = .ok r → P) : P :=
  ebind h fun a1 h1 h => ebind h fun a2 h2 h => ebind h fun a3 h3 h => ebind h fun a4 h4 h => ebind h fun a5 h5 h => ebind h fun a6 h6 hf => k a1 a2 a3 a4 a5 a6 h1 h2 h3 h4 h5 h6 hf

private theorem pePool_op_ok {α : Type} {c1 c2 : Bool} {cmpW? : Option DecodedWrite}
    {cMax : DecodedWrite → Bool} {e1 e3 : String} {eMax eAvg : DecodedWrite → String}
    {f : Unit → Except String α} {r : α} {P : Prop}
    (h : (if c1 = true then
            match cmpW? with
            | some wc => if cMax wc = true then throw (eMax wc) >>= f else f ()
            | _ => throw e1 >>= f
          else if c2 = true then
            match cmpW? with | some wc => throw (eAvg wc) >>= f | _ => f ()
          else throw e3 >>= f) = .ok r)
    (k : f () = .ok r → P) : P := by
  cases c1 with
  | true => cases cmpW? with | none => cases h | some _ => exact eite_ h k
  | false => cases c2 with | false => cases h | true => cases cmpW? with | none => exact k h | some _ => cases h

theorem verifyPePoolTaskMulti_footprint
    {n t : Nat} {hpNe hpPe : Bool} {info : HwxInfo}
    {task : DecodedTask} {fp : VerifiedTaskFootprint} {op : DecodedTaskOp}
    (hVer : verifyPePoolTaskMulti n hpNe hpPe info task = .ok fp)
    (hPool : decodePePoolOp info task.writes = .ok op) :
    TaskOpWithinFootprint info (mySurfRes info) t op fp := by
  unfold verifyPePoolTaskMulti at hVer
  refine ebind5_ hVer fun _ _ _ _ dims hDimsV h => eite_ h fun h =>
    ebind h fun peCtrl hPeCtrl h => ebind h fun cfg hCfgV h =>
    eite_ h fun h => eite_ h fun h => eite_ h fun h => pePool_op_ok h fun h =>
    ebind6 h fun ports src1DmaTgt? _ _ resDmaTgt? src1L2Acc hPorts hS1TgtOk hGeomH hGeomW hResTgtOk hL2S1 h =>
    ebind6 h fun resL2Acc _ d1s d2 _ _ hL2Res _ hD1 hD2 _ _ h => ebind_ h fun _ hPure => ?_
  have hFp := (Except.ok.inj hPure).symm
  rcases decodePePoolOp_extract hPool with
    ⟨_, cin, hin, win, cout, hout, wout, kh, kw, sy, sx, pt, pl, th, kind,
      src, dst, srcStage?, dstStage?, hDims, hCfg, hTh, hSrc, hDst, hSS, hDS, hOp⟩
  rcases decodePePoolDims_pos hDims with ⟨hcin0, hhin0, _, hcout0, hhout0, _, _⟩
  rcases vDecodeCommonDims_match_poolDims hDimsV hDims hTh with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases vVerifyPoolConvCfg_match hCfgV hCfg with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  rcases vDecodePeCtrl_ok hPeCtrl with ⟨_, wPT, kU, _, _, hfPT, hKU, hKEq⟩
  rcases vDecodeStdPortCfgs_ok hPorts with
    ⟨wSrc1Cfg, m1V, wResCfg, mResV, dirU, hfS1Cfg, hm1V, hS1IsL2, hfResCfg, hmResV, hDirU, hResIsL2, hDirectEq⟩
  rcases decodeSrcMemPort_extract hSrc with ⟨cfgW1', m1', hfC1', hm1', hS1L2Ex, hS1DmaEx⟩
  rw [hfS1Cfg] at hfC1'; cases hfC1'; rw [hm1V] at hm1'; cases hm1'
  rcases decodeResMemPort_extract hDst with ⟨cfgWR', mR', hfCR', hmR', hResL2Ex, hResDmaEx⟩
  rw [hfResCfg] at hfCR'; cases hfCR'; rw [hmResV] at hmR'; cases hmR'
  rcases vResolveDmaPort_match (isOutput := false) hS1IsL2 hS1TgtOk (fun hne => (hS1DmaEx hne).2.2.2) with ⟨hS1TgtL2, hS1TgtDma⟩
  rcases pool_fullDims_le hGeomH hGeomW with ⟨hHinLe, hWinLe⟩
  rcases vResolveDmaPort_match (isOutput := true) hResIsL2 hResTgtOk (fun hne => (hResDmaEx hne).2.2.2) with ⟨hResTgtL2, hResTgtDma⟩
  have hL2_1 := vVerifySrcL2Port_mem_cov (hOk := hL2S1) (opT := .s1 t) hS1IsL2 (fun _ _ => trivial) (fun _ _ => trivial)
    hS1L2Ex (fun hne => (hS1DmaEx hne).2.1) (decodePoolSrcStage_props hSS).1
    (fun wB wR r hfB hfR hr => decodePoolSrcStage_l2_bounds hfB hfR hSS r hr)
  have hL2_2 := vVerifyResL2Port_mem_cov (hOk := hL2Res) (t := t) hResIsL2 hDirectEq
    hResL2Ex (fun hne => (hResDmaEx hne).2.1) (decodeResStage_props hDS).1
    (fun wB hfB hDir1 r hr => hKEq ▸ decodeResStage_l2_pe_dir_bounds hfResCfg hDirU hfB hfPT hKU hDS hDir1 r hr)
    (fun wB wR hfB hfR hDirNe1 r hr => decodeResStage_l2_nondir_bounds_align64 hfResCfg hDirU hfB hDS hDirNe1 r wR hr hfR)
  have hD1Cov := (vAppendSrcDma3D_ok false (t := t) (c := dims.cin) (h := dims.hin) (w := dims.win)
    hS1IsL2 (fun h => (hS1L2Ex h).1) hS1TgtL2 hS1TgtDma (fun h => (hS1DmaEx h).2.2.1)
    (decodeSrcMemPort_props hSrc).1 hcin0 hhin0 (Nat.le_refl _) hHinLe hWinLe hD1).2
  rcases vAppendResDma3D_ok (t := t) (c := dims.cout) (h := dims.hout) (w := dims.wout)
    hResIsL2 (fun h => (hResL2Ex h).1) hResTgtL2 hResTgtDma (fun h => (hResDmaEx h).2.2.1)
    (decodeResMemPort_props hDst).1 hcout0 hhout0 hD2 with ⟨hD12, hD2Cov⟩
  rw [hOp]
  exact pair_l2_dram_footprint_mk (congrArg VerifiedTaskFootprint.l2Accesses hFp)
    (congrArg VerifiedTaskFootprint.dramAccesses hFp) hD12 hL2_1 hL2_2 hD1Cov hD2Cov

end Vane.Proofs
