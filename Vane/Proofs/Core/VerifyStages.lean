import Vane.Proofs.Core.VerifyHelpers
import Vane.Proofs.Core.Words

/-!
# Acceptance lemmas for the verifier's shared stage helpers

One lemma per helper of `Vane/Verify.lean` that the task verifiers share: the 9-word header, the
source and result port configuration words, the `(BaseLo, BaseHi)` pair, the DMA dependency and
stride checks, the kernel and output stages, and the intra-task L2 access check. Each states the
helper's result under explicit conditions on the words and lookups it reads, so a task verifier
is evaluated by composing them.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Hwx
open Vane.Verify
open Vane.Proofs.HwxRoundTrip

/-! ## Decoding the words of a first-and-last PE task -/

theorem decode_dim16 (name : String) (n : Nat) (hn : n ≤ 65535) :
    decodeFieldChecked (dim16Layout name) n.toUInt32 "val" = .ok n.toUInt32 :=
  Vane.Proofs.encodeWord_decodeFieldChecked _ #[("val", n.toUInt32)] _ "val" _
    ((encodeWord_dim16 name _ _).mpr ⟨by rw [u32_toNat_of_le n (by unfold maxU32Nat; omega)]; omega, rfl⟩) rfl

theorem decode_taskHeader0 (n : Nat) (hn : n ≤ 0x7ff) :
    decodeFieldChecked taskHeader0Layout (n.toUInt32 <<< 16) "taskId" = .ok 0 ∧
    decodeFieldChecked taskHeader0Layout (n.toUInt32 <<< 16) "taskWords" = .ok n.toUInt32 := by
  have hEnc := (encodeWord_taskHeader0_task0 n.toUInt32 (n.toUInt32 <<< 16)).mpr
    ⟨by rw [u32_toNat_of_le n (by unfold maxU32Nat; omega)]; omega, rfl⟩
  exact ⟨Vane.Proofs.encodeWord_decodeFieldChecked _ _ _ "taskId" _ hEnc rfl,
    Vane.Proofs.encodeWord_decodeFieldChecked _ _ _ "taskWords" _ hEnc rfl⟩

theorem decode_peTile (k m : Nat) (hk : k < 16) (hm : m < 16) :
    decodeFieldChecked peTileLayout (k.toUInt32 ||| m.toUInt32 <<< 4) "k" = .ok k.toUInt32 ∧
    decodeFieldChecked peTileLayout (k.toUInt32 ||| m.toUInt32 <<< 4) "m" = .ok m.toUInt32 := by
  have hEnc := (encodeWord_peTile k.toUInt32 m.toUInt32 _).mpr
    ⟨by rw [u32_toNat_of_le k (by unfold maxU32Nat; omega)]; omega,
     by rw [u32_toNat_of_le m (by unfold maxU32Nat; omega)]; omega, rfl⟩
  exact ⟨Vane.Proofs.encodeWord_decodeFieldChecked _ _ _ "k" _ hEnc rfl,
    Vane.Proofs.encodeWord_decodeFieldChecked _ _ _ "m" _ hEnc rfl⟩

/-- The fields of a DMA source dependency word of task `0`. The register name only labels error
    messages; the verifier passes one of these two. -/
theorem decode_srcDepDma (name : String) (hName : name = "src1Dep" ∨ name = "src2Dep") :
    decodeFieldChecked (srcDepMultiLayout name) srcDepCodeDma "code" = .ok srcDepCodeDma ∧
    decodeFieldChecked (srcDepMultiLayout name) srcDepCodeDma "task" = .ok 0 ∧
    decodeFieldChecked (srcDepMultiLayout name) srcDepCodeDma "depDist" = .ok 0 ∧
    decodeFieldChecked (srcDepMultiLayout name) srcDepCodeDma "depKind" = .ok 0 := by
  rcases hName with rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Header -/

/-- The header check accepts the `peTaskHeader` of a single task and returns task id `0`,
    `ene = 0` and an empty live-L2 mask. -/
theorem vVerifyTaskHeader9_pe (target : Target) (task : DecodedTask) (n : Nat) (msg : String)
    (hIdx : task.taskIndex = 0) (hHdr : task.header = peTaskHeader target n) (h9 : 9 ≤ n) (hn : n ≤ 0x7ff) :
    vVerifyTaskHeader9 target task 1 true false msg = .ok (0, 0, 0) := by
  obtain ⟨hId, hWords⟩ := decode_taskHeader0 n hn
  have hN : n.toUInt32.toNat = n := u32_toNat_of_le n (by unfold maxU32Nat; omega)
  have h2a : decodeFieldChecked taskHeader2Layout taskHeaderWord2Const "firstFlags" = .ok taskHeader2FirstFlags := rfl
  have h2b : decodeFieldChecked taskHeader2Layout taskHeaderWord2Const "lastFlag" = .ok 1 := rfl
  have h8a : decodeFieldChecked taskHeader8MultiLayout peHeader8Word "active" = .ok 1 := rfl
  have h8b : decodeFieldChecked taskHeader8MultiLayout peHeader8Word "isLast" = .ok 1 := rfl
  have h8c : decodeFieldChecked taskHeader8MultiLayout peHeader8Word "ene" = .ok 0 := rfl
  rw [vVerifyTaskHeader9_def]
  simp [hIdx, hHdr, peTaskHeader, hId, hWords, hN, h2a, h2b, h8a, h8b, h8c, vMaxTasks_def, pure, Except.pure,
    bind, Except.bind]
  omega

/-! ## Port configuration words -/

/-- `src1Cfg` / `src2Cfg` of a first task: the DMA-fed word is accepted, with no wait or handoff
    bits. The register name only labels error messages; the verifier passes one of these two. -/
theorem vDecodeSrcPortCfg_first (name msg : String) (pn pp : Bool) (hName : name = "src1Cfg" ∨ name = "src2Cfg") :
    vDecodeSrcPortCfg name peSrc1CfgWord true pn pp msg = .ok (VSrcPortCfg.mk false false false false false) := by
  rcases hName with rfl | rfl <;> rfl

/-- The enabled `src2Cfg` word of a two-source task is the DMA-fed first-task word of `src1Cfg`. -/
theorem src2CfgEnabledValue_eq : src2CfgEnabledValue = peSrc1CfgWord := by decide

/-- `resCfg` of a single task: DMA-drained, with the word's direct flag. -/
theorem vDecodeResPortCfg_single (direct : Bool) (msg : String) :
    vDecodeResPortCfg (peResCfgWord direct) true true msg = .ok (false, direct) := by
  cases direct <;> rfl

/-! ## DMA endpoints -/

/-- A `(BaseLo, BaseHi)` pair whose two words carry the same BAR slot resolves to that slot's
    target and the 64-bit offset the words spell. -/
theorem vResolveBasePair_ok (info : HwxInfo) (ws : Array DecodedWrite) (lo hi : Nat) (loName hiName msg : String)
    {wLo wHi : DecodedWrite} {slot : UInt8} {tgt : BarTarget}
    (hLo : vFindWrite ws lo = some wLo) (hHi : vFindWrite ws hi = some wHi)
    (hsLo : wLo.barSlot = some slot) (hsHi : wHi.barSlot = some slot)
    (hT : resolveBarTarget info slot = .ok tgt) :
    vResolveBasePair info ws lo hi loName hiName msg =
      .ok (slot, tgt, wHi.value.toNat <<< 32 ||| wLo.value.toNat, wLo.payloadOffset) := by
  rw [vResolveBasePair_def, vRequireWrite_ok hLo, vRequireWrite_ok hHi]
  simp [hsLo, hsHi, hT, pure, Except.pure, bind, Except.bind]

/-- The source dependency word of a first task reading through DMA (`code = 0x21`, task `0`,
    no dependency) with the matching DMA configuration word is accepted. -/
theorem vDecodeSrcDep_first (info : HwxInfo) (ws : Array DecodedWrite) (depAddr cfgAddr : Nat)
    (depName cfgName msg : String) {wDep wCfg : DecodedWrite}
    (hName : depName = "src1Dep" ∨ depName = "src2Dep")
    (hZero : resolveBarTarget info barSlotConfigZero = .ok .configZero)
    (hDep : vFindWrite ws depAddr = some wDep) (hSlot : wDep.barSlot = some barSlotConfigZero)
    (hVal : wDep.value = srcDepCodeDma)
    (hCfg : vFindWrite ws cfgAddr = some wCfg) (hCfgVal : wCfg.value = src1DmaCfgValue) :
    vDecodeSrcDep info ws depAddr cfgAddr depName cfgName 0 true msg = .ok (0, 0) := by
  obtain ⟨hCode, hTask, hDist, hKind⟩ := decode_srcDepDma depName hName
  rw [vDecodeSrcDep_def, hZero, vRequireWrite_ok hDep, vRequireWrite_ok hCfg]
  simp [hSlot, hVal, hCfgVal, hCode, hTask, hDist, hKind, pure, Except.pure, bind, Except.bind]

/-- DMA strides and bounds: with a row stride of at least `2 * w` on a 64-byte line, a plane
    stride of at least `h` rows, and the strided extent inside the capacity (and inside one plane
    of a surface), the check returns that extent and its coverage class. -/
theorem vVerifyDmaStridesAndBounds_ok (ws : Array DecodedWrite) (c h w baseOff cap : Nat) (isSurface : Bool)
    (rowAddr planeAddr : Nat) (rowName planeName dirLabel targetLabel msg : String) {wr wp : DecodedWrite}
    (hRow : vFindWrite ws rowAddr = some wr) (hPlane : vFindWrite ws planeAddr = some wp)
    (hBase : baseOff % 64 = 0) (hRs : 2 * w ≤ wr.value.toNat) (hRsAl : wr.value.toNat % 64 = 0)
    (hPs : h * wr.value.toNat ≤ wp.value.toNat) (hc : 1 ≤ c) (hh : 1 ≤ h) (hw : 1 ≤ w)
    (hCap : baseOff + ((c - 1) * wp.value.toNat + h * wr.value.toNat) ≤ cap)
    (hBleed : baseOff % wp.value.toNat + h * wr.value.toNat ≤ wp.value.toNat) :
    vVerifyDmaStridesAndBounds ws c h w baseOff cap isSurface rowAddr planeAddr rowName planeName dirLabel
        targetLabel msg =
      .ok ((c - 1) * wp.value.toNat + h * wr.value.toNat,
        classifyStridedWriteCoverage 1 1 c h w baseOff 0 0 wp.value.toNat wr.value.toNat) := by
  have hPos : 0 < h * wr.value.toNat := Nat.mul_pos hh (by omega)
  rw [vVerifyDmaStridesAndBounds_def]
  simp [hRow, hPlane, vDmaLineBytes_def, hBase, hRsAl, Nat.not_lt.2 hRs, Nat.not_lt.2 hPs, Nat.not_lt.2 hCap,
    Nat.not_lt.2 hBleed, show c ≠ 0 by omega, show h ≠ 0 by omega, pure, Except.pure, bind, Except.bind]
  omega

/-! ## Kernel and output stages -/

/-- A final task without a kernel must write the no-kernel stage word. -/
theorem vVerifyKernelStageMulti_noKernel_last (ws : Array DecodedWrite) (taskId : Nat) (msg : String)
    {wKs : DecodedWrite} (hKs : vFindWrite ws regKernelStage = some wKs)
    (hVal : wKs.value = kernelStageNoKernValue) :
    vVerifyKernelStageMulti ws taskId true false false msg = .ok () := by
  rw [vVerifyKernelStageMulti_def]
  simp [vRequireWrite_ok hKs, hVal, pure, Except.pure, bind, Except.bind]

/-- The output stage block of a final task `0` with its six expected words is accepted. -/
theorem vVerifyOutputStageMulti_last (ws : Array DecodedWrite) (msg : String) {w0 w1 w2 w3 w4 w5 : DecodedWrite}
    (h0 : vFindWrite ws regOut0 = some w0) (v0 : w0.value = out0Value)
    (h1 : vFindWrite ws regOut1 = some w1) (v1 : w1.value = out1Value)
    (h2 : vFindWrite ws regOut2 = some w2) (v2 : w2.value = out2FormValue)
    (h3 : vFindWrite ws regOut3 = some w3) (v3 : w3.value = out3Value)
    (h4 : vFindWrite ws regOut4 = some w4) (v4 : w4.value = out4Value)
    (h5 : vFindWrite ws regOut5 = some w5) (v5 : w5.value = out5Value) :
    vVerifyOutputStageMulti ws 0 true msg = .ok () := by
  have hForm : decodeFieldChecked out2Layout out2FormValue "form" = .ok out2FormValue := rfl
  have hTask : decodeFieldChecked out2Layout out2FormValue "task" = .ok 0 := rfl
  rw [vVerifyOutputStageMulti_def]
  simp [vRequireWrite_ok h0, vRequireWrite_ok h1, vRequireWrite_ok h2, vRequireWrite_ok h3, vRequireWrite_ok h4,
    vRequireWrite_ok h5, v0, v1, v2, v3, v4, v5, hForm, hTask, pure, Except.pure, bind, Except.bind]

/-! ## Intra-task L2 accesses -/

/-- L2 accesses that are each non-empty, inside the 2 MiB L2 and 64-byte aligned, and laid out
    one after the other, pass the intra-task check. -/
theorem vCheckTaskL2Accesses_ok (accs : Array VerifiedL2Access) (msg : String)
    (hEach : ∀ a ∈ accs.toList, a.lo < a.hi ∧ a.hi ≤ 0x200000 ∧ a.lo % 64 = 0)
    (hOrd : accs.toList.Pairwise (fun a b => a.hi ≤ b.lo)) :
    vCheckTaskL2Accesses accs msg = .ok () := by
  rw [vCheckTaskL2Accesses_def, except_forIn_array_unit_ok, Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
  · refine (congrArg (· >>= fun _ => pure ()) (except_forIn_range_unit_ok 0 accs.size _ fun i _ hi => ?_)).trans rfl
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size_sub]
    refine (congrArg (· >>= fun _ => pure (ForInStep.yield ()))
      (except_forIn_range_unit_ok (i + 1) (accs.size - (i + 1)) _ fun j hj1 hj2 => ?_)).trans rfl
    have hi' : i < accs.toList.length := by simpa using hi
    have hj' : j < accs.toList.length := by rw [Array.length_toList]; omega
    have := List.pairwise_iff_getElem.mp hOrd i j hi' hj' (by omega)
    rw [Array.getElem_toList, Array.getElem_toList] at this
    simp [getElem!_pos accs i (by omega), getElem!_pos accs j (by omega), Nat.not_lt.2 this, pure, Except.pure]
  · intro a ha
    obtain ⟨h1, h2, h3⟩ := hEach a (Array.mem_def.1 ha)
    simp [vDmaLineBytes_def, vL2CapacityBytes_def, Nat.not_le.2 h1, Nat.not_lt.2 h2, h3, pure, Except.pure]

end Vane.Proofs.Core
