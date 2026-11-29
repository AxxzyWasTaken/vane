import Vane.Verify

/-!
# Names for the verifier's private definitions

`Vane/Verify.lean` is TCB and keeps its helpers `private`. The proofs about the verifier need to
state facts about those helpers, so this module gives each one a notation (`vFindWrite`,
`vVerifyTaskHeader9`, …) and its unfolding equation (`…_def`), obtained from the private constant
itself. No other proof module refers to a mangled private name.
-/

namespace Vane.Proofs.Core

open Lean in
/-- `vPriv(c)` is the private constant `Vane.Verify.c` of `Vane/Verify.lean`. -/
macro "vPriv(" x:ident ")" : term =>
  pure (mkIdent ((Name.num `_private.Vane.Verify 0) ++ `Vane.Verify ++ x.getId.eraseMacroScopes))

notation "vL2CapacityBytes" => vPriv(vL2CapacityBytes)
notation "vDmaLineBytes" => vPriv(vDmaLineBytes)
notation "vMaxTasks" => vPriv(vMaxTasks)
notation "vCeilLog2" => vPriv(vCeilLog2)
notation "vPeIsDirect" => vPriv(vPeIsDirect)
notation "vPeDirectResBytes" => vPriv(vPeDirectResBytes)
notation "vFindWrite" => vPriv(findDecodedWrite)
notation "vRequireWrite" => vPriv(requireDecodedWrite)
notation "vCheckNoDuplicateWrites" => vPriv(vCheckNoDuplicateWrites)
notation "vCheckNoUnmodelledDmaRegs" => vPriv(vCheckNoUnmodelledDmaRegs)
notation "vCheckOmitted" => vPriv(vCheckOmitted)
notation "vCheckAllowedRegs" => vPriv(vCheckAllowedRegs)
notation "vVerifyTaskHeader9" => vPriv(vVerifyTaskHeader9)
notation "VSrcPortCfg" => vPriv(DecodedSrcPortCfg)
notation "VSrcPortCfg.mk" => vPriv(DecodedSrcPortCfg.mk)
notation "vDecodeSrcPortCfg" => vPriv(vDecodeSrcPortCfg)
notation "vDecodeResPortCfg" => vPriv(vDecodeResPortCfg)
notation "vDecodeSrcDep" => vPriv(vDecodeSrcDep)
notation "vResolveBasePair" => vPriv(resolveBasePair)
notation "vResolveBarSlotVmBase" => vPriv(resolveBarSlotVmBase)
notation "vFindSurfaceIndex" => vPriv(findSurfaceIndex)
notation "vVerifyDmaStridesAndBounds" => vPriv(vVerifyDmaStridesAndBounds)
notation "vVerifyKernelStageMulti" => vPriv(vVerifyKernelStageMulti)
notation "vVerifyOutputStageMulti" => vPriv(vVerifyOutputStageMulti)
notation "vCheckTaskL2Accesses" => vPriv(vCheckTaskL2Accesses)

theorem vL2CapacityBytes_def : type_of% @vPriv(vL2CapacityBytes.eq_1) := @vPriv(vL2CapacityBytes.eq_1)
theorem vDmaLineBytes_def : type_of% @vPriv(vDmaLineBytes.eq_1) := @vPriv(vDmaLineBytes.eq_1)
theorem vMaxTasks_def : type_of% @vPriv(vMaxTasks.eq_1) := @vPriv(vMaxTasks.eq_1)
theorem vCeilLog2_def : type_of% @vPriv(vCeilLog2.eq_1) := @vPriv(vCeilLog2.eq_1)
theorem vPeIsDirect_def : type_of% @vPriv(vPeIsDirect.eq_1) := @vPriv(vPeIsDirect.eq_1)
theorem vPeDirectResBytes_def : type_of% @vPriv(vPeDirectResBytes.eq_1) := @vPriv(vPeDirectResBytes.eq_1)
theorem vFindWrite_def : type_of% @vPriv(findDecodedWrite.eq_1) := @vPriv(findDecodedWrite.eq_1)
theorem vRequireWrite_def : type_of% @vPriv(requireDecodedWrite.eq_1) := @vPriv(requireDecodedWrite.eq_1)
theorem vCheckNoDuplicateWrites_def :
    type_of% @vPriv(vCheckNoDuplicateWrites.eq_1) := @vPriv(vCheckNoDuplicateWrites.eq_1)
theorem vCheckNoUnmodelledDmaRegs_def :
    type_of% @vPriv(vCheckNoUnmodelledDmaRegs.eq_1) := @vPriv(vCheckNoUnmodelledDmaRegs.eq_1)
theorem vCheckOmitted_def : type_of% @vPriv(vCheckOmitted.eq_1) := @vPriv(vCheckOmitted.eq_1)
theorem vCheckAllowedRegs_def : type_of% @vPriv(vCheckAllowedRegs.eq_1) := @vPriv(vCheckAllowedRegs.eq_1)
theorem vVerifyTaskHeader9_def : type_of% @vPriv(vVerifyTaskHeader9.eq_1) := @vPriv(vVerifyTaskHeader9.eq_1)
theorem vDecodeSrcPortCfg_def : type_of% @vPriv(vDecodeSrcPortCfg.eq_1) := @vPriv(vDecodeSrcPortCfg.eq_1)
theorem vDecodeResPortCfg_def : type_of% @vPriv(vDecodeResPortCfg.eq_1) := @vPriv(vDecodeResPortCfg.eq_1)
theorem vDecodeSrcDep_def : type_of% @vPriv(vDecodeSrcDep.eq_1) := @vPriv(vDecodeSrcDep.eq_1)
theorem vResolveBarSlotVmBase_def :
    type_of% @vPriv(resolveBarSlotVmBase.eq_1) := @vPriv(resolveBarSlotVmBase.eq_1)
theorem vResolveBasePair_def : type_of% @vPriv(resolveBasePair.eq_1) := @vPriv(resolveBasePair.eq_1)
theorem vVerifyDmaStridesAndBounds_def :
    type_of% @vPriv(vVerifyDmaStridesAndBounds.eq_1) := @vPriv(vVerifyDmaStridesAndBounds.eq_1)
theorem vVerifyKernelStageMulti_def :
    type_of% @vPriv(vVerifyKernelStageMulti.eq_1) := @vPriv(vVerifyKernelStageMulti.eq_1)
theorem vVerifyOutputStageMulti_def :
    type_of% @vPriv(vVerifyOutputStageMulti.eq_1) := @vPriv(vVerifyOutputStageMulti.eq_1)
theorem vCheckTaskL2Accesses_def :
    type_of% @vPriv(vCheckTaskL2Accesses.eq_1) := @vPriv(vCheckTaskL2Accesses.eq_1)

end Vane.Proofs.Core
