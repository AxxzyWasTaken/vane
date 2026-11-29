import Vane.Sections

/-!
# Names for the private definitions of `Vane/Sections.lean`

`buildSectionsFromInfo` and `validateSectionsWithInfo` call four `private` helpers. This module
gives each a notation and its unfolding equation (`…_def`), obtained from the private constant
itself, so that the success proofs for the load-section stage never write a mangled name.
-/

namespace Vane.Proofs.Core

open Lean in
/-- `sPriv(c)` is the private constant `Vane.Sections.c` of `Vane/Sections.lean`. -/
macro "sPriv(" x:ident ")" : term =>
  pure (mkIdent ((Name.num `_private.Vane.Sections 0) ++ `Vane.Sections ++ x.getId.eraseMacroScopes))

notation "sBuildProcedureSection" => sPriv(buildProcedureSection)
notation "sBuildTextPropertiesSection" => sPriv(buildTextPropertiesSection)
notation "sResolveBarSlotBase" => sPriv(resolveBarSlotBase)
notation "sCheckSectionSize" => sPriv(checkSectionSize)

theorem sBuildProcedureSection_def :
    type_of% @sPriv(buildProcedureSection.eq_1) := @sPriv(buildProcedureSection.eq_1)
theorem sBuildTextPropertiesSection_def :
    type_of% @sPriv(buildTextPropertiesSection.eq_1) := @sPriv(buildTextPropertiesSection.eq_1)
theorem sResolveBarSlotBase_def : type_of% @sPriv(resolveBarSlotBase.eq_1) := @sPriv(resolveBarSlotBase.eq_1)
theorem sCheckSectionSize_def : type_of% @sPriv(checkSectionSize.eq_1) := @sPriv(checkSectionSize.eq_1)

end Vane.Proofs.Core
