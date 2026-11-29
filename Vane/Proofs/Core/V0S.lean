import Vane.Proofs.Core.PeS
import Vane.Spec.Frozen

/-!
# S: soundness of `compilePe` for `abs` and `square`

`s_v0'` proves `Vane.Spec.S_v0'` as the instances of `s_pe` at `abs` and `square`: for these ops
`peSem` at an index of the tensor is `peUnarySem` of the element. `s_v0` is the `ov = none`
instance.
-/

namespace Vane.Proofs.Core

open Vane.Spec

theorem s_v0' : Vane.Spec.S_v0' := by
  intro tgt op d ov c hc hop α _ x
  rcases hop with rfl | rfl
  all_goals
    obtain ⟨y, hRun, hY⟩ := s_pe tgt _ d ov c hc x
    exact ⟨y, hRun, fun ch r col => (hY ch r col).trans (congrArg (Option.map _) (bget_fin x ch r col))⟩

theorem s_v0 : Vane.Spec.S_v0 :=
  fun tgt op d c hc hop => s_v0' tgt op d none c hc hop

end Vane.Proofs.Core
