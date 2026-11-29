import Vane.Proofs.Core.MachinePe
import Vane.Spec.Frozen

/-!
# S: soundness of `compilePe` for `abs` and `square`

`s_v0'` proves `Vane.Spec.S_v0'`: P1's `compilePe_emits` gives the emitted program,
`PeProgramEmitted.run_eq` runs it in the machine model, and `unaryOut_surface_elem` reads the
output. `s_v0` is the `ov = none` instance.
-/

namespace Vane.Proofs.Core

open Vane.Spec

theorem s_v0' : Vane.Spec.S_v0' := by
  intro tgt op d ov c hc hop α _ x
  obtain ⟨t, text, task, nWords, hE⟩ := compilePe_emits tgt op d ov c hc
  have hOne := peGeom_oneSrc d (unary_oneSrc hop)
  have hV := hE.tiling_valid
  have hP := hE.plane_fits
  rw [hOne] at hV hP
  have hd := ((validatePeTiling_oneSrc_ok_iff tgt d t).mp hV).1
  refine ⟨_, hE.program.run_eq hop hd hP x, fun ch r col => ?_⟩
  rw [unaryOut_surface_elem, peUnarySem_eq op hop]

theorem s_v0 : Vane.Spec.S_v0 :=
  fun tgt op d c hc hop => s_v0' tgt op d none c hc hop

end Vane.Proofs.Core
