import Vane.Proofs.Core.MachinePe
import Vane.Spec.Frozen

/-!
# S: soundness of `compilePe` for `abs` and `square`

`s_v0'` proves `Vane.Spec.S_v0'`: P1's `compilePe_unary_emits` gives the emitted program,
`PeProgramEmitted.run_eq` runs it in the machine model, and `unaryOut_surface_elem` reads the
output. `s_v0` is the `ov = none` instance.
-/

namespace Vane.Proofs.Core

open Vane.Spec

theorem s_v0' : Vane.Spec.S_v0' := by
  intro tgt op d ov c hc hop α _ x
  obtain ⟨t, sIn, sOut, text, task, nWords, hE⟩ := compilePe_unary_emits tgt op d ov c hc hop
  have hd := ((validatePeTiling_oneSrc_ok_iff tgt d t).mp hE.tiling_valid).1
  refine ⟨_, hE.program.run_eq hd hE.plane_fits x, fun ch r col => ?_⟩
  rw [unaryOut_surface_elem, peUnarySem_eq op hop]

theorem s_v0 : Vane.Spec.S_v0 :=
  fun tgt op d c hc hop => s_v0' tgt op d none c hc hop

end Vane.Proofs.Core
