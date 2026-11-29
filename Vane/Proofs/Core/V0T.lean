import Vane.Proofs.Core.PeT
import Vane.Spec.Frozen

/-!
# Core v0: `T_v0` and `S0_v0`

`t_v0 : Vane.Spec.T_v0`: `compilePe` succeeds on every input in `PeCoreSupported`. It is the
`abs` / `square` instance of `t_pe` (`PeT`): on those ops `PeSupported` is `PeCoreSupported`
(`peSupported_abs_iff`, `peSupported_square_iff`).

`s0_v0 : Vane.Spec.S0_v0` holds for every op: `compilePe` runs the verifier on the container it
returns (`PeEmitted.verified`).
-/

namespace Vane.Proofs.Core

open Vane.Spec

/-- **T**: `compilePe` succeeds on every input in `PeCoreSupported`. -/
theorem t_v0 : Vane.Spec.T_v0 := by
  intro target op d h
  rcases h.1 with rfl | rfl
  · exact t_pe target .abs d ((peSupported_abs_iff target d).mpr h)
  · exact t_pe target .square d ((peSupported_square_iff target d).mpr h)

/-- **S0**: every program `compilePe` returns was accepted by the verifier inside `compilePe`,
    for every op. -/
theorem s0_v0 : Vane.Spec.S0_v0 := by
  intro target op d c h
  obtain ⟨t, text, task, nWords, hE⟩ := compilePe_emits target op d none c h
  exact hE.verified

end Vane.Proofs.Core
