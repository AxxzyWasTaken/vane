import Vane.Proofs.Core.V0S
import Vane.Proofs.Core.V0T

/-!
# Core v0: the frozen statements, proved

For the unary Planar Engine ops `abs` and `square`, the single-task compiler `Vane.Pe.compilePe`:

- computes the op in the machine model whenever it succeeds (`S_v0`, and `S_v0'` for any
  tiling override);
- succeeds on every input in `PeCoreSupported` (`T_v0`);
- returns only programs the verifier accepted (`S0_v0`, for every op).

The statements are the definitions in `Vane/Spec/Frozen.lean`, unchanged.
-/

namespace Vane.Proofs.Core

theorem core_v0 : Vane.Spec.S_v0 ∧ Vane.Spec.S_v0' ∧ Vane.Spec.T_v0 ∧ Vane.Spec.S0_v0 :=
  ⟨s_v0, s_v0', t_v0, s0_v0⟩

end Vane.Proofs.Core
