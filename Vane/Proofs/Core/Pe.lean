import Vane.Proofs.Core.PeS
import Vane.Proofs.Core.PeT

/-!
# Core v0.1: the frozen statements for every `PeOp`, proved

For every Planar Engine op the single-task compiler `Vane.Pe.compilePe` takes (`abs`, `square`,
the one-source chain and the two-source binary ops with broadcast), it:

- computes the op in the machine model whenever it succeeds, with any tiling override (`S_pe`);
- succeeds on every input in `PeSupported` (`T_pe`).

The statements are the definitions in `Vane/Spec/FrozenPe.lean`, unchanged.
-/

namespace Vane.Proofs.Core

theorem core_pe : Vane.Spec.S_pe ∧ Vane.Spec.T_pe :=
  ⟨s_pe, t_pe⟩

end Vane.Proofs.Core
