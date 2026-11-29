import Vane.Proofs.Core.PeS
import Vane.Proofs.Core.PeT
import Vane.Proofs.Core.PeRegion

/-!
# Core v0.1: the frozen statements for every `PeOp`, proved

For every Planar Engine op the single-task compiler `Vane.Pe.compilePe` takes (`abs`, `square`,
the one-source chain and the two-source binary ops with broadcast), it:

- computes the op in the machine model whenever it succeeds, with any tiling override (`S_pe`);
- succeeds on every input in `PeSupported` (`T_pe`).

The statements are the definitions in `Vane/Spec/FrozenPe.lean`, unchanged.

`s_pe_unfolded` and `t_pe_unfolded` state the same two results with the bodies of `S_pe` and
`T_pe` written out. The audit (`Test/Audit.lean`) requires each with exactly that type, so a
change to what `S_pe` or `T_pe` says is caught there even when the frozen file, its pin and the
proofs are edited together. `T_pe` is unfolded one level and names `PeSupported`; the tests in
`Test/CorePe.lean` fix that domain at its boundaries.
-/

namespace Vane.Proofs.Core

open Vane.TaskStream
open Vane.Pe
open Vane.Spec
open Vane.Spec.Machine

theorem core_pe : Vane.Spec.S_pe ∧ Vane.Spec.T_pe :=
  ⟨s_pe, t_pe⟩

/-- `S_pe` with its body written out. The text must stay the body of `Vane.Spec.S_pe`. -/
theorem s_pe_unfolded :
    ∀ (tgt : Target) (op : PeOp) (d : TensorDims) (ov : Option PeTiling) (c : CompiledPe),
      compilePe tgt op d ov = .ok c →
      ∀ {α : Type} [PeScalar α] (xs : PeInputs α op d),
        ∃ y, Machine.run c.hwx c.info (peInputSurfaces op d xs) = .ok #[y] ∧
          ∀ (ch : Fin (peOutDims op d).c) (r : Fin (peOutDims op d).h) (col : Fin (peOutDims op d).w),
            elem (peOutDims op d) y ch r col = peSem op d xs ch r col :=
  s_pe

/-- `T_pe` with its body written out. The text must stay the body of `Vane.Spec.T_pe`. -/
theorem t_pe_unfolded :
    ∀ (tgt : Target) (op : PeOp) (d : TensorDims),
      PeSupported tgt op d → ∃ c, compilePe tgt op d = .ok c :=
  t_pe

end Vane.Proofs.Core
