import Vane.Proofs.Core.MachinePe
import Vane.Spec.FrozenPe

/-!
# S: soundness of `compilePe` for every `PeOp`

`s_pe` proves `Vane.Spec.S_pe`: P1's `compilePe_emits` gives the emitted program, and
`PeProgramEmitted.run_oneSrc` or `PeProgramEmitted.run_twoSrc` runs it in the machine model and
reads the output.

`abs`, `square` and chain are the one-source statement `s_oneSrc` at their element function.
The five binary ops are `s_binary`; `rev` only chooses which input surface is hardware source 1.
-/

namespace Vane.Proofs.Core

open Vane.TaskStream
open Vane.Pe
open Vane.Spec
open Vane.Spec.Machine

/-- S for a one-source op: every output element is the op's element function of the input
    element. -/
theorem s_oneSrc (tgt : Target) (op : PeOp) (d : TensorDims) (ov : Option PeTiling) (c : CompiledPe)
    (hc : compilePe tgt op d ov = .ok c) (hop : op.isTwoSource = false) {α : Type} [PeScalar α] (x : Tensor α d) :
    ∃ y, Machine.run c.hwx c.info #[surfaceOf d x] = .ok #[y] ∧
      ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w), elem d y ch r col = (x.bget ch r col).map (peOneSrcFn op) := by
  obtain ⟨t, text, task, nWords, hE⟩ := compilePe_emits tgt op d ov c hc
  have hV := hE.tiling_valid
  have hP := hE.plane_fits
  rw [peGeom_oneSrc d hop] at hV hP
  exact hE.program.run_oneSrc hop hE.geom_ok ((validatePeTiling_ok_iff tgt d d none t).mp hV).1 hP x

theorem option_bind_map_comm {α β : Type} (o₁ o₂ : Option α) (f : α → α → β) :
    (o₁.bind fun a => o₂.map fun b => f a b) = o₂.bind fun b => o₁.map fun a => f a b := by
  cases o₁ <;> cases o₂ <;> rfl

/-- S for a binary op: every output element is the op of the broadcast reads of `x` and `z`. -/
theorem s_binary (tgt : Target) (b : PeBinOp) (xd zd : TensorDims) (rev : Bool) (d : TensorDims)
    (ov : Option PeTiling) (c : CompiledPe) (hc : compilePe tgt (.binary b xd zd rev) d ov = .ok c) {α : Type}
    [PeScalar α] (x : Tensor α xd) (z : Tensor α zd) :
    ∃ y, Machine.run c.hwx c.info #[surfaceOf xd x, surfaceOf zd z] = .ok #[y] ∧
      ∀ (ch : Fin (bcastDims xd zd).c) (r : Fin (bcastDims xd zd).h) (col : Fin (bcastDims xd zd).w),
        elem (bcastDims xd zd) y ch r col =
          (x.bget ch r col).bind fun a => (z.bget ch r col).map fun v => peBinarySem b rev a v := by
  obtain ⟨t, text, task, nWords, hE⟩ := compilePe_emits tgt _ d ov c hc
  have hS := hE.program.twoSrc
  generalize c.info.surfaces[0]! = sX at hS
  generalize c.info.surfaces[1]! = sZ at hS
  generalize c.info.surfaces[2]! = sOut at hS
  have hIns : c.info.surfaces.filter (·.direction == .input) = #[sX, sZ] := by
    simp (decide := true) [hS.surfaces, Array.filter, hS.x.direction, hS.z.direction, hS.output.direction]
  have hOuts : (c.info.surfaces.filter (·.direction == .output)).size = 1 := by
    simp (decide := true) [hS.surfaces, Array.filter, hS.x.direction, hS.z.direction, hS.output.direction]
  have hRun := fun s2 b2 hg S1 S2 n1 n2 hB1 hS1 hB2 hS2 t1 t2 hI1 hI2 =>
    hE.program.run_twoSrc hE.tiling_valid hE.plane_fits (s2 := s2) (b2 := b2) hg (peBinaryOp b)
      (peOpBlock_binary b xd zd rev) S1 S2 sOut n1 n2 "y" hB1 hS1 hB2 hS2 hS.bar_output hS.output
      #[surfaceOf xd x, surfaceOf zd z] t1 t2 (by rw [hIns]; rfl) hOuts rfl
      (by rw [hIns]; simp [surfaceOf, hS.x.span, hS.z.span]) hI1 hI2
  have hIX : inputFor (c.info.surfaces.filter (·.direction == .input)) #[surfaceOf xd x, surfaceOf zd z] sX =
      .ok (surfaceOf xd x) := by rw [hIns]; simp [inputFor, pure, Except.pure]
  have hIZ : inputFor (c.info.surfaces.filter (·.direction == .input)) #[surfaceOf xd x, surfaceOf zd z] sZ =
      .ok (surfaceOf zd z) := by rw [hIns]; simp [inputFor, hS.addr_ne, pure, Except.pure]
  cases rev
  · obtain ⟨y, hY, hElem⟩ := hRun zd 7 rfl sX sZ "x" "z" hS.bar_x hS.x hS.bar_z hS.z x z hIX hIZ
    exact ⟨y, hY, fun ch r col => (hElem ch r col).trans (by simp only [(peBinaryOp_apply b _ _).1]; rfl)⟩
  · obtain ⟨y, hY, hElem⟩ := hRun xd 6 rfl sZ sX "z" "x" hS.bar_z hS.z hS.bar_x hS.x z x hIZ hIX
    exact ⟨y, hY, fun ch r col => (hElem ch r col).trans (by
      rw [option_bind_map_comm]; simp only [(peBinaryOp_apply b _ _).2]; rfl)⟩

/-- **S**: whenever `compilePe` succeeds, with any tiling override, running the program in the
    machine model computes the op on every element, for every scalar instance. -/
theorem s_pe : Vane.Spec.S_pe := by
  intro tgt op d ov c hc α _ xs
  rcases op with _ | _ | ⟨inScale, bias, scale⟩ | ⟨b, xd, zd, rev⟩
  case binary =>
    obtain ⟨x, z⟩ := xs
    exact s_binary tgt b xd zd rev d ov c hc x z
  all_goals exact s_oneSrc tgt _ d ov c hc rfl xs

end Vane.Proofs.Core
