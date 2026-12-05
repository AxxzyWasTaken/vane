import Vane.Ane.Types
import Vane.Lut
import Vane.Spec.Machine
import Vane.Spec.PeAneDesc

/-!
# Shared single-node standalone NE activation `AneProgram` descriptor and semantics (spec-owned)

Leaf specification module defining `NeActOpDesc` across all 10 modelled standalone NE activation
operations (`copy`, `relu`, `relu6`, `clip`, `abs`, `sign`, `threshold`, `thresholdedRelu`,
`clampMax`, `clampMin`), pure mathematical fp16 semantics `NeActOpDesc.eval`, the decidable
single-node extractor `extractSingleNeActAne?`, and `neActAneSem`.

Reuses `Tensor`, `surfRow`, `surfPlane`, `surfSpan`, `surfOffset`, `elem`, `surfaceOf`, and
`parseDims4D?` from `Vane.Spec.PeAneDesc` with zero duplication, and does not import
`Vane.Backend.SyncAndEmit`.
-/

namespace Vane.Spec

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.Ane
open Vane.Spec.Machine

/-- Clamp a normalized fp16 word `x` into `[lo, hi]` using `f16Ord`. -/
def f16Clamp (x lo hi : UInt16) : UInt16 :=
  if f16Ord x ≤ f16Ord lo then lo
  else if f16Ord x ≥ f16Ord hi then hi
  else x

/-- `true` iff `h` is a finite, normalized fp16 bit pattern (neither NaN, Inf, nor `-0.0`). -/
def isFiniteNormF16 (h : UInt16) : Bool :=
  f16IsFinite h && neNorm h == h

/-- Convert a `Float` parameter to a finite normalized fp16 word, or `none` if out of range. -/
def floatToFiniteNormF16? (v : Float) (label : String) : Option UInt16 :=
  match floatToFiniteF16? v label with
  | .ok h => if isFiniteNormF16 h then some h else none
  | .error _ => none

/-- Spec-owned descriptor for the 10 modelled standalone NE activation operations. -/
inductive NeActOpDesc where
  | copy
  | relu
  | relu6
  | clip (lo hi : UInt16)
  | abs
  | sign
  | threshold (a : UInt16)
  | thresholdedRelu (a : UInt16)
  | clampMax (v : UInt16)
  | clampMin (v : UInt16)
  deriving Repr, BEq, DecidableEq

/-- Pure mathematical fp16 semantics of each standalone NE activation operation,
    stated directly in terms of `neNorm` and `f16Ord` (independent of `PwlLut.eval`). -/
def NeActOpDesc.eval : NeActOpDesc → UInt16 → UInt16
  | .copy, u => neNorm u
  | .relu, u => neRelu u
  | .relu6, u => f16Clamp (neNorm u) 0x0000 0x4600
  | .clip lo hi, u => f16Clamp (neNorm u) lo hi
  | .abs, u => neNorm u &&& 0x7fff
  | .sign, u =>
    let x := neNorm u
    if f16Ord x < 0 then 0xbc00
    else if f16Ord x > 0 then 0x3c00
    else 0x0000
  | .threshold a, u =>
    let x := neNorm u
    if f16Ord x ≤ f16Ord a then a else x
  | .thresholdedRelu a, u =>
    let x := neNorm u
    if f16Ord x ≤ f16Ord a then 0x0000 else x
  | .clampMax v, u =>
    let x := neNorm u
    if f16Ord x ≤ f16Ord v then v else x
  | .clampMin v, u =>
    let x := neNorm u
    if f16Ord x ≥ f16Ord v then v else x

/-- Parameter well-formedness invariant for `NeActOpDesc`. -/
def NeActOpDesc.Valid : NeActOpDesc → Prop
  | .copy => True
  | .relu => True
  | .relu6 => True
  | .clip lo hi =>
    isFiniteNormF16 lo = true ∧ isFiniteNormF16 hi = true ∧ f16Ord lo ≤ f16Ord hi
  | .abs => True
  | .sign => True
  | .threshold a => isFiniteNormF16 a = true
  | .thresholdedRelu a => isFiniteNormF16 a = true
  | .clampMax v => isFiniteNormF16 v = true
  | .clampMin v => isFiniteNormF16 v = true

/-- Spec-owned description of a single-node standalone NE activation `AneProgram`. -/
structure SingleNeActAneDesc where
  dims : TensorDims
  op : NeActOpDesc
  deriving Repr, BEq, DecidableEq

/-- Well-formedness invariant guaranteed by `extractSingleNeActAne?`. -/
def SingleNeActAneDesc.Valid (desc : SingleNeActAneDesc) : Prop :=
  0 < desc.dims.c ∧ 0 < desc.dims.h ∧ 0 < desc.dims.w ∧ desc.op.Valid

/-- Extract a modelled `NeActOpDesc` from a `NeActSpec`, returning `none` for out-of-scope LUTs
    or invalid parameters. -/
def extractNeActOp? : NeActSpec → Option NeActOpDesc
  | .copy => some .copy
  | .relu => some .relu
  | .lut .relu6 => some .relu6
  | .lut (.clip lo hi) =>
    if lo > hi then none
    else match floatToFiniteNormF16? lo "clip.lo", floatToFiniteNormF16? hi "clip.hi" with
    | some loH, some hiH =>
      if decide (f16Ord loH ≤ f16Ord hiH) then some (.clip loH hiH) else none
    | _, _ => none
  | .lut .abs => some .abs
  | .lut .sign => some .sign
  | .lut (.threshold a) => (floatToFiniteNormF16? a "threshold.a").map .threshold
  | .lut (.thresholdedRelu a) =>
    (floatToFiniteNormF16? a "thresholded_relu.a").map .thresholdedRelu
  | .lut (.clampMax v) => (floatToFiniteNormF16? v "clamp_max.v").map .clampMax
  | .lut (.clampMin v) => (floatToFiniteNormF16? v "clamp_min.v").map .clampMin
  | .lut _ => none

/-- Spec-owned extractor for single-node standalone NE activation `AneProgram`s (1 node, 1 input,
    1 output, matching positive 4D `[1, C, H, W]` shapes, no donations, and a modelled `NeActSpec`). -/
def extractSingleNeActAne? (prog : AneProgram) : Option SingleNeActAneDesc :=
  if !prog.donations.isEmpty then none
  else match prog.graph.nodes.toList, prog.graph.outputs.toList, prog.graph.inputs.toList with
  | [nd], [outId], [(inId, _, inTy)] =>
    match nd.inputs.toList, nd.outputs.toList with
    | [inId'], [(outId', outTy)] =>
      if inId' != inId || outId' != outId then none
      else match parseDims4D? inTy.shape, parseDims4D? outTy.shape with
      | some inDims, some outDims =>
        if inDims != outDims then none
        else match nd.op with
          | .neAct (.act spec) _ _ =>
            (extractNeActOp? spec).map fun op => { dims := outDims, op := op }
          | _ => none
      | _, _ => none
    | _, _ => none
  | _, _, _ => none

/-- Decidable predicate asserting `prog` is a modelled single-node standalone NE activation `AneProgram`. -/
def SingleNeActAneProgram (prog : AneProgram) : Prop :=
  (extractSingleNeActAne? prog).isSome = true

instance (prog : AneProgram) : Decidable (SingleNeActAneProgram prog) :=
  inferInstanceAs (Decidable ((extractSingleNeActAne? prog).isSome = true))

/-- Extract the `SingleNeActAneDesc` witnessed by `h : SingleNeActAneProgram prog`. -/
def singleNeActAneDesc (prog : AneProgram) (h : SingleNeActAneProgram prog) :
    SingleNeActAneDesc :=
  (extractSingleNeActAne? prog).get h

/-- 3D `(C, H, W)` tensor dimensions of a `SingleNeActAneProgram`. -/
def neActAneDims (prog : AneProgram) (h : SingleNeActAneProgram prog) : TensorDims :=
  (singleNeActAneDesc prog h).dims

/-- Exact elementwise fp16 spec semantics of a `SingleNeActAneProgram`. -/
def neActAneSem (prog : AneProgram) (h : SingleNeActAneProgram prog)
    (x : Tensor UInt16 (neActAneDims prog h))
    (ch : Fin (neActAneDims prog h).c) (r : Fin (neActAneDims prog h).h)
    (col : Fin (neActAneDims prog h).w) : UInt16 :=
  (singleNeActAneDesc prog h).op.eval (x ch r col)

private theorem parseDims4D_pos' {sh : Array Nat} {d : TensorDims}
    (h : parseDims4D? sh = some d) : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w := by
  unfold parseDims4D? at h
  split at h
  · split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2⟩
    · cases h
  · cases h

private theorem floatToFiniteNormF16_valid {v : Float} {label : String} {h : UInt16}
    (heq : floatToFiniteNormF16? v label = some h) : isFiniteNormF16 h = true := by
  unfold floatToFiniteNormF16? at heq
  split at heq
  · split at heq
    · rename_i hf
      cases heq
      exact hf
    · cases heq
  · cases heq

private theorem extractNeActOp_valid {spec : NeActSpec} {op : NeActOpDesc}
    (h : extractNeActOp? spec = some op) : op.Valid := by
  cases spec with
  | copy => cases h; trivial
  | relu => cases h; trivial
  | lut lspec =>
    cases lspec with
    | relu6 => cases h; trivial
    | abs => cases h; trivial
    | sign => cases h; trivial
    | clip lo hi =>
      simp only [extractNeActOp?] at h
      split at h
      · cases h
      · split at h
        · rename_i hlo hhi
          split at h
          · rename_i hord
            cases h
            exact ⟨floatToFiniteNormF16_valid hlo, floatToFiniteNormF16_valid hhi,
              of_decide_eq_true hord⟩
          · cases h
        · cases h
    | threshold a =>
      simp only [extractNeActOp?] at h
      cases hf : floatToFiniteNormF16? a "threshold.a" with
      | none => simp [hf] at h
      | some aH => simp [hf] at h; subst h; exact floatToFiniteNormF16_valid hf
    | thresholdedRelu a =>
      simp only [extractNeActOp?] at h
      cases hf : floatToFiniteNormF16? a "thresholded_relu.a" with
      | none => simp [hf] at h
      | some aH => simp [hf] at h; subst h; exact floatToFiniteNormF16_valid hf
    | clampMax v =>
      simp only [extractNeActOp?] at h
      cases hf : floatToFiniteNormF16? v "clamp_max.v" with
      | none => simp [hf] at h
      | some vH => simp [hf] at h; subst h; exact floatToFiniteNormF16_valid hf
    | clampMin v =>
      simp only [extractNeActOp?] at h
      cases hf : floatToFiniteNormF16? v "clamp_min.v" with
      | none => simp [hf] at h
      | some vH => simp [hf] at h; subst h; exact floatToFiniteNormF16_valid hf
    | leakyRelu _ | hardSigmoid _ _ | elu _ | tanh | scaledTanh _ _ | erf | sigmoid | gelu
    | silu | exp2 | exp | sqrt | rsqrt _ | inverse | log2 =>
      cases h

theorem extractSingleNeActAne_valid {prog : AneProgram} {desc : SingleNeActAneDesc}
    (h : extractSingleNeActAne? prog = some desc) : desc.Valid := by
  unfold extractSingleNeActAne? at h
  split at h
  · cases h
  · split at h
    · split at h
      · split at h
        · cases h
        · split at h
          · rename_i _ hout
            split at h
            · cases h
            · split at h
              · rename_i spec _ _ _
                cases hop : extractNeActOp? spec with
                | none => simp [hop] at h
                | some op =>
                  simp only [hop, Option.map_some, Option.some.injEq] at h
                  subst h
                  have ⟨hc, hh, hw⟩ := parseDims4D_pos' hout
                  exact ⟨hc, hh, hw, extractNeActOp_valid hop⟩
              · cases h
          · cases h
      · cases h
    · cases h

theorem singleNeActAneDesc_valid (prog : AneProgram) (h : SingleNeActAneProgram prog) :
    (singleNeActAneDesc prog h).Valid :=
  extractSingleNeActAne_valid (Option.some_get h).symm

end Vane.Spec
