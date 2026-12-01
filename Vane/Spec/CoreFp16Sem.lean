import Vane.IR.Semantics
import Vane.Spec.Machine
import Vane.Spec.PeAneDesc
import Vane.Spec.NeActAneDesc
import Vane.Spec.DagAneDesc

/-!
# Hardware-Exact fp16 `OpSemantics CoreOp UInt16` and CoreIR DAG Descriptor (spec-owned)

Leaf specification module defining:
1. The exact 4D `TensorVal UInt16` (`[1, C, H, W]`) ↔ 3D `Tensor UInt16 d` bridge;
2. The concrete hardware-exact fp16 compute evaluator `coreFp16EvalCompute` and
   `coreFp16Sem : OpSemantics CoreOp UInt16` (built via `mkCoreSemantics`, so `CoreViewLawful`
   holds automatically and `SiluFusionLaw` holds trivially);
3. The decidable CoreIR DAG descriptor `CoreDagDesc` and extractor `extractCoreDag?` covering
   1..3 fp16 positive-4D inputs, 1 non-aliased fp16 output, and all hardware-modelled PE unary,
   PE binary (with per-axis broadcast), and standalone NE activation CoreOps.

Does not import `Vane.Backend.LayoutSelect` or `Vane.Backend.SyncAndEmit`.
-/

namespace Vane.Spec

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Spec.Machine

-- ============================================================================
-- 1. 4D `TensorVal UInt16` <-> 3D `Tensor UInt16 d` Bridge
-- ============================================================================

/-- Canonical batch-1 4D shape list `[1, C, H, W]` corresponding to `d : TensorDims`. -/
def dimsToShape4D (d : TensorDims) : List Nat :=
  [1, d.c, d.h, d.w]

/-- Row-major flat element index of `(0, ch, r, col)` inside a `[1, C, H, W]` tensor. -/
def flatIdx4D (d : TensorDims) (ch r col : Nat) : Nat :=
  ch * (d.h * d.w) + r * d.w + col

theorem shapeProd_dimsToShape4D (d : TensorDims) :
    shapeProd [1, d.c, d.h, d.w] = d.c * (d.h * d.w) := by
  simp [shapeProd, Nat.mul_one, Nat.one_mul]

/-- Every valid 3D coordinate `(ch, r, col)` maps into `Fin (shapeProd [1, d.c, d.h, d.w])`. -/
theorem flatIdx4D_lt (d : TensorDims) (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    flatIdx4D d ch.val r.val col.val < shapeProd [1, d.c, d.h, d.w] := by
  rw [shapeProd_dimsToShape4D]
  unfold flatIdx4D
  have hr : r.val + 1 ≤ d.h := r.isLt
  have hch : ch.val + 1 ≤ d.c := ch.isLt
  have hrw : r.val * d.w + col.val < d.h * d.w := by
    have h1 : (r.val + 1) * d.w ≤ d.h * d.w := Nat.mul_le_mul_right d.w hr
    have h2 : r.val * d.w + col.val < (r.val + 1) * d.w := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  have hchw : ch.val * (d.h * d.w) + (r.val * d.w + col.val) < d.c * (d.h * d.w) := by
    have h1 : (ch.val + 1) * (d.h * d.w) ≤ d.c * (d.h * d.w) := Nat.mul_le_mul_right (d.h * d.w) hch
    have h2 : ch.val * (d.h * d.w) + (r.val * d.w + col.val) < (ch.val + 1) * (d.h * d.w) := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  omega

/-- Convert a 4D `[1, C, H, W]` `TensorVal UInt16` to a 3D `Tensor UInt16 d`. -/
def tensorValToTensor (d : TensorDims) (t : TensorVal UInt16)
    (hsh : t.shape = [1, d.c, d.h, d.w]) : Tensor UInt16 d :=
  fun ch r col => t.data ⟨flatIdx4D d ch.val r.val col.val, hsh ▸ flatIdx4D_lt d ch r col⟩

/-- Convert a 3D `Tensor UInt16 d` to a 4D `[1, C, H, W]` `TensorVal UInt16`. -/
def tensorToTensorVal (d : TensorDims) (t : Tensor UInt16 d) : TensorVal UInt16 where
  shape := [1, d.c, d.h, d.w]
  data := fun idx =>
    let hw := d.h * d.w
    have hIdx : idx.val < d.c * hw := shapeProd_dimsToShape4D d ▸ idx.isLt
    have hHwPos : 0 < hw := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hIdx
    have hWPos : 0 < d.w := Nat.pos_of_ne_zero fun h0 => by simp [hw, h0] at hHwPos
    have hCh : idx.val / hw < d.c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hRem : idx.val % hw < hw := Nat.mod_lt _ hHwPos
    have hR : (idx.val % hw) / d.w < d.h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hCol : (idx.val % hw) % d.w < d.w := Nat.mod_lt _ hWPos
    t ⟨idx.val / hw, hCh⟩ ⟨(idx.val % hw) / d.w, hR⟩ ⟨(idx.val % hw) % d.w, hCol⟩

theorem tensorToTensorVal_data_flatIdx4D (d : TensorDims) (t : Tensor UInt16 d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    (tensorToTensorVal d t).data ⟨flatIdx4D d ch.val r.val col.val, flatIdx4D_lt d ch r col⟩ =
      t ch r col := by
  dsimp only [tensorToTensorVal, flatIdx4D]
  have hWPos : 0 < d.w := Nat.lt_of_le_of_lt (Nat.zero_le _) col.isLt
  have hHPos : 0 < d.h := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hHwPos : 0 < d.h * d.w := Nat.mul_pos hHPos hWPos
  have hrw : r.val * d.w + col.val < d.h * d.w := by
    have h1 : (r.val + 1) * d.w ≤ d.h * d.w := Nat.mul_le_mul_right d.w r.isLt
    have h2 : r.val * d.w + col.val < (r.val + 1) * d.w := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  have hAssoc : ch.val * (d.h * d.w) + r.val * d.w + col.val =
      ch.val * (d.h * d.w) + (r.val * d.w + col.val) := Nat.add_assoc ..
  have hDiv1 : (ch.val * (d.h * d.w) + r.val * d.w + col.val) / (d.h * d.w) = ch.val := by
    rw [hAssoc, Nat.mul_comm ch.val (d.h * d.w), Nat.mul_add_div hHwPos, Nat.div_eq_of_lt hrw,
      Nat.add_zero]
  have hMod1 : (ch.val * (d.h * d.w) + r.val * d.w + col.val) % (d.h * d.w) =
      r.val * d.w + col.val := by
    rw [hAssoc, Nat.mul_comm ch.val (d.h * d.w), Nat.mul_add_mod, Nat.mod_eq_of_lt hrw]
  have hDiv2 : (r.val * d.w + col.val) / d.w = r.val := by
    rw [Nat.mul_comm r.val d.w, Nat.mul_add_div hWPos, Nat.div_eq_of_lt col.isLt, Nat.add_zero]
  have hMod2 : (r.val * d.w + col.val) % d.w = col.val := by
    rw [Nat.mul_comm r.val d.w, Nat.mul_add_mod, Nat.mod_eq_of_lt col.isLt]
  congr 1
  · apply Fin.ext; dsimp only; exact hDiv1
  · apply Fin.ext; dsimp only; rw [hMod1]; exact hDiv2
  · apply Fin.ext; dsimp only; rw [hMod1]; exact hMod2

theorem tensorValToTensor_tensorToTensorVal (d : TensorDims) (t : Tensor UInt16 d) :
    tensorValToTensor d (tensorToTensorVal d t) rfl = t := by
  funext ch r col
  exact tensorToTensorVal_data_flatIdx4D d t ch r col

-- ============================================================================
-- 2. Hardware-Exact fp16 `OpSemantics CoreOp UInt16`
-- ============================================================================

/-- Parse a positive batch-1 4D shape list `[1, C, H, W]` into `TensorDims`. -/
def parseDims4DList? : List Nat → Option TensorDims
  | [1, c, h, w] =>
    if c > 0 && h > 0 && w > 0 then some { c := c, h := h, w := w } else none
  | _ => none

/-- Map each modelled `ElemUnaryOp` to its exact hardware `DagNodeOp`, matching
    `Vane.Backend.LayoutSelect` and `Vane.Pe` bit-for-bit.
    Returns `none` for `.log`, `.softplus`, and `.scalarDiv`. -/
def coreUnaryToDagOp? : ElemUnaryOp → Option DagNodeOp
  | .abs => some .peAbs
  | .neg => some (.peChain none none (some f16NegOne))
  | .square => some .peSquare
  | .scalarAdd b => some (.peChain none (some b) none)
  | .scalarSub b => some (.peChain none (some (negF16CanonicalZero b)) none)
  | .scalarRSub b => some (.peChain (some f16NegOne) (some b) none)
  | .scalarMul b => some (.peChain none none (some b))
  | .linearAct a b => some (.peChain (some a) (some b) none)
  | .log | .softplus | .scalarDiv _ => none

/-- Map each modelled `ElemBinaryOp` to its hardware `PeBinOp` (`none` for `.div`). -/
def coreBinaryToPeBinOp? : ElemBinaryOp → Option PeBinOp
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .max => some .max
  | .min => some .min
  | .div => none

/-- Hardware-exact fp16 compute evaluator for modelled `CoreOp`s over `TensorVal UInt16`. -/
def coreFp16EvalCompute :
    CoreOp → List (TensorVal UInt16) → List TensorType → Option (List (TensorVal UInt16))
  | .elemUnary uop, [x], [outTy] =>
    if outTy.dtype != .fp16 then none
    else match coreUnaryToDagOp? uop, parseDims4D? outTy.shape with
      | some dagOp, some outD =>
        if hsh : x.shape = [1, outD.c, outD.h, outD.w] then
          let tx := tensorValToTensor outD x hsh
          some [tensorToTensorVal outD (fun ch r col => evalDagUnaryOp dagOp (tx ch r col))]
        else none
      | _, _ => none
  | .elemBinary bop, [x, z], [outTy] =>
    if outTy.dtype != .fp16 then none
    else match coreBinaryToPeBinOp? bop, parseDims4DList? x.shape, parseDims4DList? z.shape,
               parseDims4D? outTy.shape with
      | some peBin, some dx, some dz, some outD =>
        if h : x.shape = [1, dx.c, dx.h, dx.w] ∧ z.shape = [1, dz.c, dz.h, dz.w] ∧
               outD = bcastDims dx dz then
          if hb : BcastValid dx outD ∧ BcastValid dz outD then
            let tx := tensorValToTensor dx x h.1
            let tz := tensorValToTensor dz z h.2.1
            let outT : Tensor UInt16 outD := fun ch r col =>
              peF16Binary (peBinOpToMachine peBin)
                (tx.bget hb.1 ch r col)
                (tz.bget hb.2 ch r col)
            some [tensorToTensorVal outD outT]
          else none
        else none
      | _, _, _, _ => none
  | .lut act, [x], [outTy] =>
    if outTy.dtype != .fp16 then none
    else match extractNeActOp? act, parseDims4D? outTy.shape with
      | some actOp, some outD =>
        if hsh : x.shape = [1, outD.c, outD.h, outD.w] then
          let tx := tensorValToTensor outD x hsh
          some [tensorToTensorVal outD (fun ch r col => actOp.eval (tx ch r col))]
        else none
      | _, _ => none
  | _, _, _ => none

theorem coreFp16EvalCompute_len :
    ∀ op ins outTys outs, coreFp16EvalCompute op ins outTys = some outs →
      outs.length = outTys.length := by
  intro op ins outTys outs h
  unfold coreFp16EvalCompute at h
  split at h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h; rfl
        · cases h
      · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · split at h
          · cases h; rfl
          · cases h
        · cases h
      · cases h
  · split at h
    · cases h
    · split at h
      · split at h
        · cases h; rfl
        · cases h
      · cases h
  · cases h

/-- Concrete hardware-exact fp16 `OpSemantics CoreOp UInt16` built via `mkCoreSemantics`. -/
def coreFp16Sem : OpSemantics CoreOp UInt16 :=
  mkCoreSemantics coreFp16EvalCompute coreFp16EvalCompute_len

-- ============================================================================
-- 3. CoreIR DAG Descriptor & Decidable Extractor (`extractCoreDag?`)
-- ============================================================================

/-- Spec-owned descriptor of a modelled fp16 PE + NE Act `SSAGraph CoreOp` DAG. -/
structure CoreDagDesc where
  inputs : Array DagAneInput
  nodes : Array DagAneNode
  outId : ValueId
  outDims : TensorDims
  deriving Repr, BEq, DecidableEq

/-- Extract one modelled fp16 PE or standalone NE activation `CoreOp` node against `env`. -/
def extractCoreDagNode (env : List (ValueId × TensorDims)) (nd : IRNode CoreOp) :
    Option (DagAneNode × List (ValueId × TensorDims)) :=
  match nd.outputs.toList with
  | [(outId, outTy)] =>
    if outTy.dtype != .fp16 then none
    else if (lookupShape env outId).isSome then none
    else match parseDims4D? outTy.shape with
      | none => none
      | some outDims =>
        match nd.op with
        | .elemUnary uop =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId, coreUnaryToDagOp? uop with
            | some inDims, some dagOp =>
              if inDims != outDims then none
              else some (.unary inId outId outDims dagOp, (outId, outDims) :: env)
            | _, _ => none
          | _ => none
        | .elemBinary bop =>
          match nd.inputs.toList with
          | [xId, zId] =>
            match lookupShape env xId, lookupShape env zId, coreBinaryToPeBinOp? bop with
            | some xDims, some zDims, some peBin =>
              if bcastCompatible xDims zDims outDims then
                some (.binary xId zId outId xDims zDims outDims peBin false, (outId, outDims) :: env)
              else none
            | _, _, _ => none
          | _ => none
        | .lut act =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId, extractNeActOp? act with
            | some inDims, some actOp =>
              if inDims != outDims then none
              else some (.unary inId outId outDims (.neAct actOp), (outId, outDims) :: env)
            | _, _ => none
          | _ => none
        | _ => none
  | _ => none

/-- Extract a topological sequence of modelled CoreIR DAG nodes. -/
def extractCoreDagNodes (env : List (ValueId × TensorDims)) :
    List (IRNode CoreOp) → Option (List DagAneNode × List (ValueId × TensorDims))
  | [] => some ([], env)
  | nd :: rest =>
    match extractCoreDagNode env nd with
    | none => none
    | some (cNode, env') =>
      match extractCoreDagNodes env' rest with
      | none => none
      | some (cNodes, envFinal) => some (cNode :: cNodes, envFinal)

/-- Spec-owned decidable extractor for fp16 PE + NE Act `SSAGraph CoreOp` DAGs
    (`1..3` fp16 positive-4D inputs, `1` non-aliased fp16 output, `nodes.size ≥ 1`, fresh SSA IDs). -/
def extractCoreDag? (g : SSAGraph CoreOp) : Option CoreDagDesc :=
  if g.nodes.size < 1 || g.inputs.size < 1 || g.inputs.size > 3 then none
  else match g.outputs.toList with
    | [outId] =>
      match extractDagInputs g.inputs.toList with
      | none => none
      | some inps =>
        let env0 := dagInputShapeEnv inps
        match extractCoreDagNodes env0 g.nodes.toList with
        | none => none
        | some (cNodes, envFinal) =>
          if (lookupShape env0 outId).isSome then none
          else match lookupShape envFinal outId with
            | none => none
            | some outDims =>
              some {
                inputs := inps.toArray
                nodes := cNodes.toArray
                outId := outId
                outDims := outDims
              }
    | _ => none

/-- Decidable predicate asserting `g` is a modelled fp16 PE + NE Act CoreIR DAG. -/
def CoreDagGraph (g : SSAGraph CoreOp) : Prop :=
  (extractCoreDag? g).isSome = true

instance (g : SSAGraph CoreOp) : Decidable (CoreDagGraph g) :=
  inferInstanceAs (Decidable ((extractCoreDag? g).isSome = true))

/-- Extract the `CoreDagDesc` witnessed by `h : CoreDagGraph g`. -/
def coreDagDesc (g : SSAGraph CoreOp) (h : CoreDagGraph g) : CoreDagDesc :=
  (extractCoreDag? g).get h

/-- Output 3D `(C, H, W)` dimensions of a `CoreDagGraph`. -/
def coreDagOutDims (g : SSAGraph CoreOp) (h : CoreDagGraph g) : TensorDims :=
  (coreDagDesc g h).outDims

/-- Encode one CoreIR graph input from `env` into a `Machine.Surface UInt16`. -/
def coreInputSurface? (inp : DagAneInput) (env : Env UInt16) : Option (Machine.Surface UInt16) :=
  match env inp.id with
  | none => none
  | some t =>
    if hsh : t.shape = [1, inp.dims.c, inp.dims.h, inp.dims.w] then
      some (surfaceOf inp.dims (tensorValToTensor inp.dims t hsh))
    else none

/-- Encode a list of CoreIR graph inputs from `env` into HWX input surfaces in graph-input order. -/
def coreInputSurfacesList (inps : List DagAneInput) (env : Env UInt16) :
    Option (List (Machine.Surface UInt16)) :=
  match inps with
  | [] => some []
  | inp :: rest =>
    match coreInputSurface? inp env, coreInputSurfacesList rest env with
    | some s, some ss => some (s :: ss)
    | _, _ => none

/-- Encode all runtime inputs of a `CoreDagGraph` from `env` into HWX input surfaces. -/
def coreInputSurfaces (g : SSAGraph CoreOp) (h : CoreDagGraph g) (env : Env UInt16) :
    Option (Array (Machine.Surface UInt16)) :=
  (coreInputSurfacesList (coreDagDesc g h).inputs.toList env).map List.toArray

/-- Build a CoreIR `Env UInt16` binding every graph input of `g` from shaped 3D input tensors. -/
def coreEnvOfInputs (g : SSAGraph CoreOp) (h : CoreDagGraph g)
    (xs : (i : Fin (coreDagDesc g h).inputs.size) → Tensor UInt16 (coreDagDesc g h).inputs[i].dims) :
    Env UInt16 :=
  let desc := coreDagDesc g h
  (List.ofFn fun i : Fin desc.inputs.size =>
    (desc.inputs[i].id, tensorToTensorVal desc.inputs[i].dims (xs i))).foldr
    (fun p e => Env.set e p.1 p.2) Env.empty

end Vane.Spec
