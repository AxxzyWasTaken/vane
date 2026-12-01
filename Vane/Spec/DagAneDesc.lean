import Vane.Ane.Types
import Vane.Spec.Machine
import Vane.Spec.PeAneDesc
import Vane.Spec.NeActAneDesc

/-!
# Shared multi-task PE + NE Act DAG `AneProgram` descriptor and semantics (spec-owned)

Leaf specification module defining `DagNodeOp`, `DagAneInput`, `DagAneNode`, `DagAneDesc`, the
decidable multi-task DAG extractor `extractDagAne?`, and the pure mathematical DAG evaluator
`DagAneDesc.eval` / `dagAneSem` (independent of HWX, L2 SRAM, BAR 3 scratch, and `PwlLut.eval`).

Does not import `Vane.Backend.SyncAndEmit`, so `Vane.Backend.ValidateDag` and
`Vane.Spec.FrozenBackendDag` share the exact same descriptor and extractor with zero duplication.
-/

namespace Vane.Spec

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Spec.Machine

/-- Decidable instance for `BcastValid` so pure DAG evaluation can dispatch on broadcast legality. -/
instance instDecidableBcastValid (d out : TensorDims) : Decidable (BcastValid d out) := by
  unfold BcastValid
  infer_instance

/-- Spec-owned operation descriptor for unary nodes in a modelled multi-task PE + NE Act DAG. -/
inductive DagNodeOp where
  | peAbs
  | peSquare
  | peChain (inScale bias scale : Option UInt16)
  | neAct (op : NeActOpDesc)
  deriving Repr, BEq, DecidableEq

/-- Parameter well-formedness for a unary `DagNodeOp`. -/
def DagNodeOp.Valid : DagNodeOp → Prop
  | .peAbs => True
  | .peSquare => True
  | .peChain inScale bias scale => (inScale.isSome || bias.isSome || scale.isSome) = true
  | .neAct op => op.Valid

/-- Spec-owned descriptor of one graph input in a `DagAneDesc`. -/
structure DagAneInput where
  id : ValueId
  dims : TensorDims
  deriving Repr, BEq, DecidableEq

/-- Spec-owned descriptor of one node in a multi-task PE + NE Act DAG. -/
inductive DagAneNode where
  | unary (inId outId : ValueId) (dims : TensorDims) (op : DagNodeOp)
  | binary (xId zId outId : ValueId) (xDims zDims outDims : TensorDims) (op : PeBinOp) (rev : Bool)
  deriving Repr, BEq, DecidableEq

/-- Output `ValueId` defined by a `DagAneNode`. -/
def DagAneNode.outId : DagAneNode → ValueId
  | .unary _ outId _ _ => outId
  | .binary _ _ outId _ _ _ _ _ => outId

/-- Output 3D dimensions of a `DagAneNode`. -/
def DagAneNode.outDims : DagAneNode → TensorDims
  | .unary _ _ dims _ => dims
  | .binary _ _ _ _ _ outDims _ _ => outDims

/-- Input `ValueId`s read by a `DagAneNode`. -/
def DagAneNode.inIds : DagAneNode → List ValueId
  | .unary inId _ _ _ => [inId]
  | .binary xId zId _ _ _ _ _ _ => [xId, zId]

/-- Spec-owned descriptor of an unstripped multi-task (`N ≥ 1`) PE + NE Act `AneProgram` DAG. -/
structure DagAneDesc where
  inputs : Array DagAneInput
  nodes : Array DagAneNode
  outId : ValueId
  outDims : TensorDims
  deriving Repr, BEq, DecidableEq

/-- Look up the shape bound to `v` in an association list. -/
def lookupShape (env : List (ValueId × TensorDims)) (v : ValueId) : Option TensorDims :=
  match env with
  | [] => none
  | (k, d) :: rest => if k == v then some d else lookupShape rest v

/-- Convert an input descriptor list into its initial shape environment. -/
def dagInputShapeEnv : List DagAneInput → List (ValueId × TensorDims)
  | [] => []
  | inp :: rest => (inp.id, inp.dims) :: dagInputShapeEnv rest

/-- Well-formedness of one `DagAneNode` relative to the shape environment of prior definitions. -/
def DagAneNode.Valid (env : List (ValueId × TensorDims)) : DagAneNode → Prop
  | .unary inId outId dims op =>
    0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w ∧
    lookupShape env outId = none ∧
    lookupShape env inId = some dims ∧
    op.Valid
  | .binary xId zId outId xDims zDims outDims _ _ =>
    0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w ∧
    lookupShape env outId = none ∧
    lookupShape env xId = some xDims ∧
    lookupShape env zId = some zDims ∧
    outDims = bcastDims xDims zDims ∧
    BcastValid xDims outDims ∧ BcastValid zDims outDims

/-- Structural well-formedness of a topological node list, threading `env` to `envOut`. -/
def DagNodesValid : List (ValueId × TensorDims) → List DagAneNode → List (ValueId × TensorDims) → Prop
  | env, [], envOut => envOut = env
  | env, nd :: rest, envOut =>
    nd.Valid env ∧ DagNodesValid ((nd.outId, nd.outDims) :: env) rest envOut

/-- Complete well-formedness invariant guaranteed by `extractDagAne?`. -/
def DagAneDesc.Valid (desc : DagAneDesc) : Prop :=
  desc.inputs.size ≥ 1 ∧ desc.inputs.size ≤ 3 ∧
  desc.nodes.size ≥ 1 ∧
  (desc.inputs.toList.map (·.id)).Nodup ∧
  (∀ inp ∈ desc.inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) ∧
  ∃ envFinal,
    DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal ∧
    lookupShape (dagInputShapeEnv desc.inputs.toList) desc.outId = none ∧
    lookupShape envFinal desc.outId = some desc.outDims

/-- Extract distinct positive-4D fp16 graph inputs in graph-input order. -/
def extractDagInputs : List (ValueId × String × TensorType) → Option (List DagAneInput)
  | [] => some []
  | (id, _, ty) :: rest =>
    if ty.dtype != .fp16 then none
    else match parseDims4D? ty.shape, extractDagInputs rest with
    | some d, some inps =>
      if inps.any (fun inp => inp.id == id) then none
      else some ({ id := id, dims := d } :: inps)
    | _, _ => none

/-- Extract one modelled fp16 PE or standalone NE activation node against the current shape environment. -/
def extractDagNode (env : List (ValueId × TensorDims)) (nd : IRNode AneOp) :
    Option (DagAneNode × List (ValueId × TensorDims)) :=
  match nd.outputs.toList with
  | [(outId, outTy)] =>
    if outTy.dtype != .fp16 then none
    else if (lookupShape env outId).isSome then none
    else match parseDims4D? outTy.shape with
      | none => none
      | some outDims =>
        match nd.op with
        | .pe (.unary op) _ =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId with
            | some inDims =>
              if inDims != outDims then none
              else match op with
                | .abs => some (.unary inId outId outDims .peAbs, (outId, outDims) :: env)
                | .square => some (.unary inId outId outDims .peSquare, (outId, outDims) :: env)
                | .chain inScale bias scale =>
                  if inScale.isSome || bias.isSome || scale.isSome then
                    some (.unary inId outId outDims (.peChain inScale bias scale), (outId, outDims) :: env)
                  else none
                | .binary .. => none
            | none => none
          | _ => none
        | .pe (.binary op rev) _ =>
          match nd.inputs.toList with
          | [xId, zId] =>
            match lookupShape env xId, lookupShape env zId with
            | some xDims, some zDims =>
              if bcastCompatible xDims zDims outDims then
                some (.binary xId zId outId xDims zDims outDims op rev, (outId, outDims) :: env)
              else none
            | _, _ => none
          | _ => none
        | .neAct (.act spec) _ _ =>
          match nd.inputs.toList with
          | [inId] =>
            match lookupShape env inId with
            | some inDims =>
              if inDims != outDims then none
              else match extractNeActOp? spec with
                | some op => some (.unary inId outId outDims (.neAct op), (outId, outDims) :: env)
                | none => none
            | none => none
          | _ => none
        | _ => none
  | _ => none

/-- Extract a topological sequence of modelled DAG nodes. -/
def extractDagNodes (env : List (ValueId × TensorDims)) :
    List (IRNode AneOp) → Option (List DagAneNode × List (ValueId × TensorDims))
  | [] => some ([], env)
  | nd :: rest =>
    match extractDagNode env nd with
    | none => none
    | some (dNode, env') =>
      match extractDagNodes env' rest with
      | none => none
      | some (dNodes, envFinal) => some (dNode :: dNodes, envFinal)

/-- Spec-owned decidable extractor for multi-task (`N ≥ 1`) PE + NE Act `AneProgram` DAGs
    (`1..3` input surfaces, `1` output surface, no donations, positive 4D `[1, C, H, W]` shapes,
    fresh SSA outputs). -/
def extractDagAne? (prog : AneProgram) : Option DagAneDesc :=
  if !prog.donations.isEmpty then none
  else if prog.graph.nodes.size < 1 || prog.graph.inputs.size < 1 || prog.graph.inputs.size > 3 then none
  else match prog.graph.outputs.toList with
    | [outId] =>
      match extractDagInputs prog.graph.inputs.toList with
      | none => none
      | some inps =>
        let env0 := dagInputShapeEnv inps
        match extractDagNodes env0 prog.graph.nodes.toList with
        | none => none
        | some (dNodes, envFinal) =>
          if (lookupShape env0 outId).isSome then none
          else match lookupShape envFinal outId with
            | none => none
            | some outDims =>
              some {
                inputs := inps.toArray
                nodes := dNodes.toArray
                outId := outId
                outDims := outDims
              }
    | _ => none

/-- Decidable predicate asserting `prog` is a modelled multi-task PE + NE Act DAG `AneProgram`. -/
def DagAneProgram (prog : AneProgram) : Prop :=
  (extractDagAne? prog).isSome = true

instance (prog : AneProgram) : Decidable (DagAneProgram prog) :=
  inferInstanceAs (Decidable ((extractDagAne? prog).isSome = true))

/-- Extract the `DagAneDesc` witnessed by `h : DagAneProgram prog`. -/
def dagAneDesc (prog : AneProgram) (h : DagAneProgram prog) : DagAneDesc :=
  (extractDagAne? prog).get h

-- ============================================================================
-- Pure Mathematical DAG Evaluator (Independent of HWX, L2, BAR 3, and PwlLut)
-- ============================================================================

/-- Dependent tuple of input tensors indexed by graph-input position. -/
def DagAneDesc.Inputs (desc : DagAneDesc) : Type :=
  (i : Fin desc.inputs.size) → Tensor UInt16 desc.inputs[i].dims

/-- Encode DAG input tensors into HWX input surfaces in graph-input order. -/
def DagAneDesc.inputSurfaces (desc : DagAneDesc) (xs : desc.Inputs) :
    Array (Machine.Surface UInt16) :=
  Array.ofFn fun i : Fin desc.inputs.size => surfaceOf desc.inputs[i].dims (xs i)

/-- Value environment mapping `ValueId`s to shaped fp16 tensors during pure DAG evaluation. -/
abbrev DagVal := Sigma (Tensor UInt16)
abbrev DagEnv := List (ValueId × DagVal)

/-- Look up the shaped fp16 tensor bound to `v` in `env`. -/
def lookupDagVal (env : DagEnv) (v : ValueId) : Option DagVal :=
  match env with
  | [] => none
  | (k, val) :: rest => if k == v then some val else lookupDagVal rest v

/-- Initialize the pure DAG value environment from graph inputs. -/
def initDagEnv (desc : DagAneDesc) (xs : desc.Inputs) : DagEnv :=
  List.ofFn fun i : Fin desc.inputs.size =>
    (desc.inputs[i].id, ⟨desc.inputs[i].dims, xs i⟩)

/-- Pure mathematical scalar semantics of a unary `DagNodeOp` on an fp16 bit pattern. -/
def evalDagUnaryOp : DagNodeOp → UInt16 → UInt16
  | .peAbs, u => peF16Unary .abs u
  | .peSquare, u => peF16Unary .square u
  | .peChain inScale bias scale, u =>
    peF16Chain
      (inScale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
      (bias.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
      (scale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
      u
  | .neAct op, u => op.eval u

/-- Evaluate one `DagAneNode` in the pure mathematical value environment. -/
def evalDagNode (env : DagEnv) : DagAneNode → Option DagEnv
  | .unary inId outId dims op =>
    match lookupDagVal env inId with
    | some ⟨d, t⟩ =>
      if h : d = dims then
        let t' : Tensor UInt16 dims := h ▸ t
        some ((outId, ⟨dims, fun ch r col => evalDagUnaryOp op (t' ch r col)⟩) :: env)
      else none
    | none => none
  | .binary xId zId outId xDims zDims outDims op rev =>
    match lookupDagVal env xId, lookupDagVal env zId with
    | some ⟨dx, tx⟩, some ⟨dz, tz⟩ =>
      if h : dx = xDims ∧ dz = zDims ∧ outDims = bcastDims xDims zDims then
        if hb : BcastValid xDims outDims ∧ BcastValid zDims outDims then
          let tx' : Tensor UInt16 xDims := h.1 ▸ tx
          let tz' : Tensor UInt16 zDims := h.2.1 ▸ tz
          let outT : Tensor UInt16 outDims := fun ch r col =>
            let a := tx'.bget hb.1 ch r col
            let b := tz'.bget hb.2 ch r col
            if rev then peF16Binary (peBinOpToMachine op) b a
            else peF16Binary (peBinOpToMachine op) a b
          some ((outId, ⟨outDims, outT⟩) :: env)
        else none
      else none
    | _, _ => none

/-- Evaluate a list of `DagAneNode`s sequentially in `env`. -/
def evalDagNodes (env : DagEnv) : List DagAneNode → Option DagEnv
  | [] => some env
  | nd :: rest =>
    match evalDagNode env nd with
    | none => none
    | some env' => evalDagNodes env' rest

/-- Pure mathematical evaluation of a `DagAneDesc`, returning the output tensor if well-formed. -/
def DagAneDesc.evalTensor (desc : DagAneDesc) (xs : desc.Inputs) :
    Option (Tensor UInt16 desc.outDims) :=
  match evalDagNodes (initDagEnv desc xs) desc.nodes.toList with
  | none => none
  | some envFinal =>
    match lookupDagVal envFinal desc.outId with
    | some ⟨d, t⟩ => if h : d = desc.outDims then some (h ▸ t) else none
    | none => none

-- ============================================================================
-- Validity & Totality Proofs (Zero Float Reasoning)
-- ============================================================================

private theorem parseDims4D_pos_dag {sh : Array Nat} {d : TensorDims}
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

private theorem floatToFiniteNormF16_valid_dag {v : Float} {label : String} {h : UInt16}
    (heq : floatToFiniteNormF16? v label = some h) : isFiniteNormF16 h = true := by
  unfold floatToFiniteNormF16? at heq
  split at heq
  · split at heq
    · rename_i hf; cases heq; exact hf
    · cases heq
  · cases heq

private theorem extractNeActOp_valid_dag {spec : NeActSpec} {op : NeActOpDesc}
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
          · rename_i hord; cases h
            exact ⟨floatToFiniteNormF16_valid_dag hlo, floatToFiniteNormF16_valid_dag hhi,
              of_decide_eq_true hord⟩
          · cases h
        · cases h
    | threshold a =>
      simp only [extractNeActOp?] at h
      cases hf : floatToFiniteNormF16? a "threshold.a" with
      | none => simp [hf] at h
      | some aH => simp [hf] at h; subst h; exact floatToFiniteNormF16_valid_dag hf
    | thresholdedRelu a =>
      simp only [extractNeActOp?] at h
      cases hf : floatToFiniteNormF16? a "thresholded_relu.a" with
      | none => simp [hf] at h
      | some aH => simp [hf] at h; subst h; exact floatToFiniteNormF16_valid_dag hf
    | clampMax v =>
      simp only [extractNeActOp?] at h
      cases hf : floatToFiniteNormF16? v "clamp_max.v" with
      | none => simp [hf] at h
      | some vH => simp [hf] at h; subst h; exact floatToFiniteNormF16_valid_dag hf
    | clampMin v =>
      simp only [extractNeActOp?] at h
      cases hf : floatToFiniteNormF16? v "clamp_min.v" with
      | none => simp [hf] at h
      | some vH => simp [hf] at h; subst h; exact floatToFiniteNormF16_valid_dag hf
    | leakyRelu _ | hardSigmoid _ _ | elu _ | tanh | scaledTanh _ _ | erf | sigmoid | gelu
    | silu | exp2 | exp | sqrt | rsqrt _ | inverse | log2 =>
      cases h

private theorem extractDagInputs_props :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput},
      extractDagInputs raw = some inps →
      inps.length = raw.length ∧
      (inps.map (·.id)).Nodup ∧
      (∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
  | [], _, h => by cases h; exact ⟨rfl, List.nodup_nil, by intro _ hmem; cases hmem⟩
  | (id, nm, ty) :: rest, inps, h => by
    unfold extractDagInputs at h
    split at h
    · cases h
    · cases hd : parseDims4D? ty.shape with
      | none => simp [hd] at h
      | some d =>
        cases hr : extractDagInputs rest with
        | none => simp [hd, hr] at h
        | some inps' =>
          simp only [hd, hr] at h
          split at h
          · cases h
          · rename_i hnot
            cases h
            have ⟨hlen, hnd, hpos⟩ := extractDagInputs_props hr
            have hnotMem : id ∉ inps'.map (·.id) := by
              intro hmem
              rw [List.mem_map] at hmem
              rcases hmem with ⟨inp, hinp, hid⟩
              apply hnot
              rw [List.any_eq_true]
              exact ⟨inp, hinp, beq_iff_eq.mpr hid⟩
            refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hnotMem, hnd⟩, ?_⟩
            intro inp hmem
            rcases List.mem_cons.mp hmem with rfl | hmem'
            · exact parseDims4D_pos_dag hd
            · exact hpos inp hmem'

private theorem lookupShape_pos_of_all {env : List (ValueId × TensorDims)}
    (hall : ∀ p ∈ env, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
    {v : ValueId} {d : TensorDims} (hl : lookupShape env v = some d) :
    0 < d.c ∧ 0 < d.h ∧ 0 < d.w := by
  induction env with
  | nil => cases hl
  | cons p rest ih =>
    unfold lookupShape at hl
    split at hl
    · cases hl; exact hall p (List.mem_cons_self ..)
    · exact ih (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hl

private theorem dagInputShapeEnv_pos {inps : List DagAneInput}
    (h : ∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) :
    ∀ p ∈ dagInputShapeEnv inps, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
  induction inps with
  | nil => intro _ hm; cases hm
  | cons inp rest ih =>
    intro p hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h inp (List.mem_cons_self ..)
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) p hm'

theorem tensorDims_eq_of_beq {a b : TensorDims} (h : (a == b) = true) : a = b := by
  cases a; cases b
  simp only [BEq.beq, instBEqTensorDims.beq, Bool.and_eq_true] at h
  rcases h with ⟨hc, hh, hw⟩
  rw [Nat.eq_of_beq_eq_true hc, Nat.eq_of_beq_eq_true hh, Nat.eq_of_beq_eq_true hw]

private theorem tensorDims_eq_of_not_bne {a b : TensorDims} (h : ¬((a != b) = true)) : a = b := by
  apply tensorDims_eq_of_beq
  cases hb : (a == b)
  · exfalso; apply h; simp [bne, hb]
  · rfl

private theorem extractDagNode_valid {env : List (ValueId × TensorDims)} {nd : IRNode AneOp}
    {dNode : DagAneNode} {env' : List (ValueId × TensorDims)}
    (hall : ∀ p ∈ env, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
    (h : extractDagNode env nd = some (dNode, env')) :
    dNode.Valid env ∧ env' = (dNode.outId, dNode.outDims) :: env ∧
    (∀ p ∈ env', 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) := by
  unfold extractDagNode at h
  split at h
  · rename_i outId outTy _
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hfresh
        have hfreshNone : lookupShape env outId = none := by
          cases hl : lookupShape env outId with
          | none => rfl
          | some _ => simp [hl] at hfresh
        split at h
        · cases h
        · rename_i outDims hout
          have houtPos := parseDims4D_pos_dag hout
          split at h
          · -- pe unary
            rename_i op _ _
            split at h
            · rename_i inId _
              split at h
              · rename_i inDims hin
                split at h
                · cases h
                · rename_i hdeq
                  have hdeq' : inDims = outDims := tensorDims_eq_of_not_bne hdeq
                  subst hdeq'
                  split at h
                  · cases h
                    refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin, trivial⟩, rfl, ?_⟩
                    intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact houtPos
                    · exact hall p hm'
                  · cases h
                    refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin, trivial⟩, rfl, ?_⟩
                    intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact houtPos
                    · exact hall p hm'
                  · rename_i inScale bias scale
                    split at h
                    · rename_i hany
                      cases h
                      refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin, hany⟩, rfl, ?_⟩
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact houtPos
                      · exact hall p hm'
                    · cases h
                  · cases h
              · cases h
            · cases h
          · -- pe binary
            rename_i op rev _ _
            split at h
            · rename_i xId zId _
              split at h
              · rename_i xDims zDims hx hz
                split at h
                · rename_i hbc
                  cases h
                  have hxp := lookupShape_pos_of_all hall hx
                  have hzp := lookupShape_pos_of_all hall hz
                  unfold bcastCompatible at hbc
                  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbc
                  rcases hbc with ⟨⟨⟨⟨⟨⟨⟨⟨hoc, hoh⟩, how⟩, hxc⟩, hxh⟩, hxw⟩, hzc⟩, hzh⟩, hzw⟩
                  have houtEq : outDims = bcastDims xDims zDims := by
                    cases outDims; simp [bcastDims] at hoc hoh how ⊢; exact ⟨hoc, hoh, how⟩
                  refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hx, hz, houtEq,
                    ⟨hxp.1, hxp.2.1, hxp.2.2, hxc, hxh, hxw⟩,
                    ⟨hzp.1, hzp.2.1, hzp.2.2, hzc, hzh, hzw⟩⟩, rfl, ?_⟩
                  intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                  · exact houtPos
                  · exact hall p hm'
                · cases h
              · cases h
            · cases h
          · -- neAct
            rename_i spec _ _ _
            split at h
            · rename_i inId _
              split at h
              · rename_i inDims hin
                split at h
                · cases h
                · rename_i hdeq
                  have hdeq' : inDims = outDims := tensorDims_eq_of_not_bne hdeq
                  subst hdeq'
                  split at h
                  · rename_i actOp hact
                    cases h
                    refine ⟨⟨houtPos.1, houtPos.2.1, houtPos.2.2, hfreshNone, hin,
                      extractNeActOp_valid_dag hact⟩, rfl, ?_⟩
                    intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                    · exact houtPos
                    · exact hall p hm'
                  · cases h
              · cases h
            · cases h
          · cases h
  · cases h

private theorem extractDagNodes_valid :
    ∀ {env : List (ValueId × TensorDims)} {raw : List (IRNode AneOp)}
      {dNodes : List DagAneNode} {envFinal : List (ValueId × TensorDims)},
      (∀ p ∈ env, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) →
      extractDagNodes env raw = some (dNodes, envFinal) →
      dNodes.length = raw.length ∧ DagNodesValid env dNodes envFinal
  | env, [], dNodes, envFinal, _, h => by
    cases h; exact ⟨rfl, rfl⟩
  | env, nd :: rest, dNodes, envFinal, hall, h => by
    unfold extractDagNodes at h
    cases h1 : extractDagNode env nd with
    | none => simp [h1] at h
    | some pair1 =>
      rcases pair1 with ⟨dNode, env'⟩
      simp only [h1] at h
      cases h2 : extractDagNodes env' rest with
      | none => simp [h2] at h
      | some pair2 =>
        rcases pair2 with ⟨dRest, envF⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        have ⟨hndV, henv', hall'⟩ := extractDagNode_valid hall h1
        subst henv'
        have ⟨hlen, hrestV⟩ := extractDagNodes_valid hall' h2
        exact ⟨by simp [hlen], hndV, hrestV⟩

/-- Every `DagAneDesc` produced by `extractDagAne?` satisfies `DagAneDesc.Valid`. -/
theorem extractDagAne_valid {prog : AneProgram} {desc : DagAneDesc}
    (h : extractDagAne? prog = some desc) : desc.Valid := by
  unfold extractDagAne? at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hsz
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hsz
      rcases hsz with ⟨⟨hNodesGe, hInsGe⟩, hInsLe⟩
      split at h
      · rename_i outId _
        cases hi : extractDagInputs prog.graph.inputs.toList with
        | none => simp [hi] at h
        | some inps =>
          simp only [hi] at h
          cases hn : extractDagNodes (dagInputShapeEnv inps) prog.graph.nodes.toList with
          | none => simp [hn] at h
          | some pair =>
            rcases pair with ⟨dNodes, envFinal⟩
            simp only [hn] at h
            split at h
            · cases h
            · rename_i hnotIn0
              have hnotIn0' : lookupShape (dagInputShapeEnv inps) outId = none := by
                cases hl : lookupShape (dagInputShapeEnv inps) outId with
                | none => rfl
                | some _ => simp [hl] at hnotIn0
              cases ho : lookupShape envFinal outId with
              | none => simp [ho] at h
              | some outDims =>
                simp only [ho, Option.some.injEq] at h
                subst h
                have ⟨hInLen, hInNd, hInPos⟩ := extractDagInputs_props hi
                have ⟨hNdLen, hNdV⟩ := extractDagNodes_valid (dagInputShapeEnv_pos hInPos) hn
                have hInSz : inps.toArray.size = prog.graph.inputs.size := by
                  simpa [Array.length_toList] using hInLen
                have hNdSz : dNodes.toArray.size = prog.graph.nodes.size := by
                  simpa [Array.length_toList] using hNdLen
                refine ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
                  by simpa using hInNd, by simpa using hInPos,
                  envFinal, by simpa using hNdV, by simpa using hnotIn0', ho⟩
      · cases h

theorem dagAneDesc_valid (prog : AneProgram) (h : DagAneProgram prog) :
    (dagAneDesc prog h).Valid :=
  extractDagAne_valid (Option.some_get h).symm

/-- Agreement between the static shape environment and the dynamic value environment. -/
def EnvShapesMatch (sEnv : List (ValueId × TensorDims)) (vEnv : DagEnv) : Prop :=
  ∀ v d, lookupShape sEnv v = some d → ∃ t : Tensor UInt16 d, lookupDagVal vEnv v = some ⟨d, t⟩

private theorem lookupDagVal_ofFn {n : Nat} (f : Fin n → DagAneInput)
    (g : (i : Fin n) → Tensor UInt16 (f i).dims) (v : ValueId) (d : TensorDims) :
    lookupShape (dagInputShapeEnv (List.ofFn f)) v = some d →
    ∃ t : Tensor UInt16 d,
      lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) v =
        some ⟨d, t⟩ := by
  induction n with
  | zero => intro hl; simp [List.ofFn, dagInputShapeEnv, lookupShape] at hl
  | succ k ih =>
    intro hl
    rw [List.ofFn_succ, dagInputShapeEnv, lookupShape] at hl
    rw [List.ofFn_succ, lookupDagVal]
    by_cases hEq : (f 0).id == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
      subst hl; exact ⟨g 0, rfl⟩
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
      exact ih (fun i => f i.succ) (fun i => g i.succ) hl

private theorem array_toList_eq_ofFn {α : Type} (a : Array α) :
    a.toList = List.ofFn (fun i : Fin a.size => a[i]) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp

theorem initDagEnv_shapesMatch (desc : DagAneDesc) (xs : desc.Inputs) :
    EnvShapesMatch (dagInputShapeEnv desc.inputs.toList) (initDagEnv desc xs) := by
  intro v d hl
  rw [array_toList_eq_ofFn desc.inputs] at hl
  exact lookupDagVal_ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) xs v d hl

theorem evalDagNode_valid {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv} {nd : DagAneNode}
    (hm : EnvShapesMatch sEnv vEnv) (hv : nd.Valid sEnv) :
    ∃ vEnv', evalDagNode vEnv nd = some vEnv' ∧
      EnvShapesMatch ((nd.outId, nd.outDims) :: sEnv) vEnv' := by
  cases nd with
  | unary inId outId dims op =>
    rcases hv with ⟨_, _, _, _, hin, _⟩
    obtain ⟨t, ht⟩ := hm inId dims hin
    refine ⟨(outId, ⟨dims, fun ch r col => evalDagUnaryOp op (t ch r col)⟩) :: vEnv, ?_, ?_⟩
    · simp [evalDagNode, ht]
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl
        exact ⟨fun ch r col => evalDagUnaryOp op (t ch r col), rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl
  | binary xId zId outId xDims zDims outDims op rev =>
    rcases hv with ⟨_, _, _, _, hx, hz, houtEq, hbx, hbz⟩
    obtain ⟨tx, htx⟩ := hm xId xDims hx
    obtain ⟨tz, htz⟩ := hm zId zDims hz
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let a := tx.bget hbx ch r col
      let b := tz.bget hbz ch r col
      if rev then peF16Binary (peBinOpToMachine op) b a
      else peF16Binary (peBinOpToMachine op) a b
    have hcond : xDims = xDims ∧ zDims = zDims ∧ outDims = bcastDims xDims zDims := ⟨rfl, rfl, houtEq⟩
    have hb : BcastValid xDims outDims ∧ BcastValid zDims outDims := ⟨hbx, hbz⟩
    refine ⟨(outId, ⟨outDims, outT⟩) :: vEnv, ?_, ?_⟩
    · dsimp only [evalDagNode]
      rw [htx, htz]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond), dite_eq_left_of_eq_true (eq_true hb)]
    · intro v d hl
      dsimp only [DagAneNode.outId, DagAneNode.outDims] at hl
      unfold lookupShape at hl
      unfold lookupDagVal
      by_cases hEq : outId == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl
        exact ⟨outT, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact hm v d hl

theorem evalDagNodes_valid :
    ∀ {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv} {nodes : List DagAneNode},
      EnvShapesMatch sEnv vEnv →
      DagNodesValid sEnv nodes sEnvOut →
      ∃ vEnvOut, evalDagNodes vEnv nodes = some vEnvOut ∧ EnvShapesMatch sEnvOut vEnvOut
  | sEnv, sEnvOut, vEnv, [], hm, hv => by
    subst hv; exact ⟨vEnv, rfl, hm⟩
  | sEnv, sEnvOut, vEnv, nd :: rest, hm, ⟨hnd, hrest⟩ => by
    obtain ⟨vEnv', hev, hm'⟩ := evalDagNode_valid hm hnd
    obtain ⟨vEnvOut, hrestEv, hmOut⟩ := evalDagNodes_valid hm' hrest
    exact ⟨vEnvOut, by simp [evalDagNodes, hev, hrestEv], hmOut⟩

/-- Pure DAG evaluation succeeds for every well-formed `DagAneDesc`. -/
theorem DagAneDesc.evalTensor_isSome (desc : DagAneDesc) (hv : desc.Valid) (xs : desc.Inputs) :
    (desc.evalTensor xs).isSome = true := by
  rcases hv with ⟨_, _, _, _, _, envFinal, hNodesV, _, hOut⟩
  obtain ⟨vEnvOut, hEv, hmOut⟩ := evalDagNodes_valid (initDagEnv_shapesMatch desc xs) hNodesV
  obtain ⟨t, ht⟩ := hmOut desc.outId desc.outDims hOut
  simp [DagAneDesc.evalTensor, hEv, ht]

/-- Pure mathematical fp16 tensor output of a validated `DagAneDesc`. -/
def DagAneDesc.eval (desc : DagAneDesc) (hv : desc.Valid) (xs : desc.Inputs) :
    Tensor UInt16 desc.outDims :=
  (desc.evalTensor xs).get (desc.evalTensor_isSome hv xs)

/-- Output 3D `(C, H, W)` dimensions of a `DagAneProgram`. -/
def dagAneOutDims (prog : AneProgram) (h : DagAneProgram prog) : TensorDims :=
  (dagAneDesc prog h).outDims

/-- Input tensors (in graph-input order) for a `DagAneProgram`. -/
def DagAneInputs (prog : AneProgram) (h : DagAneProgram prog) : Type :=
  (dagAneDesc prog h).Inputs

/-- Input surfaces (in HWX input-surface order) for a `DagAneProgram`. -/
def dagAneInputSurfaces (prog : AneProgram) (h : DagAneProgram prog)
    (xs : DagAneInputs prog h) : Array (Machine.Surface UInt16) :=
  (dagAneDesc prog h).inputSurfaces xs

/-- Exact pure mathematical fp16 semantics of a `DagAneProgram` at coordinate `(ch, r, col)`. -/
def dagAneSem (prog : AneProgram) (h : DagAneProgram prog)
    (xs : DagAneInputs prog h)
    (ch : Fin (dagAneOutDims prog h).c) (r : Fin (dagAneOutDims prog h).h)
    (col : Fin (dagAneOutDims prog h).w) : UInt16 :=
  (dagAneDesc prog h).eval (dagAneDesc_valid prog h) xs ch r col

end Vane.Spec