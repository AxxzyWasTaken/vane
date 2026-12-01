import Vane.Ane.Types
import Vane.Spec.DagAneDesc
import Vane.Spec.CoreFp16Sem

/-!
# Option A Translation Validator for `CoreOp` → `AneProgram` Lowering

Pure, total translation validator `validateCoreToAne` invoked at the return site of
`Vane.Backend.LayoutSelect.lowerCoreToAne`.

- For out-of-scope CoreIR graphs (`extractCoreDag? g = none`), returns `.ok ()` (passthrough).
- For every in-scope `CoreDagGraph g` (`extractCoreDag? g = some cdesc`), verifies that:
  1. `extractDagAne? ane = some adesc` (guaranteeing `DagAneProgram ane`),
  2. `adesc.inputs` matches `cdesc.inputs` in count and 3D dimensions,
  3. every node in `adesc.nodes` matches a node in `cdesc.nodes` with identical hardware op
     semantics (`DagNodeOp` / `PeBinOp` with `rev = false`), mapped input `ValueId`s, and
     matching output dimensions,
  4. `adesc.outId` maps to `cdesc.outId` and `adesc.outDims == cdesc.outDims`.
-/

namespace Vane.Backend.ValidateCoreToAne

open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Spec

/-- Look up the CoreIR `ValueId` mapped to an `AneProgram` `ValueId`. -/
def lookupVid (m : List (ValueId × ValueId)) (v : ValueId) : Option ValueId :=
  match m with
  | [] => none
  | (k, val) :: rest => if k == v then some val else lookupVid rest v

/-- Match `AneProgram` inputs against CoreIR inputs in order, verifying equal count and 3D dims. -/
def matchInputs : List DagAneInput → List DagAneInput → Except String (List (ValueId × ValueId))
  | [], [] => .ok []
  | a :: as, c :: cs =>
    if a.dims != c.dims then
      .error s!"validateCoreToAne: input dims mismatch (ane={repr a.dims}, core={repr c.dims})"
    else
      matchInputs as cs >>= fun rest => .ok ((a.id, c.id) :: rest)
  | _, _ => .error "validateCoreToAne: input count mismatch between CoreIR and AneProgram"

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` unary node under mapped input `cIn`. -/
def matchesCoreUnary (cIn : ValueId) (aDims : TensorDims) (aOp : DagNodeOp) : DagAneNode → Bool
  | .unary cIn' _ cDims cOp => cIn' == cIn && cDims == aDims && cOp == aOp
  | .binary .. => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` binary node (`rev = false`). -/
def matchesCoreBinary (cX cZ : ValueId) (aXDims aZDims aOutDims : TensorDims) (aOp : PeBinOp) :
    DagAneNode → Bool
  | .binary cX' cZ' _ cXDims cZDims cOutDims cOp cRev =>
    !cRev && cX' == cX && cZ' == cZ &&
    cXDims == aXDims && cZDims == aZDims && cOutDims == aOutDims &&
    cOp == aOp
  | .unary .. => false

/-- Find a matching CoreIR node for one lowered `DagAneNode` and return its CoreIR output `ValueId`. -/
def findMatchingCoreNode (cnodes : List DagAneNode) (an : DagAneNode)
    (m : List (ValueId × ValueId)) : Except String ValueId :=
  match an with
  | .unary aIn _ aDims aOp =>
    match lookupVid m aIn with
    | none => .error s!"validateCoreToAne: unmapped unary input %{aIn}"
    | some cIn =>
      match cnodes.find? (matchesCoreUnary cIn aDims aOp) with
      | some cn => .ok cn.outId
      | none =>
        .error s!"validateCoreToAne: no matching CoreIR unary node for op={repr aOp} dims={repr aDims} input=%{cIn}"
  | .binary aX aZ _ aXDims aZDims aOutDims aOp rev =>
    if rev then
      .error s!"validateCoreToAne: unexpected rev=true on binary op={repr aOp}"
    else match lookupVid m aX, lookupVid m aZ with
    | some cX, some cZ =>
      match cnodes.find? (matchesCoreBinary cX cZ aXDims aZDims aOutDims aOp) with
      | some cn => .ok cn.outId
      | none =>
        .error s!"validateCoreToAne: no matching CoreIR binary node for op={repr aOp} dims={repr aOutDims} inputs=(%{cX}, %{cZ})"
    | _, _ => .error s!"validateCoreToAne: unmapped binary inputs (%{aX}, %{aZ})"

/-- Validate every lowered `DagAneNode` in topological order, extending the `aneToCore` ID map. -/
def validateDagNodes (cnodes : List DagAneNode) (m : List (ValueId × ValueId)) :
    List DagAneNode → Except String (List (ValueId × ValueId))
  | [] => .ok m
  | an :: rest =>
    findMatchingCoreNode cnodes an m >>= fun cOutId =>
    validateDagNodes cnodes ((an.outId, cOutId) :: m) rest

/-- Option A translation validator checking `lowerCoreToAne g opts = .ok ane` against `g`.
    Passes through (`.ok ()`) whenever `extractCoreDag? g = none`. -/
def validateCoreToAne (g : SSAGraph CoreOp) (ane : AneProgram) : Except String Unit :=
  match extractCoreDag? g with
  | none => .ok ()
  | some cdesc =>
    match extractDagAne? ane with
    | none => .error "validateCoreToAne: lowered AneProgram is not a modelled fp16 PE/NE-Act DAG"
    | some adesc =>
      matchInputs adesc.inputs.toList cdesc.inputs.toList >>= fun m0 =>
      validateDagNodes cdesc.nodes.toList m0 adesc.nodes.toList >>= fun mFinal =>
      if lookupVid mFinal adesc.outId != some cdesc.outId then
        .error s!"validateCoreToAne: output ValueId mismatch (ane=%{adesc.outId}, expected core=%{cdesc.outId})"
      else if adesc.outDims != cdesc.outDims then
        .error s!"validateCoreToAne: output dims mismatch (ane={repr adesc.outDims}, core={repr cdesc.outDims})"
      else
        .ok ()

end Vane.Backend.ValidateCoreToAne
