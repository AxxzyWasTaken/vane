import Vane.Ane.Types
import Vane.Spec.DagAneDesc
import Vane.Spec.CoreFp16Sem

/-!
# Option A Translation Validator for `CoreOp` → `AneProgram` Lowering

Pure, total translation validator `validateCoreToAne` invoked at the return site of
`Vane.Backend.LayoutSelect.lowerCoreToAne`.

- For out-of-scope CoreIR graphs (`extractCoreDag? g = none`), returns `.ok ()` (passthrough).
- For every in-scope `CoreDagGraph g` (`extractCoreDag? g = some cdesc`), maintains a
  value-equivalence relation `rel : List (ValueId × ValueId)` between `AneProgram` `ValueId`s
  and CoreIR `ValueId`s (recording every matching CoreIR node so live duplicate nodes and
  distinct CoreOps with identical lowering both validate cleanly), verifying that:
  1. `extractDagAne? ane = some adesc` (guaranteeing `DagAneProgram ane`),
  2. `adesc.inputs` matches `cdesc.inputs` in count and 3D dimensions,
  3. every node in `adesc.nodes` matches at least one node in `cdesc.nodes` with identical
     hardware op semantics (`DagNodeOp` / `PeBinOp` with `rev = false`), related input
     `ValueId`s, and matching output dimensions,
  4. `(adesc.outId, cdesc.outId)` is in `relFinal` and `adesc.outDims == cdesc.outDims`.
-/

namespace Vane.Backend.ValidateCoreToAne

open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Spec

/-- Check whether `AneProgram` value `a` is related to CoreIR value `c` in `rel`. -/
def isRelated (rel : List (ValueId × ValueId)) (a c : ValueId) : Bool :=
  rel.any (fun p => p.1 == a && p.2 == c)

/-- Match `AneProgram` inputs against CoreIR inputs in order, verifying equal count and 3D dims. -/
def matchInputs : List DagAneInput → List DagAneInput → Except String (List (ValueId × ValueId))
  | [], [] => .ok []
  | a :: as, c :: cs =>
    if a.dims != c.dims then
      .error s!"validateCoreToAne: input dims mismatch (ane={repr a.dims}, core={repr c.dims})"
    else
      matchInputs as cs >>= fun rest => .ok ((a.id, c.id) :: rest)
  | _, _ => .error "validateCoreToAne: input count mismatch between CoreIR and AneProgram"

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` unary node under relation `rel`. -/
def matchesCoreUnary (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aDims : TensorDims) (aOp : DagNodeOp) : DagAneNode → Bool
  | .unary cIn' _ cDims cOp => isRelated rel aIn cIn' && cDims == aDims && cOp == aOp
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` binary node (`rev = false`) under `rel`. -/
def matchesCoreBinary (rel : List (ValueId × ValueId)) (aX aZ : ValueId)
    (aXDims aZDims aOutDims : TensorDims) (aOp : PeBinOp) : DagAneNode → Bool
  | .binary cX' cZ' _ cXDims cZDims cOutDims cOp cRev =>
    !cRev && isRelated rel aX cX' && isRelated rel aZ cZ' &&
    cXDims == aXDims && cZDims == aZDims && cOutDims == aOutDims &&
    cOp == aOp
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` NE conv node under `rel`. -/
def matchesCoreNeConv (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aInDims aOutDims : TensorDims) (aKh aKw aSy aSx aPt aPl : Nat) (aIsDw : Bool)
    (aWeights : Array UInt16) (aBias? : Option (Array UInt16)) (aAct : ConvActDesc) :
    DagAneNode → Bool
  | .neConv cIn' _ cInDims cOutDims cKh cKw cSy cSx cPt cPl cIsDw cWeights cBias? cAct =>
    isRelated rel aIn cIn' &&
    cInDims == aInDims && cOutDims == aOutDims &&
    cKh == aKh && cKw == aKw && cSy == aSy && cSx == aSx &&
    cPt == aPt && cPl == aPl && cIsDw == aIsDw &&
    cWeights == aWeights && cBias? == aBias? && cAct == aAct
  | _ => false

/-- Find every matching CoreIR node for one lowered `DagAneNode` and return all matching CoreIR
    output `ValueId`s (failing if no match exists or if a binary node has `rev = true`). -/
def findMatchingCoreNodes (cnodes : List DagAneNode) (an : DagAneNode)
    (rel : List (ValueId × ValueId)) : Except String (List ValueId) :=
  match an with
  | .unary aIn _ aDims aOp =>
    let cOutIds := (cnodes.filter (matchesCoreUnary rel aIn aDims aOp)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR unary node for op={repr aOp} dims={repr aDims} aneInput=%{aIn}"
    else
      .ok cOutIds
  | .binary aX aZ _ aXDims aZDims aOutDims aOp rev =>
    if rev then
      .error s!"validateCoreToAne: unexpected rev=true on binary op={repr aOp}"
    else
      let cOutIds :=
        (cnodes.filter (matchesCoreBinary rel aX aZ aXDims aZDims aOutDims aOp)).map DagAneNode.outId
      if cOutIds.isEmpty then
        .error s!"validateCoreToAne: no matching CoreIR binary node for op={repr aOp} dims={repr aOutDims} aneInputs=(%{aX}, %{aZ})"
      else
        .ok cOutIds
  | .neConv aIn _ aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw aWeights aBias? aAct =>
    let cOutIds :=
      (cnodes.filter (matchesCoreNeConv rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw
        aWeights aBias? aAct)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR neConv node ({aKh}x{aKw}, s={aSy}x{aSx}, p={aPt},{aPl}, dw={aIsDw}) dims={repr aOutDims} aneInput=%{aIn}"
    else
      .ok cOutIds

/-- Validate every lowered `DagAneNode` in topological order, extending the equivalence relation
    with `(an.outId, cOut)` for every matching CoreIR node `cn`. -/
def validateDagNodes (cnodes : List DagAneNode) (rel : List (ValueId × ValueId)) :
    List DagAneNode → Except String (List (ValueId × ValueId))
  | [] => .ok rel
  | an :: rest =>
    findMatchingCoreNodes cnodes an rel >>= fun cOutIds =>
    let newPairs := cOutIds.map fun cOut => (an.outId, cOut)
    validateDagNodes cnodes (newPairs ++ rel) rest

/-- Option A translation validator checking `lowerCoreToAne g opts = .ok ane` against `g`.
    Passes through (`.ok ()`) whenever `extractCoreDag? g = none`. -/
def validateCoreToAne (g : SSAGraph CoreOp) (ane : AneProgram) : Except String Unit :=
  match extractCoreDag? g with
  | none => .ok ()
  | some cdesc =>
    match extractDagAne? ane with
    | none => .error "validateCoreToAne: lowered AneProgram is not a modelled fp16 PE/NE-Act DAG"
    | some adesc =>
      matchInputs adesc.inputs.toList cdesc.inputs.toList >>= fun rel0 =>
      validateDagNodes cdesc.nodes.toList rel0 adesc.nodes.toList >>= fun relFinal =>
      if !isRelated relFinal adesc.outId cdesc.outId then
        let mapped := (relFinal.filter (fun p => p.1 == adesc.outId)).map Prod.snd
        .error s!"validateCoreToAne: output ValueId mismatch (ane=%{adesc.outId} mapped to core={mapped}, expected core=%{cdesc.outId})"
      else if adesc.outDims != cdesc.outDims then
        .error s!"validateCoreToAne: output dims mismatch (ane={repr adesc.outDims}, core={repr cdesc.outDims})"
      else
        .ok ()

end Vane.Backend.ValidateCoreToAne
