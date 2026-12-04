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

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` PE pool node under `rel`. -/
def matchesCorePePool (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aInDims aOutDims : TensorDims) (aKh aKw aSy aSx aPt aPl : Nat) (aKind : Machine.PePoolKind) :
    DagAneNode → Bool
  | .pePool cIn' _ cInDims cOutDims cKh cKw cSy cSx cPt cPl cKind =>
    isRelated rel aIn cIn' &&
    cInDims == aInDims && cOutDims == aOutDims &&
    cKh == aKh && cKw == aKw && cSy == aSy && cSx == aSx &&
    cPt == aPt && cPl == aPl && cKind == aKind
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` NE pool node under `rel`. -/
def matchesCoreNePool (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aInDims aOutDims : TensorDims) (aKh aKw aSy aSx aPt aPl : Nat) (aKind : Machine.NePoolKind) :
    DagAneNode → Bool
  | .nePool cIn' _ cInDims cOutDims cKh cKw cSy cSx cPt cPl cKind =>
    isRelated rel aIn cIn' &&
    cInDims == aInDims && cOutDims == aOutDims &&
    cKh == aKh && cKw == aKw && cSy == aSy && cSx == aSx &&
    cPt == aPt && cPl == aPl && cKind == aKind
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` C-axis slice node under `rel`. -/
def matchesCoreCSlice (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aInDims aOutDims : TensorDims) (aCStart : Nat) : DagAneNode → Bool
  | .cSlice cIn' _ cInDims cOutDims cCStart =>
    isRelated rel aIn cIn' &&
    cInDims == aInDims && cOutDims == aOutDims && cCStart == aCStart
  | _ => false

/-- Check whether two `ValueId` lists are pointwise related under `rel`. -/
def allRelated (rel : List (ValueId × ValueId)) : List ValueId → List ValueId → Bool
  | [], [] => true
  | a :: as, c :: cs => isRelated rel a c && allRelated rel as cs
  | _, _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` C-axis concat node under `rel`. -/
def matchesCoreCConcat (rel : List (ValueId × ValueId)) (aInIds : List ValueId)
    (aInDims : List TensorDims) (aOutDims : TensorDims) : DagAneNode → Bool
  | .cConcat cInIds _ cInDims cOutDims =>
    allRelated rel aInIds cInIds && cInDims == aInDims && cOutDims == aOutDims
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` PE reduce node under `rel`. -/
def matchesCorePeReduce (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aInDims aOutDims : TensorDims) (aRc aRh : Bool) (aKind : Machine.PeReduceKind) :
    DagAneNode → Bool
  | .peReduce cIn' _ cInDims cOutDims cRc cRh cKind =>
    isRelated rel aIn cIn' &&
    cInDims == aInDims && cOutDims == aOutDims &&
    cRc == aRc && cRh == aRh && cKind == aKind
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` NE channel reduce node under `rel`. -/
def matchesCoreNeChannelReduce (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aInDims aOutDims : TensorDims) (aKind : Machine.NeChannelReduceKind) :
    DagAneNode → Bool
  | .neChannelReduce cIn' _ cInDims cOutDims cKind =>
    isRelated rel aIn cIn' &&
    cInDims == aInDims && cOutDims == aOutDims && cKind == aKind
  | _ => false

/-- Propagate `rel` forward through CoreIR identity C-axis slices (`cStart = 0`, `outDims = inDims`)
    which `LayoutSelect` elides as zero-copy no-ops. -/
def closeIdentitySlices : List DagAneNode → List (ValueId × ValueId) → List (ValueId × ValueId)
  | [], rel => rel
  | .cSlice cIn cOut cInD cOutD cStart :: rest, rel =>
    let rel' :=
      if cStart == 0 && cOutD == cInD then
        let added := (rel.filter (fun p => p.2 == cIn)).map (fun p => (p.1, cOut))
        added ++ rel
      else rel
    closeIdentitySlices rest rel'
  | _ :: rest, rel => closeIdentitySlices rest rel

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
  | .pePool aIn _ aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind =>
    let cOutIds :=
      (cnodes.filter (matchesCorePePool rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind)).map
        DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR pePool node ({aKh}x{aKw}, s={aSy}x{aSx}, p={aPt},{aPl}, kind={repr aKind}) dims={repr aOutDims} aneInput=%{aIn}"
    else
      .ok cOutIds
  | .nePool aIn _ aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind =>
    let cOutIds :=
      (cnodes.filter (matchesCoreNePool rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind)).map
        DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR nePool node ({aKh}x{aKw}, s={aSy}x{aSx}, p={aPt},{aPl}, kind={repr aKind}) dims={repr aOutDims} aneInput=%{aIn}"
    else
      .ok cOutIds
  | .cSlice aIn _ aInDims aOutDims aCStart =>
    let cOutIds :=
      (cnodes.filter (matchesCoreCSlice rel aIn aInDims aOutDims aCStart)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR cSlice node (cStart={aCStart}) dims={repr aOutDims} aneInput=%{aIn}"
    else
      .ok cOutIds
  | .cConcat aInIds _ aInDims aOutDims =>
    let cOutIds :=
      (cnodes.filter (matchesCoreCConcat rel aInIds aInDims aOutDims)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR cConcat node dims={repr aOutDims} aneInputs={aInIds}"
    else
      .ok cOutIds
  | .peReduce aIn _ aInDims aOutDims aRc aRh aKind =>
    let cOutIds :=
      (cnodes.filter (matchesCorePeReduce rel aIn aInDims aOutDims aRc aRh aKind)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR peReduce node (rc={aRc}, rh={aRh}, kind={repr aKind}) dims={repr aOutDims} aneInput=%{aIn}"
    else
      .ok cOutIds
  | .neChannelReduce aIn _ aInDims aOutDims aKind =>
    let cOutIds :=
      (cnodes.filter (matchesCoreNeChannelReduce rel aIn aInDims aOutDims aKind)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR neChannelReduce node (kind={repr aKind}) dims={repr aOutDims} aneInput=%{aIn}"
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
    let rel' := closeIdentitySlices cnodes (newPairs ++ rel)
    validateDagNodes cnodes rel' rest

/-- Check that every lowered `AneProgram` output is related to the corresponding CoreIR output
    in `relFinal` with matching 3D dimensions. -/
def checkOutputsRelated (rel : List (ValueId × ValueId)) :
    Nat → List DagAneOutput → List DagAneOutput → Except String Unit
  | _, [], [] => .ok ()
  | oi, a :: as, c :: cs =>
    if !isRelated rel a.id c.id then
      let mapped := (rel.filter (fun p => p.1 == a.id)).map Prod.snd
      .error s!"validateCoreToAne: output ValueId mismatch (output[{oi}], ane=%{a.id} mapped to core={mapped}, expected core=%{c.id})"
    else if a.dims != c.dims then
      .error s!"validateCoreToAne: output dims mismatch (output[{oi}], ane={repr a.dims}, core={repr c.dims})"
    else
      checkOutputsRelated rel (oi + 1) as cs
  | _, _, _ =>
    .error "validateCoreToAne: output count mismatch between CoreIR and AneProgram"

/-- Option A translation validator checking `lowerCoreToAne g opts = .ok ane` against `g`.
    Supports single- and multi-output graphs (`outputs.size ≥ 1`) and passes through buffer
    donations cleanly. When `strict = false`, passes through (`.ok ()`) whenever
    `extractMultiCoreDag? g = none`. When `strict = true`, fails closed whenever
    `extractMultiCoreDag? g = none`. -/
def validateCoreToAne (g : SSAGraph CoreOp) (ane : AneProgram) (strict : Bool := false) :
    Except String Unit :=
  match extractMultiCoreDag? g with
  | none =>
    if strict then
      .error "validateCoreToAne (strict): CoreIR graph is outside the formally verified fp16 DAG subset"
    else
      .ok ()
  | some cdesc =>
    match extractMultiDagAne? ane with
    | none => .error "validateCoreToAne: lowered AneProgram is not a modelled fp16 PE/NE-Act/Conv/Pool/C-View DAG"
    | some adesc =>
      matchInputs adesc.inputs.toList cdesc.inputs.toList >>= fun rel0 =>
      let rel0' := closeIdentitySlices cdesc.nodes.toList rel0
      validateDagNodes cdesc.nodes.toList rel0' adesc.nodes.toList >>= fun relFinal =>
      checkOutputsRelated relFinal 0 adesc.outputs.toList cdesc.outputs.toList

end Vane.Backend.ValidateCoreToAne
