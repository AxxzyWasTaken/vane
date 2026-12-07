module

public import Vane.Backend.SyncAndEmit

public section

namespace Vane.Graph

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Tiling
open Vane.Quant
open Vane.Verify
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Matmul
open Vane.IR
open Vane.Ane
open Vane.Machine
open Vane.Backend.SyncAndEmit

-- Re-export `EdgePlacementMode` and `StripMode` (with constructors & methods) from `Vane.Ane`
-- so all existing callers using `Vane.Graph.EdgePlacementMode.*` / `StripMode.*` remain source-compatible.
export Vane.Ane (EdgePlacementMode StripMode)
namespace EdgePlacementMode
export Vane.Ane.EdgePlacementMode (auto l2 dram name parse?)
end EdgePlacementMode

namespace StripMode
export Vane.Ane.StripMode (off auto fixed parse?)
end StripMode

-- ============================================================================
-- Multi-Task DAG Graph IR (Thin Adapter over L2 AneIR -> L3 MachineIR -> L4 SyncAndEmit)
-- ============================================================================

/-- Network input surface specification in a multi-task graph. -/
structure GraphInput where
  name : String
  shape : TensorDims
  shortName : String := ""
  deriving Repr, BEq, Inhabited

/-- Supported node operations in a multi-task ANE DAG. -/
inductive NodeOp where
  | conv1x1 (cin cout : Nat) (weights : ByteArray) (bias : Option ByteArray := none) (act : ConvActivation := .none) (quant : Option QuantWeightSpec := none) (hx : Nat := 1) (vy : Nat := 1) (edgePad : Bool := false)
  | conv3x3 (mode : Conv3x3Mode) (cin cout stride : Nat) (padding : PadMode) (weights : ByteArray) (bias : Option ByteArray := none) (act : ConvActivation := .none) (quant : Option QuantWeightSpec := none) (hx : Nat := 1) (vy : Nat := 1) (edgePad : Bool := false)
  | conv (kh kw : Nat) (mode : Conv3x3Mode) (cin cout sy sx : Nat) (padding : PadMode) (weights : ByteArray) (bias : Option ByteArray := none) (act : ConvActivation := .none) (quant : Option QuantWeightSpec := none) (hx : Nat := 1) (vy : Nat := 1) (edgePad : Bool := false)
  | linear (cin cout : Nat) (weights : ByteArray) (bias : Option ByteArray := none) (act : ConvActivation := .none) (quant : Option QuantWeightSpec := none)
  | pe1 (op : PeOp)
  | pe2 (op : PeBinOp) (rev : Bool := false)
  | lut (act : NeActSpec)
  | pool (op : PoolKind) (kh kw sh sw : Nat) (pad : PoolPad) (excludePad : Bool := true)
  | reduce (op : ReduceOp) (axes : ReduceAxes) (eps : UInt16 := 0)
  | transpose (perm : Array Nat)
  | slice (beginIdx endIdx step : Array Nat)
  | concat (axis : Nat)
  | reshape (outDims : TensorDims)
  | matmul (heads : Nat := 1) (transposeA : Bool := false) (transposeB : Bool := false) (scaleBits : UInt16 := f16PosOne)
  | convTranspose2x2 (cin cout : Nat) (weights : ByteArray) (bias : Option ByteArray := none) (act : ConvActivation := .none)
  | depthToSpace2x (cin : Nat) (crdMode : Bool := false)
  | conv1x1P2 (cin cout : Nat) (weights : ByteArray) (bias : Option ByteArray := none) (act : ConvActivation := .none)
  | partialConv (cin cp : Nat) (weights : ByteArray) (bias : Option ByteArray := none) (act : ConvActivation := .none) (quant : Option QuantWeightSpec := none) (groups : Nat := 1)
  deriving BEq

instance : Inhabited NodeOp := ⟨.pe2 .add false⟩

/-- One node in topological order inside a multi-task DAG. -/
structure GraphNode where
  id : String
  inputs : Array String
  op : NodeOp
  outPlacement : Option EdgePlacementMode := none
  deriving BEq, Inhabited

/-- Complete multi-task DAG specification for compilation.
    When `outputs` is empty, the final node in `nodes` is the sole graph output (backwards-compatible default).
    When `outputs` is non-empty (`1..3` node IDs, with `inputs.size + outputs.size <= 4`), each listed node
    is emitted to a distinct HWX output surface. -/
structure GraphSpec where
  target : Target
  inputs : Array GraphInput
  nodes : Array GraphNode
  defaultPlacement : EdgePlacementMode := .auto
  stripMode : StripMode := .off
  outputs : Array String := #[]
  donations : Array (Nat × Nat) := #[]
  allowWStrip : Bool := false
  deriving BEq

/-- Concrete storage location assigned to a graph tensor. -/
inductive TensorLocation where
  | surface (surfIndex : Nat) (barSlot : UInt8)
  | l2 (base : Nat) (bytes : Nat)
  | dram (offset : Nat) (bytes : Nat)
  deriving Repr, BEq, Inhabited

def TensorLocation.placementName : TensorLocation → String
  | .surface _ _ => "surface"
  | .l2 _ _ => "l2"
  | .dram _ _ => "dram"

/-- Compilation metadata for one lowered node in a compiled multi-task graph. -/
structure CompiledGraphNode where
  id : String
  taskId : Nat
  engine : Engine
  opKind : String
  outDims : TensorDims
  outLocation : TensorLocation
  direct : Bool
  l2UseBytes : Nat
  deriving Repr, BEq, Inhabited

/-- Complete compiled multi-task graph artifact, verified by `Vane.Verify.verifyHwxTasksSummary`. -/
structure CompiledGraph where
  target : Target
  taskCount : Nat
  scratchBytes : Nat
  l2PeakBytes : Nat
  kernelBytes : Nat
  stripCount : Nat := 1
  stripHeight : Nat := 0
  stripAxis : Nat := 2
  requiresNonNaNInputs : Bool := false
  nodes : Array CompiledGraphNode
  hwx : ByteArray
  info : HwxInfo
  sections : LoadSections
  aneProgram : Option AneProgram := none
  machineProgram : Option MachineProgram := none

-- ============================================================================
-- Adapter: `GraphSpec` -> `AneProgram` (L2 Value-Semantic ANE Engine IR)
-- ============================================================================

private def lookupAssoc {α : Type} (arr : Array (String × α)) (k : String) : Option α :=
  (arr.find? fun p => p.1 == k).map Prod.snd

/-- If a dense `3x3 stride=2 pad=same` FP16 weight tensor `[Cout, Cin, 3, 3]` has exact `+0.0`
    (`0x0000`) in every `ky = 2` and `kx = 2` tap, shrink it to a native `2x2 stride=2 pad=valid`
    weight tensor `[Cout, Cin, 2, 2]` (2.25x fewer MACs and smaller kernel weights, bit-exact on
    even `(H, W)` inputs). -/
private def shrinkZeroTap3x3Stride2? (cin cout : Nat) (weights : ByteArray) : Option ByteArray := Id.run do
  if cin == 0 || cout == 0 || weights.size != 2 * cout * cin * 9 then
    return none
  let mut out := ByteArray.emptyWithCapacity (2 * cout * cin * 4)
  for oc in [:cout] do
    for ic in [:cin] do
      let base := (oc * cin + ic) * 9
      for ky in [:3] do
        for kx in [:3] do
          let off := 2 * (base + ky * 3 + kx)
          let b0 := weights.get! off
          let b1 := weights.get! (off + 1)
          if ky == 2 || kx == 2 then
            if b0 != 0 || b1 != 0 then
              return none
          else
            out := out.push b0
            out := out.push b1
  return some out

/-- Repack `ConvTranspose2x2` weights `[Cin, Cout, 2, 2]` and optional bias `[Cout]` into native
    NE phase-conv (`hx = 2, vy = 2`, `kh = 1, kw = 1`) lane layout `lane = (co * 2 + dy) * 2 + dx`,
    lowering 2x spatial upsampling into a single NE conv task (halving input DRAM reads). -/
private def packConvTranspose2x2PhaseWeights
    (cin cout : Nat) (weights : ByteArray) (bias : Option ByteArray) :
    Except String (ByteArray × Option ByteArray) := do
  if cin == 0 || cout == 0 then
    throw s!"convTranspose2x2: cin={cin} and cout={cout} must both be >= 1"
  let expectedW := 2 * cin * cout * 4
  if weights.size != expectedW then
    throw s!"convTranspose2x2: weights byte size {weights.size} != expected {expectedW} (2 * Cin={cin} * Cout={cout} * 2 * 2)"
  let mut wPhase := ByteArray.emptyWithCapacity (2 * cout * 4 * cin)
  for co in [:cout] do
    for dy in [:2] do
      for dx in [:2] do
        for ci in [:cin] do
          let srcOff := 2 * (((ci * cout + co) * 2 + dy) * 2 + dx)
          wPhase := wPhase.push (← readU8 weights srcOff)
          wPhase := wPhase.push (← readU8 weights (srcOff + 1))
  let bPhase? ← match bias with
    | none => pure none
    | some b =>
      if b.size != 2 * cout then
        throw s!"convTranspose2x2: bias byte size {b.size} != expected {2 * cout} (2 * Cout={cout})"
      let mut bd := ByteArray.emptyWithCapacity (2 * cout * 4)
      for co in [:cout] do
        let lo ← readU8 b (2 * co)
        let hi ← readU8 b (2 * co + 1)
        for _ in [:4] do
          bd := bd.push lo
          bd := bd.push hi
      pure (some bd)
  pure (wPhase, bPhase?)

private def validateGraphConvWeightData (ctx : String) (cs : ConvSpec)
    (weights : ByteArray) (bias : Option ByteArray) (quant? : Option QuantWeightSpec) :
    Except String WeightData := do
  if let some b := bias then
    let expBias := 2 * cs.cout * cs.phases
    if b.size != expBias then
      throw s!"{ctx}: bias byte size {b.size} != expected {expBias}"
  let cinPerG := if cs.effMode == Conv3x3Mode.depthwise then 1 else cs.cin
  let kArea := cs.taps
  match quant? with
  | none =>
    let expBytes := 2 * cs.cout * cs.phases * cinPerG * kArea
    if weights.size != expBytes then
      throw s!"{ctx}: weights byte size {weights.size} != expected {expBytes}"
    pure (.fp16 weights)
  | some q =>
    if cs.isPhaseConv then
      throw s!"{ctx}: phase-conv (hx={cs.hx}, vy={cs.vy}) requires fp16 weights"
    if cs.edgePad then
      throw s!"{ctx}: edge-replicate padding requires fp16 weights"
    validateQuantWeightSpec q cs.cout cinPerG kArea
    let q ← q.materializeExactScales
    pure (.quant q)

/-- Lower a FasterNet `PartialConv` (`x[:, 0:cp] -> conv3x3 s=1 same` with `groups >= 1`,
    `x[:, cp:cin]` passthrough, concatenated along C) into typed `AneOp` nodes with zero-copy
    aliasable C-slices and C-concat so `MemoryPlan` elides redundant scratch copies:
    - `groups = 1`: emits 2 tasks (`conv3x3` writing `y[0:cp]` + `dmaView` copying `x[cp:cin] -> y[cp:cin]`).
    - `groups >= 2` (e.g., `cin=64, cp=32, groups=2`, weights `[cp, cp/groups, 3, 3]`): emits `groups`
      aliasable `(cp/groups)->(cp/groups)` `conv3x3` tasks writing `y[g*gCh..(g+1)*gCh)` plus 1
      passthrough `dmaView` copying `x[cp:cin] -> y[cp:cin]` with zero concat overhead and zero
      block-diagonal weight bloat. -/
def lowerPartialConvAne
    (nodeId : String) (xVid : ValueId) (xDims : TensorDims)
    (cin cp : Nat) (weights : ByteArray) (bias : Option ByteArray)
    (act : ConvActivation) (quant? : Option QuantWeightSpec)
    (wgId : Nat) (place : Option EdgePlacementMode) (nextVid : ValueId)
    (groups : Nat := 1) :
    Except String (Array (IRNode AneOp) × Array AneNodeMeta × ValueId × ValueId) := do
  if xDims.c != cin then
    throw s!"node '{nodeId}' (partial_conv): input channels {xDims.c} != cin={cin}"
  if cp == 0 || cp >= cin then
    throw s!"node '{nodeId}' (partial_conv): partial channels cp={cp} must satisfy 1 <= cp < cin ({cin})"
  if groups == 0 || cp % groups != 0 then
    throw s!"node '{nodeId}' (partial_conv): groups={groups} must be >= 1 and divide cp={cp}"
  let inSh : Shape4D := { n := 1, c := cin, h := xDims.h, w := xDims.w }
  let restSh : Shape4D := { n := 1, c := cin - cp, h := xDims.h, w := xDims.w }
  let vpRest ← planSlice inSh #[0, cp, 0, 0] #[1, cin, xDims.h, xDims.w] #[1, 1, 1, 1]
  if groups == 1 then
    let cs : ConvSpec := {
      kernelSize := 3, mode := .dense, h := xDims.h, w := xDims.w,
      cin := cp, cout := cp, stride := 1, pad := .same
    }
    validateConvShape cs
    let wd ← validateGraphConvWeightData s!"node '{nodeId}' (partial_conv)" cs weights bias quant?
    let partSh : Shape4D := { n := 1, c := cp, h := xDims.h, w := xDims.w }
    let vpPart ← planSlice inSh #[0, 0, 0, 0] #[1, cp, xDims.h, xDims.w] #[1, 1, 1, 1]
    let vPart := nextVid
    let vConv := nextVid + 1
    let vRest := nextVid + 2
    let vOut := nextVid + 3
    let nodes : Array (IRNode AneOp) := #[
      {
        name := s!"{nodeId}_pconv_part"
        op := .dmaView (dmaViewSpecFromPlan inSh vpPart (aliasable := true)) "slice"
        inputs := #[xVid]
        outputs := #[(vPart, shape4DToTensorType partSh)]
      },
      {
        name := s!"{nodeId}_conv3x3"
        op := .neConv 3 3 1 1 .same .dense cp cp wd bias act none wgId "conv3x3"
        inputs := #[vPart]
        outputs := #[(vConv, shape4DToTensorType partSh)]
      },
      {
        name := s!"{nodeId}_pconv_rest"
        op := .dmaView (dmaViewSpecFromPlan inSh vpRest (aliasable := false)) "slice"
        inputs := #[xVid]
        outputs := #[(vRest, shape4DToTensorType restSh)]
      },
      {
        name := nodeId
        op := .dmaView {
          inShape := partSh
          outShape := inSh
          concatAxis? := some 1
          concatInShapes := #[partSh, restSh]
          aliasable := true
        } "concat"
        inputs := #[vConv, vRest]
        outputs := #[(vOut, shape4DToTensorType inSh)]
      }
    ]
    let metas : Array AneNodeMeta := #[
      { logicalId := nodeId, outPlacement := some .dram },
      { logicalId := nodeId, outPlacement := some .dram },
      { logicalId := nodeId, outPlacement := some .dram },
      { logicalId := nodeId, outPlacement := place }
    ]
    pure (nodes, metas, vOut, nextVid + 4)
  else
    if quant?.isSome then
      throw s!"node '{nodeId}' (partial_conv): grouped partial_conv (groups={groups}) currently supports fp16 weights only"
    let gCh := cp / groups
    let cs : ConvSpec := {
      kernelSize := 3, mode := .dense, h := xDims.h, w := xDims.w,
      cin := gCh, cout := gCh, stride := 1, pad := .same
    }
    validateConvShape cs
    let gWBytes := 2 * gCh * gCh * 9
    let expectedW := groups * gWBytes
    if weights.size != expectedW then
      throw s!"node '{nodeId}' (partial_conv, groups={groups}): weights byte size {weights.size} != expected {expectedW} (2 * cp={cp} * (cp/groups={gCh}) * 9)"
    if let some b := bias then
      if b.size != 2 * cp then
        throw s!"node '{nodeId}' (partial_conv, groups={groups}): bias byte size {b.size} != expected {2 * cp}"
    let gSh : Shape4D := { n := 1, c := gCh, h := xDims.h, w := xDims.w }
    let mut nodes : Array (IRNode AneOp) := Array.mkEmpty (2 * groups + 2)
    let mut metas : Array AneNodeMeta := Array.mkEmpty (2 * groups + 2)
    let mut concatInps : Array ValueId := Array.mkEmpty (groups + 1)
    let mut concatShapes : Array Shape4D := Array.mkEmpty (groups + 1)
    let mut curVid := nextVid
    for gi in [:groups] do
      let cStart := gi * gCh
      let cEnd := cStart + gCh
      let vpPart ← planSlice inSh #[0, cStart, 0, 0] #[1, cEnd, xDims.h, xDims.w] #[1, 1, 1, 1]
      let wLo := gi * gWBytes
      let wGi := weights.extract wLo (wLo + gWBytes)
      let bGi? := bias.map fun b => b.extract (gi * 2 * gCh) ((gi + 1) * 2 * gCh)
      let wdGi ← validateGraphConvWeightData s!"node '{nodeId}' (partial_conv g{gi})" cs wGi bGi? none
      let vPart := curVid; curVid := curVid + 1
      let vConv := curVid; curVid := curVid + 1
      nodes := nodes.push {
        name := s!"{nodeId}_g{gi}_pconv_part"
        op := .dmaView (dmaViewSpecFromPlan inSh vpPart (aliasable := true)) "slice"
        inputs := #[xVid]
        outputs := #[(vPart, shape4DToTensorType gSh)]
      }
      metas := metas.push { logicalId := nodeId, outPlacement := some .dram }
      nodes := nodes.push {
        name := s!"{nodeId}_g{gi}_conv3x3"
        op := .neConv 3 3 1 1 .same .dense gCh gCh wdGi bGi? act none (100000 + wgId * 1024 + gi) "conv3x3"
        inputs := #[vPart]
        outputs := #[(vConv, shape4DToTensorType gSh)]
      }
      metas := metas.push { logicalId := nodeId, outPlacement := some .dram }
      concatInps := concatInps.push vConv
      concatShapes := concatShapes.push gSh
    let vRest := curVid; curVid := curVid + 1
    let vOut := curVid; curVid := curVid + 1
    nodes := nodes.push {
      name := s!"{nodeId}_pconv_rest"
      op := .dmaView (dmaViewSpecFromPlan inSh vpRest (aliasable := false)) "slice"
      inputs := #[xVid]
      outputs := #[(vRest, shape4DToTensorType restSh)]
    }
    metas := metas.push { logicalId := nodeId, outPlacement := some .dram }
    concatInps := concatInps.push vRest
    concatShapes := concatShapes.push restSh
    nodes := nodes.push {
      name := nodeId
      op := .dmaView {
        inShape := gSh
        outShape := inSh
        concatAxis? := some 1
        concatInShapes := concatShapes
        aliasable := true
      } "concat"
      inputs := concatInps
      outputs := #[(vOut, shape4DToTensorType inSh)]
    }
    metas := metas.push { logicalId := nodeId, outPlacement := place }
    pure (nodes, metas, vOut, curVid)

/-- Translate a `GraphSpec` JSON/struct DAG into a typed `AneProgram` (`SSAGraph AneOp`)
    plus optional `P = 2` result DMA interleave descriptors for `convTranspose2x2` /
    `depthToSpace2x` / `conv1x1P2` nodes. -/
def graphSpecToAneWithP2 (spec : GraphSpec) :
    Except String (AneProgram × Array (ValueId × Vane.Backend.MemoryPlan.ResP2Spec)) := do
  if spec.inputs.isEmpty || spec.inputs.size > 3 then
    throw s!"graph must have 1..3 inputs, got {spec.inputs.size}"
  if (spec.nodes.isEmpty && spec.outputs.size < 2) || spec.nodes.size > 256 then
    throw s!"graph must have 1..256 nodes, got {spec.nodes.size}"

  let mut nameToVid : Array (String × ValueId) := #[]
  let mut nameToDims : Array (String × TensorDims) := #[]
  let mut ssaInputs : Array (ValueId × String × TensorType) := Array.mkEmpty spec.inputs.size
  let mut inShorts : Array String := Array.mkEmpty spec.inputs.size
  let mut nextVid : ValueId := 0
  let mut p2Nodes : Array (ValueId × Vane.Backend.MemoryPlan.ResP2Spec) := #[]

  for i in [:spec.inputs.size] do
    let inp := spec.inputs[i]!
    if inp.name.isEmpty then
      throw s!"graph input[{i}] has empty name"
    if (lookupAssoc nameToVid inp.name).isSome then
      throw s!"duplicate graph input name '{inp.name}'"
    if inp.shape.c == 0 || inp.shape.h == 0 || inp.shape.w == 0 then
      throw s!"graph input '{inp.name}' has zero dimension ({inp.shape.c}x{inp.shape.h}x{inp.shape.w})"
    let vid := nextVid; nextVid := nextVid + 1
    let sh : Shape4D := { n := 1, c := inp.shape.c, h := inp.shape.h, w := inp.shape.w }
    ssaInputs := ssaInputs.push (vid, inp.name, shape4DToTensorType sh)
    inShorts := inShorts.push inp.shortName
    nameToVid := nameToVid.push (inp.name, vid)
    nameToDims := nameToDims.push (inp.name, inp.shape)

  let mut aneNodes : Array (IRNode AneOp) := Array.mkEmpty spec.nodes.size
  let mut nodeMeta : Array AneNodeMeta := Array.mkEmpty spec.nodes.size

  let lookupInput (vidMap : Array (String × ValueId)) (dimMap : Array (String × TensorDims))
      (nodeId inpName : String) := do
    match lookupAssoc vidMap inpName, lookupAssoc dimMap inpName with
    | some v, some d => pure (v, d)
    | _, _ => throw s!"node '{nodeId}' references unknown input '{inpName}'"

  for ni in [:spec.nodes.size] do
    let nd := spec.nodes[ni]!
    if nd.id.isEmpty then
      throw s!"graph node[{ni}] has empty id"
    if (lookupAssoc nameToVid nd.id).isSome then
      throw s!"duplicate node/input id '{nd.id}'"

    let place := nd.outPlacement
    let wgId := ni + 1
    let lookup := lookupInput nameToVid nameToDims

    let (outVid, outDims) : ValueId × TensorDims ← match nd.op with
      | .conv1x1 cin cout weights bias act quant? hx vy edgePad =>
        let opNm := "conv1x1"
        if nd.inputs.size != 1 then
          throw s!"node '{nd.id}' ({opNm}) expects 1 input, got {nd.inputs.size}"
        let (xVid, xDims) ← lookup nd.id nd.inputs[0]!
        if xDims.c != cin then
          throw s!"node '{nd.id}' ({opNm}): input channels {xDims.c} != cin={cin}"
        let cs : ConvSpec := {
          kernelSize := 1, mode := .dense, h := xDims.h, w := xDims.w,
          cin := cin, cout := cout, stride := 1, pad := .same,
          hx := hx, vy := vy, edgePad := edgePad
        }
        validateConvShape cs
        let wd ← validateGraphConvWeightData s!"node '{nd.id}' ({opNm})" cs weights bias quant?
        let oDims : TensorDims := { c := cout, h := cs.outH, w := cs.outW }
        let ov := nextVid; nextVid := nextVid + 1
        aneNodes := aneNodes.push {
          name := nd.id
          op := .neConv 1 1 1 1 .same .dense cin cout wd bias act none wgId opNm hx vy edgePad
          inputs := #[xVid]
          outputs := #[(ov, shape4DToTensorType { n := 1, c := oDims.c, h := oDims.h, w := oDims.w })]
        }
        nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := place }
        pure (ov, oDims)

      | .linear cin cout weights bias act quant? =>
        let opNm := "linear"
        if nd.inputs.size != 1 then
          throw s!"node '{nd.id}' ({opNm}) expects 1 input, got {nd.inputs.size}"
        let (xVid, xDims) ← lookup nd.id nd.inputs[0]!
        if xDims.c != cin then
          throw s!"node '{nd.id}' ({opNm}): input channels {xDims.c} != cin={cin}"
        let cs : ConvSpec := {
          kernelSize := 1, mode := .dense, h := xDims.h, w := xDims.w,
          cin := cin, cout := cout, stride := 1, pad := .same
        }
        validateConvShape cs
        let wd ← validateGraphConvWeightData s!"node '{nd.id}' ({opNm})" cs weights bias quant?
        let oDims : TensorDims := { c := cout, h := xDims.h, w := xDims.w }
        let ov := nextVid; nextVid := nextVid + 1
        aneNodes := aneNodes.push {
          name := nd.id
          op := .neConv 1 1 1 1 .same .dense cin cout wd bias act none wgId opNm
          inputs := #[xVid]
          outputs := #[(ov, shape4DToTensorType { n := 1, c := oDims.c, h := oDims.h, w := oDims.w })]
        }
        nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := place }
        pure (ov, oDims)

      | .conv3x3 mode cin cout stride pad weights bias act quant? hx vy edgePad =>
        if nd.inputs.size != 1 then
          throw s!"node '{nd.id}' (conv3x3) expects 1 input, got {nd.inputs.size}"
        let (xVid, xDims) ← lookup nd.id nd.inputs[0]!
        if xDims.c != cin then
          throw s!"node '{nd.id}' (conv3x3): input channels {xDims.c} != cin={cin}"
        let shrunk2x2? : Option ByteArray :=
          if mode == .dense && stride == 2 && pad == .same && quant?.isNone &&
             hx == 1 && vy == 1 && !edgePad &&
             xDims.h >= 2 && xDims.h % 2 == 0 && xDims.w >= 2 && xDims.w % 2 == 0 then
            shrinkZeroTap3x3Stride2? cin cout weights
          else none
        match shrunk2x2? with
        | some w2x2 =>
          let cs : ConvSpec := {
            kernelSize := 2, mode := .dense, h := xDims.h, w := xDims.w,
            cin := cin, cout := cout, stride := 2, pad := .valid,
            kh? := some 2, kw? := some 2, sy? := some 2, sx? := some 2
          }
          validateConvShape cs
          let wd ← validateGraphConvWeightData s!"node '{nd.id}' (conv2x2)" cs w2x2 bias none
          let oDims : TensorDims := { c := cout, h := cs.outH, w := cs.outW }
          let ov := nextVid; nextVid := nextVid + 1
          aneNodes := aneNodes.push {
            name := nd.id
            op := .neConv 2 2 2 2 .valid .dense cin cout wd bias act none wgId "conv2x2"
            inputs := #[xVid]
            outputs := #[(ov, shape4DToTensorType { n := 1, c := oDims.c, h := oDims.h, w := oDims.w })]
          }
          nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := place }
          pure (ov, oDims)
        | none =>
          let cs : ConvSpec := {
            kernelSize := 3, mode := mode, h := xDims.h, w := xDims.w,
            cin := cin, cout := cout, stride := stride, pad := pad,
            hx := hx, vy := vy, edgePad := edgePad
          }
          validateConvShape cs
          let wd ← validateGraphConvWeightData s!"node '{nd.id}' (conv3x3)" cs weights bias quant?
          let oDims : TensorDims := { c := cout, h := cs.outH, w := cs.outW }
          let ov := nextVid; nextVid := nextVid + 1
          let cMode : ConvMode := match mode with | .dense => .dense | .depthwise => .depthwise
          aneNodes := aneNodes.push {
            name := nd.id
            op := .neConv 3 3 stride stride pad cMode cin cout wd bias act none wgId "conv3x3" hx vy edgePad
            inputs := #[xVid]
            outputs := #[(ov, shape4DToTensorType { n := 1, c := oDims.c, h := oDims.h, w := oDims.w })]
          }
          nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := place }
          pure (ov, oDims)

      | .conv kh kw mode cin cout sy sx pad weights bias act quant? hx vy edgePad =>
        if nd.inputs.size != 1 then
          throw s!"node '{nd.id}' (conv) expects 1 input, got {nd.inputs.size}"
        let (xVid, xDims) ← lookup nd.id nd.inputs[0]!
        if xDims.c != cin then
          throw s!"node '{nd.id}' (conv): input channels {xDims.c} != cin={cin}"
        let cs : ConvSpec := {
          kernelSize := max kh kw, mode := mode, h := xDims.h, w := xDims.w,
          cin := cin, cout := cout, stride := max sy sx, pad := pad,
          kh? := some kh, kw? := some kw, sy? := some sy, sx? := some sx,
          hx := hx, vy := vy, edgePad := edgePad
        }
        validateConvShape cs
        let wd ← validateGraphConvWeightData s!"node '{nd.id}' (conv)" cs weights bias quant?
        let oDims : TensorDims := { c := cout, h := cs.outH, w := cs.outW }
        let ov := nextVid; nextVid := nextVid + 1
        let cMode : ConvMode := match mode with | .dense => .dense | .depthwise => .depthwise
        aneNodes := aneNodes.push {
          name := nd.id
          op := .neConv kh kw sy sx pad cMode cin cout wd bias act none wgId s!"conv{kh}x{kw}" hx vy edgePad
          inputs := #[xVid]
          outputs := #[(ov, shape4DToTensorType { n := 1, c := oDims.c, h := oDims.h, w := oDims.w })]
        }
        nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := place }
        pure (ov, oDims)

      | .pe1 op =>
        if nd.inputs.size != 1 then
          throw s!"node '{nd.id}' (pe1) expects 1 input, got {nd.inputs.size}"
        if op.isTwoSource then
          throw s!"node '{nd.id}' (pe1) cannot use two-source op"
        let (xVid, xDims) ← lookup nd.id nd.inputs[0]!
        let ov := nextVid; nextVid := nextVid + 1
        aneNodes := aneNodes.push {
          name := nd.id
          op := .pe (.unary op) none
          inputs := #[xVid]
          outputs := #[(ov, shape4DToTensorType { n := 1, c := xDims.c, h := xDims.h, w := xDims.w })]
        }
        nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := place }
        pure (ov, xDims)

      | .pe2 binOp rev =>
        if nd.inputs.size != 2 then
          throw s!"node '{nd.id}' (pe2) expects 2 inputs, got {nd.inputs.size}"
        let (xVid, d1) ← lookup nd.id nd.inputs[0]!
        let (yVid, d2) ← lookup nd.id nd.inputs[1]!
        let oDims ← broadcastDims d1 d2
        let ov := nextVid; nextVid := nextVid + 1
        aneNodes := aneNodes.push {
          name := nd.id
          op := .pe (.binary binOp rev) none
          inputs := #[xVid, yVid]
          outputs := #[(ov, shape4DToTensorType { n := 1, c := oDims.c, h := oDims.h, w := oDims.w })]
        }
        nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := place }
        pure (ov, oDims)

      | .lut act =>
        if nd.inputs.size != 1 then
          throw s!"node '{nd.id}' (lut) expects 1 input, got {nd.inputs.size}"
        let (xVid, xDims) ← lookup nd.id nd.inputs[0]!
        let ov := nextVid; nextVid := nextVid + 1
        aneNodes := aneNodes.push {
          name := nd.id
          op := .neAct (.act act) none wgId
          inputs := #[xVid]
          outputs := #[(ov, shape4DToTensorType { n := 1, c := xDims.c, h := xDims.h, w := xDims.w })]
        }
        nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := place }
        pure (ov, xDims)

      | .pool op kh kw sh sw pad excl =>
        if nd.inputs.size != 1 then
          throw s!"node '{nd.id}' (pool) expects 1 input, got {nd.inputs.size}"
        let (xVid, xDims) ← lookup nd.id nd.inputs[0]!
        let pspec : PoolSpec := {
          target := spec.target, op := op, dims := xDims,
          kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl
        }
        let (backend, gh, gw) ← resolvePoolBackend pspec
        let oDims : TensorDims := { c := xDims.c, h := gh.out, w := gw.out }
        let ov := nextVid; nextVid := nextVid + 1
        let aOp : AneOp := match backend with
          | .pePool => .pe (.pool op kh kw sh sw pad excl) none
          | .nePool => .neAct (.nePool op kh kw sh sw pad excl) none wgId
          | .peReduceGlobal =>
            let rOp : ReduceOp := match op with | .max => .max | .avg => .mean
            .pe (.reduce rOp { reduceC := false, reduceH := true, reduceW := true } 0) none
        aneNodes := aneNodes.push {
          name := nd.id
          op := aOp
          inputs := #[xVid]
          outputs := #[(ov, shape4DToTensorType { n := 1, c := oDims.c, h := oDims.h, w := oDims.w })]
        }
        nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := place }
        pure (ov, oDims)

      | .reduce op axes eps =>
        if nd.inputs.size != 1 then
          throw s!"node '{nd.id}' (reduce) expects 1 input, got {nd.inputs.size}"
        let (xVid, xDims) ← lookup nd.id nd.inputs[0]!
        let rspec : ReduceSpec := {
          target := spec.target, op := op, dims := xDims, axes := axes, eps := eps
        }
        let (backend, oDims) ← resolveReduceBackend rspec
        let ov := nextVid; nextVid := nextVid + 1
        let aOp : AneOp := match backend with
          | .peReduce => .pe (.reduce op axes eps) none
          | .neChannelReduce => .neAct (.channelReduce op) none wgId
        aneNodes := aneNodes.push {
          name := nd.id
          op := aOp
          inputs := #[xVid]
          outputs := #[(ov, shape4DToTensorType { n := 1, c := oDims.c, h := oDims.h, w := oDims.w })]
        }
        nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := place }
        pure (ov, oDims)

      | .transpose perm =>
        if nd.inputs.size != 1 then
          throw s!"node '{nd.id}' (transpose) expects 1 input, got {nd.inputs.size}"
        let (xVid, xDims) ← lookup nd.id nd.inputs[0]!
        let inSh : Shape4D := { n := 1, c := xDims.c, h := xDims.h, w := xDims.w }
        let vp ← planTranspose inSh perm
        if vp.outShape.n != 1 then
          throw s!"node '{nd.id}' (transpose): output requires N=1, got {vp.outShape.n}"
        let oDims : TensorDims := { c := vp.outShape.c, h := vp.outShape.h, w := vp.outShape.w }
        let ov := nextVid; nextVid := nextVid + 1
        let aOp : AneOp :=
          if perm == #[0, 1, 2, 3] then
            .neAct (.act .copy) none wgId
          else
            .dmaView (dmaViewSpecFromPlan inSh vp) "transpose"
        aneNodes := aneNodes.push {
          name := nd.id
          op := aOp
          inputs := #[xVid]
          outputs := #[(ov, shape4DToTensorType vp.outShape)]
        }
        nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := place }
        pure (ov, oDims)

      | .slice beg en st =>
        if nd.inputs.size != 1 then
          throw s!"node '{nd.id}' (slice) expects 1 input, got {nd.inputs.size}"
        let (xVid, xDims) ← lookup nd.id nd.inputs[0]!
        let inSh : Shape4D := { n := 1, c := xDims.c, h := xDims.h, w := xDims.w }
        let vp ← planSlice inSh beg en st
        if vp.outShape.n != 1 then
          throw s!"node '{nd.id}' (slice): output requires N=1, got {vp.outShape.n}"
        let isContigC := beg.size == 4 && en.size == 4 && st.size == 4 &&
          beg[0]! == 0 && en[0]! == 1 && beg[2]! == 0 && en[2]! == xDims.h &&
          beg[3]! == 0 && en[3]! == xDims.w &&
          st[0]! == 1 && st[1]! == 1 && st[2]! == 1 && st[3]! == 1
        let oDims : TensorDims := { c := vp.outShape.c, h := vp.outShape.h, w := vp.outShape.w }
        let ov := nextVid; nextVid := nextVid + 1
        aneNodes := aneNodes.push {
          name := nd.id
          op := .dmaView (dmaViewSpecFromPlan inSh vp (aliasable := isContigC)) "slice"
          inputs := #[xVid]
          outputs := #[(ov, shape4DToTensorType vp.outShape)]
        }
        nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := place }
        pure (ov, oDims)

      | .concat axis =>
        if nd.inputs.size < 2 then
          throw s!"node '{nd.id}' (concat) expects >= 2 inputs, got {nd.inputs.size}"
        let mut inVids : Array ValueId := Array.mkEmpty nd.inputs.size
        let mut inShapes : Array Shape4D := Array.mkEmpty nd.inputs.size
        for inpNm in nd.inputs do
          let (v, d) ← lookup nd.id inpNm
          inVids := inVids.push v
          inShapes := inShapes.push { n := 1, c := d.c, h := d.h, w := d.w }
        let vp ← planConcat inShapes axis
        let oDims : TensorDims := { c := vp.outShape.c, h := vp.outShape.h, w := vp.outShape.w }
        let ov := nextVid; nextVid := nextVid + 1
        let desc : DmaViewSpec := {
          inShape := inShapes[0]!
          outShape := vp.outShape
          concatAxis? := some axis
          concatInShapes := inShapes
          aliasable := axis == 1
        }
        aneNodes := aneNodes.push {
          name := nd.id
          op := .dmaView desc "concat"
          inputs := inVids
          outputs := #[(ov, shape4DToTensorType vp.outShape)]
        }
        nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := place }
        pure (ov, oDims)

      | .reshape targetDims =>
        if nd.inputs.size != 1 then
          throw s!"node '{nd.id}' (reshape) expects 1 input, got {nd.inputs.size}"
        let (xVid, xDims) ← lookup nd.id nd.inputs[0]!
        let inSh : Shape4D := { n := 1, c := xDims.c, h := xDims.h, w := xDims.w }
        let outSh : Shape4D := { n := 1, c := targetDims.c, h := targetDims.h, w := targetDims.w }
        let vp ← planReshape inSh outSh
        let ov := nextVid; nextVid := nextVid + 1
        aneNodes := aneNodes.push {
          name := nd.id
          op := .dmaView (dmaViewSpecFromPlan inSh vp) "reshape"
          inputs := #[xVid]
          outputs := #[(ov, shape4DToTensorType vp.outShape)]
        }
        nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := place }
        pure (ov, targetDims)

      | .matmul heads trA trB scaleBits =>
        if nd.inputs.size != 2 then
          throw s!"node '{nd.id}' (matmul) expects 2 inputs, got {nd.inputs.size}"
        let (aVid0, da) ← lookup nd.id nd.inputs[0]!
        let (bVid0, db) ← lookup nd.id nd.inputs[1]!
        if heads == 0 then
          throw s!"node '{nd.id}' (matmul): heads must be >= 1"
        if da.h != 1 || db.h != 1 then
          throw s!"node '{nd.id}' (matmul): requires H=1 for both inputs (got A.h={da.h}, B.h={db.h})"
        if da.c % heads != 0 || db.c % heads != 0 then
          throw s!"node '{nd.id}' (matmul): input channels ({da.c}, {db.c}) not divisible by heads={heads}"
        let (m, ka) := if trA then (da.w, da.c / heads) else (da.c / heads, da.w)
        let (kb, nCols) := if trB then (db.w, db.c / heads) else (db.c / heads, db.w)
        if ka != kb then
          throw s!"node '{nd.id}' (matmul): inner dimension mismatch A.K={ka} != B.K={kb}"
        let mmSpec : MatmulSpec := {
          b := heads, m := m, k := ka, n := nCols,
          transposeA := trA, transposeB := trB, scaleBits := scaleBits
        }
        validateMatmulSpec mmSpec

        -- Emit transpose dmaView if trA / trB
        let aVid ←
          if trA then
            let (trCp, minBytes) ← planMatmulScratchTranspose heads ka m
            let tv := nextVid; nextVid := nextVid + 1
            let trOutSh : Shape4D := { n := 1, c := heads * m, h := 1, w := ka }
            let aInSh : Shape4D := { n := 1, c := da.c, h := 1, w := da.w }
            aneNodes := aneNodes.push {
              name := s!"{nd.id}_trA"
              op := .dmaView { inShape := aInSh, outShape := trOutSh, transposeCW := trCp.transposeCW, batchN := heads, explicitCopy? := some trCp, minDramBytes := minBytes } "matmul_trA"
              inputs := #[aVid0]
              outputs := #[(tv, shape4DToTensorType trOutSh)]
            }
            nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := some .dram }
            pure tv
          else pure aVid0

        let bVid ←
          if trB then
            let (trCp, minBytes) ← planMatmulScratchTranspose heads nCols ka
            let tv := nextVid; nextVid := nextVid + 1
            let trOutSh : Shape4D := { n := 1, c := heads * ka, h := 1, w := nCols }
            let bInSh : Shape4D := { n := 1, c := db.c, h := 1, w := db.w }
            aneNodes := aneNodes.push {
              name := s!"{nd.id}_trB"
              op := .dmaView { inShape := bInSh, outShape := trOutSh, transposeCW := trCp.transposeCW, batchN := heads, explicitCopy? := some trCp, minDramBytes := minBytes } "matmul_trB"
              inputs := #[bVid0]
              outputs := #[(tv, shape4DToTensorType trOutSh)]
            }
            nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := some .dram }
            pure tv
          else pure bVid0

        let oDims : TensorDims := { c := heads * m, h := 1, w := nCols }
        let fullOutSh : Shape4D := { n := 1, c := oDims.c, h := 1, w := oDims.w }
        if m <= 16 then
          let ov := nextVid; nextVid := nextVid + 1
          aneNodes := aneNodes.push {
            name := nd.id
            op := .neMatmul heads m ka nCols false false scaleBits 0 m
            inputs := #[aVid, bVid]
            outputs := #[(ov, shape4DToTensorType fullOutSh)]
          }
          nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := place }
          pure (ov, oDims)
        else
          let numSlices := ceilDiv m 16
          let mut slVids : Array ValueId := Array.mkEmpty numSlices
          let mut slShapes : Array Shape4D := Array.mkEmpty numSlices
          for si in [:numSlices] do
            let m0 := si * 16
            let curM := min 16 (m - m0)
            let slSh : Shape4D := { n := 1, c := heads * curM, h := 1, w := nCols }
            let sv := nextVid; nextVid := nextVid + 1
            aneNodes := aneNodes.push {
              name := s!"{nd.id}_m{si}"
              op := .neMatmul heads curM ka nCols false false scaleBits m0 m
              inputs := #[aVid, bVid]
              outputs := #[(sv, shape4DToTensorType slSh)]
            }
            nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := place }
            slVids := slVids.push sv
            slShapes := slShapes.push slSh
          let ov := nextVid; nextVid := nextVid + 1
          aneNodes := aneNodes.push {
            name := s!"{nd.id}_join"
            op := .dmaView { inShape := slShapes[0]!, outShape := fullOutSh, batchN := heads, concatAxis? := some 1, concatInShapes := slShapes, aliasable := true } "matmul_join"
            inputs := slVids
            outputs := #[(ov, shape4DToTensorType fullOutSh)]
          }
          nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := place }
          pure (ov, oDims)

      | .convTranspose2x2 cin cout weights bias act =>
        if nd.inputs.size != 1 then
          throw s!"node '{nd.id}' (conv_transpose2x2) expects 1 input, got {nd.inputs.size}"
        let (xVid, xDims) ← lookup nd.id nd.inputs[0]!
        if xDims.c != cin then
          throw s!"node '{nd.id}' (conv_transpose2x2): input channels {xDims.c} != cin={cin}"
        let maxPhaseCout := 64
        let canPhaseConv :=
          cout <= maxPhaseCout &&
          2 * xDims.h <= 65535 && 2 * xDims.w <= 65535 &&
          alignUp (128 + 2 * 16 * (cin + 1)) 64 <= maxKernelChunkBytes
        if canPhaseConv then
          let (wPhase, bPhase?) ← packConvTranspose2x2PhaseWeights cin cout weights bias
          let cs : ConvSpec := {
            kernelSize := 1, mode := .dense, h := xDims.h, w := xDims.w,
            cin := cin, cout := cout, stride := 1, pad := .same,
            hx := 2, vy := 2
          }
          validateConvShape cs
          let outSh : Shape4D := { n := 1, c := cout, h := 2 * xDims.h, w := 2 * xDims.w }
          let ov := nextVid; nextVid := nextVid + 1
          aneNodes := aneNodes.push {
            name := nd.id
            op := .neConv 1 1 1 1 .same .dense cin cout (.fp16 wPhase) bPhase? act none wgId "conv_transpose2x2" 2 2 false
            inputs := #[xVid]
            outputs := #[(ov, shape4DToTensorType outSh)]
          }
          nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := place }
          pure (ov, { c := outSh.c, h := outSh.h, w := outSh.w })
        else
          let (wEven, wOdd, bEven?, bOdd?) ← splitConvTranspose2x2Weights cin cout weights bias
          let cout2 := 2 * cout
          let cs : ConvSpec := {
            kernelSize := 1, mode := .dense, h := xDims.h, w := xDims.w,
            cin := cin, cout := cout2, stride := 1, pad := .same
          }
          validateConvShape cs
          let subSh : Shape4D := { n := 1, c := cout2, h := xDims.h, w := xDims.w }
          let outSh : Shape4D := { n := 1, c := cout, h := 2 * xDims.h, w := 2 * xDims.w }
          let vEven := nextVid; nextVid := nextVid + 1
          let vOdd := nextVid; nextVid := nextVid + 1
          let ov := nextVid; nextVid := nextVid + 1
          aneNodes := aneNodes.push {
            name := s!"{nd.id}_dy0"
            op := .neConv 1 1 1 1 .same .dense cin cout2 (.fp16 wEven) bEven? act none (wgId * 2) "conv1x1_p2"
            inputs := #[xVid]
            outputs := #[(vEven, shape4DToTensorType subSh)]
          }
          nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := some .dram }
          aneNodes := aneNodes.push {
            name := s!"{nd.id}_dy1"
            op := .neConv 1 1 1 1 .same .dense cin cout2 (.fp16 wOdd) bOdd? act none (wgId * 2 + 1) "conv1x1_p2"
            inputs := #[xVid]
            outputs := #[(vOdd, shape4DToTensorType subSh)]
          }
          nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := some .dram }
          aneNodes := aneNodes.push {
            name := s!"{nd.id}_p2join"
            op := .dmaView { inShape := subSh, outShape := outSh, aliasable := false } "p2_interleave"
            inputs := #[vEven, vOdd]
            outputs := #[(ov, shape4DToTensorType outSh)]
          }
          nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := some .dram }
          p2Nodes := p2Nodes.push (vEven, {
            rowSkip := 2, rowPhase := 0,
            fullOutC := cout, fullOutH := outSh.h, fullOutW := outSh.w,
            parentOutVid? := some ov
          })
          p2Nodes := p2Nodes.push (vOdd, {
            rowSkip := 2, rowPhase := 1,
            fullOutC := cout, fullOutH := outSh.h, fullOutW := outSh.w,
            parentOutVid? := some ov
          })
          pure (ov, { c := outSh.c, h := outSh.h, w := outSh.w })

      | .depthToSpace2x cin crdMode =>
        if nd.inputs.size != 1 then
          throw s!"node '{nd.id}' (depth_to_space2x) expects 1 input, got {nd.inputs.size}"
        let (xVid, xDims) ← lookup nd.id nd.inputs[0]!
        if xDims.c != cin then
          throw s!"node '{nd.id}' (depth_to_space2x): input channels {xDims.c} != cin={cin}"
        if cin < 4 || cin % 4 != 0 then
          throw s!"node '{nd.id}' (depth_to_space2x): cin={cin} must be a positive multiple of 4"
        let cout := cin / 4
        let (wEven, wOdd) ← buildDepthToSpace2xWeights cout crdMode
        let cout2 := 2 * cout
        let cs : ConvSpec := {
          kernelSize := 1, mode := .dense, h := xDims.h, w := xDims.w,
          cin := cin, cout := cout2, stride := 1, pad := .same
        }
        validateConvShape cs
        let subSh : Shape4D := { n := 1, c := cout2, h := xDims.h, w := xDims.w }
        let outSh : Shape4D := { n := 1, c := cout, h := 2 * xDims.h, w := 2 * xDims.w }
        let vEven := nextVid; nextVid := nextVid + 1
        let vOdd := nextVid; nextVid := nextVid + 1
        let ov := nextVid; nextVid := nextVid + 1
        aneNodes := aneNodes.push {
          name := s!"{nd.id}_dy0"
          op := .neConv 1 1 1 1 .same .dense cin cout2 (.fp16 wEven) none .none none (wgId * 2) "conv1x1_p2"
          inputs := #[xVid]
          outputs := #[(vEven, shape4DToTensorType subSh)]
        }
        nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := some .dram }
        aneNodes := aneNodes.push {
          name := s!"{nd.id}_dy1"
          op := .neConv 1 1 1 1 .same .dense cin cout2 (.fp16 wOdd) none .none none (wgId * 2 + 1) "conv1x1_p2"
          inputs := #[xVid]
          outputs := #[(vOdd, shape4DToTensorType subSh)]
        }
        nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := some .dram }
        aneNodes := aneNodes.push {
          name := s!"{nd.id}_p2join"
          op := .dmaView { inShape := subSh, outShape := outSh, aliasable := false } "p2_interleave"
          inputs := #[vEven, vOdd]
          outputs := #[(ov, shape4DToTensorType outSh)]
        }
        nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := some .dram }
        p2Nodes := p2Nodes.push (vEven, {
          rowSkip := 2, rowPhase := 0,
          fullOutC := cout, fullOutH := outSh.h, fullOutW := outSh.w,
          parentOutVid? := some ov
        })
        p2Nodes := p2Nodes.push (vOdd, {
          rowSkip := 2, rowPhase := 1,
          fullOutC := cout, fullOutH := outSh.h, fullOutW := outSh.w,
          parentOutVid? := some ov
        })
        pure (ov, { c := outSh.c, h := outSh.h, w := outSh.w })

      | .conv1x1P2 cin cout weights bias act =>
        if nd.inputs.size != 1 then
          throw s!"node '{nd.id}' (conv1x1_p2) expects 1 input, got {nd.inputs.size}"
        let (xVid, xDims) ← lookup nd.id nd.inputs[0]!
        if xDims.c != cin then
          throw s!"node '{nd.id}' (conv1x1_p2): input channels {xDims.c} != cin={cin}"
        if cout < 2 || cout % 2 != 0 then
          throw s!"node '{nd.id}' (conv1x1_p2): hardware cout={cout} must be even and >= 2"
        let cs : ConvSpec := {
          kernelSize := 1, mode := .dense, h := xDims.h, w := xDims.w,
          cin := cin, cout := cout, stride := 1, pad := .same
        }
        validateConvShape cs
        let wd ← validateGraphConvWeightData s!"node '{nd.id}' (conv1x1_p2)" cs weights bias none
        let subSh : Shape4D := { n := 1, c := cout, h := xDims.h, w := xDims.w }
        let outSh : Shape4D := { n := 1, c := cout / 2, h := xDims.h, w := 2 * xDims.w }
        let v0 := nextVid; nextVid := nextVid + 1
        let ov := nextVid; nextVid := nextVid + 1
        aneNodes := aneNodes.push {
          name := nd.id
          op := .neConv 1 1 1 1 .same .dense cin cout wd bias act none (wgId * 2) "conv1x1_p2"
          inputs := #[xVid]
          outputs := #[(v0, shape4DToTensorType subSh)]
        }
        nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := some .dram }
        aneNodes := aneNodes.push {
          name := s!"{nd.id}_p2join"
          op := .dmaView { inShape := subSh, outShape := outSh, aliasable := false } "p2_interleave"
          inputs := #[v0]
          outputs := #[(ov, shape4DToTensorType outSh)]
        }
        nodeMeta := nodeMeta.push { logicalId := nd.id, outPlacement := some .dram }
        p2Nodes := p2Nodes.push (v0, {
          rowSkip := 1, rowPhase := 0,
          fullOutC := outSh.c, fullOutH := outSh.h, fullOutW := outSh.w,
          parentOutVid? := some ov
        })
        pure (ov, { c := outSh.c, h := outSh.h, w := outSh.w })

      | .partialConv cin cp weights bias act quant? groups =>
        if nd.inputs.size != 1 then
          throw s!"node '{nd.id}' (partial_conv) expects 1 input, got {nd.inputs.size}"
        let (xVid, xDims) ← lookup nd.id nd.inputs[0]!
        let (pNodes, pMetas, ov, nextVid') ← lowerPartialConvAne
          nd.id xVid xDims cin cp weights bias act quant? wgId place nextVid groups
        aneNodes := aneNodes ++ pNodes
        nodeMeta := nodeMeta ++ pMetas
        nextVid := nextVid'
        pure (ov, xDims)

    nameToVid := nameToVid.push (nd.id, outVid)
    nameToDims := nameToDims.push (nd.id, outDims)

  -- Resolve graph output ValueIds (default: final node; or explicit `spec.outputs` for multi-output!)
  let outNames : Array String :=
    if spec.outputs.isEmpty then #[spec.nodes[spec.nodes.size - 1]!.id]
    else spec.outputs
  if outNames.isEmpty then
    throw "graph must have at least 1 output"

  let mut outVids : Array ValueId := Array.mkEmpty outNames.size
  for oi in [:outNames.size] do
    let oNm := outNames[oi]!
    let some ov := lookupAssoc nameToVid oNm
      | throw s!"graph output[{oi}] '{oNm}' not found among graph nodes"
    -- For single-output graphs where the output aliases a graph input, insert an explicit copy.
    -- For multi-output graphs (`outNames.size >= 2`), `MemoryPlan` packs all logical outputs into
    -- the single ABI v3 HWX output surface (handling direct zero-copy or `pack_out` DMA stores).
    if outNames.size == 1 && spec.inputs.any (fun inp => inp.name == oNm) then
      let some d := lookupAssoc nameToDims oNm
        | throw s!"graph output[{oi}] '{oNm}' missing dimensions"
      let cv := nextVid; nextVid := nextVid + 1
      aneNodes := aneNodes.push {
        name := s!"out_copy_{oi}"
        op := .neAct (.act .copy) none (spec.nodes.size + oi + 1)
        inputs := #[ov]
        outputs := #[(cv, shape4DToTensorType { n := 1, c := d.c, h := d.h, w := d.w })]
      }
      nodeMeta := nodeMeta.push { logicalId := oNm, outPlacement := none }
      outVids := outVids.push cv
    else
      outVids := outVids.push ov

  -- When explicit `spec.outputs` is provided, prune any dead/unused trailing nodes via DCE
  -- (preserving aligned `nodeMeta` and `p2Nodes`) so unused nodes do not trip MemoryPlan dead-intermediate checks.
  let (finalNodes, finalMeta, finalP2) :=
    if spec.outputs.isEmpty then
      (aneNodes, nodeMeta, p2Nodes)
    else Id.run do
      let mut live : Array Bool := Array.replicate (nextVid + 1) false
      for ov in outVids do
        if ov < live.size then live := live.set! ov true
      for step in [:aneNodes.size] do
        let idx := aneNodes.size - 1 - step
        let nd := aneNodes[idx]!
        if nd.outputs.any (fun (v, _) => v < live.size && live[v]!) then
          for iv in nd.inputs do
            if iv < live.size then live := live.set! iv true
      let mut keptNodes : Array (IRNode AneOp) := #[]
      let mut keptMeta : Array AneNodeMeta := #[]
      for idx in [:aneNodes.size] do
        let nd := aneNodes[idx]!
        if nd.outputs.any (fun (v, _) => v < live.size && live[v]!) then
          keptNodes := keptNodes.push nd
          keptMeta := keptMeta.push (nodeMeta.getD idx {})
      let keptP2 := p2Nodes.filter fun (vid, _) => vid < live.size && live[vid]!
      return (keptNodes, keptMeta, keptP2)

  pure ({
    graph := {
      target := spec.target
      inputs := ssaInputs
      nodes := finalNodes
      outputs := outVids
    }
    defaultPlacement := spec.defaultPlacement
    nodeMeta := finalMeta
    inputShortNames := inShorts
    outputNames := outNames
    donations := spec.donations
  }, finalP2)

/-- Translate a `GraphSpec` JSON/struct DAG into a typed `AneProgram` (`SSAGraph AneOp`). -/
def graphSpecToAne (spec : GraphSpec) : Except String AneProgram :=
  (·.1) <$> graphSpecToAneWithP2 spec

/-- Convert a `CompiledMachineProgram` (L4 output) into the public `CompiledGraph` record. -/
def compiledMachineToGraph
    (cm : CompiledMachineProgram)
    (ane? : Option AneProgram := none) : CompiledGraph :=
  let mp := cm.machine
  let compiledNodes : Array CompiledGraphNode := mp.tasks.map fun mt =>
    let outLoc : TensorLocation := match resolveBufferStorage mp.buffers mt.output with
      | .ok (.surface surfIdx _ barSlot _ _ _) => .surface surfIdx barSlot
      | .ok (.l2 base bytes) => .l2 base bytes
      | .ok (.dramScratch off bytes) => .dram off bytes
      | .error _ => .dram 0 0
    {
      id := mt.name
      taskId := mt.id
      engine := mt.engine
      opKind := mt.opKind
      outDims := shape4DToDims mt.outShape
      outLocation := outLoc
      direct := mt.tilePlan.direct
      l2UseBytes := mt.tilePlan.l2Peak
    }
  let sAxis := (ane?.map (·.stripAxis)).getD 2
  {
    target := mp.target
    taskCount := mp.tasks.size
    scratchBytes := mp.scratchBytes
    l2PeakBytes := mp.l2PeakBytes
    kernelBytes := mp.kernelBytes
    stripCount := mp.stripCount
    stripHeight := mp.stripHeight
    stripAxis := sAxis
    requiresNonNaNInputs := mp.stripCount > 1 && sAxis == 3
    nodes := compiledNodes
    hwx := cm.hwx
    info := cm.info
    sections := cm.sections
    aneProgram := ane?
    machineProgram := some mp
  }

/-- Compile an arbitrary multi-task DAG (`1..256` tasks, `1..3` inputs, `1..3` outputs, `inputs + outputs <= 4`)
    through L2 (`AneIR`) → L3 (`MachineIR` + `MemoryPlan`) → L4 (`SyncAndEmit`) into a statically
    verified HWX binary and its 4 host-built Linux LOAD sections. -/
def compileGraph (spec : GraphSpec) : Except String CompiledGraph := do
  let (aneProg, p2Nodes) ← graphSpecToAneWithP2 spec
  let (finalAne, cm) ← compileAneProgramWithP2 aneProg p2Nodes spec.stripMode spec.allowWStrip
  pure (compiledMachineToGraph cm (some finalAne))

end Vane.Graph
