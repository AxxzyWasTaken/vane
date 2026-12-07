module

public import Vane.Ane.Types

public section

namespace Vane.Backend.Cascade

open Vane.Binary
open Vane.TaskStream
open Vane.Alloc
open Vane.Tiling
open Vane.View
open Vane.IR
open Vane.Ane

-- ============================================================================
-- L2 Pass: Vela-Style Rolling L2 Cascades in SSA (`SSAGraph AneOp`)
-- ============================================================================
--
-- Supports three pure SSA strip-cascade transformations before bufferization:
-- 1. Direct L2-only H-strip rolling cascade (`stripAxis = 2`):
--    Unrolls eligible spatial subgraphs (chains, input-skip DAGs, and multi-branch
--    DAGs with matching halo intervals, including multi-output graphs) into
--    interleaved strip-level `AneOp` tasks in strict topological order so L3
--    `Vane.Alloc.allocate` folds strip buffers into rolling/ping-pong physical L2
--    slots with 0 B DRAM scratch and shared `__KERN_0` (`weightGroupId`).
-- 2. Rolling halo-stitch H-strip cascade (`rollingHalo = true`):
--    Zero recomputed MACs on deep 3x3 stacks: each strip `s` of layer `L` computes
--    disjoint rows `[y0, y1)` exactly once, and micro-DMA `dmaView` halo stitching
--    concatenates strip `s-1`'s bottom halo row + strip `s` + strip `s+1`'s top row
--    only before 3x3 consumers (zero extra DMA on 1x1/PE/LUT where halo = 0).
-- 3. W/sequence stripping (`stripAxis = 3`) for `H = 1, W = seq_len` blocks:
--    Slices 64B-aligned W strips (`stripW % 32 == 0`) via `dmaView` (Surface->L2
--    input slice and L2->Surface output stitch), keeping all compute layers 100%
--    L2-resident (`scratchBytes == 0`).

/-- Configuration for the L2 rolling cascade pass. -/
structure CascadeConfig where
  stripMode : StripMode := .off
  /-- Enable rolling micro-DMA halo stitching (zero recomputed MACs) when direct
      halo overlap cannot fit or encounters an internal skip-halo mismatch. -/
  allowRollingHaloStitch : Bool := false
  /-- Enable W/sequence stripping for `H = 1, W = seq_len` blocks under `.auto`. -/
  allowSequenceWStrip : Bool := true
  deriving Repr, BEq, Inhabited

/-- Summary of a selected cascade schedule. -/
structure CascadePlan where
  axis : Nat            -- 2 = H, 3 = W
  stripSize : Nat
  numStrips : Nat
  fullExtent : Nat
  rollingHalo : Bool := false
  deriving Repr, BEq, Inhabited

-- ============================================================================
-- Pure Strip-Window & Halo Geometry Primitives (Shared with Formal Proofs)
-- ============================================================================

/-- Disjoint output row (or column) band `[lo, hi)` for strip `s` of extent `full` at strip size `step`. -/
@[expose] def stripOutBand (full step s : Nat) : Nat × Nat :=
  let lo := s * step
  (lo, min full (lo + step))

/-- Clamped input halo interval `[inLo, inHi)` required to produce output rows `[lo, hi)` with radius `rad`. -/
@[expose] def haloInBand (hFull rad lo hi : Nat) : Nat × Nat :=
  let inLo := if lo >= rad then lo - rad else 0
  let inHi := min hFull (hi + rad)
  (inLo, inHi)

/-- Top boundary zero-padding (`1` at top edge `outLo = 0`, `0` for interior/bottom strips). -/
@[expose] def stripPadTop (outLo : Nat) : Nat :=
  if outLo == 0 then 1 else 0

/-- Bottom boundary zero-padding (`1` at bottom edge `outHi = hFull`, `0` for top/interior strips). -/
@[expose] def stripPadBot (outHi hFull : Nat) : Nat :=
  if outHi == hFull then 1 else 0

/-- Compute cumulative wavefront lag per layer for rolling halo cascades:
    layer `0` has lag `0`, and each subsequent layer `l > 0` advances lag by `+1` iff `radii[l] > 0`. -/
def rollingHaloLayerLagsAux (radii : Array Nat) (l accLag : Nat) (acc : Array Nat) : Array Nat :=
  if h : l < radii.size then
    let nextLag := if l > 0 && radii[l] > 0 then accLag + 1 else accLag
    rollingHaloLayerLagsAux radii (l + 1) nextLag (acc.push nextLag)
  else
    acc
termination_by radii.size - l

/-- Cumulative wavefront lag array for `unrollRollingHaloCascade`. -/
def rollingHaloLayerLags (radii : Array Nat) : Array Nat :=
  rollingHaloLayerLagsAux radii 0 0 (Array.mkEmpty radii.size)

/-- Wavefront step at which layer `l` executes strip `s` under lag schedule `lags`. -/
def rollingHaloWave (lags : Array Nat) (l s : Nat) : Nat :=
  s + lags[l]!

-- ============================================================================
-- Geometry & Eligibility Helpers
-- ============================================================================

private def lookupShape (shMap : Array (ValueId × Shape4D)) (v : ValueId) (ctx : String) :
    Except String Shape4D := do
  match shMap.find? fun p => p.1 == v with
  | some (_, s) => pure s
  | none => throw s!"Cascade ({ctx}): missing shape for %{v}"

private def buildShapeMap (g : SSAGraph AneOp) : Except String (Array (ValueId × Shape4D)) := do
  let mut shMap : Array (ValueId × Shape4D) := #[]
  for (vid, nm, ty) in g.inputs do
    shMap := shMap.push (vid, ← tensorTypeToShape4D ty s!"input '{nm}'")
  for nd in g.nodes do
    for (ov, oty) in nd.outputs do
      shMap := shMap.push (ov, ← tensorTypeToShape4D oty s!"node '{nd.name}'")
  pure shMap

/-- Map each SSA value to either `.inl inputIdx` or `.inr nodeIdx`. -/
private def buildProducerMap (g : SSAGraph AneOp) : Array (ValueId × Sum Nat Nat) := Id.run do
  let mut m : Array (ValueId × Sum Nat Nat) := #[]
  for i in [:g.inputs.size] do
    m := m.push (g.inputs[i]!.1, .inl i)
  for ni in [:g.nodes.size] do
    for (ov, _) in g.nodes[ni]!.outputs do
      m := m.push (ov, .inr ni)
  return m

private def lookupProd (pm : Array (ValueId × Sum Nat Nat)) (v : ValueId) : Option (Sum Nat Nat) :=
  (pm.find? fun p => p.1 == v).map Prod.snd

/-- Reverse halo propagation across the DAG for an output row band `[y0, y1)` on ALL graph outputs.
    Returns `(outIntervals, inIntervals)` per node `0..M-1`. -/
def propagateStripIntervals
    (g : SSAGraph AneOp) (radii : Array Nat) (hFull y0 y1 : Nat) :
    Except String (Array (Nat × Nat) × Array (Nat × Nat)) := do
  let m := g.nodes.size
  if y0 >= y1 || y1 > hFull then
    throw s!"invalid strip row band [{y0}, {y1}) for H={hFull}"
  let pm := buildProducerMap g
  let mut reqOut : Array (Option (Nat × Nat)) := Array.replicate m none
  let mut reqIn : Array (Nat × Nat) := Array.replicate m (0, 0)

  for ov in g.outputs do
    match lookupProd pm ov with
    | some (.inr ni) =>
      reqOut := reqOut.set! ni (some (y0, y1))
    | _ =>
      throw "spatial strip fusion: graph output must be produced by a node"

  for step in [:m] do
    let u := m - 1 - step
    let some (lo, hi) := reqOut[u]!
      | throw s!"spatial strip fusion: node '{g.nodes[u]!.name}' is unreachable from output"
    let rad := radii[u]!
    let (inLo, inHi) := haloInBand hFull rad lo hi
    if inLo >= inHi then
      throw s!"spatial strip fusion: empty input interval [{inLo}, {inHi}) on node '{g.nodes[u]!.name}'"
    reqIn := reqIn.set! u (inLo, inHi)
    for iv in g.nodes[u]!.inputs do
      match lookupProd pm iv with
      | some (.inl _) => pure ()
      | some (.inr prodIdx) =>
        match reqOut[prodIdx]! with
        | none =>
          reqOut := reqOut.set! prodIdx (some (inLo, inHi))
        | some (prevLo, prevHi) =>
          if prevLo != inLo || prevHi != inHi then
            throw s!"spatial strip fusion ineligible: skip-halo interval mismatch on internal node '{g.nodes[prodIdx]!.name}' (consumer '{g.nodes[u]!.name}' requires [{inLo}, {inHi}), another consumer requires [{prevLo}, {prevHi}))"
      | none =>
        throw s!"spatial strip fusion: unknown input %{iv} on node '{g.nodes[u]!.name}'"

  let mut outIntervals : Array (Nat × Nat) := Array.mkEmpty m
  for u in [:m] do
    match reqOut[u]! with
    | some iv => outIntervals := outIntervals.push iv
    | none => throw s!"spatial strip fusion: node '{g.nodes[u]!.name}' missing interval"
  pure (outIntervals, reqIn)

/-- Check whether an `AneProgram` is eligible for spatial H-strip cascading.
    Returns `(hFull, wFull, radii, maxTasks)`. -/
def checkHStripEligible (prog : AneProgram) : Except String (Nat × Nat × Array Nat × Nat) := do
  let g := prog.graph
  let m := g.nodes.size
  if m == 0 then
    throw "spatial strip fusion ineligible: graph has 0 nodes"
  -- Reject duplicate graph output ValueIds so each node maps cleanly to at most one output slot
  for i in [:g.outputs.size] do
    for j in [i + 1 : g.outputs.size] do
      if g.outputs[i]! == g.outputs[j]! then
        throw "spatial strip fusion ineligible: duplicate graph output ValueIds"
  let shMap ← buildShapeMap g
  let in0Sh ← lookupShape shMap g.inputs[0]!.1 "in0"
  let hFull := in0Sh.h
  let wFull := in0Sh.w
  if hFull <= 1 then
    throw s!"spatial strip fusion ineligible: input height H={hFull} must be > 1"
  for (iv, nm, _) in g.inputs do
    let s ← lookupShape shMap iv nm
    if s.h != hFull || s.w != wFull then
      throw s!"spatial strip fusion ineligible: input '{nm}' shape ({s.h}x{s.w}) != ({hFull}x{wFull})"

  let mut radii : Array Nat := Array.mkEmpty m
  for ni in [:m] do
    let nd := g.nodes[ni]!
    let outSh ← lookupShape shMap nd.outputs[0]!.1 nd.name
    let rad ← match nd.op with
      | .neConv kh kw sh sw pad _ _ _ _ _ _ _ _ _ hx vy edgePad =>
        if hx != 1 || vy != 1 || edgePad then
          throw s!"spatial strip fusion ineligible: node '{nd.name}' phase-conv/edge-pad is not supported by spatial H-strip fusion"
        else if kh == 1 && kw == 1 && sh == 1 && sw == 1 then
          if outSh.w != wFull then
            throw s!"spatial strip fusion ineligible: node '{nd.name}' width {outSh.w} != {wFull}"
          pure 0
        else if kh == 3 && kw == 3 && sh == 1 && sw == 1 && pad == .same then
          if outSh.w != wFull then
            throw s!"spatial strip fusion ineligible: node '{nd.name}' width {outSh.w} != {wFull}"
          pure 1
        else
          throw s!"spatial strip fusion ineligible: node '{nd.name}' conv{kh}x{kw} requires stride=1 and pad=same (got stride={sh}x{sw}, pad={pad.name})"
      | .pe (.unary _) _ =>
        if outSh.w != wFull then
          throw s!"spatial strip fusion ineligible: node '{nd.name}' width {outSh.w} != {wFull}"
        pure 0
      | .pe (.binary _ _) _ =>
        let s1 ← lookupShape shMap nd.inputs[0]! nd.name
        let s2 ← lookupShape shMap nd.inputs[1]! nd.name
        if s1.h != hFull || s1.w != wFull || s2.h != hFull || s2.w != wFull ||
           outSh.h != hFull || outSh.w != wFull then
          throw s!"spatial strip fusion ineligible: node '{nd.name}' pe2 broadcast inputs are not supported"
        pure 0
      | .neAct (.act _) _ _ =>
        if outSh.w != wFull then
          throw s!"spatial strip fusion ineligible: node '{nd.name}' width {outSh.w} != {wFull}"
        pure 0
      | .pe (.pool ..) _ | .neAct (.nePool ..) _ _ =>
        throw s!"spatial strip fusion ineligible: node '{nd.name}' pool operation is not supported by spatial H-strip fusion"
      | .pe (.reduce ..) _ | .neAct (.channelReduce ..) _ _ =>
        throw s!"spatial strip fusion ineligible: node '{nd.name}' reduce operation is not supported by spatial H-strip fusion"
      | .dmaView _ _ =>
        throw s!"spatial strip fusion ineligible: node '{nd.name}' view operation is not supported by spatial H-strip fusion"
      | .neMatmul .. =>
        throw s!"spatial strip fusion ineligible: node '{nd.name}' matmul operation is not supported by spatial H-strip fusion"
    radii := radii.push rad

  -- Probe skip-halo exact interval match on top and interior 1-row bands
  let _ ← propagateStripIntervals g radii hFull 0 1
  let mid := hFull / 2
  let _ ← propagateStripIntervals g radii hFull mid (mid + 1)

  let anyKern := g.nodes.any fun nd => nd.op.usesKernel
  let maxTasks := if anyKern then 255 else 256
  pure (hFull, wFull, radii, maxTasks)

/-- Estimate peak live L2 bytes across all tasks of a single strip (or unstripped graph)
    using `Vane.Alloc.allocate` over exact intermediate lifetimes plus conservative staging headroom. -/
def estimateGraphL2Bytes (g : SSAGraph AneOp) (shMap : Array (ValueId × Shape4D))
    (nodeHOverride? : Option (Array Nat) := none) : Nat := Id.run do
  let m := g.nodes.size
  if m == 0 then return 0
  let pm := buildProducerMap g
  let mut lastUse : Array Nat := Array.replicate m 0
  for ni in [:m] do
    for iv in g.nodes[ni]!.inputs do
      if let some (.inr p) := lookupProd pm iv then
        lastUse := lastUse.set! p (max lastUse[p]! ni)
  let mut isOut : Array Bool := Array.replicate m false
  for ov in g.outputs do
    if let some (.inr p) := lookupProd pm ov then
      isOut := isOut.set! p true

  let shapeAt := fun (ni : Nat) =>
    let baseSh := (shMap.find? fun p => p.1 == g.nodes[ni]!.outputs[0]!.1).map Prod.snd |>.getD { n := 1, c := 1, h := 1, w := 1 }
    match nodeHOverride? with
    | some hs => { baseSh with h := hs.getD ni baseSh.h }
    | none => baseSh

  let mut liveBufs : List LiveBuf := []
  for ni in [:m] do
    if !isOut[ni]! && lastUse[ni]! > ni then
      let sh := shapeAt ni
      liveBufs := {
        id := ni
        bytes := l2ResidentBytes4D sh
        first := ni
        last := lastUse[ni]!
        priority := lastUse[ni]! - ni
      } :: liveBufs
  let placed := allocate true liveBufs
  let residentTop := topOf placed
  -- Also estimate max staging for first/last tasks (surface DMA staging)
  let mut peak := residentTop
  for ni in [:m] do
    let liveAtT := (liveAt placed ni).foldl (fun acc r => max acc r.hi) 0
    let nd := g.nodes[ni]!
    let outSh := shapeAt ni
    -- Conservative staging estimate for surface-connected tasks (tileHeight >= 1, up to 3 rows for 3x3)
    let mut stageExtra : Nat := 0
    for iv in nd.inputs do
      if let some (.inl _) := lookupProd pm iv then
        let inSh := (shMap.find? fun p => p.1 == iv).map Prod.snd |>.getD outSh
        let rows := match nd.op with
          | .neConv 3 3 .. => min 3 (match nodeHOverride? with | some hs => hs.getD ni inSh.h | none => inSh.h)
          | _ => 1
        let chs := 2 * min (alignUp inSh.w 8) 128
        stageExtra := stageExtra + alignUp (rows * inSh.c * chs) 64
    if isOut[ni]! then
      stageExtra := stageExtra + 65536 -- conservative direct/staged output headroom
    peak := max peak (liveAtT + stageExtra)
  return peak

/-- Unroll an `AneProgram` into an interleaved strip-level `SSAGraph AneOp` at strip height `hOut`
    (direct L2-only H-strip rolling cascade). Every strip `s` emits layers `0..M-1` in strict
    topological order, preserving `weightGroupId` for zero kernel duplication! -/
def unrollHStripCascade (prog : AneProgram) (hFull : Nat) (radii : Array Nat)
    (maxTasks hOut : Nat) : Except String AneProgram := do
  if hOut == 0 then
    throw "strip height must be >= 1"
  let g := prog.graph
  let m := g.nodes.size
  let sCount := ceilDiv hFull hOut
  let pm := buildProducerMap g
  -- Account for per-strip `pack_out` tasks that `MemoryPlan` will insert for non-direct multi-outputs
  let extraPackPerStrip : Nat :=
    if g.outputs.size < 2 then 0
    else (Array.range g.outputs.size).foldl (fun (acc : Nat) oi =>
      let ov := g.outputs[oi]!
      let isDirect := match lookupProd pm ov with
        | some (.inr ni) =>
          let hasDown := g.nodes.any fun nd => nd.inputs.contains ov
          match g.nodes[ni]!.op with
          | .neConv 1 1 1 1 .. => !hasDown
          | .dmaView .. => !hasDown
          | _ => false
        | _ => false
      if isDirect then acc else acc + 1) 0
  let totalTasks := sCount * (m + extraPackPerStrip)
  if totalTasks > maxTasks then
    throw s!"strip height {hOut} expands {m} nodes (+{extraPackPerStrip} pack_out/strip) across {sCount} strips to {totalTasks} tasks, exceeding limit {maxTasks}"

  let shMap ← buildShapeMap g

  -- Map each node index to its graph output index (if it produces a graph output)
  let mut nodeOutIdx : Array (Option Nat) := Array.replicate m none
  for oi in [:g.outputs.size] do
    if let some (.inr ni) := lookupProd pm g.outputs[oi]! then
      nodeOutIdx := nodeOutIdx.set! ni (some oi)

  let mut nextVid : ValueId := g.inputs.foldl (fun acc e => max acc (e.1 + 1)) 0
  let mut newNodes : Array (IRNode AneOp) := Array.mkEmpty totalTasks
  let mut newMeta : Array AneNodeMeta := Array.mkEmpty totalTasks
  -- Keep the last strip's output ValueId per graph output (and mark ALL strips' output nodes via stripOutputIdx?)
  let mut finalOutVids : Array ValueId := Array.replicate g.outputs.size 0

  for s in [:sCount] do
    let (y0, y1) := stripOutBand hFull hOut s
    let suffix := if sCount > 1 then s!"_s{s}" else ""
    let (outIntervals, inIntervals) ← propagateStripIntervals g radii hFull y0 y1
    let mut stripVidMap : Array ValueId := Array.replicate m 0

    for l in [:m] do
      let nd := g.nodes[l]!
      let origMeta := prog.getNodeMeta l
      let (outLo, outHi) := outIntervals[l]!
      let (inLo, _inHi) := inIntervals[l]!
      let outH := outHi - outLo
      let origOutSh ← lookupShape shMap nd.outputs[0]!.1 nd.name
      let stripOutSh : Shape4D := { origOutSh with h := outH }

      let newOp : AneOp := match nd.op with
        | .neConv kh kw sh sw _ mode cin cout w b act til wgId lbl hx vy edgePad =>
          if kh == 1 && kw == 1 then
            .neConv 1 1 sh sw .same mode cin cout w b act til wgId lbl hx vy edgePad
          else
            let pt := stripPadTop outLo
            let pb := stripPadBot outHi hFull
            .neConv 3 3 sh sw (.strip pt pb) mode cin cout w b act til wgId lbl hx vy edgePad
        | other => other

      let newInps : Array ValueId := nd.inputs.map fun iv =>
        match lookupProd pm iv with
        | some (.inl _) => iv
        | some (.inr pIdx) => stripVidMap[pIdx]!
        | none => iv

      let isSrcInput := fun (slot : Nat) =>
        match nd.inputs[slot]? with
        | some iv => match lookupProd pm iv with | some (.inl _) => true | _ => false
        | none => false

      let src1Win : AneSurfaceWindow :=
        if isSrcInput 0 then { rowOffset := inLo, fullH := hFull } else {}
      let src2Win : AneSurfaceWindow :=
        if isSrcInput 1 then { rowOffset := inLo, fullH := hFull } else {}
      let resWin : AneSurfaceWindow :=
        if nodeOutIdx[l]!.isSome then { rowOffset := outLo, fullH := hFull } else {}

      let newVid := nextVid; nextVid := nextVid + 1
      stripVidMap := stripVidMap.set! l newVid

      let nodeName := if suffix.isEmpty then nd.name else s!"{nd.name}{suffix}"
      newNodes := newNodes.push {
        name := nodeName
        op := newOp
        inputs := newInps
        outputs := #[(newVid, shape4DToTensorType stripOutSh)]
      }
      newMeta := newMeta.push {
        logicalId := if origMeta.logicalId.isEmpty then nd.name else origMeta.logicalId
        outPlacement := origMeta.outPlacement
        src1Win := src1Win
        src2Win := src2Win
        resWin := resWin
        stripOutputIdx? := nodeOutIdx[l]!
      }
      if let some oi := nodeOutIdx[l]! then
        finalOutVids := finalOutVids.set! oi newVid

  pure {
    prog with
    graph := { g with nodes := newNodes, outputs := finalOutVids }
    nodeMeta := newMeta
    stripCount := sCount
    stripHeight := min hOut hFull
    stripAxis := 2
  }

/-- Build a single interior strip `AneProgram` covering output rows `[y0, y1)` of a `hFull`-row
    frame. Used by auto-strip selection to probe exact `planMemory` L2/DRAM behavior on one
    representative interior strip in O(M) time. -/
def buildSingleInteriorStripAne (prog : AneProgram) (hFull : Nat) (radii : Array Nat)
    (y0 y1 : Nat) : Except String AneProgram := do
  let g := prog.graph
  let m := g.nodes.size
  let shMap ← buildShapeMap g
  let pm := buildProducerMap g
  let (outIntervals, inIntervals) ← propagateStripIntervals g radii hFull y0 y1
  let mut nodeOutIdx : Array (Option Nat) := Array.replicate m none
  for oi in [:g.outputs.size] do
    if let some (.inr ni) := lookupProd pm g.outputs[oi]! then
      nodeOutIdx := nodeOutIdx.set! ni (some oi)

  let mut nextVid : ValueId := g.inputs.foldl (fun acc e => max acc (e.1 + 1)) 0
  let mut newNodes : Array (IRNode AneOp) := Array.mkEmpty m
  let mut newMeta : Array AneNodeMeta := Array.mkEmpty m
  let mut stripVidMap : Array ValueId := Array.replicate m 0
  let mut finalOutVids : Array ValueId := Array.replicate g.outputs.size 0

  for l in [:m] do
    let nd := g.nodes[l]!
    let origMeta := prog.getNodeMeta l
    let (outLo, outHi) := outIntervals[l]!
    let (inLo, _) := inIntervals[l]!
    let outH := outHi - outLo
    let origOutSh ← lookupShape shMap nd.outputs[0]!.1 nd.name
    let stripOutSh : Shape4D := { origOutSh with h := outH }
    let newOp : AneOp := match nd.op with
      | .neConv kh kw sh sw _ mode cin cout w b act til wgId lbl hx vy edgePad =>
        if kh == 1 && kw == 1 then
          .neConv 1 1 sh sw .same mode cin cout w b act til wgId lbl hx vy edgePad
        else
          let pt := if outLo == 0 then 1 else 0
          let pb := if outHi == hFull then 1 else 0
          .neConv 3 3 sh sw (.strip pt pb) mode cin cout w b act til wgId lbl hx vy edgePad
      | other => other
    let newInps : Array ValueId := nd.inputs.map fun iv =>
      match lookupProd pm iv with
      | some (.inl _) => iv
      | some (.inr pIdx) => stripVidMap[pIdx]!
      | none => iv
    let isSrcInput := fun (slot : Nat) =>
      match nd.inputs[slot]? with
      | some iv => match lookupProd pm iv with | some (.inl _) => true | _ => false
      | none => false
    let src1Win : AneSurfaceWindow := if isSrcInput 0 then { rowOffset := inLo, fullH := hFull } else {}
    let src2Win : AneSurfaceWindow := if isSrcInput 1 then { rowOffset := inLo, fullH := hFull } else {}
    let resWin : AneSurfaceWindow := if nodeOutIdx[l]!.isSome then { rowOffset := outLo, fullH := hFull } else {}
    let nv := nextVid; nextVid := nextVid + 1
    stripVidMap := stripVidMap.set! l nv
    newNodes := newNodes.push {
      name := nd.name, op := newOp, inputs := newInps, outputs := #[(nv, shape4DToTensorType stripOutSh)]
    }
    newMeta := newMeta.push {
      logicalId := if origMeta.logicalId.isEmpty then nd.name else origMeta.logicalId
      outPlacement := origMeta.outPlacement
      src1Win := src1Win, src2Win := src2Win, resWin := resWin
      stripOutputIdx? := nodeOutIdx[l]!
    }
    if let some oi := nodeOutIdx[l]! then
      finalOutVids := finalOutVids.set! oi nv

  pure {
    prog with
    graph := { g with nodes := newNodes, outputs := finalOutVids }
    nodeMeta := newMeta
    stripCount := 1
    stripHeight := y1 - y0
    stripAxis := 2
  }

-- ============================================================================
-- True Zero-Recompute Rolling Halo-Stitch Cascade (Micro-DMA Halo Reuse)
-- ============================================================================

/-- Check whether an `AneProgram` is a linear chain of H-preserving ops (`neConv` 1x1/3x3-s1-same,
    `pe` unary, `neAct`) suitable for zero-recompute rolling halo-stitch cascading. -/
def checkRollingHaloChainEligible (prog : AneProgram) : Except String (Nat × Nat × Array Nat) := do
  let g := prog.graph
  let m := g.nodes.size
  if m < 2 || g.inputs.size != 1 || g.outputs.size != 1 then
    throw "rolling halo cascade requires single-input single-output chain with >= 2 layers"
  let shMap ← buildShapeMap g
  let in0Sh ← lookupShape shMap g.inputs[0]!.1 "in0"
  let hFull := in0Sh.h; let wFull := in0Sh.w
  if hFull < 4 then
    throw s!"rolling halo cascade requires H >= 4, got H={hFull}"
  let mut radii : Array Nat := Array.mkEmpty m
  let mut prevVid := g.inputs[0]!.1
  for ni in [:m] do
    let nd := g.nodes[ni]!
    if nd.inputs.size != 1 || nd.inputs[0]! != prevVid then
      throw s!"rolling halo cascade: node '{nd.name}' breaks linear chain"
    let outSh ← lookupShape shMap nd.outputs[0]!.1 nd.name
    if outSh.h != hFull || outSh.w != wFull then
      throw s!"rolling halo cascade: node '{nd.name}' changes spatial dims"
    let rad ← match nd.op with
      | .neConv 1 1 1 1 .same _ _ _ _ _ _ _ _ _ 1 1 false => pure 0
      | .neConv 3 3 1 1 .same _ _ _ _ _ _ _ _ _ 1 1 false => pure 1
      | .pe (.unary _) _ => pure 0
      | .neAct (.act _) _ _ => pure 0
      | _ => throw s!"rolling halo cascade: unsupported op on node '{nd.name}'"
    radii := radii.push rad
    prevVid := nd.outputs[0]!.1
  if prevVid != g.outputs[0]! then
    throw "rolling halo cascade: final node does not match graph output"
  pure (hFull, wFull, radii)

/-- Unroll a chain with **zero recomputed MACs** on 3x3 layers:
    each strip `s` of layer `L` computes disjoint rows `[y0, y1)` exactly once, and when
    layer `L+1` is a 3x3 conv (`rad = 1`), emits micro-DMA `dmaView` halo stitch tasks
    combining strip `s-1`'s bottom row + strip `s` + strip `s+1`'s top row into a contiguous
    stitched buffer (zero extra DMA when `rad = 0` on 1x1/PE/LUT!). -/
def unrollRollingHaloCascade (prog : AneProgram) (hOut : Nat) : Except String AneProgram := do
  let (hFull, wFull, radii) ← checkRollingHaloChainEligible prog
  if hOut < 2 then
    throw "rolling halo cascade requires stripHeight >= 2"
  let g := prog.graph
  let m := g.nodes.size
  let shMap ← buildShapeMap g
  let sCount := ceilDiv hFull hOut
  if sCount <= 1 then
    return prog

  let mut nextVid : ValueId := g.inputs.foldl (fun acc e => max acc (e.1 + 1)) 0
  let mut newNodes : Array (IRNode AneOp) := #[]
  let mut newMeta : Array AneNodeMeta := #[]

  -- Compute per-strip disjoint row ranges `[(y0, y1)]`
  let stripBounds : Array (Nat × Nat) := Array.ofFn (n := sCount) fun s =>
    stripOutBand hFull hOut s.val

  -- `produced[l][s]` = SSA ValueId for strip `s` of layer `l` (valid once produced)
  -- Emit in wavefront order so strip `s` of layer `l` runs as soon as strips `s-1, s, s+1` of `l-1` exist!
  let mut produced : Array (Array ValueId) := Array.replicate m (Array.replicate sCount 0)
  let mut finalOutVid : ValueId := 0

  -- Layer-wavefront schedule: advance layer 0 by 1 strip ahead of each 3x3 layer
  -- Total wavefront steps = sCount + sum(radii)
  let lag : Array Nat := rollingHaloLayerLags radii
  let accLag : Nat := if m > 0 then lag[m - 1]! else 0
  let totalWaves := sCount + accLag

  for wave in [:totalWaves] do
    for l in [:m] do
      if wave >= lag[l]! && wave - lag[l]! < sCount then
        let s := wave - lag[l]!
        let (y0, y1) := stripBounds[s]!
        let stripH := y1 - y0
        let nd := g.nodes[l]!
        let origMeta := prog.getNodeMeta l
        let origOutSh ← lookupShape shMap nd.outputs[0]!.1 nd.name
        let stripOutSh : Shape4D := { origOutSh with h := stripH }
        let isLastLayer := l + 1 == m

        let (effInVid, src1Win) ←
          if l == 0 then
            let rad := radii[0]!
            let (inLo, _) := haloInBand hFull rad y0 y1
            pure (g.inputs[0]!.1, ({ rowOffset := inLo, fullH := hFull } : AneSurfaceWindow))
          else if radii[l]! == 0 then
            -- Zero halo -> ZERO extra DMA! Direct L2 feed from strip `s` of layer `l - 1`!
            pure (produced[l - 1]![s]!, ({} : AneSurfaceWindow))
          else
            -- 3x3 consumer reading from layer `l - 1`: stitch `[prev_bottom?, curr_strip, next_top?]`
            let prevOutSh ← lookupShape shMap g.nodes[l - 1]!.outputs[0]!.1 nd.name
            let cIn := prevOutSh.c
            let hasPrev := s > 0
            let hasNext := s + 1 < sCount
            let stitchH := (if hasPrev then 1 else 0) + stripH + (if hasNext then 1 else 0)
            let stitchSh : Shape4D := { n := 1, c := cIn, h := stitchH, w := wFull }
            let mut stitchInputs : Array ValueId := #[]
            let mut stitchShapes : Array Shape4D := #[]
            if hasPrev then
              let (_, prevY1) := stripBounds[s - 1]!
              let (prevY0, _) := stripBounds[s - 1]!
              let prevH := prevY1 - prevY0
              let prevFullSh : Shape4D := { n := 1, c := cIn, h := prevH, w := wFull }
              let vpSlice ← planSlice prevFullSh #[0, 0, prevH - 1, 0] #[1, cIn, prevH, wFull] #[1, 1, 1, 1]
              let haloTopVid := nextVid; nextVid := nextVid + 1
              newNodes := newNodes.push {
                name := s!"{nd.name}_s{s}_halo_top"
                op := .dmaView (dmaViewSpecFromPlan prevFullSh vpSlice) "halo_slice"
                inputs := #[produced[l - 1]![s - 1]!]
                outputs := #[(haloTopVid, shape4DToTensorType vpSlice.outShape)]
              }
              newMeta := newMeta.push { logicalId := nd.name, outPlacement := none }
              stitchInputs := stitchInputs.push haloTopVid
              stitchShapes := stitchShapes.push vpSlice.outShape
            stitchInputs := stitchInputs.push produced[l - 1]![s]!
            stitchShapes := stitchShapes.push { n := 1, c := cIn, h := stripH, w := wFull }
            if hasNext then
              let (nextY0, nextY1) := stripBounds[s + 1]!
              let nextH := nextY1 - nextY0
              let nextFullSh : Shape4D := { n := 1, c := cIn, h := nextH, w := wFull }
              let vpSlice ← planSlice nextFullSh #[0, 0, 0, 0] #[1, cIn, 1, wFull] #[1, 1, 1, 1]
              let haloBotVid := nextVid; nextVid := nextVid + 1
              newNodes := newNodes.push {
                name := s!"{nd.name}_s{s}_halo_bot"
                op := .dmaView (dmaViewSpecFromPlan nextFullSh vpSlice) "halo_slice"
                inputs := #[produced[l - 1]![s + 1]!]
                outputs := #[(haloBotVid, shape4DToTensorType vpSlice.outShape)]
              }
              newMeta := newMeta.push { logicalId := nd.name, outPlacement := none }
              stitchInputs := stitchInputs.push haloBotVid
              stitchShapes := stitchShapes.push vpSlice.outShape
            let stitchedVid := nextVid; nextVid := nextVid + 1
            let concatDesc := dmaViewSpecFromConcat stitchShapes 2 stitchSh (aliasable := false)
            newNodes := newNodes.push {
              name := s!"{nd.name}_s{s}_halo_stitch"
              op := .dmaView concatDesc "halo_stitch"
              inputs := stitchInputs
              outputs := #[(stitchedVid, shape4DToTensorType stitchSh)]
            }
            newMeta := newMeta.push { logicalId := nd.name, outPlacement := none }
            pure (stitchedVid, ({} : AneSurfaceWindow))

        let newOp : AneOp := match nd.op with
          | .neConv 3 3 sh sw _ mode cin cout w b act til wgId lbl hx vy edgePad =>
            let pt := stripPadTop y0
            let pb := stripPadBot y1 hFull
            .neConv 3 3 sh sw (.strip pt pb) mode cin cout w b act til wgId lbl hx vy edgePad
          | other => other

        let outVid := nextVid; nextVid := nextVid + 1
        produced := produced.set! l (produced[l]!.set! s outVid)
        let resWin : AneSurfaceWindow := if isLastLayer then { rowOffset := y0, fullH := hFull } else {}
        newNodes := newNodes.push {
          name := s!"{nd.name}_s{s}"
          op := newOp
          inputs := #[effInVid]
          outputs := #[(outVid, shape4DToTensorType stripOutSh)]
        }
        newMeta := newMeta.push {
          logicalId := if origMeta.logicalId.isEmpty then nd.name else origMeta.logicalId
          outPlacement := origMeta.outPlacement
          src1Win := src1Win
          resWin := resWin
          stripOutputIdx? := if isLastLayer then some 0 else none
        }
        if isLastLayer then
          finalOutVid := outVid

  -- Enforce hardware task-count limit (counting expanded `halo_stitch` concat copies!)
  let anyKern := g.nodes.any fun nd => nd.op.usesKernel
  let maxTasks := if anyKern then 255 else 256
  let expandedTasks : Nat := newNodes.foldl (fun (acc : Nat) nd =>
    match nd.op with
    | .dmaView desc _ =>
      if desc.concatAxis?.isSome && !desc.aliasable then acc + nd.inputs.size else acc + 1
    | _ => acc + 1) 0
  if expandedTasks > maxTasks then
    throw s!"rolling halo cascade at stripHeight={hOut} expands to {expandedTasks} tasks, exceeding limit {maxTasks}"

  pure {
    prog with
    graph := { g with nodes := newNodes, outputs := #[finalOutVid] }
    nodeMeta := newMeta
    stripCount := sCount
    stripHeight := min hOut hFull
    stripAxis := 2
  }

-- ============================================================================
-- W/Sequence Stripping for `H = 1, W = seq_len` Blocks (`stripAxis = 3`)
-- ============================================================================

/-- Check whether an `AneProgram` is a pointwise `H = 1, W = seq_len` block eligible for
    64B-aligned W/sequence stripping (`stripW % 32 == 0`). -/
def checkWStripEligible (prog : AneProgram) : Except String (Nat × Nat) := do
  let g := prog.graph
  let m := g.nodes.size
  if m == 0 then
    throw "W-strip ineligible: graph has 0 nodes"
  for i in [:g.outputs.size] do
    for j in [i + 1 : g.outputs.size] do
      if g.outputs[i]! == g.outputs[j]! then
        throw "W-strip ineligible: duplicate graph output ValueIds"
  let shMap ← buildShapeMap g
  let in0Sh ← lookupShape shMap g.inputs[0]!.1 "in0"
  if in0Sh.h != 1 || in0Sh.w <= 32 then
    throw s!"W-strip ineligible: requires H=1 and W>32, got {in0Sh.h}x{in0Sh.w}"
  let wFull := in0Sh.w
  for (iv, nm, _) in g.inputs do
    let s ← lookupShape shMap iv nm
    if s.h != 1 || s.w != wFull then
      throw s!"W-strip ineligible: input '{nm}' shape ({s.h}x{s.w}) != (1x{wFull})"
  for nd in g.nodes do
    let outSh ← lookupShape shMap nd.outputs[0]!.1 nd.name
    if outSh.h != 1 || outSh.w != wFull then
      throw s!"W-strip ineligible: node '{nd.name}' output shape ({outSh.h}x{outSh.w}) != (1x{wFull})"
    match nd.op with
    | .neConv 1 1 1 1 .same _ _ _ _ _ _ _ _ _ 1 1 false => pure ()
    | .pe (.unary _) _ => pure ()
    | .pe (.binary _ _) _ =>
      let s1 ← lookupShape shMap nd.inputs[0]! nd.name
      let s2 ← lookupShape shMap nd.inputs[1]! nd.name
      if s1.h != 1 || s1.w != wFull || s2.h != 1 || s2.w != wFull then
        throw s!"W-strip ineligible: node '{nd.name}' broadcast pe2 not supported"
    | .neAct (.act _) _ _ => pure ()
    | _ =>
      throw s!"W-strip ineligible: op on node '{nd.name}' not pointwise along W"
  let anyKern := g.nodes.any fun nd => nd.op.usesKernel
  let maxTasks := if anyKern then 255 else 256
  pure (wFull, maxTasks)

/-- Unroll a pointwise `H = 1, W = seq_len` block into interleaved 64B-aligned W strips
    using `dmaView` input slices (`Surface -> L2`) and output stitches (`L2 -> Surface`)
    so all intermediate compute layers stay 100% L2-resident (`scratchBytes == 0`)! -/
def unrollWStripCascade (prog : AneProgram) (stripW : Nat) : Except String AneProgram := do
  let (wFull, maxTasks) ← checkWStripEligible prog
  if stripW == 0 || stripW % 32 != 0 then
    throw s!"W-strip width {stripW} must be a positive multiple of 32 (64B DMA alignment)"
  let g := prog.graph
  let m := g.nodes.size
  let sCount := ceilDiv wFull stripW
  if sCount <= 1 then
    return prog
  -- Each strip emits: (#inputs slice views) + m compute nodes + (#outputs stitch views)
  let tasksPerStrip := g.inputs.size + m + g.outputs.size
  if sCount * tasksPerStrip > maxTasks then
    throw s!"W-strip width {stripW} expands to {sCount * tasksPerStrip} tasks, exceeding limit {maxTasks}"

  let shMap ← buildShapeMap g
  let pm := buildProducerMap g
  let mut nextVid : ValueId := g.inputs.foldl (fun acc e => max acc (e.1 + 1)) 0
  let mut newNodes : Array (IRNode AneOp) := Array.mkEmpty (sCount * tasksPerStrip)
  let mut newMeta : Array AneNodeMeta := Array.mkEmpty (sCount * tasksPerStrip)
  let mut finalOutVids : Array ValueId := Array.replicate g.outputs.size 0

  for s in [:sCount] do
    let (w0, w1) := stripOutBand wFull stripW s
    let curW := w1 - w0
    -- 1. Slice each graph input along W [w0, w1) via dmaView (Surface -> L2!)
    let mut slicedInVids : Array ValueId := Array.mkEmpty g.inputs.size
    for ii in [:g.inputs.size] do
      let (inVid, inNm, _) := g.inputs[ii]!
      let inSh ← lookupShape shMap inVid inNm
      let vpSlice ← planSlice inSh #[0, 0, 0, w0] #[1, inSh.c, 1, w1] #[1, 1, 1, 1]
      let sv := nextVid; nextVid := nextVid + 1
      newNodes := newNodes.push {
        name := s!"{inNm}_wslice_s{s}"
        op := .dmaView (dmaViewSpecFromPlan inSh vpSlice) "w_slice"
        inputs := #[inVid]
        outputs := #[(sv, shape4DToTensorType vpSlice.outShape)]
      }
      newMeta := newMeta.push { logicalId := inNm, outPlacement := some .l2 }
      slicedInVids := slicedInVids.push sv

    -- 2. Emit all m compute layers on width `curW` in L2
    let mut stripVidMap : Array ValueId := Array.replicate m 0
    for l in [:m] do
      let nd := g.nodes[l]!
      let origMeta := prog.getNodeMeta l
      let origOutSh ← lookupShape shMap nd.outputs[0]!.1 nd.name
      let stripOutSh : Shape4D := { origOutSh with w := curW }
      let newInps : Array ValueId := nd.inputs.map fun iv =>
        match lookupProd pm iv with
        | some (.inl ii) => slicedInVids[ii]!
        | some (.inr pIdx) => stripVidMap[pIdx]!
        | none => iv
      let nv := nextVid; nextVid := nextVid + 1
      stripVidMap := stripVidMap.set! l nv
      newNodes := newNodes.push {
        name := s!"{nd.name}_ws{s}"
        op := nd.op
        inputs := newInps
        outputs := #[(nv, shape4DToTensorType stripOutSh)]
      }
      newMeta := newMeta.push {
        logicalId := if origMeta.logicalId.isEmpty then nd.name else origMeta.logicalId
        outPlacement := origMeta.outPlacement
      }

    -- 3. Stitch each graph output into the output surface at column `w0` via dmaView (L2 -> Surface!)
    for oi in [:g.outputs.size] do
      let origOutVid := g.outputs[oi]!
      let origOutSh ← lookupShape shMap origOutVid s!"output[{oi}]"
      let prodIdx ← match lookupProd pm origOutVid with
        | some (.inr p) => pure p
        | _ => throw s!"W-strip cascade: graph output[{oi}] (%{origOutVid}) must be produced by a graph node"
      let stripProdVid := stripVidMap[prodIdx]!
      let stripOutSh : Shape4D := { origOutSh with w := curW }
      let ys := origOutSh.dramStrides
      let xs := stripOutSh.dramStrides
      let cp : ViewCopy := {
        n := 1, c := origOutSh.c, h := 1, w := curW, d := 1
        inOff := 0
        inPlaneStride := if origOutSh.c > 1 then xs[1]! else 0
        outOff := 2 * w0
        outPlaneStride := if origOutSh.c > 1 then ys[1]! else 0
        transposeCW := false
      }
      let desc : DmaViewSpec := {
        inShape := stripOutSh, outShape := origOutSh,
        dstBaseOff := 2 * w0, dstStrides := ys,
        explicitCopy? := some cp
      }
      let ov := nextVid; nextVid := nextVid + 1
      newNodes := newNodes.push {
        name := s!"out{oi}_wstitch_s{s}"
        op := .dmaView desc "w_stitch"
        inputs := #[stripProdVid]
        outputs := #[(ov, shape4DToTensorType stripOutSh)]
      }
      newMeta := newMeta.push {
        logicalId := prog.outputNames.getD oi s!"y{oi}"
        stripOutputIdx? := some oi
      }
      finalOutVids := finalOutVids.set! oi ov

  pure {
    prog with
    graph := { g with nodes := newNodes, outputs := finalOutVids }
    nodeMeta := newMeta
    stripCount := sCount
    stripHeight := stripW
    stripAxis := 3
  }

-- ============================================================================
-- Top-Level L2 Rolling Cascade Pass Driver
-- ============================================================================

/-- Estimate whether an interior strip of height `h` fits comfortably inside 2 MiB L2. -/
private def interiorStripFitsL2 (g : SSAGraph AneOp) (shMap : Array (ValueId × Shape4D))
    (radii : Array Nat) (hFull h : Nat) : Bool :=
  if h == 0 || h > hFull then false
  else
    let y0 := (hFull - h) / 2
    let y1 := y0 + h
    match propagateStripIntervals g radii hFull y0 y1 with
    | .error _ => false
    | .ok (outIvs, _) =>
      let hs := outIvs.map fun (lo, hi) => hi - lo
      estimateGraphL2Bytes g shMap (some hs) <= l2CapacityBytes

/-- Choose the largest legal strip height `h in [minH, hFull)` whose interior strip fits in 2 MiB L2,
    falling back to `minH` when even `minH` requires minimal DRAM spill (e.g. 1080p frames). -/
def chooseAutoHStripHeight (g : SSAGraph AneOp) (shMap : Array (ValueId × Shape4D))
    (radii : Array Nat) (hFull minH : Nat) : Option Nat := Id.run do
  if minH == 0 || minH >= hFull then
    return none
  if interiorStripFitsL2 g shMap radii hFull minH then
    let mut lo := minH
    let mut hi := hFull - 1
    let mut best := minH
    for _ in [:20] do
      if lo > hi then break
      let mid := (lo + hi) / 2
      if interiorStripFitsL2 g shMap radii hFull mid then
        best := mid
        lo := mid + 1
      else
        if mid == 0 then break
        hi := mid - 1
    return some best
  return some minH

/-- Pure SSA L2 rolling cascade pass on `AneProgram`.
    - `.off`: returns `prog` unchanged.
    - `.fixed hOut`: unrolls at fixed H-strip height `hOut` (or fails with exact eligibility diagnostics).
    - `.auto`: if unstripped estimated L2 exceeds 2 MiB, automatically selects optimal H-strip
      cascade (or W-strip sequence cascade for `H = 1, W = seq_len` blocks!). -/
def cascadePass (prog : AneProgram) (cfg : CascadeConfig := {}) : Except String AneProgram := do
  match cfg.stripMode with
  | .off => pure prog
  | .fixed hOut =>
    let (hFull, _, radii, maxTasks) ← checkHStripEligible prog
    unrollHStripCascade prog hFull radii maxTasks hOut
  | .auto =>
    let shMap ← buildShapeMap prog.graph
    let unstrippedPeak := estimateGraphL2Bytes prog.graph shMap none
    if unstrippedPeak <= l2CapacityBytes then
      return prog
    -- 1. If rolling halo stitching is explicitly requested and eligible, try it first (falling back to H-strip!)
    if cfg.allowRollingHaloStitch then
      if let .ok (hFull, _, _) := checkRollingHaloChainEligible prog then
        let hOut := max 2 (min 16 (hFull / 4))
        if let .ok rolled := unrollRollingHaloCascade prog hOut then
          return rolled
    -- 2. Try H-strip rolling cascade
    match checkHStripEligible prog with
    | .ok (hFull, _, radii, maxTasks) =>
      let m := prog.graph.nodes.size
      let maxStrips := maxTasks / m
      if maxStrips > 1 then
        let minH := ceilDiv hFull maxStrips
        if let some hOut := chooseAutoHStripHeight prog.graph shMap radii hFull minH then
          return ← unrollHStripCascade prog hFull radii maxTasks hOut
    | .error _ =>
      -- 3. Try W/sequence stripping for `H = 1, W = seq_len` blocks (accounting for `w_slice` L2 buffers!)
      if cfg.allowSequenceWStrip then
        if let .ok (wFull, maxTasks) := checkWStripEligible prog then
          let tasksPerStrip := prog.graph.inputs.size + prog.graph.nodes.size + prog.graph.outputs.size
          let maxStrips := maxTasks / max 1 tasksPerStrip
          if maxStrips > 1 then
            let minW := alignUp (ceilDiv wFull maxStrips) 32
            let mut bestW : Option Nat := none
            let mut curW := minW
            for _ in [:32] do
              if curW >= wFull then break
              let wShMap := shMap.map fun (v, s) => (v, { s with w := curW })
              let mut wSliceL2 : Nat := 0
              for (inVid, _, _) in prog.graph.inputs do
                if let some (_, s) := wShMap.find? (fun p => p.1 == inVid) then
                  wSliceL2 := wSliceL2 + l2ResidentBytes4D s
              if estimateGraphL2Bytes prog.graph wShMap none + wSliceL2 <= l2CapacityBytes then
                bestW := some curW
                curW := curW + 32
              else
                break
            if let some sw := bestW then
              if let .ok wStripped := unrollWStripCascade prog sw then
                return wStripped
    -- Otherwise leave unstripped so L3 MemoryPlan applies selective L2<->DRAM BAR 3 spilling!
    pure prog

-- ============================================================================
-- Per-Block / Subgraph L2 Strip Fusion for Multi-Scale Graphs (U-Nets, etc.)
-- ============================================================================

/-- True iff `nd` is a `1x1` 2x spatial upsample NE phase-conv (`hx = 2, vy = 2`). -/
private def nodeIsVy2PhaseConv (nd : IRNode AneOp) : Bool :=
  match nd.op with
  | .neConv 1 1 1 1 .same _ _ _ _ _ _ _ _ _ 2 2 false => true
  | _ => false

/-- H-strip halo radius for one `AneOp` node (`some 0` pointwise or `1x1` `hx=2,vy=2` phase-conv,
    `some 1` for 3x3 s=1 same, `none` for other resolution-changing, view, pool, reduce, matmul, or broadcast ops). -/
private def nodeHStripRadius? (shMap : Array (ValueId × Shape4D)) (nd : IRNode AneOp) : Option Nat :=
  match nd.outputs[0]? with
  | none => none
  | some (ov, _) =>
    match (shMap.find? fun p => p.1 == ov).map Prod.snd with
    | none => none
    | some outSh =>
      if outSh.n != 1 || outSh.h <= 1 then none
      else match nd.op with
      | .neConv 1 1 1 1 .same _ _ _ _ _ _ _ _ _ 1 1 false => some 0
      | .neConv 1 1 1 1 .same _ _ _ _ _ _ _ _ _ 2 2 false =>
        if outSh.h % 2 == 0 && outSh.w % 2 == 0 then some 0 else none
      | .neConv 3 3 1 1 .same _ _ _ _ _ _ _ _ _ 1 1 false => some 1
      | .pe (.unary _) _ => some 0
      | .pe (.binary _ _) _ =>
        match nd.inputs[0]?, nd.inputs[1]? with
        | some v1, some v2 =>
          match (shMap.find? fun p => p.1 == v1).map Prod.snd,
                (shMap.find? fun p => p.1 == v2).map Prod.snd with
          | some s1, some s2 =>
            if s1.h == outSh.h && s1.w == outSh.w && s2.h == outSh.h && s2.w == outSh.w then some 0
            else none
          | _, _ => none
        | _, _ => none
      | .neAct (.act _) _ _ => some 0
      | _ => none

/-- Reverse halo interval propagation restricted to a contiguous subgraph slice `[start, stop)`.
    Inputs produced outside `[start, stop)` receive independent per-consumer DRAM row windows.
    Internal producers consumed at different halo bands receive the exact union `[minLo, maxHi)`
    so narrower consumers read contiguous 64B-aligned L2 row-subviews (`D-02a`) with zero DRAM traffic.
    Leading `1x1` `hx=2,vy=2` phase-conv upsample nodes round their output band outward to even
    rows `[eLo, eHi)` and read external input rows `[eLo/2, eHi/2)`. -/
def propagateSubgraphIntervals
    (g : SSAGraph AneOp) (radii : Array Nat) (start stop hFull y0 y1 : Nat)
    (allowL2SubViews : Bool := true) :
    Except String (Array (Nat × Nat) × Array (Nat × Nat)) := do
  let len := stop - start
  if len == 0 || stop > g.nodes.size then
    throw "subgraph strip fusion: invalid node range"
  if y0 >= y1 || y1 > hFull then
    throw s!"subgraph strip fusion: invalid row band [{y0}, {y1}) for H={hFull}"
  let pm := buildProducerMap g
  let mut reqOut : Array (Option (Nat × Nat)) := Array.replicate len none
  let mut reqIn : Array (Nat × Nat) := Array.replicate len (0, 0)
  reqOut := reqOut.set! (len - 1) (some (y0, y1))

  for step in [:len] do
    let u := len - 1 - step
    let gi := start + u
    let nd := g.nodes[gi]!
    let some (lo0, hi0) := reqOut[u]!
      | throw s!"subgraph strip fusion: node '{nd.name}' is unreachable from subgraph output"
    if nodeIsVy2PhaseConv nd then
      let eLo := lo0 - (lo0 % 2)
      let eHi := min hFull (hi0 + (hi0 % 2))
      if eLo >= eHi || eLo % 2 != 0 || eHi % 2 != 0 then
        throw s!"subgraph strip fusion: invalid vy=2 band [{eLo}, {eHi}) on '{nd.name}'"
      reqOut := reqOut.set! u (some (eLo, eHi))
      reqIn := reqIn.set! u (eLo / 2, eHi / 2)
      for iv in nd.inputs do
        if let some (.inr prodIdx) := lookupProd pm iv then
          if start <= prodIdx && prodIdx < stop then
            throw s!"subgraph strip fusion: vy=2 phase-conv '{nd.name}' must read external input"
    else
      let rad := radii[gi]!
      let (inLo, inHi) := haloInBand hFull rad lo0 hi0
      if inLo >= inHi then
        throw s!"subgraph strip fusion: empty input interval on node '{nd.name}'"
      reqIn := reqIn.set! u (inLo, inHi)
      for iv in nd.inputs do
        match lookupProd pm iv with
        | some (.inr prodIdx) =>
          if start <= prodIdx && prodIdx < stop then
            let pu := prodIdx - start
            match reqOut[pu]! with
            | none =>
              reqOut := reqOut.set! pu (some (inLo, inHi))
            | some (prevLo, prevHi) =>
              if prevLo != inLo || prevHi != inHi then
                if allowL2SubViews then
                  reqOut := reqOut.set! pu (some (min prevLo inLo, max prevHi inHi))
                else
                  throw s!"subgraph strip fusion: skip-halo mismatch on internal node '{g.nodes[prodIdx]!.name}'"
        | _ => pure ()

  let mut outIntervals : Array (Nat × Nat) := Array.mkEmpty len
  for u in [:len] do
    match reqOut[u]! with
    | some iv => outIntervals := outIntervals.push iv
    | none => throw s!"subgraph strip fusion: missing interval at local node {u}"
  pure (outIntervals, reqIn)

/-- Validated candidate sub-range `[lo, hi)` inside a multi-scale graph and its chosen strip schedule. -/
structure SubgraphStripOption where
  lo : Nat
  hi : Nat
  hFull : Nat
  stripH : Nat
  stripCount : Nat
  extraTasks : Nat
  savedDramBw : Nat
  isL2Resident : Bool
  deriving Repr, BEq, Inhabited

/-- Check whether contiguous slice `[lo, hi)` is a valid single-output uniform-resolution
    H-strip-eligible subgraph, returning `(hFull, wFull, extInputVids, internalSavedBytes)`.
    `internalSavedBytes` accounts for exact internal fanout (`(1 + internalConsumers) * bytes`). -/
private def validateSubgraphSlice
    (prog : AneProgram) (shMap : Array (ValueId × Shape4D))
    (pm : Array (ValueId × Sum Nat Nat))
    (nodeRad : Array (Option Nat)) (blocked : Array Bool)
    (lo hi : Nat) (allowL2SubViews : Bool := true) :
    Option (Nat × Nat × Array ValueId × Nat) := Id.run do
  let g := prog.graph
  if hi <= lo + 1 || hi > g.nodes.size then return none
  let out0Vid := g.nodes[lo]!.outputs[0]!.1
  let some sh0 := (shMap.find? fun p => p.1 == out0Vid).map Prod.snd | return none
  let hFull := sh0.h
  let wFull := sh0.w
  if hFull <= 1 then return none

  -- 1. All nodes in `[lo, hi)` must be eligible, unblocked, and share `(hFull, wFull)`
  let mut radii : Array Nat := Array.replicate g.nodes.size 0
  for u in [lo : hi] do
    if blocked[u]! then return none
    match nodeRad[u]! with
    | none => return none
    | some r => radii := radii.set! u r
    let nd := g.nodes[u]!
    let ov := nd.outputs[0]!.1
    let some sh := (shMap.find? fun p => p.1 == ov).map Prod.snd | return none
    if sh.h != hFull || sh.w != wFull || sh.n != 1 then return none

  -- 2. Enforce single external output at `hi - 1`: no earlier internal node may escape `[lo, hi)`
  --    or be a graph output; if `hi - 1` is a graph output, require single-output tail (`hi == g.nodes.size`).
  let mut internalSavedBytes : Nat := 0
  for u in [lo : hi - 1] do
    let ov := g.nodes[u]!.outputs[0]!.1
    if g.outputs.contains ov then return none
    for v in [hi : g.nodes.size] do
      if g.nodes[v]!.inputs.contains ov then return none
    let mut intCons : Nat := 0
    for v in [u + 1 : hi] do
      for iv in g.nodes[v]!.inputs do
        if iv == ov then intCons := intCons + 1
    if intCons == 0 then return none
    let some sh := (shMap.find? fun p => p.1 == ov).map Prod.snd | return none
    internalSavedBytes := internalSavedBytes + (1 + intCons) * dramScratchBytes4D sh

  let tailOutVid := g.nodes[hi - 1]!.outputs[0]!.1
  if g.outputs.contains tailOutVid then
    if g.outputs.size != 1 || hi != g.nodes.size then return none
    for v in [hi : g.nodes.size] do
      if g.nodes[v]!.inputs.contains tailOutVid then return none

  -- 3. Collect distinct external inputs (must be `1..3` and match `(hFull, wFull)` or `(hFull/2, wFull/2)` for vy=2)
  let mut extInps : Array ValueId := #[]
  let mut hasVy2 := false
  for u in [lo : hi] do
    let nd := g.nodes[u]!
    let isVy2 := nodeIsVy2PhaseConv nd
    if isVy2 then hasVy2 := true
    for iv in nd.inputs do
      let isInternal := match lookupProd pm iv with
        | some (.inr pIdx) => lo <= pIdx && pIdx < hi
        | _ => false
      if !isInternal then
        let some inSh := (shMap.find? fun p => p.1 == iv).map Prod.snd | return none
        let dimsOk :=
          if isVy2 then inSh.h * 2 == hFull && inSh.w * 2 == wFull && inSh.n == 1
          else inSh.h == hFull && inSh.w == wFull && inSh.n == 1
        if !dimsOk then return none
        if !extInps.contains iv then
          extInps := extInps.push iv
  if extInps.isEmpty || extInps.size > 3 then return none

  -- 4. Verify halo propagation & L2 row-subview 64B alignment on top and interior bands
  let checkBand (y0 y1 : Nat) : Bool :=
    match propagateSubgraphIntervals g radii lo hi hFull y0 y1 allowL2SubViews with
    | .error _ => false
    | .ok (outIvs, inIvs) => Id.run do
      let len := hi - lo
      for u in [:len] do
        let gi := lo + u
        let (inLo, inHi) := inIvs[u]!
        for iv in g.nodes[gi]!.inputs do
          if let some (.inr pIdx) := lookupProd pm iv then
            if lo <= pIdx && pIdx < hi then
              let (pLo, pHi) := outIvs[pIdx - lo]!
              if inLo < pLo || inHi > pHi then return false
              if inLo != pLo || inHi != pHi then
                let some pSh := (shMap.find? fun p => p.1 == iv).map Prod.snd | return false
                let l2RowSt := pSh.c * (2 * alignUp pSh.w 8)
                if ((inLo - pLo) * l2RowSt) % 64 != 0 then return false
      return true
  let bandH := if hasVy2 then 2 else 1
  if hFull < bandH then return none
  if !checkBand 0 bandH then return none
  let mid0 := hFull / 2
  let mid := if hasVy2 then mid0 - (mid0 % 2) else mid0
  if mid + bandH <= hFull && !checkBand mid (mid + bandH) then return none

  return some (hFull, wFull, extInps, internalSavedBytes)

/-- Build a minimal standalone single-strip `AneProgram` for subgraph `[lo, hi)` covering
    output rows `[y0, y1)` so `MemoryPlan.planMemory` can probe exact 2 MiB L2 fit. -/
def buildSubgraphProbeAne
    (prog : AneProgram) (shMap : Array (ValueId × Shape4D))
    (radii : Array Nat) (extInps : Array ValueId)
    (lo hi hFull y0 y1 : Nat) : Except String AneProgram := do
  let g := prog.graph
  let len := hi - lo
  let pm := buildProducerMap g
  let isFull := y0 == 0 && y1 == hFull
  let (outIntervals, inIntervals) ← propagateSubgraphIntervals g radii lo hi hFull y0 y1 true

  let mut ssaInputs : Array (ValueId × String × TensorType) := Array.mkEmpty extInps.size
  let mut extVidMap : Array (ValueId × ValueId) := Array.mkEmpty extInps.size
  let mut nextVid : ValueId := 0
  for ii in [:extInps.size] do
    let origV := extInps[ii]!
    let sh ← lookupShape shMap origV s!"sub_in{ii}"
    let nv := nextVid; nextVid := nextVid + 1
    ssaInputs := ssaInputs.push (nv, s!"sub_in{ii}", shape4DToTensorType sh)
    extVidMap := extVidMap.push (origV, nv)

  let mut newNodes : Array (IRNode AneOp) := Array.mkEmpty len
  let mut newMeta : Array AneNodeMeta := Array.mkEmpty len
  let mut localVidMap : Array ValueId := Array.replicate len 0

  for u in [:len] do
    let gi := lo + u
    let nd := g.nodes[gi]!
    let origMeta := prog.getNodeMeta gi
    let (outLo, outHi) := outIntervals[u]!
    let (inLo, inHi) := inIntervals[u]!
    let outH := outHi - outLo
    let origOutSh ← lookupShape shMap nd.outputs[0]!.1 nd.name
    let stripOutSh : Shape4D := { origOutSh with h := outH }

    let newOp : AneOp :=
      if isFull then nd.op
      else match nd.op with
        | .neConv 3 3 sh sw _ mode cin cout w b act til wgId lbl 1 1 false =>
          .neConv 3 3 sh sw (.strip (stripPadTop outLo) (stripPadBot outHi hFull)) mode cin cout w b act til wgId lbl 1 1 false
        | other => other

    let intProdIdxOf (slot : Nat) : Option Nat :=
      match nd.inputs[slot]? with
      | some iv =>
        match lookupProd pm iv with
        | some (.inr pIdx) => if lo <= pIdx && pIdx < hi then some pIdx else none
        | _ => none
      | none => none

    let extFullH := if nodeIsVy2PhaseConv nd then hFull / 2 else hFull
    let winForSlot (slot : Nat) : AneSurfaceWindow :=
      if isFull then {}
      else match intProdIdxOf slot with
        | none =>
          if slot < nd.inputs.size then { rowOffset := inLo, fullH := extFullH } else {}
        | some pIdx =>
          let (pLo, pHi) := outIntervals[pIdx - lo]!
          if inLo != pLo || inHi != pHi then { rowOffset := inLo - pLo, fullH := pHi - pLo }
          else {}

    let newInps0 : Array ValueId := nd.inputs.map fun iv =>
      match lookupProd pm iv with
      | some (.inr pIdx) =>
        if lo <= pIdx && pIdx < hi then localVidMap[pIdx - lo]!
        else (extVidMap.find? fun p => p.1 == iv).map Prod.snd |>.getD 0
      | _ =>
        (extVidMap.find? fun p => p.1 == iv).map Prod.snd |>.getD 0

    let p0? := intProdIdxOf 0
    let p1? := intProdIdxOf 1
    let swapCommPe : Bool :=
      newInps0.size == 2 && p1?.isSome &&
      (p0?.isNone || (p1? == some (gi - 1) && p0? != some (gi - 1))) &&
      match newOp with
      | .pe (.binary .add false) _ | .pe (.binary .mul false) _
      | .pe (.binary .max false) _ | .pe (.binary .min false) _ => true
      | _ => false
    let newInps : Array ValueId :=
      if swapCommPe then #[newInps0[1]!, newInps0[0]!] else newInps0
    let w0 := winForSlot 0
    let w1 := winForSlot 1
    let src1Win : AneSurfaceWindow := if swapCommPe then w1 else w0
    let src2Win : AneSurfaceWindow := if swapCommPe then w0 else w1
    let resWin : AneSurfaceWindow :=
      if !isFull && u + 1 == len then { rowOffset := outLo, fullH := hFull } else {}

    let nv := nextVid; nextVid := nextVid + 1
    localVidMap := localVidMap.set! u nv
    newNodes := newNodes.push {
      name := nd.name
      op := newOp
      inputs := newInps
      outputs := #[(nv, shape4DToTensorType stripOutSh)]
    }
    newMeta := newMeta.push {
      logicalId := if origMeta.logicalId.isEmpty then nd.name else origMeta.logicalId
      outPlacement := origMeta.outPlacement
      src1Win := src1Win
      src2Win := src2Win
      resWin := resWin
      stripOutputIdx? := if !isFull && u + 1 == len then some 0 else none
    }

  pure {
    graph := {
      target := g.target
      inputs := ssaInputs
      nodes := newNodes
      outputs := #[localVidMap[len - 1]!]
    }
    defaultPlacement := .auto
    nodeMeta := newMeta
    stripCount := 1
    stripHeight := if isFull then 0 else y1 - y0
    stripAxis := 2
  }

/-- Binary-search the largest strip height `h in [1, hFull)` whose interior strip fits 100% in L2
    according to exact `probeFitsL2` (backed by `MemoryPlan.planMemory`). -/
private def findMaxL2SubgraphStripH
    (prog : AneProgram) (shMap : Array (ValueId × Shape4D))
    (radii : Array Nat) (extInps : Array ValueId)
    (lo hi hFull : Nat) (probeFitsL2 : AneProgram → Bool) : Option Nat := Id.run do
  let g := prog.graph
  let mut hasVy2 := false
  for u in [lo : hi] do
    if nodeIsVy2PhaseConv g.nodes[u]! then hasVy2 := true
  let step := if hasVy2 then 2 else 1
  if hFull <= step then return none
  let fits := fun (h : Nat) =>
    if h == 0 || h >= hFull || h % step != 0 then false
    else
      let y0Raw := (hFull - h) / 2
      let y0 := y0Raw - (y0Raw % step)
      let y1 := y0 + h
      if y1 > hFull then false
      else match buildSubgraphProbeAne prog shMap radii extInps lo hi hFull y0 y1 with
        | .ok probe => probeFitsL2 probe
        | .error _ => false
  if !fits step then return none
  let mut loK : Nat := 1
  let mut hiK : Nat := (hFull - 1) / step
  let mut bestH : Nat := step
  for _ in [:16] do
    if loK > hiK then break
    let midK := (loK + hiK) / 2
    let mid := midK * step
    if fits mid then
      bestH := mid
      loK := midK + 1
    else
      if midK == 0 then break
      hiK := midK - 1
  return some bestH

/-- Compute exact external DRAM halo re-read bytes AND internal recomputed MACs incurred by
    stripping `[lo, hi)` into strips of height `hBal` across `sEff` strips.
    Returns `(haloDramBytes, recomputedMacs, baseMacs)`. -/
private def computeStripHaloCosts
    (g : SSAGraph AneOp) (shMap : Array (ValueId × Shape4D))
    (pm : Array (ValueId × Sum Nat Nat)) (radii : Array Nat)
    (lo hi hFull hBal sEff : Nat) : Nat × Nat × Nat := Id.run do
  if sEff <= 1 then return (0, 0, 0)
  let len := hi - lo
  let mut totalReadRows : Array Nat := Array.replicate len 0
  let mut totalOutRows : Array Nat := Array.replicate len 0
  for s in [:sEff] do
    let (y0, y1) := stripOutBand hFull hBal s
    match propagateSubgraphIntervals g radii lo hi hFull y0 y1 true with
    | .ok (outIvs, inIvs) =>
      for u in [:len] do
        let (inLo, inHi) := inIvs[u]!
        let (outLo, outHi) := outIvs[u]!
        totalReadRows := totalReadRows.set! u (totalReadRows[u]! + (inHi - inLo))
        totalOutRows := totalOutRows.set! u (totalOutRows[u]! + (outHi - outLo))
    | .error _ => return (0, 0, 0)
  let mut dramOverhead : Nat := 0
  let mut recompMacs : Nat := 0
  let mut baseMacs : Nat := 0
  for u in [:len] do
    let nd := g.nodes[lo + u]!
    let isVy2 := nodeIsVy2PhaseConv nd
    let baseInH := if isVy2 then hFull / 2 else hFull
    let extraInRows := if totalReadRows[u]! > baseInH then totalReadRows[u]! - baseInH else 0
    if extraInRows > 0 then
      for iv in nd.inputs do
        let isInternal := match lookupProd pm iv with
          | some (.inr pIdx) => lo <= pIdx && pIdx < hi
          | _ => false
        if !isInternal then
          if let some inSh := (shMap.find? fun p => p.1 == iv).map Prod.snd then
            dramOverhead := dramOverhead + extraInRows * inSh.c * alignUp (2 * inSh.w) 64
    let extraOutRows := if totalOutRows[u]! > hFull then totalOutRows[u]! - hFull else 0
    if let some outSh := (shMap.find? fun p => p.1 == nd.outputs[0]!.1).map Prod.snd then
      let macsPerRow : Nat := match nd.op with
        | .neConv kh kw _ _ _ mode cin cout _ _ _ _ _ _ hx vy _ =>
          let cinEff := if mode == .depthwise then 1 else cin
          let wEff := if hx > 1 then outSh.w / hx else outSh.w
          let pMult := hx * vy
          -- For vy=2, 1 output row corresponds to 1/2 input row * 4 phases = 2x per output row
          let rowMacs := wEff * cinEff * cout * kh * kw * pMult
          if vy > 1 then rowMacs / vy else rowMacs
        | _ => 0
      baseMacs := baseMacs + hFull * macsPerRow
      recompMacs := recompMacs + extraOutRows * macsPerRow
  return (dramOverhead, recompMacs, baseMacs)

/-- Partition a multi-scale `AneProgram` into globally optimal disjoint L2-resident H-strip
    subgraphs under `taskBudget` via exact 2D Global Interval-Knapsack DP (maximizing net
    DRAM traffic saved minus halo re-read and NE recomputation cost, supporting `D-02a` L2
    row-subviews and leading `vy=2` phase-conv upsamples), followed by a coarse scratch-trim
    pass if leftover budget can shrink any remaining unselected giant tensor (`>= 8 MiB`). -/
def planSubgraphStrips
    (prog : AneProgram) (blockedOutVids : Array ValueId) (taskBudget : Nat)
    (probeFitsL2 : AneProgram → Bool)
    (probeHealthyL2 : AneProgram → Bool := probeFitsL2) : Except String (Array SubgraphStripOption) := do
  let g := prog.graph
  let m := g.nodes.size
  if m < 2 || taskBudget == 0 then return #[]
  let shMap ← buildShapeMap g
  let pm := buildProducerMap g

  -- Mark nodes that cannot participate in strip subgraphs:
  -- - P=2 writers (`blockedOutVids`)
  -- - inputs of `p2_interleave`, `strip_join`, or non-P2 aliasable `concat`
  let mut p2InterleaveVids : Array ValueId := #[]
  for nd in g.nodes do
    if let .dmaView _ "p2_interleave" := nd.op then
      p2InterleaveVids := p2InterleaveVids.push nd.outputs[0]!.1

  let mut blocked : Array Bool := Array.replicate m false
  for ni in [:m] do
    let nd := g.nodes[ni]!
    if blockedOutVids.contains nd.outputs[0]!.1 then
      blocked := blocked.set! ni true
    match nd.op with
    | .dmaView desc lbl =>
      let isNonP2Concat := desc.aliasable && desc.concatAxis?.isSome &&
        !(nd.inputs.any fun iv => p2InterleaveVids.contains iv)
      if isNonP2Concat || lbl == "p2_interleave" || lbl == "strip_join" then
        for iv in nd.inputs do
          if let some (.inr pIdx) := lookupProd pm iv then
            blocked := blocked.set! pIdx true
    | _ => pure ()

  let nodeRad : Array (Option Nat) := Array.ofFn (n := m) fun i => nodeHStripRadius? shMap g.nodes[i.val]!
  let radii : Array Nat := nodeRad.map (·.getD 0)

  -- 1. Find maximal contiguous uniform-resolution eligible spans `[sStart, sEnd)`
  let mut spans : Array (Nat × Nat) := #[]
  let mut cur : Nat := 0
  for _ in [:m] do
    if cur >= m then break
    if blocked[cur]! || nodeRad[cur]!.isNone then
      cur := cur + 1
      continue
    let some shCur := (shMap.find? fun p => p.1 == g.nodes[cur]!.outputs[0]!.1).map Prod.snd
      | do cur := cur + 1; continue
    let mut stop := cur + 1
    for j in [cur + 1 : m] do
      if blocked[j]! || nodeRad[j]!.isNone then break
      let some shJ := (shMap.find? fun p => p.1 == g.nodes[j]!.outputs[0]!.1).map Prod.snd | break
      if shJ.h != shCur.h || shJ.w != shCur.w then break
      stop := j + 1
    if stop >= cur + 2 then
      spans := spans.push (cur, stop)
    cur := stop

  if spans.isEmpty then return #[]

  -- Helper: probe both staging-healthy and minimum-strip L2 options for a single sub-range `[sLo, sHi)`
  let probeSliceOpts (spHi sLo sHi : Nat) : Array SubgraphStripOption := Id.run do
    let mut out : Array SubgraphStripOption := #[]
    let some (hFull, _, extInps, internalSavedBytes) :=
        validateSubgraphSlice prog shMap pm nodeRad blocked sLo sHi true
      | return out
    if internalSavedBytes == 0 then return out
    -- Avoid cutting a subgraph right on a giant channel-expanded tensor (`>= 8 MiB`) inside a
    -- uniform span when a contraction follows immediately, which would spill the peak expansion
    -- tensor to DRAM and bloat BAR 3 scratch.
    if sHi < spHi then
      let tailOv := g.nodes[sHi - 1]!.outputs[0]!.1
      let prevOv := g.nodes[sHi - 2]!.outputs[0]!.1
      let nextOv := g.nodes[sHi]!.outputs[0]!.1
      if let (some tSh, some pSh, some nSh) :=
          ((shMap.find? fun p => p.1 == tailOv).map Prod.snd,
           (shMap.find? fun p => p.1 == prevOv).map Prod.snd,
           (shMap.find? fun p => p.1 == nextOv).map Prod.snd) then
        if tSh.c > pSh.c && nSh.c < tSh.c && dramScratchBytes4D tSh >= 4 * l2CapacityBytes then
          return out
    -- Skip stripping if `[sLo, sHi)` ALREADY fits 100% in L2 unstripped!
    let alreadyFits := match buildSubgraphProbeAne prog shMap radii extInps sLo sHi hFull 0 hFull with
      | .ok probe => probeFitsL2 probe
      | .error _ => false
    if alreadyFits then return out

    let mut hasVy2 := false
    for u in [sLo : sHi] do
      if nodeIsVy2PhaseConv g.nodes[u]! then hasVy2 := true
    let roundH (h : Nat) : Nat := if hasVy2 then alignUp h 2 else h
    let len := sHi - sLo
    let hHealthy? := findMaxL2SubgraphStripH prog shMap radii extInps sLo sHi hFull probeHealthyL2
    let hTight? := findMaxL2SubgraphStripH prog shMap radii extInps sLo sHi hFull probeFitsL2
    let mbInt := internalSavedBytes / (2 * 1024 * 1024)
    let tieBonus := min (mbInt * mbInt) 4096
    let scoreNet (hBal sEff : Nat) : Option Nat :=
      let (haloDram, recompMacs, baseMacs) := computeStripHaloCosts g shMap pm radii sLo sHi hFull hBal sEff
      -- Guard against multi-3x3 halo recomputation blowing up NE compute (> 18% extra MACs)
      if recompMacs > 0 && baseMacs > 0 && recompMacs * 100 > baseMacs * 18 then none
      else
        -- Calibrated compute-to-DRAM equivalence on H16: 1 GMAC ~= 83 MB DRAM (`recompMacs / 12`)
        let totalCost := haloDram + recompMacs / 12
        if internalSavedBytes > totalCost then some (internalSavedBytes - totalCost)
        else none
    let mut healthyStrips? : Option Nat := none
    if let some hH := hHealthy? then
      let s0 := ceilDiv hFull hH
      let hBal0 := roundH (ceilDiv hFull s0)
      let hBal := if hBal0 <= hH then hBal0 else hH
      let sEff := ceilDiv hFull hBal
      if sEff > 1 then
        let extra := (sEff - 1) * len
        if extra <= taskBudget then
          if let some rawNet := scoreNet hBal sEff then
            healthyStrips? := some sEff
            out := out.push {
              lo := sLo, hi := sHi, hFull := hFull, stripH := hBal,
              stripCount := sEff, extraTasks := extra,
              savedDramBw := rawNet + tieBonus, isL2Resident := true
            }
    if let some hT := hTight? then
      let s0 := ceilDiv hFull hT
      let hBal0 := roundH (ceilDiv hFull s0)
      let hBal := if hBal0 <= hT then hBal0 else hT
      let sEff := ceilDiv hFull hBal
      let addsCheaper := match healthyStrips? with
        | none => true
        | some sH => sEff < sH
      if addsCheaper && sEff > 1 then
        let extra := (sEff - 1) * len
        if extra <= taskBudget then
          if let some rawNet := scoreNet hBal sEff then
            let crampPenalty :=
              if healthyStrips?.isSome then min (rawNet / 16) (2 * 1024 * 1024)
              else 0
            let effBw := if rawNet > crampPenalty then rawNet - crampPenalty + tieBonus else 1
            out := out.push {
              lo := sLo, hi := sHi, hFull := hFull, stripH := hBal,
              stripCount := sEff, extraTasks := extra,
              savedDramBw := effBw, isL2Resident := true
            }
    return out

  -- 2. Enumerate ALL valid candidate sub-slices `[sLo, sHi)` inside each uniform-resolution span
  let mut optsByHi : Array (Array SubgraphStripOption) := Array.replicate (m + 1) #[]
  let mut coarseCands : Array (Nat × Nat × Nat × Nat) := #[]
  for (spLo, spHi) in spans do
    for sLo in [spLo : spHi] do
      let maxHi := min spHi (sLo + 12)
      for sHi in [sLo + 2 : maxHi + 1] do
        let sOpts := probeSliceOpts spHi sLo sHi
        for opt in sOpts do
          optsByHi := optsByHi.set! sHi (optsByHi[sHi]!.push opt)
        -- Record strict-halo giant core slices (`>= 8 MiB`) for Phase-B coarse scratch-trim fallback
        if sHi - sLo <= 4 then
          if let some (hFull, _, _, _) := validateSubgraphSlice prog shMap pm nodeRad blocked sLo sHi false then
            let mut pkB : Nat := 0
            for u in [sLo : sHi - 1] do
              let ov := g.nodes[u]!.outputs[0]!.1
              let b := ((shMap.find? fun p => p.1 == ov).map fun (_, s) => dramScratchBytes4D s).getD 0
              if b > pkB then pkB := b
            if pkB >= 4 * l2CapacityBytes && hFull >= 4 then
              coarseCands := coarseCands.push (pkB, sLo, sHi, hFull)

  -- 3. Phase A: Exact Global 2D Interval-Knapsack DP (`dp[i][b]` over node prefixes `0..m` and budget `0..taskBudget`)
  let strideB := taskBudget + 1
  let mut dpVal : Array Nat := Array.replicate ((m + 1) * strideB) 0
  let mut dpPick : Array (Option SubgraphStripOption) := Array.replicate ((m + 1) * strideB) none

  for i in [1 : m + 1] do
    let rowBase := i * strideB
    let prevBase := (i - 1) * strideB
    for b in [:strideB] do
      dpVal := dpVal.set! (rowBase + b) dpVal[prevBase + b]!
    for opt in optsByHi[i]! do
      let cost := opt.extraTasks
      if cost <= taskBudget then
        let loBase := opt.lo * strideB
        for b in [cost : strideB] do
          let cand := dpVal[loBase + (b - cost)]! + opt.savedDramBw
          if cand > dpVal[rowBase + b]! then
            dpVal := dpVal.set! (rowBase + b) cand
            dpPick := dpPick.set! (rowBase + b) (some opt)

  -- Pick highest-value budget, breaking ties by lowest task count
  let lastRow := m * strideB
  let mut bestB : Nat := 0
  for b in [1 : strideB] do
    if dpVal[lastRow + b]! > dpVal[lastRow + bestB]! then
      bestB := b

  -- Backtrack optimal disjoint plan
  let mut revPlan : Array SubgraphStripOption := #[]
  let mut ci := m
  let mut cb := bestB
  for _ in [:m + 1] do
    if ci == 0 then break
    match dpPick[ci * strideB + cb]! with
    | none => ci := ci - 1
    | some opt =>
      revPlan := revPlan.push opt
      cb := cb - opt.extraTasks
      ci := opt.lo

  let mut finalPlan : Array SubgraphStripOption := revPlan.reverse
  let mut remBudget := taskBudget - bestB

  -- 4. Phase B: Coarse DRAM-scratch trim on unselected giant slices (`>= 8 MiB`) with leftover budget
  if remBudget > 0 && !coarseCands.isEmpty then
    let sortedCoarse := coarseCands.qsort fun a b =>
      if a.1 != b.1 then a.1 > b.1 else (a.2.2.1 - a.2.1) < (b.2.2.1 - b.2.1)
    let maxGiantBytes := sortedCoarse[0]!.1
    for (pBytes, cLo, cHi, hFull) in sortedCoarse do
      if pBytes * 2 <= maxGiantBytes then continue
      let overlapsChosen := finalPlan.any fun o => cLo < o.hi && o.lo < cHi
      if overlapsChosen then continue
      let len := cHi - cLo
      if len > 0 && remBudget >= len then
        let maxS := min 4 (1 + remBudget / len)
        if maxS >= 2 then
          let hOut := ceilDiv hFull maxS
          let sCount := ceilDiv hFull hOut
          let extra := (sCount - 1) * len
          if sCount >= 2 && extra <= remBudget then
            finalPlan := finalPlan.push {
              lo := cLo, hi := cHi, hFull := hFull, stripH := hOut,
              stripCount := sCount, extraTasks := extra,
              savedDramBw := 0, isL2Resident := false
            }
            remBudget := remBudget - extra

  pure (finalPlan.qsort fun a b => a.lo < b.lo)

/-- Unroll a validated disjoint `plan : Array SubgraphStripOption` into a single topological
    `AneProgram`. Every selected subgraph `[lo, hi)` is interleaved across its `sCount` strips
    (preserving `weightGroupId` for zero kernel duplication) and terminated with a zero-copy
    `"strip_join"` node outputting the original `ValueId` (or writing directly to the graph output
    surface when the subgraph ends at the sole graph output). -/
def unrollSubgraphStripPlan (prog : AneProgram) (plan : Array SubgraphStripOption) :
    Except String AneProgram := do
  if plan.isEmpty then return prog
  let g := prog.graph
  let m := g.nodes.size
  let shMap ← buildShapeMap g
  let pm := buildProducerMap g
  let nodeRad : Array (Option Nat) := Array.ofFn (n := m) fun i => nodeHStripRadius? shMap g.nodes[i.val]!
  let radii : Array Nat := nodeRad.map (·.getD 0)

  let sortedPlan := plan.qsort fun a b => a.lo < b.lo
  let mut nextVid : ValueId := g.inputs.foldl (fun acc e => max acc (e.1 + 1)) 0
  for nd in g.nodes do
    for (ov, _) in nd.outputs do
      nextVid := max nextVid (ov + 1)

  let mut newNodes : Array (IRNode AneOp) := Array.mkEmpty (m + sortedPlan.foldl (fun acc o => acc + o.extraTasks + 1) 0)
  let mut newMeta : Array AneNodeMeta := Array.mkEmpty newNodes.size
  let mut finalOutVids := g.outputs
  let mut maxStrips : Nat := 1
  let mut repStripH : Nat := 0

  let mut ni : Nat := 0
  let mut pi : Nat := 0
  for _ in [:m + 1] do
    if ni >= m then break
    let activeOpt? : Option SubgraphStripOption :=
      if pi < sortedPlan.size && sortedPlan[pi]!.lo == ni then some sortedPlan[pi]! else none
    match activeOpt? with
    | none =>
      newNodes := newNodes.push g.nodes[ni]!
      newMeta := newMeta.push (prog.getNodeMeta ni)
      ni := ni + 1
    | some opt =>
      let lo := opt.lo
      let hi := opt.hi
      let len := hi - lo
      let hFull := opt.hFull
      let hOut := opt.stripH
      let sCount := ceilDiv hFull hOut
      let tailNd := g.nodes[hi - 1]!
      let origOutVid := tailNd.outputs[0]!.1
      let fullOutSh ← lookupShape shMap origOutVid tailNd.name
      let outSurfIdx? : Option Nat := g.outputs.findIdx? (· == origOutVid)

      let mut stripOutVids : Array ValueId := Array.mkEmpty sCount
      let mut firstStripSh : Shape4D := fullOutSh
      let mut lastStripOutVid : ValueId := origOutVid

      for s in [:sCount] do
        let (y0, y1) := stripOutBand hFull hOut s
        let (outIntervals, inIntervals) ← propagateSubgraphIntervals g radii lo hi hFull y0 y1 true
        let mut stripVidMap : Array ValueId := Array.replicate len 0

        for u in [:len] do
          let gi := lo + u
          let nd := g.nodes[gi]!
          let origMeta := prog.getNodeMeta gi
          let (outLo, outHi) := outIntervals[u]!
          let (inLo, inHi) := inIntervals[u]!
          let outH := outHi - outLo
          let origNodeOutSh ← lookupShape shMap nd.outputs[0]!.1 nd.name
          let stripNodeOutSh : Shape4D := { origNodeOutSh with h := outH }

          let newOp : AneOp := match nd.op with
            | .neConv 3 3 sh sw _ mode cin cout w b act til wgId lbl 1 1 false =>
              .neConv 3 3 sh sw (.strip (stripPadTop outLo) (stripPadBot outHi hFull)) mode cin cout w b act til wgId lbl 1 1 false
            | other => other

          let intProdIdxOf (slot : Nat) : Option Nat :=
            match nd.inputs[slot]? with
            | some iv =>
              match lookupProd pm iv with
              | some (.inr pIdx) => if lo <= pIdx && pIdx < hi then some pIdx else none
              | _ => none
            | none => none

          let extFullH := if nodeIsVy2PhaseConv nd then hFull / 2 else hFull
          let winForSlot (slot : Nat) : AneSurfaceWindow :=
            match intProdIdxOf slot with
            | none =>
              if slot < nd.inputs.size then { rowOffset := inLo, fullH := extFullH } else {}
            | some pIdx =>
              let (pLo, pHi) := outIntervals[pIdx - lo]!
              if inLo != pLo || inHi != pHi then { rowOffset := inLo - pLo, fullH := pHi - pLo }
              else {}

          let newInps0 : Array ValueId := nd.inputs.map fun iv =>
            match lookupProd pm iv with
            | some (.inr pIdx) =>
              if lo <= pIdx && pIdx < hi then stripVidMap[pIdx - lo]! else iv
            | _ => iv

          let p0? := intProdIdxOf 0
          let p1? := intProdIdxOf 1
          let swapCommPe : Bool :=
            newInps0.size == 2 && p1?.isSome &&
            (p0?.isNone || (p1? == some (gi - 1) && p0? != some (gi - 1))) &&
            match newOp with
            | .pe (.binary .add false) _ | .pe (.binary .mul false) _
            | .pe (.binary .max false) _ | .pe (.binary .min false) _ => true
            | _ => false
          let newInps : Array ValueId :=
            if swapCommPe then #[newInps0[1]!, newInps0[0]!] else newInps0
          let isTail := u + 1 == len
          let w0 := winForSlot 0
          let w1 := winForSlot 1
          let src1Win : AneSurfaceWindow := if swapCommPe then w1 else w0
          let src2Win : AneSurfaceWindow := if swapCommPe then w0 else w1
          let resWin : AneSurfaceWindow := if isTail then { rowOffset := outLo, fullH := hFull } else {}

          let nv := nextVid; nextVid := nextVid + 1
          stripVidMap := stripVidMap.set! u nv
          newNodes := newNodes.push {
            name := s!"{nd.name}_s{s}"
            op := newOp
            inputs := newInps
            outputs := #[(nv, shape4DToTensorType stripNodeOutSh)]
          }
          newMeta := newMeta.push {
            logicalId := if origMeta.logicalId.isEmpty then nd.name else origMeta.logicalId
            outPlacement := origMeta.outPlacement
            src1Win := src1Win
            src2Win := src2Win
            resWin := resWin
            stripOutputIdx? := if isTail then outSurfIdx? else none
          }
          if isTail then
            if s == 0 then firstStripSh := stripNodeOutSh
            stripOutVids := stripOutVids.push nv
            lastStripOutVid := nv

      match outSurfIdx? with
      | some oi =>
        finalOutVids := finalOutVids.set! oi lastStripOutVid
      | none =>
        -- Emit zero-copy `"strip_join"` node preserving `origOutVid` and full shape for downstream consumers
        newNodes := newNodes.push {
          name := s!"{tailNd.name}_stripjoin"
          op := .dmaView { inShape := firstStripSh, outShape := fullOutSh, aliasable := false } "strip_join"
          inputs := stripOutVids
          outputs := #[(origOutVid, shape4DToTensorType fullOutSh)]
        }
        newMeta := newMeta.push {
          logicalId := tailNd.name
          outPlacement := some .dram
        }

      maxStrips := max maxStrips sCount
      if repStripH == 0 || hOut < repStripH then repStripH := hOut
      ni := hi
      pi := pi + 1

  pure {
    prog with
    graph := { g with nodes := newNodes, outputs := finalOutVids }
    nodeMeta := newMeta
    stripCount := maxStrips
    stripHeight := repStripH
    stripAxis := 2
  }

end Vane.Backend.Cascade
