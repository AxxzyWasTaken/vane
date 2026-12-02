import Vane.Binary
import Vane.Float16
import Vane.TaskStream
import Vane.Hwx
import Vane.Register
import Vane.Verify
import Vane.Lut
import Vane.Pe
import Vane.Ane.Types
import Vane.Spec.Machine
import Vane.Spec.PeAneDesc
import Vane.Spec.NeActAneDesc
import Vane.Spec.DagAneDesc
import Vane.Backend.ValidatePe
import Vane.Backend.ValidateNeAct

/-!
# Translation validator for multi-task PE + standalone NE activation DAG programs

Checks that an unstripped multi-task (`N ≥ 1`) HWX binary emitted by C2 `compileAneProgram` for a
`DagAneProgram` decodes to the exact sequence of PE and standalone NE activation tasks expected by
`Vane.Spec.Machine.runProgram`, tracking live symbolic memory regions across Input/Output Surfaces,
L2 SRAM (`.hcw`), and BAR 3 DRAM Scratch (`.chw`), pruning dead bindings at their last use to
allow live-interval buffer reuse, and enforcing byte-range disjointness against all surviving live
values on every write.

Shares `Vane.Spec.extractDagAne?` and `Vane.Spec.DagAneDesc` directly from
`Vane/Spec/DagAneDesc.lean` and `expectedPwlLut?` from `Vane/Backend/ValidateNeAct.lean`.
Outside the 5-module verifier TCB (`Vane/Verify.lean` does not import this module).
-/

namespace Vane.Backend.ValidateDag

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Lut
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Spec
open Vane.Spec.Machine
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct

/-- Symbolic live region map associating each live `ValueId` with its hardware `MemRegion` and dims. -/
abbrev LiveLocMap := List (ValueId × Machine.MemRegion × TensorDims)

/-- Look up the live `MemRegion` and dimensions bound to `v`. -/
def lookupLoc (loc : LiveLocMap) (v : ValueId) : Option (Machine.MemRegion × TensorDims) :=
  match loc with
  | [] => none
  | (k, reg, d) :: rest => if k == v then some (reg, d) else lookupLoc rest v

/-- Expected `MemRegion` for an input surface of shape `d`. -/
def inputSurfRegion (s : ValidatedSurface) (d : TensorDims) : Machine.MemRegion := {
  target := .inputSurf s.sect.addr s.span.toNat
  port := { layout := .chw, base := 0, chanStride := surfPlane d, rowStride := surfRow d }
}

/-- Expected `MemRegion` for an output surface of shape `d`. -/
def outputSurfRegion (s : ValidatedSurface) (d : TensorDims) : Machine.MemRegion := {
  target := .outputSurf s.sect.addr s.span.toNat
  port := { layout := .chw, base := 0, chanStride := surfPlane d, rowStride := surfRow d }
}

/-- Build the initial `LiveLocMap` from validated HWX input surfaces and `desc.inputs`, verifying
    exact surface spans along the way. -/
def initDagLoc : List ValidatedSurface → List DagAneInput → Except String LiveLocMap
  | [], [] => .ok []
  | s :: ss, inp :: inps => do
    guardOk (s.span.toNat == surfSpan inp.dims)
      s!"DAG validator: input surface '{s.shortName}' span {s.span.toNat} != expected {surfSpan inp.dims}"
    let rest ← initDagLoc ss inps
    pure ((inp.id, inputSurfRegion s inp.dims, inp.dims) :: rest)
  | _, _ => .error "DAG validator: input surface count mismatch"

/-- Last task index that reads `v`, or `totalTasks` if `v == outId`. Used to prune dead bindings
    so live-interval buffer reuse in L2 SRAM and BAR 3 scratch validates cleanly. -/
def lastUseOf (nodes : List DagAneNode) (outId : ValueId) (totalTasks : Nat) (v : ValueId) : Nat :=
  if v == outId then totalTasks
  else
    let rec go (idx best : Nat) : List DagAneNode → Nat
      | [] => best
      | nd :: rest =>
        let best' := if nd.inIds.contains v then idx else best
        go (idx + 1) best' rest
    go 0 0 nodes

/-- `true` iff two `MemTarget`s refer to the same underlying hardware memory buffer. -/
def targetsAlias : Machine.MemTarget → Machine.MemTarget → Bool
  | .l2, .l2 => true
  | .scratch _, .scratch _ => true
  | .outputSurf a1 _, .outputSurf a2 _ => a1 == a2
  | .inputSurf a1 _, .inputSurf a2 _ => a1 == a2
  | _, _ => false

/-- `true` iff writing `(resReg, resDims)` cannot overwrite any byte of `(liveReg, liveDims)`. -/
def regionDisjointFromWrite (resReg : Machine.MemRegion) (resDims : TensorDims)
    (liveReg : Machine.MemRegion) (liveDims : TensorDims) : Bool :=
  if !targetsAlias resReg.target liveReg.target then true
  else
    let resLo := resReg.port.base
    let resHi := resLo + resReg.port.extent resDims.c resDims.h resDims.w
    let liveLo := liveReg.port.base
    let liveHi := liveLo + liveReg.port.extent liveDims.c liveDims.h liveDims.w
    resHi <= liveLo || liveHi <= resLo

/-- Check that a write to `(resReg, resDims)` is disjoint from every live binding in `loc`. -/
def checkDisjointAll (resReg : Machine.MemRegion) (resDims : TensorDims) (taskId : Nat) :
    LiveLocMap → Except String Unit
  | [] => .ok ()
  | (v, liveReg, liveDims) :: rest => do
    guardOk (regionDisjointFromWrite resReg resDims liveReg liveDims)
      s!"DAG validator (task {taskId}): result region overlaps live value {v}"
    checkDisjointAll resReg resDims taskId rest

/-- Check that every DMA L2 staging range in `stages` is disjoint from `liveRange`. -/
def checkStagesDisjointRange (liveRange : Machine.L2Range) (v : ValueId) (taskId : Nat) :
    List Machine.L2Range → Except String Unit
  | [] => .ok ()
  | stg :: rest => do
    guardOk (stg.disjoint liveRange)
      s!"DAG validator (task {taskId}): DMA L2 staging [{stg.lo}, {stg.hi}) overlaps live value {v}"
    checkStagesDisjointRange liveRange v taskId rest

/-- Check that every DMA L2 staging range in `stages` is disjoint from every live L2 binding. -/
def checkStageDisjointAll (stages : List Machine.L2Range) (taskId : Nat) :
    LiveLocMap → Except String Unit
  | [] => .ok ()
  | (v, liveReg, liveDims) :: rest => do
    match liveReg.target with
    | .l2 =>
      let liveRange : Machine.L2Range := {
        lo := liveReg.port.base
        hi := liveReg.port.base + liveReg.port.extent liveDims.c liveDims.h liveDims.w
      }
      checkStagesDisjointRange liveRange v taskId stages
    | _ => pure ()
    checkStageDisjointAll stages taskId rest

/-- Validate a one-source task's register allowlist, dimensions, tile height, disabled `src2Cfg`,
    source region matching `expSrc`, decoded result region, same-task source/result disjointness,
    and DMA L2 staging ranges + intra-task L2 disjointness. -/
def validateDagOneSrc (info : HwxInfo) (out0 : ValidatedSurface) (ws : Array DecodedWrite)
    (known : List Nat) (isNeAct : Bool) (dims : TensorDims) (expSrc : Machine.MemRegion)
    (taskId : Nat) : Except String (Machine.MemRegion × List Machine.L2Range) := do
  requireNone (ws.find? (fun w => !known.contains w.byteAddr)) fun w =>
    s!"DAG validator (task {taskId}): register {toHex w.byteAddr} outside allowed one-source register set"
  let (c, h, w) ← Machine.decodeDims ws
  guardOk (c == dims.c && h == dims.h && w == dims.w)
    s!"DAG validator (task {taskId}): decoded dims {c}x{h}x{w} != expected {dims.c}x{dims.h}x{dims.w}"
  let th ← Machine.decodeTh ws h
  checkDisabledSrc2 ws
  let src ← Machine.decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    c h w "source port"
  guardOk (decide (src = expSrc))
    s!"DAG validator (task {taskId}): source port region mismatch"
  let dst ← Machine.decodeResMemPort info ws c h w "result port"
  guardOk (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true)
    s!"DAG validator (task {taskId}): result port targets unknown output surface"
  Machine.checkSrcDstDisjoint src c h w dst c h w "one-source task"
  let srcStage? ← Machine.decodeSrcStage ws isNeAct src h th regSrc1Base regSrc1RowStride "source port"
  let dstStage? ← Machine.decodeResStage ws isNeAct dst c w th "result port"
  Machine.checkIntraTaskL2 (Machine.oneSrcL2Accesses src dst c h w srcStage? dstStage?)
  pure (dst, srcStage?.toList ++ dstStage?.toList)

/-- Validate a two-source PE binary task's registers, opcode, dims, tile height, broadcast dims,
    both source regions, decoded result region, same-task source/result disjointness, and DMA L2
    staging ranges + intra-task L2 disjointness. -/
def validateDagTwoSrc (info : HwxInfo) (out0 : ValidatedSurface) (ws : Array DecodedWrite)
    (binOp : PeBinOp) (rev : Bool) (xDims zDims outDims : TensorDims)
    (xReg zReg : Machine.MemRegion) (taskId : Nat) :
    Except String (Machine.MemRegion × List Machine.L2Range) := do
  let wOp ← requireSome (ws.find? (·.byteAddr == regPeOp))
    s!"DAG validator (task {taskId}): two-source PE task missing peOp register"
  guardOk (wOp.value == binOp.regValue)
    s!"DAG validator (task {taskId}): two-source peOp {toHex wOp.value.toNat} != expected {toHex binOp.regValue.toNat}"
  requireNone (ws.find? (fun w => !Machine.binaryRegs.contains w.byteAddr)) fun w =>
    s!"DAG validator (task {taskId}): register {toHex w.byteAddr} outside allowed two-source PE register set"
  let (c, h, w) ← Machine.decodeDims ws
  guardOk (c == outDims.c && h == outDims.h && w == outDims.w)
    s!"DAG validator (task {taskId}): decoded dims {c}x{h}x{w} != expected {outDims.c}x{outDims.h}x{outDims.w}"
  let th ← Machine.decodeTh ws h
  let bcast ← Machine.reg ws regPeBcast "peBcast"
  let (c1, h1, w1) ← Machine.srcDims bcast "src1" c h w
  let (c2, h2, w2) ← Machine.srcDims bcast "src2" c h w
  let hw1 := if rev then zDims else xDims
  let hw2 := if rev then xDims else zDims
  let expReg1 := if rev then zReg else xReg
  let expReg2 := if rev then xReg else zReg
  guardOk (c1 == hw1.c && h1 == hw1.h && w1 == hw1.w)
    s!"DAG validator (task {taskId}): src1 broadcast dims {c1}x{h1}x{w1} != expected {hw1.c}x{hw1.h}x{hw1.w}"
  guardOk (c2 == hw2.c && h2 == hw2.h && w2 == hw2.w)
    s!"DAG validator (task {taskId}): src2 broadcast dims {c2}x{h2}x{w2} != expected {hw2.c}x{hw2.h}x{hw2.w}"
  let src1 ← Machine.decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    c1 h1 w1 "source 1 port"
  let src2 ← Machine.decodeSrcMemPort info ws regSrc2Cfg "src2Cfg"
    regSrc2Base regSrc2ChanStride regSrc2RowStride
    regSrc2Fmt regSrc2BaseLo regSrc2BaseHi regSrc2DmaRowStride regSrc2DmaPlaneStride
    c2 h2 w2 "source 2 port"
  guardOk (decide (src1 = expReg1))
    s!"DAG validator (task {taskId}): source 1 port region mismatch"
  guardOk (decide (src2 = expReg2))
    s!"DAG validator (task {taskId}): source 2 port region mismatch"
  let dst ← Machine.decodeResMemPort info ws c h w "result port"
  guardOk (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true)
    s!"DAG validator (task {taskId}): result port targets unknown output surface"
  Machine.checkSrcDstDisjoint src1 c1 h1 w1 dst c h w "two-source task (src1)"
  Machine.checkSrcDstDisjoint src2 c2 h2 w2 dst c h w "two-source task (src2)"
  let src1Stage? ← Machine.decodeSrcStage ws false src1 h1 th regSrc1Base regSrc1RowStride "source 1 port"
  let src2Stage? ← Machine.decodeSrcStage ws false src2 h2 th regSrc2Base regSrc2RowStride "source 2 port"
  let dstStage? ← Machine.decodeResStage ws false dst c w th "result port"
  Machine.checkIntraTaskL2
    (Machine.twoSrcL2Accesses src1 c1 h1 w1 src2 c2 h2 w2 dst c h w src1Stage? src2Stage? dstStage?)
  pure (dst, src1Stage?.toList ++ src2Stage?.toList ++ dstStage?.toList)

/-- Normalize signed zero (`-0.0 = 0x8000`) to `+0.0 = 0x0000` for NE MAC weight comparison
    (matching hardware zero-skipping sparse encoding and `macProd` zero short-circuit). -/
def zeroNormF16 (w : UInt16) : UInt16 :=
  if (w &&& 0x7fff) == 0 then 0x0000 else w

/-- `true` iff two weight arrays have identical length and agree up to signed-zero normalization. -/
def weightsMatch (a b : Array UInt16) : Bool :=
  a.size == b.size &&
  (List.range a.size).all fun i => zeroNormF16 (a.getD i 0x0000) == zeroNormF16 (b.getD i 0x0000)

/-- Validate the `dwGroups` register presence and depthwise constraints for an NE conv task. -/
def checkDagNeConvDw (ws : Array DecodedWrite) (taskId cin cout kh kw sy sx ocg : Nat)
    (isDw : Bool) : Except String Unit := do
  let dwW? := ws.find? (·.byteAddr == regDwGroups)
  if isDw then
    let wDw ← requireSome dwW?
      s!"DAG validator (task {taskId}): depthwise NE conv missing dwGroups register"
    let pgi ← decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn"
    guardOk (pgi == 1 && cin == cout && cin > 1 && ocg == 0 && !(kh == 1 && kw == 1 && sx == 1 && sy == 1))
      s!"DAG validator (task {taskId}): invalid depthwise NE conv dwGroups/ocg configuration"
  else
    requireNone dwW? fun _ =>
      s!"DAG validator (task {taskId}): dense NE conv must not write dwGroups register"

/-- Validate the fused post-MAC activation (`none`, `relu`, or PWL LUT) of a decoded NE conv kernel. -/
def checkDagNeConvAct (taskId : Nat) (kern : Machine.DecodedNeConvKernel) (act : ConvActDesc) :
    Except String Unit := do
  match act with
  | .none =>
    guardOk (kern.relu == false && kern.pwl? == none)
      s!"DAG validator (task {taskId}): expected NE conv post-op none"
  | .relu =>
    guardOk (kern.relu == true && kern.pwl? == none)
      s!"DAG validator (task {taskId}): expected NE conv post-op relu"
  | .lut actOp =>
    let expPwl ← requireSome (expectedPwlLut? actOp)
      s!"DAG validator (task {taskId}): unsupported NE conv fused LUT op {repr actOp}"
    guardOk (kern.relu == false && kern.pwl? == some expPwl)
      s!"DAG validator (task {taskId}): decoded NE conv fused PWL LUT mismatch"

/-- Validate a native fp16 NE convolution task's register allowlist, dims, convCfg, tile height,
    disabled `src2Cfg`, `neCommon`/`neTile`/`dwGroups`, decoded `__KERN_0` kernel (weights, bias,
    fused ReLU or PWL LUT), source & result regions, same-task source/result disjointness, and
    DMA L2 staging ranges + intra-task L2 disjointness. -/
def validateDagNeConv (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks taskId : Nat) (ws : Array DecodedWrite)
    (inDims outDims : TensorDims) (kh kw sy sx pt pl : Nat) (isDw : Bool)
    (weights : Array UInt16) (bias? : Option (Array UInt16)) (act : ConvActDesc)
    (expSrc : Machine.MemRegion) :
    Except String (Machine.MemRegion × List Machine.L2Range) := do
  requireNone (ws.find? (fun w => !Machine.neConvRegs.contains w.byteAddr)) fun w =>
    s!"DAG validator (task {taskId}): register {toHex w.byteAddr} outside allowed NE conv register set"
  let (cin, hin, win, cout, hout, wout) ← Machine.decodeNeConvDims ws
  let expHin := Machine.convHinReg inDims.h kh sy pt outDims.h
  let expWin := Machine.convWinReg inDims.w kw sx pl outDims.w
  guardOk (cin == inDims.c && hin == expHin && win == expWin &&
      cout == outDims.c && hout == outDims.h && wout == outDims.w)
    s!"DAG validator (task {taskId}): NE conv dims ({cin}x{hin}x{win} -> {cout}x{hout}x{wout}) != expected ({inDims.c}x{expHin}x{expWin} -> {outDims.c}x{outDims.h}x{outDims.w})"
  let (dkh, dkw, dsy, dsx, dpt, dpl) ← Machine.decodeNeConvCfg ws hin win hout wout
  guardOk (dkh == kh && dkw == kw && dsy == sy && dsx == sx && dpt == pt && dpl == pl)
    s!"DAG validator (task {taskId}): NE convCfg ({dkh}x{dkw}, s={dsy}x{dsx}, p={dpt},{dpl}) != expected ({kh}x{kw}, s={sy}x{sx}, p={pt},{pl})"
  let th ← Machine.decodeTh ws hout
  checkDisabledSrc2 ws
  let neComWord ← Machine.reg ws regNeCommon "neCommon"
  let kind ← decodeFieldChecked neCommonLayout neComWord "kind"
  let wide3x3 ← decodeFieldChecked neCommonLayout neComWord "wide3x3"
  guardOk (kind == 0 && wide3x3 == 0)
    s!"DAG validator (task {taskId}): NE conv expected neCommon kind=0, wide3x3=0"
  let f := (← decodeFieldChecked neCommonLayout neComWord "F").toNat
  let neTileWord ← Machine.reg ws regNeTile "neTile"
  let ocg := (← decodeFieldChecked neTileLayout neTileWord "ocg").toNat
  let fat := (← decodeFieldChecked neTileLayout neTileWord "fat").toNat
  let wu := (← decodeFieldChecked neTileLayout neTileWord "WU").toNat
  checkDagNeConvDw ws taskId cin cout kh kw sy sx ocg isDw
  let kern ← Machine.decodeNeConvKernel hwx info ws taskId (taskId + 1 == totalTasks)
    cin cout kh kw sy sx isDw f ocg fat wu
  guardOk (weightsMatch kern.weights weights)
    s!"DAG validator (task {taskId}): decoded NE conv weights mismatch"
  let expBias : Array UInt16 := match bias? with
    | some b => b
    | none => Array.replicate cout 0x0000
  guardOk (kern.bias == expBias)
    s!"DAG validator (task {taskId}): decoded NE conv bias mismatch"
  checkDagNeConvAct taskId kern act
  let src ← Machine.decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    cin hin win "source port"
  guardOk (decide (src = expSrc))
    s!"DAG validator (task {taskId}): NE conv source port region mismatch"
  guardOk (match src.target with | .l2 => hin == inDims.h && win == inDims.w | _ => true)
    s!"DAG validator (task {taskId}): L2-resident NE conv source cannot be cropped"
  let dst ← Machine.decodeResMemPort info ws cout hout wout "result port"
  guardOk (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true)
    s!"DAG validator (task {taskId}): NE conv result port targets unknown output surface"
  Machine.checkSrcDstDisjoint src cin hin win dst cout hout wout "NE conv task"
  let srcStage? ← Machine.decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th "source port"
  let effOcg := if isDw then 0 else ocg
  let dstStage? ← Machine.decodeNeConvResStage ws dst f effOcg fat th "result port"
  Machine.checkIntraTaskL2 (Machine.neConvL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
  pure (dst, srcStage?.toList ++ dstStage?.toList)

/-- Validate the op, registers, ports, LUT/kernel (if any), and DMA L2 staging ranges of one
    `(nd, task)` pair, returning the decoded result `MemRegion` and DMA staging ranges. -/
def validateDagNodeTask (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks taskId : Nat) (nd : DagAneNode) (task : DecodedTask) (loc : LiveLocMap) :
    Except String (Machine.MemRegion × List Machine.L2Range) := do
  let ws := task.writes
  match nd with
  | .unary inId _ dims op =>
    let (srcReg, srcDims) ← requireSome (lookupLoc loc inId)
      s!"DAG validator (task {taskId}): input value {inId} is not live"
    guardOk (decide (srcDims = dims))
      s!"DAG validator (task {taskId}): input value {inId} dims mismatch"
    match op with
    | .peAbs =>
      guardOk (classifyTask task == .peOp)
        s!"DAG validator (task {taskId}): expected PE task for abs"
      let peComW ← Machine.reg ws regPeCommon "peCommon"
      let mode ← decodeFieldChecked peCommonLayout peComW "mode"
      guardOk (mode == peCommonOneSrcValue)
        s!"DAG validator (task {taskId}): expected one-source PE mode, got {toHex mode.toNat}"
      let wOp ← requireSome (ws.find? (·.byteAddr == regPeOp))
        s!"DAG validator (task {taskId}): unary abs task missing peOp register"
      guardOk (wOp.value == peOpAbsValue)
        s!"DAG validator (task {taskId}): expected peOp abs, got {toHex wOp.value.toNat}"
      validateDagOneSrc info out0 ws Machine.knownRegs false dims srcReg taskId
    | .peSquare =>
      guardOk (classifyTask task == .peOp)
        s!"DAG validator (task {taskId}): expected PE task for square"
      let peComW ← Machine.reg ws regPeCommon "peCommon"
      let mode ← decodeFieldChecked peCommonLayout peComW "mode"
      guardOk (mode == peCommonOneSrcValue)
        s!"DAG validator (task {taskId}): expected one-source PE mode, got {toHex mode.toNat}"
      let wOp ← requireSome (ws.find? (·.byteAddr == regPeOp))
        s!"DAG validator (task {taskId}): unary square task missing peOp register"
      guardOk (wOp.value == peOpSquareValue)
        s!"DAG validator (task {taskId}): expected peOp square, got {toHex wOp.value.toNat}"
      validateDagOneSrc info out0 ws Machine.knownRegs false dims srcReg taskId
    | .peChain inScale bias scale =>
      guardOk (classifyTask task == .peOp)
        s!"DAG validator (task {taskId}): expected PE task for chain"
      let peComW ← Machine.reg ws regPeCommon "peCommon"
      let mode ← decodeFieldChecked peCommonLayout peComW "mode"
      guardOk (mode == peCommonOneSrcValue)
        s!"DAG validator (task {taskId}): expected one-source PE mode, got {toHex mode.toNat}"
      requireNone (ws.find? (·.byteAddr == regPeOp)) fun _ =>
        s!"DAG validator (task {taskId}): chain task must not write peOp register"
      guardOk (inScale.isSome || bias.isSome || scale.isSome)
        s!"DAG validator (task {taskId}): chain task requires at least one constant"
      checkChainReg ws regPeInScale inScale "peInScale"
      checkChainReg ws regPeBias bias "peBias"
      checkChainReg ws regPeScale scale "peScale"
      validateDagOneSrc info out0 ws Machine.chainRegs false dims srcReg taskId
    | .neAct actOp =>
      let clsOk : Bool := match actOp with
        | .copy => classifyTask task == .neAct || classifyTask task == .neView
        | _ => classifyTask task == .neAct
      guardOk clsOk
        s!"DAG validator (task {taskId}): expected standalone NE activation task"
      let dwWord ← Machine.reg ws regDwGroups "dwGroups"
      let perGroupIn ← decodeFieldChecked dwGroupsLayout dwWord "perGroupIn"
      guardOk (perGroupIn == 1)
        s!"DAG validator (task {taskId}): expected dwGroups perGroupIn = 1, got {perGroupIn}"
      let neComWord ← Machine.reg ws regNeCommon "neCommon"
      let kind ← decodeFieldChecked neCommonLayout neComWord "kind"
      let wide3x3 ← decodeFieldChecked neCommonLayout neComWord "wide3x3"
      guardOk (kind == 0 && wide3x3 == 0)
        s!"DAG validator (task {taskId}): expected neCommon kind=0, wide3x3=0"
      let neTileWord ← Machine.reg ws regNeTile "neTile"
      let ocg ← decodeFieldChecked neTileLayout neTileWord "ocg"
      guardOk (ocg == 0)
        s!"DAG validator (task {taskId}): expected neTile ocg = 0, got {ocg}"
      let neOpWord ← Machine.reg ws regNeOp "neOp"
      let noShift ← decodeFieldChecked neActOpLayout neOpWord "noShift"
      let relu ← decodeFieldChecked neActOpLayout neOpWord "relu"
      let lut ← decodeFieldChecked neActOpLayout neOpWord "lut"
      guardOk (noShift == 1)
        s!"DAG validator (task {taskId}): expected neOp noShift = 1, got {noShift}"
      let neScaleWord ← Machine.reg ws regNeScale "neScale"
      let scaleVal ← decodeFieldChecked neScaleLayout neScaleWord "val"
      guardOk (scaleVal == fp16OneBits)
        s!"DAG validator (task {taskId}): expected neScale = 1.0, got {toHex scaleVal.toNat}"
      match expectedPwlLut? actOp with
      | none =>
        let expRelu : UInt32 := match actOp with | .relu => 1 | _ => 0
        guardOk (lut == 0 && relu == expRelu)
          s!"DAG validator (task {taskId}): expected neOp (lut=0, relu={expRelu}), got (lut={lut}, relu={relu})"
        validateDagOneSrc info out0 ws Machine.neActRegs true dims srcReg taskId
      | some expPwl =>
        guardOk (lut == 1 && relu == 0)
          s!"DAG validator (task {taskId}): expected neOp (lut=1, relu=0), got (lut={lut}, relu={relu})"
        let pwl ← Machine.decodeLutTableAt hwx info ws taskId (taskId + 1 == totalTasks)
        guardOk (pwl == expPwl)
          s!"DAG validator (task {taskId}): decoded PWL LUT {repr pwl} != expected {repr expPwl}"
        validateDagOneSrc info out0 ws Machine.neActLutRegs true dims srcReg taskId
  | .binary xId zId _ xDims zDims outDims binOp rev =>
    let (xReg, xD) ← requireSome (lookupLoc loc xId)
      s!"DAG validator (task {taskId}): input value {xId} is not live"
    let (zReg, zD) ← requireSome (lookupLoc loc zId)
      s!"DAG validator (task {taskId}): input value {zId} is not live"
    guardOk (decide (xD = xDims ∧ zD = zDims))
      s!"DAG validator (task {taskId}): binary input dims mismatch"
    guardOk (classifyTask task == .peOp)
      s!"DAG validator (task {taskId}): expected PE task for binary op"
    let peComW ← Machine.reg ws regPeCommon "peCommon"
    let mode ← decodeFieldChecked peCommonLayout peComW "mode"
    guardOk (mode == peCommonTwoSrcValue)
      s!"DAG validator (task {taskId}): expected two-source PE mode, got {toHex mode.toNat}"
    validateDagTwoSrc info out0 ws binOp rev xDims zDims outDims xReg zReg taskId
  | .neConv inId _ inDims outDims kh kw sy sx pt pl isDw weights bias? act =>
    let (srcReg, srcD) ← requireSome (lookupLoc loc inId)
      s!"DAG validator (task {taskId}): input value {inId} is not live"
    guardOk (decide (srcD = inDims))
      s!"DAG validator (task {taskId}): NE conv input value {inId} dims mismatch"
    guardOk (classifyTask task == .neConv)
      s!"DAG validator (task {taskId}): expected NE conv task"
    validateDagNeConv hwx info out0 totalTasks taskId ws inDims outDims kh kw sy sx pt pl isDw
      weights bias? act srcReg

/-- Validate one `(nd, task)` step at `taskId`, enforcing disjointness of both the result region
    and all DMA L2 staging ranges against all currently live values (including sources whose
    `lastUse == taskId`) before pruning dead bindings (`lastUse ≤ taskId`). -/
def validateDagStep (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks : Nat) (lastUse : ValueId → Nat)
    (taskId : Nat) (nd : DagAneNode) (task : DecodedTask) (loc : LiveLocMap) :
    Except String LiveLocMap := do
  guardOk (decide (task.writes.map (·.byteAddr)).toList.Nodup)
    s!"DAG validator (task {taskId}): duplicate register write"
  let (dst, stages) ← validateDagNodeTask hwx info out0 totalTasks taskId nd task loc
  checkDisjointAll dst nd.outDims taskId loc
  checkStageDisjointAll stages taskId loc
  let pruned := loc.filter fun e => lastUse e.1 > taskId
  pure ((nd.outId, dst, nd.outDims) :: pruned)

/-- Validate a sequence of `(nd, task)` steps starting at `taskId`. -/
def validateDagSteps (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks : Nat) (lastUse : ValueId → Nat) :
    Nat → List DagAneNode → List DecodedTask → LiveLocMap → Except String LiveLocMap
  | _, [], [], loc => .ok loc
  | taskId, nd :: nds, task :: tasks, loc => do
    let loc' ← validateDagStep hwx info out0 totalTasks lastUse taskId nd task loc
    validateDagSteps hwx info out0 totalTasks lastUse (taskId + 1) nds tasks loc'
  | _, _, _, _ => .error "DAG validator: task/node list length mismatch"

/-- Validate that `(hwx, info)` implements the multi-task PE + NE Act DAG `AneProgram` `prog`.
    Returns `.ok ()` without checking when `prog` is outside the modelled DAG fragment. -/
def validateDagHwx (prog : AneProgram) (hwx : ByteArray) (info : HwxInfo) : Except String Unit :=
  match extractDagAne? prog with
  | none => .ok ()
  | some desc => do
    let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
    let tasks ← decodeTaskStream info.target text
    guardOk (tasks.size >= 1) "DAG validator: program has no tasks"
    guardOk (tasks.size == desc.nodes.size)
      s!"DAG validator: expected {desc.nodes.size} tasks, got {tasks.size}"
    let ins := info.surfaces.filter (·.direction == .input)
    let outs := info.surfaces.filter (·.direction == .output)
    guardOk (ins.size == desc.inputs.size)
      s!"DAG validator: expected {desc.inputs.size} input surface(s), got {ins.size}"
    guardOk (outs.size == 1)
      s!"DAG validator: expected 1 output surface, got {outs.size}"
    guardOk (decide (ins.map (·.sect.addr)).toList.Nodup)
      "DAG validator: duplicate input surface VM address"
    guardOk (decide (outs.map (·.sect.addr)).toList.Nodup)
      "DAG validator: duplicate output surface VM address"
    let out0 ← requireSome outs[0]? "DAG validator: missing output surface 0"
    let loc0 ← initDagLoc ins.toList desc.inputs.toList
    let lastUse := lastUseOf desc.nodes.toList desc.outId tasks.size
    let locFinal ← validateDagSteps hwx info out0 tasks.size lastUse 0
      desc.nodes.toList tasks.toList loc0
    let (outReg, outDims) ← requireSome (lookupLoc locFinal desc.outId)
      s!"DAG validator: output value {desc.outId} missing from final live map"
    guardOk (decide (outDims = desc.outDims))
      s!"DAG validator: final output dims {repr outDims} != expected {repr desc.outDims}"
    guardOk (decide (outReg = outputSurfRegion out0 desc.outDims))
      "DAG validator: final output region does not match output surface 0"
    guardOk (out0.span.toNat == surfSpan desc.outDims)
      s!"DAG validator: output surface span {out0.span.toNat} != expected {surfSpan desc.outDims}"

end Vane.Backend.ValidateDag