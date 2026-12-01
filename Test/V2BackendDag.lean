import Test.Harness
import Vane.Ane.Types
import Vane.Backend.ValidateDag
import Vane.Backend.SyncAndEmit
import Vane.Spec.Machine
import Vane.Spec.PeAneDesc
import Vane.Spec.NeActAneDesc
import Vane.Spec.DagAneDesc
import Vane.Spec.FrozenBackendDag

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Program
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateDag
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine

/-!
# Target 3 Tests — Multi-Task PE + NE Act DAG Verified Translation Validation
-/

namespace V2BackendDagTests

/-- Edge-value fp16 palette covering ±0, ±subnormals, normals, ±Inf, and ±NaN payloads. -/
private def dagEdgePalette : Array UInt16 := #[
  0x0000, 0x8000, 0x0001, 0x8001, 0x0002, 0x8002, 0x03ff, 0x83ff,
  0x0400, 0x8400, 0x3400, 0xb400, 0x3800, 0xb800, 0x3c00, 0xbc00,
  0x3e00, 0xbe00, 0x4000, 0xc000, 0x4200, 0xc200, 0x4600, 0xc600,
  0x5640, 0xd640, 0x7bff, 0xfbff, 0x7c00, 0xfc00, 0x7c01, 0xfc01,
  0x7e00, 0xfe00, 0x7fff, 0xffff
]

private def mkU16Tensor (d : TensorDims) (seed : Nat) : Tensor UInt16 d :=
  fun ch r col =>
    let idx := (ch.val * 37 + r.val * 13 + col.val * 5 + seed) % dagEdgePalette.size
    dagEdgePalette.getD idx 0x3c00

private def mkDagInputs (aneIn : AneProgram) (h : DagAneProgram aneIn) (seed : Nat) :
    DagAneInputs aneIn h :=
  fun i => mkU16Tensor (dagAneDesc aneIn h).inputs[i].dims (seed + i.val * 11)

private def expectedDagBytes (aneIn : AneProgram) (h : DagAneProgram aneIn)
    (xs : DagAneInputs aneIn h) : ByteArray :=
  let d := dagAneOutDims aneIn h
  let surf : Machine.Surface UInt16 := Array.ofFn (n := surfSpan d / 2) fun i =>
    let b := 2 * i.val
    let ch := b / surfPlane d
    let r := b % surfPlane d / surfRow d
    let xb := b % surfPlane d % surfRow d
    if hc : ch < d.c ∧ r < d.h ∧ xb / 2 < d.w then
      some (dagAneSem aneIn h xs ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨xb / 2, hc.2.2⟩)
    else
      none
  bytesOfSurface surf

private def mkTy (d : TensorDims) : TensorType :=
  { shape := #[1, d.c, d.h, d.w], dtype := .fp16 }

/-- Compile `aneIn` through `compileAneProgram`, assert `total == nodes.size`, and cross-check
    `Machine.runBytes` bit-for-bit against `dagAneSem`. -/
private def checkDagEndToEnd (label : String) (aneIn : AneProgram) (seed : Nat)
    (stripMode : StripMode := .off) : Except String CompiledMachineProgram := do
  let (_, cm) ← compileAneProgram aneIn stripMode true
  if cm.verifySummary.total != aneIn.graph.nodes.size then
    throw s!"{label}: expected total={aneIn.graph.nodes.size}, got {cm.verifySummary.total}"
  if h : DagAneProgram aneIn then
    let xs := mkDagInputs aneIn h seed
    let inBytes := (dagAneInputSurfaces aneIn h xs).map bytesOfSurface
    let outBytesArr ← Machine.runBytes cm.hwx inBytes
    if outBytesArr.size != 1 then
      throw s!"{label}: expected 1 output surface, got {outBytesArr.size}"
    let want := expectedDagBytes aneIn h xs
    if outBytesArr[0]! != want then
      throw s!"{label}: Machine.runBytes output differs from dagAneSem (got {outBytesArr[0]!.size}B, want {want.size}B)"
    pure cm
  else
    throw s!"{label}: input aneIn does not satisfy DagAneProgram"

/-- Find the file byte offset of the payload word for `byteAddr` in task `taskIdx`. -/
private def findRegFileOffsetAt (hwx : ByteArray) (info : HwxInfo) (taskIdx regAddr : Nat) :
    Except String Nat := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  let some t := tasks[taskIdx]? | throw s!"missing task {taskIdx}"
  let some w := t.writes.find? (·.byteAddr == regAddr)
    | throw s!"task {taskIdx}: register {toHex regAddr} not found"
  pure (info.textSection.offset.toNat + w.payloadOffset)

/-- Rebuild a decoded `DecodedTask` into a `TaskDesc` preserving BAR records and LUT relocations. -/
private def rebuildTaskDesc (t : DecodedTask) (totalTasks : Nat) : Except String TaskDesc := do
  let ene ← decodeFieldChecked taskHeader8MultiLayout t.header[8]! "ene"
  let mut plain : Array RegWrite := #[]
  let mut bars : Array BarRegWrite := #[]
  let mut kRelocs : Array TaskReloc := #[]
  let mut i := 0
  while i < t.writes.size do
    let w := t.writes[i]!
    match w.barSlot with
    | none =>
      plain := plain.push { byteAddr := w.byteAddr, value := w.value }
      i := i + 1
    | some slot =>
      if i + 1 < t.writes.size && t.writes[i + 1]!.barSlot == some slot &&
          t.writes[i + 1]!.byteAddr == w.byteAddr + 4 then
        let bIdx := bars.size
        bars := bars.push { baseByteAddr := w.byteAddr, barSlot := slot, values := #[w.value, t.writes[i + 1]!.value] }
        if w.byteAddr == regKernelBaseLo || w.byteAddr == regLutBaseLo then
          kRelocs := kRelocs.push { barRecIndex := bIdx, payloadWordIndex := 0 }
        i := i + 2
      else
        bars := bars.push { baseByteAddr := w.byteAddr, barSlot := slot, values := #[w.value] }
        i := i + 1
  pure {
    taskId := t.taskIndex
    logNE := 0
    eneOverride := some ene.toNat
    header4Override := some (t.header.getD 4 taskHeaderWord4Const)
    isFirst := t.taskIndex == 0
    isLast := t.taskIndex + 1 == totalTasks
    liveL2Mask := t.header[7]!
    plainWrites := plain
    barWrites := bars
    kernelRelocs := kRelocs
  }

/-- Assert `validateDagHwx` fails with an error containing `wantSubstr`. -/
private def expectRejectedWith (label wantSubstr : String)
    (prog : AneProgram) (hwx : ByteArray) (info : HwxInfo) : Except String Unit :=
  match validateDagHwx prog hwx info with
  | .ok () => throw s!"{label}: expected rejection containing '{wantSubstr}', but got .ok ()"
  | .error msg =>
    if (msg.splitOn wantSubstr).length <= 1 then
      throw s!"{label}: expected error containing '{wantSubstr}', got '{msg}'"
    else
      pure ()

private def containsSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

/-- Check how many tasks read/write L2 vs BAR 3 scratch in a compiled HWX. -/
private def countStorageDomains (cm : CompiledMachineProgram) :
    Except String (Array Nat × Array Nat) := do
  let text ← readSlice cm.hwx cm.info.textSection.offset.toNat cm.info.textSection.size.toNat
  let tasks ← decodeTaskStream cm.info.target text
  let mut l2ResBases : Array Nat := #[]
  let mut scratchResBases : Array Nat := #[]
  for t in tasks do
    let ws := t.writes
    let (c, h, w) ← Machine.decodeDims ws
    let dst ← Machine.decodeResMemPort cm.info ws c h w "res"
    match dst.target with
    | .l2 => l2ResBases := l2ResBases.push dst.port.base
    | .scratch _ => scratchResBases := scratchResBases.push dst.port.base
    | _ => pure ()
  pure (l2ResBases, scratchResBases)

def runV2BackendDagTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Positive: PE->PE, PE->NE Act (LUT at taskId > 0), NE Act->PE chains across H16 & H17
  tasks := tasks.push (fun () => checkOk "v2-dag positive: PE->PE, PE->NE Act (LUT at taskId>0), NE Act->PE chains on H16 & H17" (do
    let d : TensorDims := { c := 4, h := 6, w := 11 }
    let ty := mkTy d
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- 1a. PE -> PE -> PE chain (`abs -> square -> chain`)
      let peChainProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty)]
          nodes := #[
            { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
            { name := "n1", op := .pe (.unary .square) none, inputs := #[1], outputs := #[(2, ty)] },
            { name := "n2", op := .pe (.unary (.chain (some 0x3800) (some 0x3c00) (some 0x4000))) none,
              inputs := #[2], outputs := #[(3, ty)] }
          ]
          outputs := #[3]
        }
      }
      checks := checks.push fun () => do let _ ← checkDagEndToEnd s!"{tgt.name}/pe-pe-pe" peChainProg 3; pure ()

      -- 1b. PE -> NE Act LUT at taskId = 1 -> PE -> NE Act LUT at taskId = 3
      let mixedProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty)]
          nodes := #[
            { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
            { name := "n1", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[1], outputs := #[(2, ty)] },
            { name := "n2", op := .pe (.unary (.chain none (some 0xc000) none)) none, inputs := #[2], outputs := #[(3, ty)] },
            { name := "n3", op := .neAct (.act (.lut .sign)) none 0, inputs := #[3], outputs := #[(4, ty)] }
          ]
          outputs := #[4]
        }
      }
      checks := checks.push fun () => do let _ ← checkDagEndToEnd s!"{tgt.name}/pe-lut-pe-lut" mixedProg 7; pure ()

      -- 1c. NE Act (relu) -> NE Act (clip) -> PE (square) -> NE Act (copy)
      let neFirstProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty)]
          nodes := #[
            { name := "n0", op := .neAct (.act .relu) none 0, inputs := #[0], outputs := #[(1, ty)] },
            { name := "n1", op := .neAct (.act (.lut (.clip (-1.5) 2.5))) none 0, inputs := #[1], outputs := #[(2, ty)] },
            { name := "n2", op := .pe (.unary .square) none, inputs := #[2], outputs := #[(3, ty)] },
            { name := "n3", op := .neAct (.act .copy) none 0, inputs := #[3], outputs := #[(4, ty)] }
          ]
          outputs := #[4]
        }
      }
      checks := checks.push fun () => do let _ ← checkDagEndToEnd s!"{tgt.name}/ne-lut-pe-copy" neFirstProg 13; pure ()
    runChecks parallel checks
  ))

  -- 2. Positive: Diamond / residual fan-out, 2 & 3 input broadcast DAGs, rev=true, self-edge mul(h, h)
  tasks := tasks.push (fun () => checkOk "v2-dag positive: diamond residual, 2 & 3-input broadcast (rev=true), self-edge mul(h,h) on H16 & H17" (do
    let d : TensorDims := { c := 4, h := 5, w := 9 }
    let ty := mkTy d
    let dBcastC : TensorDims := { c := 4, h := 1, w := 1 }
    let dBcastW : TensorDims := { c := 1, h := 1, w := 9 }
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- 2a. Residual diamond: x -> abs -> relu6 -> add(x, _) -> mul(h, h) (self-edge!)
      let diamondProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty)]
          nodes := #[
            { name := "abs", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
            { name := "relu6", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[1], outputs := #[(2, ty)] },
            { name := "res_add", op := .pe (.binary .add false) none, inputs := #[0, 2], outputs := #[(3, ty)] },
            { name := "self_mul", op := .pe (.binary .mul false) none, inputs := #[3, 3], outputs := #[(4, ty)] }
          ]
          outputs := #[4]
        }
      }
      checks := checks.push fun () => do let _ ← checkDagEndToEnd s!"{tgt.name}/diamond-self-mul" diamondProg 5; pure ()

      -- 2b. 3-input broadcast DAG with rev=true sub & max
      let threeInProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty), (1, "b", mkTy dBcastC), (2, "s", mkTy dBcastW)]
          nodes := #[
            { name := "sub_rev", op := .pe (.binary .sub true) none, inputs := #[0, 1], outputs := #[(3, ty)] },
            { name := "thresh", op := .neAct (.act (.lut (.thresholdedRelu 0.5))) none 0, inputs := #[3], outputs := #[(4, ty)] },
            { name := "mul_s", op := .pe (.binary .mul false) none, inputs := #[4, 2], outputs := #[(5, ty)] },
            { name := "max_x", op := .pe (.binary .max false) none, inputs := #[5, 0], outputs := #[(6, ty)] }
          ]
          outputs := #[6]
        }
      }
      checks := checks.push fun () => do let _ ← checkDagEndToEnd s!"{tgt.name}/3in-bcast-rev" threeInProg 17; pure ()

      -- 2c. 2-input fan-out DAG reading same input in both branches + clampMin/clampMax
      let twoBranchProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty), (1, "y", ty)]
          nodes := #[
            { name := "a", op := .neAct (.act (.lut (.clampMax (-0.5)))) none 0, inputs := #[0], outputs := #[(2, ty)] },
            { name := "b", op := .neAct (.act (.lut (.clampMin 1.5))) none 0, inputs := #[1], outputs := #[(3, ty)] },
            { name := "c", op := .pe (.binary .min true) none, inputs := #[2, 3], outputs := #[(4, ty)] },
            { name := "d", op := .neAct (.act (.lut (.threshold 0.0))) none 0, inputs := #[4], outputs := #[(5, ty)] }
          ]
          outputs := #[5]
        }
      }
      checks := checks.push fun () => do let _ ← checkDagEndToEnd s!"{tgt.name}/2in-two-branch" twoBranchProg 23; pure ()
    runChecks parallel checks
  ))

  -- 3. Positive: Forced L2, forced BAR 3 scratch, mixed L2+BAR 3, and multi-hop L2 & BAR 3 buffer reuse
  tasks := tasks.push (fun () => checkOk "v2-dag positive: forced L2, forced BAR 3 scratch, mixed L2+BAR 3, and 6-task L2 & BAR 3 buffer reuse" (do
    let d : TensorDims := { c := 4, h := 6, w := 16 }
    let ty := mkTy d
    let mkSixChain (tgt : Target) (mode : EdgePlacementMode) (metas : Array AneNodeMeta := #[]) : AneProgram := {
      graph := {
        target := tgt
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "t0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "t1", op := .neAct (.act .relu) none 0, inputs := #[1], outputs := #[(2, ty)] },
          { name := "t2", op := .pe (.unary .square) none, inputs := #[2], outputs := #[(3, ty)] },
          { name := "t3", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[3], outputs := #[(4, ty)] },
          { name := "t4", op := .pe (.unary (.chain (some 0x3800) (some 0x3c00) none)) none, inputs := #[4], outputs := #[(5, ty)] },
          { name := "t5", op := .neAct (.act (.lut .abs)) none 0, inputs := #[5], outputs := #[(6, ty)] }
        ]
        outputs := #[6]
      }
      defaultPlacement := mode
      nodeMeta := metas
    }
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      -- 3a. Forced L2 6-task chain — verify L2 placement & actual live-interval offset reuse!
      checks := checks.push fun () => do
        let cm ← checkDagEndToEnd s!"{tgt.name}/6chain-l2-reuse" (mkSixChain tgt .l2) 19
        let (l2Bases, scratchBases) ← countStorageDomains cm
        if l2Bases.size != 5 || !scratchBases.isEmpty then
          throw s!"{tgt.name}/6chain-l2-reuse: expected 5 L2 & 0 scratch intermediates, got {l2Bases.size} L2, {scratchBases.size} scratch"
        -- With 5 sequential intermediates and live-interval reuse, at least one L2 base repeats
        if l2Bases.toList.Nodup then
          throw s!"{tgt.name}/6chain-l2-reuse: expected L2 buffer reuse (repeated base), got distinct bases {l2Bases.toList}"

      -- 3b. Forced BAR 3 DRAM scratch 6-task chain — verify BAR 3 placement & offset reuse!
      checks := checks.push fun () => do
        let cm ← checkDagEndToEnd s!"{tgt.name}/6chain-dram-reuse" (mkSixChain tgt .dram) 29
        let (l2Bases, scratchBases) ← countStorageDomains cm
        if !l2Bases.isEmpty || scratchBases.size != 5 then
          throw s!"{tgt.name}/6chain-dram-reuse: expected 0 L2 & 5 scratch intermediates, got {l2Bases.size} L2, {scratchBases.size} scratch"
        if scratchBases.toList.Nodup then
          throw s!"{tgt.name}/6chain-dram-reuse: expected BAR 3 scratch buffer reuse, got distinct bases {scratchBases.toList}"

      -- 3c. Mixed L2 + BAR 3 scratch alternating placements via per-node `outPlacement`
      let mixedMetas : Array AneNodeMeta := #[
        { outPlacement := some .l2 },
        { outPlacement := some .dram },
        { outPlacement := some .l2 },
        { outPlacement := some .dram },
        { outPlacement := some .l2 },
        {}
      ]
      checks := checks.push fun () => do
        let cm ← checkDagEndToEnd s!"{tgt.name}/6chain-mixed-l2-dram" (mkSixChain tgt .auto mixedMetas) 31
        let (l2Bases, scratchBases) ← countStorageDomains cm
        if l2Bases.size != 3 || scratchBases.size != 2 then
          throw s!"{tgt.name}/6chain-mixed-l2-dram: expected 3 L2 & 2 scratch, got {l2Bases.size} L2, {scratchBases.size} scratch"

      -- 3d. Automatic L2+BAR 3 spilling on a diamond whose long-lived edge exceeds 2 MiB L2
      let bigD : TensorDims := { c := 16, h := 128, w := 320 }
      let bigTy := mkTy bigD
      let autoSpillProg : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", bigTy)]
          nodes := #[
            { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, bigTy)] },
            { name := "n1", op := .neAct (.act .relu) none 0, inputs := #[1], outputs := #[(2, bigTy)] },
            { name := "n2", op := .pe (.binary .add false) none, inputs := #[1, 2], outputs := #[(3, bigTy)] }
          ]
          outputs := #[3]
        }
        defaultPlacement := .auto
      }
      checks := checks.push fun () => do
        let (_, cm) ← compileAneProgram autoSpillProg .off true
        if cm.verifySummary.total != 3 then
          throw s!"{tgt.name}/auto-spill: expected total=3, got {cm.verifySummary.total}"
        let (_, scratchBases) ← countStorageDomains cm
        if scratchBases.isEmpty then
          throw s!"{tgt.name}/auto-spill: expected BAR 3 scratch spilling under auto placement"
        validateDagHwx autoSpillProg cm.hwx cm.info
    runChecks parallel checks
  ))

  -- 4. Positive: Out-of-scope DAG passthrough (`silu` and `conv1x1`)
  tasks := tasks.push (fun () => checkOk "v2-dag positive: out-of-scope DAGs (silu, conv1x1) pass compileAneProgram & validateDagHwx no-op" (do
    let d : TensorDims := { c := 4, h := 4, w := 8 }
    let ty := mkTy d
    let siluDag : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "n1", op := .neAct (.act (.lut .silu)) none 0, inputs := #[1], outputs := #[(2, ty)] }
        ]
        outputs := #[2]
      }
    }
    if DagAneProgram siluDag then
      throw "siluDag must not satisfy DagAneProgram"
    let (_, cmSilu) ← compileAneProgram siluDag .off true
    validateDagHwx siluDag cmSilu.hwx cmSilu.info
    let inBytes := bytesOfSurface (surfaceOf d (mkU16Tensor d 1))
    match Machine.runBytes cmSilu.hwx #[inBytes] with
    | .ok _ => throw "siluDag: expected Machine.runBytes to reject out-of-scope silu"
    | .error msg =>
      if !containsSubstr msg "unsupported" then
        throw s!"siluDag: expected 'unsupported' error from Machine.runBytes, got '{msg}'"

    -- Conv1x1 + PE DAG passthrough
    let wBytes := ByteArray.mk (Array.replicate (2 * 4 * 4) 0)
    let convDag : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "c0", op := .neConv 1 1 1 1 .same .dense 4 4 (.fp16 wBytes) none .none none 0 "conv1x1",
            inputs := #[0], outputs := #[(1, ty)] },
          { name := "p1", op := .pe (.unary .abs) none, inputs := #[1], outputs := #[(2, ty)] }
        ]
        outputs := #[2]
      }
    }
    if DagAneProgram convDag then
      throw "convDag must not satisfy DagAneProgram"
    let (_, cmConv) ← compileAneProgram convDag .off true
    validateDagHwx convDag cmConv.hwx cmConv.info
  ))

  -- 5. Negative tamper tests with specific expected error substrings
  tasks := tasks.push (fun () => checkOk "v2-dag negative: validateDagHwx rejects every multi-task corruption class with specific errors" (do
    let d : TensorDims := { c := 4, h := 4, w := 8 }
    let ty := mkTy d

    -- Fixture A: 2-task PE(abs) -> NE Act(relu6 LUT at taskId=1) over L2
    let progA : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "n1", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[1], outputs := #[(2, ty)] }
        ]
        outputs := #[2]
      }
      defaultPlacement := .l2
    }
    let (_, cmA) ← compileAneProgram progA .off true

    -- 5a. Wrong task count (1-task HWX validated against 2-task progA)
    let singleProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[{ name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] }]
        outputs := #[1]
      }
    }
    let (_, cmSingle) ← compileAneProgram singleProg .off true
    expectRejectedWith "wrong task count" "expected 2 tasks, got 1" progA cmSingle.hwx cmSingle.info

    -- 5b. Wrong op at task 0 (abs -> square)
    let peOpOff ← findRegFileOffsetAt cmA.hwx cmA.info 0 regPeOp
    let badOpHwx ← putU32LE cmA.hwx peOpOff peOpSquareValue
    expectRejectedWith "wrong peOp at task 0" "expected peOp abs" progA badOpHwx (← validateHwx badOpHwx)

    -- 5c. Wrong LUT at task k = 1 > 0 (tamper hi word 1 in __KERN_0)
    let some kSecA := cmA.info.kernelSection | throw "missing __KERN_0 in cmA"
    let badLutHwx ← putU16LE cmA.hwx (kSecA.offset.toNat + 2 * 1) 0x4800
    expectRejectedWith "wrong LUT word at task 1" "decoded PWL LUT" progA badLutHwx (← validateHwx badLutHwx)

    -- 5d. Wrong lutCfg.task at task k = 1 (set task = 0 instead of 1)
    let lutCfgOff ← findRegFileOffsetAt cmA.hwx cmA.info 1 regLutCfg
    let badLutCfgW ← encodeWord chunkSlotLayout #[("enable", 1), ("on20", 1), ("task", 0)]
    let badLutCfgHwx ← putU32LE cmA.hwx lutCfgOff badLutCfgW
    expectRejectedWith "wrong lutCfg.task at task 1" "unsupported NE LUT lutCfg" progA badLutCfgHwx (← validateHwx badLutCfgHwx)

    -- 5e. Wrong kernelStage.stage at task k = 1 (set stage = 1 instead of 2)
    let ksOff ← findRegFileOffsetAt cmA.hwx cmA.info 1 regKernelStage
    let badKsW ← encodeWord kernelStageMultiLayout #[("sparse", 0), ("kernEn", 1), ("isLast", 1), ("kernCfg", 1), ("stage", 1)]
    let badKsHwx ← putU32LE cmA.hwx ksOff badKsW
    expectRejectedWith "wrong kernelStage.stage at task 1" "unsupported NE LUT kernelStage" progA badKsHwx (← validateHwx badKsHwx)

    -- 5f. Tampered L2 strides at task 1 (`regSrc1ChanStride` changed from 16 to 32)
    let l2ChsOff ← findRegFileOffsetAt cmA.hwx cmA.info 1 regSrc1ChanStride
    let badL2StrHwx ← putU32LE cmA.hwx l2ChsOff 32
    expectRejectedWith "tampered L2 chanStride" "L2 strides overlap" progA badL2StrHwx (← validateHwx badL2StrHwx)

    -- 5g. Tampered L2 base at task 1 (changed to non-matching base 64)
    let l2BaseOff ← findRegFileOffsetAt cmA.hwx cmA.info 1 regSrc1Base
    let badL2BaseHwx ← putU32LE cmA.hwx l2BaseOff 64
    expectRejectedWith "tampered L2 src1Base" "source port region mismatch" progA badL2BaseHwx (← validateHwx badL2BaseHwx)

    -- 5h. Wrong output surface base & strides
    let outRowOff ← findRegFileOffsetAt cmA.hwx cmA.info 1 regResDmaRowStride
    let badOutRowHwx ← putU32LE cmA.hwx outRowOff 128
    expectRejectedWith "tampered output surface rowStride" "strides overlap" progA badOutRowHwx (← validateHwx badOutRowHwx)

    let outPlaneOff ← findRegFileOffsetAt cmA.hwx cmA.info 1 regResDmaPlaneStride
    let badOutPlaneHwx ← putU32LE cmA.hwx outPlaneOff (surfPlane d + 64).toUInt32
    expectRejectedWith "tampered output surface planeStride" "out of bounds" progA badOutPlaneHwx (← validateHwx badOutPlaneHwx)

    let outBaseOff ← findRegFileOffsetAt cmA.hwx cmA.info 1 regResBaseLo
    let badOutBaseHwx ← putU32LE cmA.hwx outBaseOff 64
    let badOutBaseInfo0 ← validateHwx badOutBaseHwx
    let badOutBaseInfo : HwxInfo := {
      badOutBaseInfo0 with
      surfaces := badOutBaseInfo0.surfaces.map fun s =>
        if s.direction == .output then
          { s with span := s.span + 64, sect := { s.sect with size := s.sect.size + 64 } }
        else s
    }
    expectRejectedWith "non-zero output surface base" "final output region does not match" progA badOutBaseHwx badOutBaseInfo

    -- Fixture B: 3-task fan-out over L2 (`v1 = abs(x)`, `v2 = square(x)`, `out = sub(v1, v2)`)
    let progB : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "t0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "t1", op := .pe (.unary .square) none, inputs := #[0], outputs := #[(2, ty)] },
          { name := "t2", op := .pe (.binary .sub false) none, inputs := #[1, 2], outputs := #[(3, ty)] }
        ]
        outputs := #[3]
      }
      defaultPlacement := .l2
    }
    let (_, cmB) ← compileAneProgram progB .off true

    -- 5i. Swapped src1/src2 L2 bases at task 2
    let b2s1Off ← findRegFileOffsetAt cmB.hwx cmB.info 2 regSrc1Base
    let b2s2Off ← findRegFileOffsetAt cmB.hwx cmB.info 2 regSrc2Base
    let b2s1Val ← readU32LE cmB.hwx b2s1Off
    let b2s2Val ← readU32LE cmB.hwx b2s2Off
    let swapL2Hwx ← putU32LE (← putU32LE cmB.hwx b2s1Off b2s2Val) b2s2Off b2s1Val
    expectRejectedWith "swapped src1/src2 L2 bases" "source 1 port region mismatch" progB swapL2Hwx (← validateHwx swapL2Hwx)

    -- 5j. Overlapping live L2 buffer regions: make task 1 write to task 0's live L2 base!
    let b0ResOff ← findRegFileOffsetAt cmB.hwx cmB.info 0 regResBase
    let b1ResOff ← findRegFileOffsetAt cmB.hwx cmB.info 1 regResBase
    let b0Base ← readU32LE cmB.hwx b0ResOff
    let ovL2Hwx ← putU32LE cmB.hwx b1ResOff b0Base
    expectRejectedWith "overlapping live L2 buffer regions" "overlaps live value 1" progB ovL2Hwx (← validateHwx ovL2Hwx)

    -- Fixture C: Same 3-task fan-out over BAR 3 DRAM scratch
    let progC : AneProgram := { progB with defaultPlacement := .dram }
    let (_, cmC) ← compileAneProgram progC .off true

    -- 5k. Swapped src1/src2 BAR 3 scratch bases at task 2
    let c2s1Off ← findRegFileOffsetAt cmC.hwx cmC.info 2 regSrc1BaseLo
    let c2s2Off ← findRegFileOffsetAt cmC.hwx cmC.info 2 regSrc2BaseLo
    let c2s1Val ← readU32LE cmC.hwx c2s1Off
    let c2s2Val ← readU32LE cmC.hwx c2s2Off
    let swapScHwx ← putU32LE (← putU32LE cmC.hwx c2s1Off c2s2Val) c2s2Off c2s1Val
    expectRejectedWith "swapped src1/src2 BAR 3 scratch bases" "source 1 port region mismatch" progC swapScHwx (← validateHwx swapScHwx)

    -- 5l. Overlapping live BAR 3 scratch regions: make task 1 write to task 0's live scratch offset!
    let c0ResOff ← findRegFileOffsetAt cmC.hwx cmC.info 0 regResBaseLo
    let c1ResOff ← findRegFileOffsetAt cmC.hwx cmC.info 1 regResBaseLo
    let c0Base ← readU32LE cmC.hwx c0ResOff
    let ovScHwx ← putU32LE cmC.hwx c1ResOff c0Base
    expectRejectedWith "overlapping live BAR 3 scratch regions" "overlaps live value 1" progC ovScHwx (← validateHwx ovScHwx)

    -- 5m. Tampered BAR 3 scratch stride at task 2 (`regSrc1DmaRowStride` changed)
    let scRowOff ← findRegFileOffsetAt cmC.hwx cmC.info 2 regSrc1DmaRowStride
    let badScStrHwx ← putU32LE cmC.hwx scRowOff 32
    expectRejectedWith "tampered BAR 3 scratch rowStride" "not 64-byte aligned" progC badScStrHwx (← validateHwx badScStrHwx)

    -- 5n. Rebuild HWX with extra trailing task (task count mismatch 3 != 2)
    let textA ← readSlice cmA.hwx cmA.info.textSection.offset.toNat cmA.info.textSection.size.toNat
    let decA ← decodeTaskStream cmA.info.target textA
    let td0 ← rebuildTaskDesc decA[0]! 3
    let td1 ← rebuildTaskDesc decA[1]! 3
    let td2 : TaskDesc := { td0 with taskId := 2, isFirst := false, isLast := true }
    let kernA? ← match cmA.info.kernelSection with
      | some kSec => some <$> readSlice cmA.hwx kSec.offset.toNat kSec.size.toNat
      | none => pure none
    let threeEmit ← emitProgram {
      target := cmA.machine.target
      surfaces := cmA.machine.allSurfaces
      tasks := #[td0, td1, td2]
      kernel := kernA?
      scratch := none
      constants := zeroBytes textConstBytes
      ident := some "vane"
    }
    expectRejectedWith "extra trailing task" "expected 2 tasks, got 3" progA threeEmit.hwx threeEmit.info
  ))

  runTasks parallel tasks

end V2BackendDagTests