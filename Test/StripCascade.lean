module

public import Test.Harness

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Register
open Vane.Tiling
open Vane.Program
open Vane.Verify
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Matmul
open Vane.Frontend.SafeTensors
open Vane.Frontend.Onnx
open Vane.Frontend.Lower

/-- Build a 6-layer camera-denoise-shaped CNN (`3 -> 32 -> 32 -> 32 -> 32 -> 32 -> 3`,
    five 3x3 stride-1 conv+ReLU layers followed by a 1x1 projection) for spatial H-strip tests. -/
private def mkDenoiseGraphSpec (target : Target) (h w : Nat) (stripMode : Vane.Graph.StripMode) :
    Vane.Graph.GraphSpec := {
  target := target
  defaultPlacement := .auto
  stripMode := stripMode
  inputs := #[{ name := "x", shape := { c := 3, h := h, w := w } }]
  nodes := #[
    { id := "c0", inputs := #["x"],  op := .conv3x3 .dense 3 32 1 .same (mkM5aW3x3 3 32 false) (some (mkM5aBias 32)) .relu },
    { id := "c1", inputs := #["c0"], op := .conv3x3 .dense 32 32 1 .same (mkM5aW3x3 32 32 false) (some (mkM5aBias 32)) .relu },
    { id := "c2", inputs := #["c1"], op := .conv3x3 .dense 32 32 1 .same (mkM5aW3x3 32 32 false) (some (mkM5aBias 32)) .relu },
    { id := "c3", inputs := #["c2"], op := .conv3x3 .dense 32 32 1 .same (mkM5aW3x3 32 32 false) (some (mkM5aBias 32)) .relu },
    { id := "c4", inputs := #["c3"], op := .conv3x3 .dense 32 32 1 .same (mkM5aW3x3 32 32 false) (some (mkM5aBias 32)) .relu },
    { id := "c5", inputs := #["c4"], op := .conv1x1 32 3 (mkM5aW1x1 32 3 7) (some (mkM5aBias 3)) .none }
  ]
}

public def runStripCascadeTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Positive: all 4 asymmetric vertical 3x3 strip padding modes (dense + depthwise, H16 + H17)
  tasks := tasks.push (fun () => checkOk "m5a: PadMode.strip (full/top/mid/bot) single-task conv3x3 on H16 & H17 passes verifier" (do
    let stripCases : Array (Nat × Nat × Nat × Nat) := #[
      (8, 1, 1, 8), -- full frame
      (9, 1, 0, 8), -- top strip
      (10, 0, 0, 8), -- middle strip
      (9, 0, 1, 8)  -- bottom strip
    ]
    let mut subChecks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      for mode in #[Conv3x3Mode.dense, Conv3x3Mode.depthwise] do
        for (hIn, pt, pb, expHo) in stripCases do
          subChecks := subChecks.push fun () => do
            let sh : ConvSpec := {
              kernelSize := 3, mode := mode, h := hIn, w := 32, cin := 16, cout := 16,
              stride := 1, pad := .strip pt pb
            }
            if sh.outH != expHo || sh.outW != 32 || sh.padTop != pt || sh.padLeft != 1 then
              throw s!"strip({pt},{pb}) geometry mismatch: out=({sh.outH}x{sh.outW}), pad=({sh.padTop},{sh.padLeft})"
            let w := mkM5aW3x3 16 16 (mode == .depthwise)
            let c ← compileConv tgt sh w none true
            let s ← verifyHwxTasksSummary c.hwx c.info (requireKnownTask := true)
            if s.neConv != 1 then
              throw s!"expected 1 verified conv task, got {s.neConv}"
    runChecks parallel subChecks
  ))

  -- 2. Positive: 6-layer camera-denoise CNN (VGA 240x320) on H16 & H17 with stripMode = .auto -> 0 B scratch & shared __KERN_0
  for tgt in #[Target.h16, Target.h17] do
    tasks := tasks.push (fun () => checkOk s!"m5a: {tgt.name} 6-layer denoise VGA (240x320) auto-strip achieves 0B scratch & shared __KERN_0" (do
      let unstrippedTask :=
        let f := fun () => Vane.Graph.compileGraph (mkDenoiseGraphSpec tgt 240 320 .off)
        if parallel then Task.spawn (prio := .default) f else Task.pure (f ())
      let stripped ← Vane.Graph.compileGraph (mkDenoiseGraphSpec tgt 240 320 .auto)
      let _ ← verifyM5aGraph stripped stripped.taskCount
      if stripped.stripCount <= 1 || stripped.stripHeight == 0 then
        throw s!"expected stripped VGA denoise CNN (stripCount={stripped.stripCount}, stripHeight={stripped.stripHeight})"
      if stripped.taskCount != stripped.stripCount * 6 then
        throw s!"taskCount {stripped.taskCount} != stripCount({stripped.stripCount}) * 6"
      if stripped.scratchBytes != 0 then
        throw s!"expected 0 B DRAM scratch for stripped VGA denoise CNN, got {stripped.scratchBytes}B"
      let unstripped ← unstrippedTask.get
      if unstripped.scratchBytes == 0 then
        throw "expected unstripped VGA denoise CNN to spill to DRAM scratch"
      if stripped.kernelBytes != unstripped.kernelBytes then
        throw s!"expected shared __KERN_0 size {unstripped.kernelBytes}B, got {stripped.kernelBytes}B (no Sx duplication)"
      pure ()
    ))

  -- 3. Positive: 6-layer camera-denoise CNN (1080p 540x960) on H16 & H17 with stripMode = .auto -> <= 2 MiB scratch & shared __KERN_0
  for tgt in #[Target.h16, Target.h17] do
    tasks := tasks.push (fun () => checkOk s!"m5a: {tgt.name} 6-layer denoise 1080p (540x960) auto-strip <= 2 MiB scratch & shared __KERN_0" (do
      let singleTask :=
        let f := fun () => Vane.Graph.compileGraph (mkDenoiseGraphSpec tgt 16 960 .off)
        if parallel then Task.spawn (prio := .default) f else Task.pure (f ())
      let stripped ← Vane.Graph.compileGraph (mkDenoiseGraphSpec tgt 540 960 .auto)
      let _ ← verifyM5aGraph stripped stripped.taskCount
      if stripped.stripCount <= 1 || stripped.taskCount > 255 then
        throw s!"expected stripped 1080p with 2..255 tasks, got strips={stripped.stripCount}, tasks={stripped.taskCount}"
      if stripped.scratchBytes > 2 * 1024 * 1024 then
        throw s!"expected 1080p stripped scratch <= 2 MiB, got {stripped.scratchBytes}B"
      let singleStrip ← singleTask.get
      if stripped.kernelBytes != singleStrip.kernelBytes then
        throw s!"expected shared __KERN_0 size {singleStrip.kernelBytes}B, got {stripped.kernelBytes}B"
      pure ()
    ))

  -- 4. Positive: uneven remainder strip (H % h_out != 0) + mixed NE/LUT/PE input-skip + single-strip edge case
  let unevenStripped ← match Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .auto, stripMode := .fixed 8
      inputs := #[{ name := "x", shape := { c := 8, h := 25, w := 32 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv3x3 .dense 8 8 1 .same (mkM5aW3x3 8 8 false) none .relu },
        { id := "l0", inputs := #["c0"], op := .lut (.lut .silu) },
        { id := "p0", inputs := #["l0"], op := .pe1 (.chain (some 0x3800) none none) },
        { id := "res", inputs := #["p0", "x"], op := .pe2 .add false }
      ]
    } with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"unevenStripped setup failed: {e}")

  tasks := tasks.push (fun () => checkOk "m5a: uneven remainder strip (H=25, h_out=8 -> 4 strips) mixed conv3x3/lut/pe+input-skip passes S1-S5 & shares __KERN_0" (do
    let single ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .auto, stripMode := .fixed 25
      inputs := #[{ name := "x", shape := { c := 8, h := 25, w := 32 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv3x3 .dense 8 8 1 .same (mkM5aW3x3 8 8 false) none .relu },
        { id := "l0", inputs := #["c0"], op := .lut (.lut .silu) },
        { id := "p0", inputs := #["l0"], op := .pe1 (.chain (some 0x3800) none none) },
        { id := "res", inputs := #["p0", "x"], op := .pe2 .add false }
      ]
    }
    let _ ← verifyM5aGraph single 4
    if single.stripCount != 1 || single.stripHeight != 25 then
      throw s!"expected single-strip edge case stripCount=1 stripHeight=25, got count={single.stripCount} h={single.stripHeight}"
    -- [N1] Oversized fixed strip height (> H_full) clamps reported stripHeight to H_full
    let clamped ← Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .auto, stripMode := .fixed 100
      inputs := #[{ name := "x", shape := { c := 8, h := 25, w := 32 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv3x3 .dense 8 8 1 .same (mkM5aW3x3 8 8 false) none .relu }
      ]
    }
    let _ ← verifyM5aGraph clamped 1
    if clamped.stripCount != 1 || clamped.stripHeight != 25 then
      throw s!"expected clamped stripCount=1 stripHeight=25 for fixed 100 on H=25, got count={clamped.stripCount} h={clamped.stripHeight}"
    let _ ← verifyM5aGraph unevenStripped 16
    if unevenStripped.stripCount != 4 || unevenStripped.stripHeight != 8 then
      throw s!"expected 4 strips of height 8, got strips={unevenStripped.stripCount}, h={unevenStripped.stripHeight}"
    if unevenStripped.kernelBytes != single.kernelBytes then
      throw s!"expected shared __KERN_0 (conv+lut) {single.kernelBytes}B, got {unevenStripped.kernelBytes}B"
    -- Final remainder strip (strip 3, task 15) must have output height 1 (25 - 3*8)
    if unevenStripped.nodes[15]!.outDims.h != 1 then
      throw s!"expected remainder strip height 1, got {unevenStripped.nodes[15]!.outDims.h}"
    pure ()
  ))

  -- 5. Negative tamper: illegal strip padding pb = 2 (Hin=5, pt=0, Hout=5) rejected by verifier
  let baseStripPadConv ← match compileConv .h17 {
      kernelSize := 3, mode := .dense, h := 5, w := 32, cin := 4, cout := 4, stride := 1, pad := .strip 1 1
    } (mkM5aW3x3 4 4 false) none false with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"baseStripPadConv setup failed: {e}")

  tasks := tasks.push (fun () => checkErr "m5a neg: illegal strip padding pt=3 >= kh=3 (Hin=5, pt=3, Hout=5) rejected by verifier" (do
    let fCfg ← findM5aTaskRegOffset baseStripPadConv.hwx baseStripPadConv.info 0 regConvCfg
    let origCfg ← readU32LE baseStripPadConv.hwx fCfg
    -- Set pt bits [27:22] from 1 to 3 (>= kh=3) while keeping Hin=5, Hout=5
    let badCfg := (origCfg &&& (~~~((0x3f : UInt32) <<< 22))) ||| ((3 : UInt32) <<< 22)
    tamperM5aTaskReg baseStripPadConv.hwx baseStripPadConv.info 0 regConvCfg badCfg
  ) "3x3 spatial geometry mismatch")

  -- 6. Negative tamper: illegal strip padding pb < 0 (Hin=5, pt=1, Hout=3) rejected by verifier
  tasks := tasks.push (fun () => checkErr "m5a neg: illegal strip padding pb<0 (Hin=5, pt=1, Hout=3) rejected by verifier" (do
    let fHo ← findM5aTaskRegOffset baseStripPadConv.hwx baseStripPadConv.info 0 regHout
    let fTh ← findM5aTaskRegOffset baseStripPadConv.hwx baseStripPadConv.info 0 regTH
    let h1 ← putU32LE baseStripPadConv.hwx fHo 3
    let h2 ← putU32LE h1 fTh 3
    let badInfo ← validateHwx h2
    let _ ← verifyHwxTasks h2 badInfo (requireKnownTask := true)
    pure ()
  ) "3x3 spatial geometry mismatch")

  -- 7. Negative tamper: surface DMA row offset causing inter-channel plane bleed rejected by verifier
  let base2StripConv ← match Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .auto, stripMode := .fixed 4
      inputs := #[{ name := "x", shape := { c := 4, h := 16, w := 32 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv1x1 4 4 (mkM5aW1x1 4 4 1) none .none }
      ]
    } with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"base2StripConv setup failed: {e}")

  tasks := tasks.push (fun () => checkErr "m5a neg: sub-height surface DMA offset causing plane bleed rejected by verifier" (do
    -- Surface is C=4, H_full=16, W=32 -> rowStride=64, span=4096.
    -- Task 0 reads h=4 rows; shrink planeStride to 4*64=256 and set src1BaseLo=64:
    -- baseOff + extent = 64 + 3*256 + 256 = 1088 <= 4096 (fits in surface capacity),
    -- yet baseOff + h*rowStride = 64 + 256 = 320 > 256 = planeStride (inter-channel plane bleed!).
    let fBase ← findM5aTaskRegOffset base2StripConv.hwx base2StripConv.info 0 regSrc1BaseLo
    let fPlane ← findM5aTaskRegOffset base2StripConv.hwx base2StripConv.info 0 regSrc1DmaPlaneStride
    let h1 ← putU32LE base2StripConv.hwx fPlane (4 * 64)
    let h2 ← putU32LE h1 fBase 64
    let badInfo ← validateHwx h2
    let _ ← verifyHwxTasks h2 badInfo (requireKnownTask := true)
    pure ()
  ) "plane bleed")

  -- 8. Negative tamper: non-last strip setting 0x5500 kernelStage isLast=1 rejected by verifier
  tasks := tasks.push (fun () => checkErr "m5a neg: non-last strip output-surface write setting 0x5500 isLast=1 rejected by verifier" (do
    let fKs ← findM5aTaskRegOffset base2StripConv.hwx base2StripConv.info 0 regKernelStage
    let origKs ← readU32LE base2StripConv.hwx fKs
    tamperM5aTaskReg base2StripConv.hwx base2StripConv.info 0 regKernelStage (origKs ||| ((1 : UInt32) <<< 7))
  ) "kernelStage isLast=1 != expected 0")

  -- 9. Negative tamper: non-last strip emitting 0x5900 output stage on multi-strip output-surface write rejected
  tasks := tasks.push (fun () => checkErr "m5a neg: non-last strip output-surface write emitting 0x5900 output stage rejected by verifier" (do
    let textBytes ← readSlice base2StripConv.hwx base2StripConv.info.textSection.offset.toNat base2StripConv.info.textSection.size.toNat
    let decoded ← decodeTaskStream .h17 textBytes
    let t0 := decoded[0]!
    let t1 := decoded[1]!
    let rebuildTask := fun (t : DecodedTask) (extraPlain : Array RegWrite) => do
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
          if i + 1 < t.writes.size && t.writes[i + 1]!.barSlot == some slot && t.writes[i + 1]!.byteAddr == w.byteAddr + 4 then
            let bIdx := bars.size
            bars := bars.push { baseByteAddr := w.byteAddr, barSlot := slot, values := #[w.value, t.writes[i + 1]!.value] }
            if w.byteAddr == regKernelBaseLo then
              kRelocs := kRelocs.push { barRecIndex := bIdx, payloadWordIndex := 0 }
            i := i + 2
          else
            bars := bars.push { baseByteAddr := w.byteAddr, barSlot := slot, values := #[w.value] }
            i := i + 1
      pure ({
        taskId := t.taskIndex
        logNE := 0
        eneOverride := some ene.toNat
        isFirst := t.taskIndex == 0
        isLast := t.taskIndex == 1
        liveL2Mask := t.header[7]!
        plainWrites := plain ++ extraPlain
        barWrites := bars
        kernelRelocs := kRelocs
      } : TaskDesc)
    let badOutStage : Array RegWrite := #[
      { byteAddr := regOut0, value := out0Value },
      { byteAddr := regOut1, value := out1Value },
      { byteAddr := regOut2, value := (out2FormValue <<< 24) },
      { byteAddr := regOut3, value := out3Value },
      { byteAddr := regOut4, value := out4Value },
      { byteAddr := regOut5, value := out5Value }
    ]
    let kSec := base2StripConv.info.kernelSection.get!
    let kBytes ← readSlice base2StripConv.hwx kSec.offset.toNat kSec.size.toNat
    let inSurf ← makeFp16Surface .h17 "x" "input_x" .input 4 16 32
    let outSurf ← makeFp16Surface .h17 "y" "output_c0" .output 4 16 32
    let td0 ← rebuildTask t0 badOutStage
    let td1 ← rebuildTask t1 #[]
    let em ← emitProgram {
      target := .h17
      surfaces := #[inSurf, outSurf]
      tasks := #[td0, td1]
      kernel := some kBytes
      scratch := none
      constants := zeroBytes textConstBytes
      ident := some "vane"
    }
    let _ ← verifyHwxTasksSummary em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "non-last task must omit out0")

  -- 10. Negative compiler checks: over-limit (>255 tasks) and ineligible graphs (stride-2, skip-halo mismatch, broadcast pe2)
  tasks := tasks.push (fun () => checkErr "m5a neg: fixed strip height exceeding 255 kernel-bearing tasks rejected" (do
    let _ ← Vane.Graph.compileGraph (mkDenoiseGraphSpec .h17 64 32 (.fixed 1))
    pure ()
  ) "exceeding limit 255")

  tasks := tasks.push (fun () => checkErr "m5a neg: fixed strip height on stride-2 conv3x3 graph rejected" (do
    let _ ← Vane.Graph.compileGraph {
      target := .h17, stripMode := .fixed 4
      inputs := #[{ name := "x", shape := { c := 8, h := 16, w := 16 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv3x3 .dense 8 8 2 .same (mkM5aW3x3 8 8 false) none .none }
      ]
    }
    pure ()
  ) "requires stride=1 and pad=same")

  tasks := tasks.push (fun () => checkErr "m5a neg: fixed strip height on skip-halo mismatch graph rejected" (do
    let _ ← Vane.Graph.compileGraph {
      target := .h17, stripMode := .fixed 4
      inputs := #[{ name := "x", shape := { c := 8, h := 16, w := 16 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv3x3 .dense 8 8 1 .same (mkM5aW3x3 8 8 false) none .relu },
        { id := "c1", inputs := #["c0"], op := .conv3x3 .dense 8 8 1 .same (mkM5aW3x3 8 8 false) none .relu },
        { id := "add", inputs := #["c1", "c0"], op := .pe2 .add false }
      ]
    }
    pure ()
  ) "skip-halo interval mismatch")

  tasks := tasks.push (fun () => checkErr "m5a neg: fixed strip height on broadcast pe2 graph rejected" (do
    let _ ← Vane.Graph.compileGraph {
      target := .h17, stripMode := .fixed 4
      inputs := #[
        { name := "x", shape := { c := 8, h := 16, w := 16 } },
        { name := "b", shape := { c := 8, h := 1, w := 1 } }
      ]
      nodes := #[
        { id := "add", inputs := #["x", "b"], op := .pe2 .add false }
      ]
    }
    pure ()
  ) "spatial strip fusion ineligible")

  -- 11. [M2] Negative unit tests for validateConvShape / validateConvSafety on illegal PadMode.strip specs
  let dummyTiling : Tiling := {
    logNE := 4, f := 4, fat := 0, ocg := 0, shPref := 0, shMax := 0, tileHeight := 1
  }
  tasks := tasks.push (fun () => checkErr "m5a [M2] neg: PadMode.strip(1,0) with stride=2 rejected by validateConvShape" (do
    validateConvShape { kernelSize := 3, mode := .dense, h := 8, w := 32, cin := 4, cout := 4, stride := 2, pad := .strip 1 0 }
  ) "requires stride=1")

  tasks := tasks.push (fun () => checkErr "m5a [M2] neg: PadMode.strip(1,0) with stride=2 rejected by validateConvSafety" (do
    validateConvSafety .h17 { kernelSize := 3, mode := .dense, h := 8, w := 32, cin := 4, cout := 4, stride := 2, pad := .strip 1 0 } dummyTiling
  ) "requires stride=1")

  tasks := tasks.push (fun () => checkErr "m5a [M2] neg: PadMode.strip(2,0) rejected by validateConvShape" (do
    validateConvShape { kernelSize := 3, mode := .dense, h := 8, w := 32, cin := 4, cout := 4, stride := 1, pad := .strip 2 0 }
  ) "requires pt <= 1 and pb <= 1")

  tasks := tasks.push (fun () => checkErr "m5a [M2] neg: PadMode.strip(0,2) rejected by validateConvSafety" (do
    validateConvSafety .h17 { kernelSize := 3, mode := .dense, h := 8, w := 32, cin := 4, cout := 4, stride := 1, pad := .strip 0 2 } dummyTiling
  ) "requires pt <= 1 and pb <= 1")

  tasks := tasks.push (fun () => checkErr "m5a [M2] neg: PadMode.strip(1,0) with h=1 (h+pt+pb=2 < 3) rejected by validateConvShape" (do
    validateConvShape { kernelSize := 3, mode := .dense, h := 1, w := 32, cin := 4, cout := 4, stride := 1, pad := .strip 1 0 }
  ) "requires H + pt + pb >= 3")

  tasks := tasks.push (fun () => checkErr "m5a [M2] neg: PadMode.strip(0,0) with h=2 (h+pt+pb=2 < 3) rejected by validateConvSafety" (do
    validateConvSafety .h17 { kernelSize := 3, mode := .dense, h := 2, w := 32, cin := 4, cout := 4, stride := 1, pad := .strip 0 0 } dummyTiling
  ) "requires H + pt + pb >= 3")

  -- 12. [M2] Negative tamper: single-channel (C=1) sub-height surface window with baseOff + extent > cap rejected
  let baseC1StripConv ← match Vane.Graph.compileGraph {
      target := .h17, defaultPlacement := .auto, stripMode := .fixed 4
      inputs := #[{ name := "x", shape := { c := 1, h := 16, w := 32 } }]
      nodes := #[
        { id := "c0", inputs := #["x"], op := .conv1x1 1 1 (mkM5aW1x1 1 1 3) none .none }
      ]
    } with
    | .ok g => pure g
    | .error e => throw (IO.userError s!"baseC1StripConv setup failed: {e}")

  tasks := tasks.push (fun () => checkErr "m5a [M2] neg: C=1 sub-height surface window baseOff pushed past remaining rows (baseOff+extent > cap) rejected" (do
    -- Surface is C=1, H_full=16, W=32 -> rowStride=64, span=cap=1024.
    -- Task 0 reads h=4 rows (extent=256); setting src1BaseLo = 13*64 = 832 gives 832 + 256 = 1088 > 1024.
    tamperM5aTaskReg baseC1StripConv.hwx baseC1StripConv.info 0 regSrc1BaseLo (13 * 64)
  ) "exceeds")

  -- 13. Positive: Multi-scale U-Net (ConvNeXt + FasterNet partial_conv + stride-2 + P=2 convTranspose2x2 + zero-copy skip concat)
  tasks := tasks.push (fun () => checkOk "subgraph-strip: multi-scale H16 U-Net (ConvNeXt + FasterNet + s=2 + P=2 + skip concat) fuses per-block L2 strips, zero-copy skip concat, & slashes DRAM scratch" (do
    let mkUnetSpec (sm : Vane.Graph.StripMode) : Vane.Graph.GraphSpec := {
      target := .h16, defaultPlacement := .auto, stripMode := sm
      inputs := #[{ name := "x", shape := { c := 16, h := 128, w := 256 } }]
      nodes := #[
        { id := "stem", inputs := #["x"], op := .conv1x1 16 16 (mkM5aW1x1 16 16 1) (some (mkM5aBias 16)) .relu },
        -- Scale 1 ConvNeXt block (16 -> 64 -> 16 @ 128x256: 64ch = 4.19 MiB > 2 MiB L2)
        { id := "e1_dw", inputs := #["stem"], op := .conv3x3 .depthwise 16 16 1 .same (mkM5aW3x3 16 16 true) (some (mkM5aBias 16)) .none },
        { id := "e1_pw1", inputs := #["e1_dw"], op := .conv1x1 16 64 (mkM5aW1x1 16 64 2) (some (mkM5aBias 64)) .relu },
        { id := "e1_pw2", inputs := #["e1_pw1"], op := .conv1x1 64 16 (mkM5aW1x1 64 16 3) (some (mkM5aBias 16)) .none },
        { id := "e1_add", inputs := #["stem", "e1_pw2"], op := .pe2 .add false },
        -- Stride-2 downsample (128x256 -> 64x128)
        { id := "down12", inputs := #["e1_add"], op := .conv3x3 .dense 16 32 2 .same (mkM5aW3x3 16 32 false) (some (mkM5aBias 32)) .none },
        -- Scale 2 FasterNet block (32 -> 128 -> 32 @ 64x128: 128ch = 2.10 MiB > 2 MiB L2)
        { id := "b2_pc", inputs := #["down12"], op := .partialConv 32 8 (mkM5aW3x3 8 8 false) (some (mkM5aBias 8)) .none },
        { id := "b2_pw1", inputs := #["b2_pc"], op := .conv1x1 32 128 (mkM5aW1x1 32 128 4) (some (mkM5aBias 128)) .relu },
        { id := "b2_pw2", inputs := #["b2_pw1"], op := .conv1x1 128 32 (mkM5aW1x1 128 32 5) (some (mkM5aBias 32)) .none },
        { id := "b2_add", inputs := #["down12", "b2_pw2"], op := .pe2 .add false },
        -- P=2 ConvTranspose2x2 upsample (64x128 -> 128x256) + skip concat + 1x1 fuse
        { id := "up21", inputs := #["b2_add"], op := .convTranspose2x2 32 16 (mkM5aW1x1 (32 * 4) 16 10) (some (mkM5aBias 16)) .none },
        { id := "dec1_cat", inputs := #["up21", "e1_add"], op := .concat 1 },
        { id := "dec1_fuse", inputs := #["dec1_cat"], op := .conv1x1 32 16 (mkM5aW1x1 32 16 6) (some (mkM5aBias 16)) .relu },
        -- Scale 1 decoder ConvNeXt block + head
        { id := "d1_dw", inputs := #["dec1_fuse"], op := .conv3x3 .depthwise 16 16 1 .same (mkM5aW3x3 16 16 true) (some (mkM5aBias 16)) .none },
        { id := "d1_pw1", inputs := #["d1_dw"], op := .conv1x1 16 64 (mkM5aW1x1 16 64 7) (some (mkM5aBias 64)) .relu },
        { id := "d1_pw2", inputs := #["d1_pw1"], op := .conv1x1 64 16 (mkM5aW1x1 64 16 8) (some (mkM5aBias 16)) .none },
        { id := "d1_add", inputs := #["dec1_fuse", "d1_pw2"], op := .pe2 .add false },
        { id := "head", inputs := #["d1_add"], op := .conv1x1 16 16 (mkM5aW1x1 16 16 9) (some (mkM5aBias 16)) .none }
      ]
    }
    let off ← Vane.Graph.compileGraph (mkUnetSpec .off)
    let auto ← Vane.Graph.compileGraph (mkUnetSpec .auto)
    let sOff ← verifyM5aGraph off off.taskCount
    let sAuto ← verifyM5aGraph auto auto.taskCount
    if sOff.neView != 1 then
      throw s!"expected only 1 neView task (partialConv rest copy; zero-copy skip concat elided), got {sOff.neView}"
    if sAuto.neView != 1 then
      throw s!"expected 1 neView task in auto-stripped U-Net, got {sAuto.neView}"
    if auto.stripCount <= 1 || auto.taskCount <= off.taskCount || auto.taskCount > 255 then
      throw s!"expected per-block strip fusion (off={off.taskCount}, auto={auto.taskCount}, strips={auto.stripCount})"
    if auto.scratchBytes >= off.scratchBytes then
      throw s!"expected auto-strip U-Net scratch ({auto.scratchBytes}B) < unstripped ({off.scratchBytes}B)"
    if auto.kernelBytes != off.kernelBytes then
      throw s!"expected shared __KERN_0 size {off.kernelBytes}B, got {auto.kernelBytes}B"
    pure ()
  ))

  -- 14. Positive: Multi-scale P=1 graph (stride-2 + ConvNeXt blocks) on H16 & H17
  for tgt in #[Target.h16, Target.h17] do
    tasks := tasks.push (fun () => checkOk s!"subgraph-strip: multi-scale P=1 {tgt.name} graph (ConvNeXt + stride-2 + ConvNeXt) fuses per-block L2 strips & shares __KERN_0" (do
      let mkP1Multi (sm : Vane.Graph.StripMode) : Vane.Graph.GraphSpec := {
        target := tgt, defaultPlacement := .auto, stripMode := sm
        inputs := #[{ name := "x", shape := { c := 16, h := 128, w := 256 } }]
        nodes := #[
          { id := "stem", inputs := #["x"], op := .conv1x1 16 16 (mkM5aW1x1 16 16 11) (some (mkM5aBias 16)) .relu },
          { id := "e1_dw", inputs := #["stem"], op := .conv3x3 .depthwise 16 16 1 .same (mkM5aW3x3 16 16 true) (some (mkM5aBias 16)) .none },
          { id := "e1_pw1", inputs := #["e1_dw"], op := .conv1x1 16 64 (mkM5aW1x1 16 64 12) (some (mkM5aBias 64)) .relu },
          { id := "e1_pw2", inputs := #["e1_pw1"], op := .conv1x1 64 16 (mkM5aW1x1 64 16 13) (some (mkM5aBias 16)) .none },
          { id := "e1_add", inputs := #["stem", "e1_pw2"], op := .pe2 .add false },
          { id := "down12", inputs := #["e1_add"], op := .conv3x3 .dense 16 32 2 .same (mkM5aW3x3 16 32 false) (some (mkM5aBias 32)) .none },
          { id := "e2_dw", inputs := #["down12"], op := .conv3x3 .depthwise 32 32 1 .same (mkM5aW3x3 32 32 true) (some (mkM5aBias 32)) .none },
          { id := "e2_pw1", inputs := #["e2_dw"], op := .conv1x1 32 128 (mkM5aW1x1 32 128 14) (some (mkM5aBias 128)) .relu },
          { id := "e2_pw2", inputs := #["e2_pw1"], op := .conv1x1 128 32 (mkM5aW1x1 128 32 15) (some (mkM5aBias 32)) .none },
          { id := "e2_add", inputs := #["down12", "e2_pw2"], op := .pe2 .add false }
        ]
      }
      let off ← Vane.Graph.compileGraph (mkP1Multi .off)
      let auto ← Vane.Graph.compileGraph (mkP1Multi .auto)
      let _ ← verifyM5aGraph off off.taskCount
      let _ ← verifyM5aGraph auto auto.taskCount
      if auto.stripCount <= 1 || auto.taskCount <= off.taskCount || auto.taskCount > 255 then
        throw s!"expected P=1 multi-scale strip fusion (off={off.taskCount}, auto={auto.taskCount}, strips={auto.stripCount})"
      if auto.scratchBytes >= off.scratchBytes then
        throw s!"expected P=1 auto-strip scratch ({auto.scratchBytes}B) < unstripped ({off.scratchBytes}B)"
      if auto.kernelBytes != off.kernelBytes then
        throw s!"expected shared __KERN_0 size {off.kernelBytes}B, got {auto.kernelBytes}B"
      pure ()
    ))

  -- 15. Positive: Deep multi-scale graph respects 255-task hardware cap automatically under stripMode = .auto
  tasks := tasks.push (fun () => checkOk "subgraph-strip: deep wide multi-scale graph gracefully caps at <= 255 tasks and verifies cleanly" (do
    let mkDeep (sm : Vane.Graph.StripMode) : Vane.Graph.GraphSpec := Id.run do
      let mut nds : Array Vane.Graph.GraphNode := #[
        { id := "stem", inputs := #["x"], op := .conv1x1 16 16 (mkM5aW1x1 16 16 20) (some (mkM5aBias 16)) .relu }
      ]
      let mut cur := "stem"
      -- 6 wide ConvNeXt blocks at 540x960 (each full L2 strip takes ~32-48 tasks, naive total > 255!)
      for i in [:6] do
        let p := s!"b{i}"
        nds := nds.push { id := s!"{p}_dw", inputs := #[cur], op := .conv3x3 .depthwise 16 16 1 .same (mkM5aW3x3 16 16 true) (some (mkM5aBias 16)) .none }
        nds := nds.push { id := s!"{p}_pw1", inputs := #[s!"{p}_dw"], op := .conv1x1 16 32 (mkM5aW1x1 16 32 (21 + i)) (some (mkM5aBias 32)) .relu }
        nds := nds.push { id := s!"{p}_pw2", inputs := #[s!"{p}_pw1"], op := .conv1x1 32 16 (mkM5aW1x1 32 16 (31 + i)) (some (mkM5aBias 16)) .none }
        nds := nds.push { id := s!"{p}_add", inputs := #[cur, s!"{p}_pw2"], op := .pe2 .add false }
        cur := s!"{p}_add"
      -- Stride-2 tail makes the graph multi-scale so per-block subgraph fusion runs
      nds := nds.push { id := "tail", inputs := #[cur], op := .conv3x3 .dense 16 16 2 .same (mkM5aW3x3 16 16 false) (some (mkM5aBias 16)) .none }
      return {
        target := .h16, defaultPlacement := .auto, stripMode := sm
        inputs := #[{ name := "x", shape := { c := 16, h := 540, w := 960 } }]
        nodes := nds
      }
    let off ← Vane.Graph.compileGraph (mkDeep .off)
    let auto ← Vane.Graph.compileGraph (mkDeep .auto)
    let _ ← verifyM5aGraph auto auto.taskCount
    if auto.taskCount > 255 || auto.taskCount <= off.taskCount then
      throw s!"expected bounded multi-scale strip fusion (off={off.taskCount}, auto={auto.taskCount})"
    if auto.scratchBytes >= off.scratchBytes then
      throw s!"expected bounded auto-strip scratch ({auto.scratchBytes}B) < unstripped ({off.scratchBytes}B)"
    pure ()
  ))

  -- 16. Positive: DRAM scratch allocator eliminates 5-clique ConvNeXt fragmentation & split-liveness reuses concat half
  tasks := tasks.push (fun () => checkOk "scratch-alloc: allocateScratchBuffers hits exact 4-slot peak & allocateScratchBuffersWithSplits reuses unused U-Net concat half" (do
    let slot : Nat := 16588800 -- 16 ch @ 540x960 FP16 (64B-aligned)
    -- Two sequential ConvNeXt blocks whose unstripped 2x expanded pw1 buffers create a 5-clique obstacle
    -- under naive largest-first allocation (5 * slot), while theoretical live peak is 4 * slot!
    let bufs : List Vane.Alloc.LiveBuf := [
      { id := 0, bytes := slot, first := 0, last := 4 },       -- stem
      { id := 1, bytes := slot, first := 1, last := 2 },       -- b0_dw
      { id := 2, bytes := 2 * slot, first := 2, last := 3 },   -- b0_pw1 (2x)
      { id := 3, bytes := slot, first := 3, last := 4 },       -- b0_pw2
      { id := 4, bytes := slot, first := 4, last := 8 },       -- b0_add
      { id := 5, bytes := slot, first := 5, last := 6 },       -- b1_dw
      { id := 6, bytes := 2 * slot, first := 6, last := 7 },   -- b1_pw1 (2x)
      { id := 7, bytes := slot, first := 7, last := 8 },       -- b1_pw2
      { id := 8, bytes := slot, first := 8, last := 9 }        -- b1_add
    ]
    let (placed, top) := Vane.Backend.MemoryPlan.allocateScratchBuffers bufs
    if top != 4 * slot then
      throw s!"expected exact 4-slot scratch peak {4 * slot}B, got {top}B"
    for i in [:placed.length] do
      let pi := placed[i]!
      if pi.base % 64 != 0 || pi.hi % 64 != 0 || pi.hi > top then
        throw s!"misaligned or out-of-bounds placement {repr pi} (top={top})"
      for j in [i + 1 : placed.length] do
        let pj := placed[j]!
        if pi.first <= pj.last && pj.first <= pi.last then
          if !(pi.hi <= pj.base || pj.hi <= pi.base) then
            throw s!"overlapping scratch placements {repr pi} and {repr pj}"
    -- Split-liveness U-Net skip concat: [0..slot) live [10..12], [slot..2*slot) live [2..12],
    -- plus intermediate scale buffers of size slot live [3..9] and fuse output live [12..13] -> exact 3*slot!
    let splits : List Vane.Backend.MemoryPlan.SplitScratchBuf := [
      { id := 100, sz0 := slot, first0 := 10, last0 := 12, sz1 := slot, first1 := 2, last1 := 12 }
    ]
    let normals : List Vane.Alloc.LiveBuf := [
      { id := 10, bytes := slot, first := 0, last := 2 },
      { id := 11, bytes := slot, first := 1, last := 2 },
      { id := 12, bytes := slot, first := 3, last := 6 },
      { id := 13, bytes := slot, first := 4, last := 9 },
      { id := 14, bytes := slot, first := 12, last := 13 }
    ]
    let (_, slices, splitTop) := Vane.Backend.MemoryPlan.allocateScratchBuffersWithSplits normals splits
    if splitTop != 3 * slot then
      throw s!"expected exact 3-slot split-liveness scratch peak {3 * slot}B, got {splitTop}B"
    for i in [:slices.length] do
      let pi := slices[i]!
      if pi.base % 64 != 0 || pi.hi % 64 != 0 || pi.hi > splitTop then
        throw s!"misaligned split slice {repr pi} (top={splitTop})"
      for j in [i + 1 : slices.length] do
        let pj := slices[j]!
        if pi.first <= pj.last && pj.first <= pi.last then
          if !(pi.hi <= pj.base || pj.hi <= pi.base) then
            throw s!"overlapping split slices {repr pi} and {repr pj}"
    pure ()
  ))

  -- 17. Positive: size-descending chronological scratch packing (`liveBufSizeChronBefore`) eliminates
  --     mixed-tier fragmentation on hybrid Scale 2+3 live intervals (exact 3 * 8.29 MB = 24.88 MB peak!)
  tasks := tasks.push (fun () => checkOk "scratch-alloc: mixed-tier hybrid Scale 2+3 live intervals pack to exact 24.88 MB live peak (zero fragmentation)" (do
    let s2Half : Nat := 4147200   -- 16ch @ 270x480 FP16
    let s2Full : Nat := 8294400   -- 32ch @ 270x480 FP16
    let s3Full : Nat := 4423680   -- 64ch @ 135x240 FP16 (64B row stride)
    -- Mirrors 410_1080p_hyb live intervals: small 4.15 MB input slice live [0..1], S2 skip live [3..20],
    -- S2 ping-pong buffers [1..3], [2..10], [10..15], [15..20], and S3 bottleneck buffers [11..19].
    -- Live peak at any point is <= 3 * s2Full (24,883,200 B); naive size+id/chron orders fragment to 29.03 MB!
    let bufs : List Vane.Alloc.LiveBuf := [
      { id := 0, bytes := s2Half, first := 0,  last := 1 },   -- enc2.b0 input C-slice
      { id := 1, bytes := s2Full, first := 1,  last := 5 },   -- enc2.b0 pconv out
      { id := 2, bytes := s2Full, first := 3,  last := 9 },   -- enc2.b0 res
      { id := 3, bytes := s2Full, first := 6,  last := 11 },  -- enc2.b1 pconv out
      { id := 4, bytes := s2Full, first := 9,  last := 22 },  -- enc2.b1 res (Scale-2 skip!)
      { id := 5, bytes := s3Full, first := 12, last := 15 },  -- down23
      { id := 6, bytes := s3Full, first := 13, last := 17 },  -- bot.b0
      { id := 7, bytes := s3Full, first := 16, last := 20 },  -- bot.b1
      { id := 8, bytes := s2Full, first := 19, last := 22 },  -- up32
      { id := 9, bytes := s2Full, first := 21, last := 24 }   -- dec2_skip_add
    ]
    let (placed, top) := Vane.Backend.MemoryPlan.allocateScratchBuffers bufs
    if top != 3 * s2Full then
      throw s!"expected exact 3*s2Full scratch peak {3 * s2Full}B, got {top}B"
    for i in [:placed.length] do
      let pi := placed[i]!
      if pi.base % 64 != 0 || pi.hi % 64 != 0 || pi.hi > top then
        throw s!"misaligned or out-of-bounds placement {repr pi} (top={top})"
      for j in [i + 1 : placed.length] do
        let pj := placed[j]!
        if pi.first <= pj.last && pj.first <= pi.last then
          if !(pi.hi <= pj.base || pj.hi <= pi.base) then
            throw s!"overlapping scratch placements {repr pi} and {repr pj}"
    pure ()
  ))

  -- 18. Positive: healthy L2 strip tiling & disjoint [exp, con] + [res, head] split on FSR4-style decoder
  tasks := tasks.push (fun () => checkOk "subgraph-strip: FSR4-style multi-scale decoder chooses healthy uncramped L2 strips & verifies on H16" (do
    let mkFsrDec (sm : Vane.Graph.StripMode) : Vane.Graph.GraphSpec := {
      target := .h16, defaultPlacement := .auto, stripMode := sm
      inputs := #[{ name := "x", shape := { c := 16, h := 270, w := 480 } }]
      nodes := #[
        { id := "stem", inputs := #["x"], op := .conv3x3 .dense 16 16 1 .same (mkM5aW3x3 16 16 false) (some (mkM5aBias 16)) .relu },
        { id := "down12", inputs := #["stem"], op := .conv3x3 .dense 16 32 2 .same (mkM5aW3x3 16 32 false) (some (mkM5aBias 32)) .none },
        { id := "up21", inputs := #["down12"], op := .convTranspose2x2 32 16 (mkM5aW1x1 (32 * 4) 16 21) (some (mkM5aBias 16)) .none },
        { id := "dec1_skip", inputs := #["stem", "up21"], op := .pe2 .add false },
        -- Decoder Scale-1 block + trailing head conv (64ch exp = 16.59 MB > 2 MiB L2; res = 4.15 MB)
        { id := "d1_c3x3", inputs := #["dec1_skip"], op := .conv3x3 .dense 16 16 1 .same (mkM5aW3x3 16 16 false) (some (mkM5aBias 16)) .none },
        { id := "d1_exp", inputs := #["d1_c3x3"], op := .conv1x1 16 64 (mkM5aW1x1 16 64 22) (some (mkM5aBias 64)) .relu },
        { id := "d1_con", inputs := #["d1_exp"], op := .conv1x1 64 16 (mkM5aW1x1 64 16 23) (some (mkM5aBias 16)) .none },
        { id := "d1_res", inputs := #["dec1_skip", "d1_con"], op := .pe2 .add false },
        { id := "head", inputs := #["d1_res"], op := .conv3x3 .dense 16 16 1 .same (mkM5aW3x3 16 16 false) (some (mkM5aBias 16)) .none }
      ]
    }
    let off ← Vane.Graph.compileGraph (mkFsrDec .off)
    let auto ← Vane.Graph.compileGraph (mkFsrDec .auto)
    let _ ← verifyM5aGraph off off.taskCount
    let _ ← verifyM5aGraph auto auto.taskCount
    if auto.taskCount <= off.taskCount || auto.taskCount > 255 then
      throw s!"expected stripped FSR4 decoder (off={off.taskCount}, auto={auto.taskCount})"
    if auto.scratchBytes >= off.scratchBytes then
      throw s!"expected auto-strip scratch ({auto.scratchBytes}B) < unstripped ({off.scratchBytes}B)"
    if auto.kernelBytes != off.kernelBytes then
      throw s!"expected shared __KERN_0 size {off.kernelBytes}B, got {auto.kernelBytes}B"
    pure ()
  ))

  runTasks parallel tasks

