import Test.Harness
import Vane.Ane.Types
import Vane.Backend.ValidatePe
import Vane.Backend.SyncAndEmit
import Vane.Spec.Machine
import Vane.Spec.FrozenBackendPe

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Program
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidatePe
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine

/-!
# Spike 2 Tests — Verified Translation Validation for Single-Task PE on C2 `compileAneProgram`
-/

namespace V2BackendPeTests

private def mkUnaryAne (tgt : Target) (op : PeOp) (d : TensorDims) : AneProgram :=
  let ty : TensorType := { shape := #[1, d.c, d.h, d.w], dtype := .fp16 }
  { graph := {
      target := tgt
      inputs := #[(0, "x", ty)]
      nodes := #[{ name := "pe1", op := .pe (.unary op) none, inputs := #[0], outputs := #[(1, ty)] }]
      outputs := #[1]
    } }

private def mkBinaryAne (tgt : Target) (op : PeBinOp) (rev : Bool) (dx dz : TensorDims) : AneProgram :=
  let dout := bcastDims dx dz
  let tx : TensorType := { shape := #[1, dx.c, dx.h, dx.w], dtype := .fp16 }
  let tz : TensorType := { shape := #[1, dz.c, dz.h, dz.w], dtype := .fp16 }
  let to : TensorType := { shape := #[1, dout.c, dout.h, dout.w], dtype := .fp16 }
  { graph := {
      target := tgt
      inputs := #[(0, "x", tx), (1, "z", tz)]
      nodes := #[{ name := "pe2", op := .pe (.binary op rev) none, inputs := #[0, 1], outputs := #[(2, to)] }]
      outputs := #[2]
    } }

/-- Diverse fp16 edge-value palette covering ±0, ±subnormals, normals, negatives, and large values. -/
private def edgePalette : Array UInt16 := #[
  0x0000, 0x8000, 0x0001, 0x8001, 0x03ff, 0x83ff,
  0x0400, 0x8400, 0x3400, 0xb400, 0x3800, 0xb800,
  0x3c00, 0xbc00, 0x4000, 0xc000, 0x4200, 0xc200,
  0x4900, 0xc900, 0x5640, 0xd640, 0x7bff, 0xfbff
]

private def mkF16Tensor (d : TensorDims) (seed : Nat) : Tensor F16Exact d :=
  fun ch r col =>
    let idx := (ch.val * 37 + r.val * 13 + col.val * 5 + seed) % edgePalette.size
    F16Exact.ofBits (edgePalette.getD idx 0x3c00)

private def mkF16InputsForDesc (seed : Nat) : (desc : SinglePeAneDesc) → desc.Inputs F16Exact
  | .abs d => mkF16Tensor d seed
  | .square d => mkF16Tensor d seed
  | .chain d _ _ _ => mkF16Tensor d seed
  | .binary _ _ dx dz => (mkF16Tensor dx seed, mkF16Tensor dz (seed + 11))

private def mkF16Inputs (aneOut : AneProgram) (h : SinglePeAneProgram aneOut) (seed : Nat) :
    PeAneInputs F16Exact aneOut h :=
  mkF16InputsForDesc seed (singlePeAneDesc aneOut h)

private def mkRatInputsForDesc : (desc : SinglePeAneDesc) → desc.Inputs Rat
  | .abs _ => fun _ _ col => Rat.ofInt (col.val + 1)
  | .square _ => fun _ _ col => Rat.ofInt (col.val + 1)
  | .chain _ _ _ _ => fun _ _ col => Rat.ofInt (col.val + 1)
  | .binary _ _ _ _ =>
    (fun _ _ col => Rat.ofInt (col.val + 1), fun _ _ col => Rat.ofInt (col.val + 2))

private def expectedBytesFromSem (aneOut : AneProgram) (h : SinglePeAneProgram aneOut)
    (xs : PeAneInputs F16Exact aneOut h) : ByteArray :=
  let d := peAneOutDims aneOut h
  let surf : Machine.Surface F16Exact := Array.ofFn (n := surfSpan d / 2) fun i =>
    let b := 2 * i.val
    let ch := b / surfPlane d
    let r := b % surfPlane d / surfRow d
    let xb := b % surfPlane d % surfRow d
    if hc : ch < d.c ∧ r < d.h ∧ xb / 2 < d.w then
      peAneSem aneOut h xs ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨xb / 2, hc.2.2⟩
    else
      none
  bytesOfSurface surf

/-- Compile `prog` through real `compileAneProgram`, assert validator acceptance, and verify
    `Machine.runBytes` matches `peAneSem` (`F16Exact`) byte-for-byte. -/
private def checkPeEndToEnd (label : String) (prog : AneProgram) (seed : Nat)
    (stripMode : StripMode := .off) : Except String Unit := do
  let (aneOut, cm) ← compileAneProgram prog stripMode true
  if h : SinglePeAneProgram aneOut then
    let xs := mkF16Inputs aneOut h seed
    let inBytes := (peAneInputSurfaces aneOut h xs).map bytesOfSurface
    let outBytesArr ← Machine.runBytes cm.hwx inBytes
    if outBytesArr.size != 1 then
      throw s!"{label}: expected 1 output surface, got {outBytesArr.size}"
    let want := expectedBytesFromSem aneOut h xs
    if outBytesArr[0]! != want then
      throw s!"{label}: Machine.runBytes output differs from peAneSem (got {outBytesArr[0]!.size}B, want {want.size}B)"
    pure ()
  else
    throw s!"{label}: compiled aneOut does not satisfy SinglePeAneProgram"

/-- Rebuild a compiled single-task HWX after modifying its decoded `TaskDesc`. -/
private def rebuildSingleTaskHwx (cm : CompiledMachineProgram) (f : DecodedTask → Except String TaskDesc) :
    Except String (ByteArray × HwxInfo) := do
  let textBytes ← readSlice cm.hwx cm.info.textSection.offset.toNat cm.info.textSection.size.toNat
  let tasks ← decodeTaskStream cm.info.target textBytes
  let some t := tasks[0]? | throw "no task in compiled HWX"
  let td ← f t
  let emitted ← emitProgram {
    target := cm.machine.target
    surfaces := cm.machine.allSurfaces
    tasks := #[td]
    kernel := none
    scratch := none
    constants := zeroBytes textConstBytes
    ident := some "vane"
  }
  pure (emitted.hwx, emitted.info)

def runV2BackendPeTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Positive: unary abs and square on H16 and H17 across multiple shapes and StripMode.auto
  tasks := tasks.push (fun () => checkOk "v2-pe positive: unary abs & square match peAneSem byte-for-byte (H16 & H17)" (do
    let shapes : Array TensorDims := #[
      { c := 1, h := 1, w := 1 },
      { c := 3, h := 5, w := 7 },
      { c := 8, h := 4, w := 35 }
    ]
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      for d in shapes do
        for op in #[PeOp.abs, PeOp.square] do
          let prog := mkUnaryAne tgt op d
          checks := checks.push fun () =>
            checkPeEndToEnd s!"{tgt.name}/{op.opName}/{d.c}x{d.h}x{d.w}" prog 3
      checks := checks.push fun () =>
        checkPeEndToEnd s!"{tgt.name}/abs/auto" (mkUnaryAne tgt .abs { c := 4, h := 4, w := 9 }) 5 .auto
    runChecks parallel checks
  ))

  -- 2. Positive: unary chain (single constants, multi constants, subnormal & large intermediates) on H16 & H17
  tasks := tasks.push (fun () => checkOk "v2-pe positive: unary chain (single/multi/subnormal/large intermediates) matches peAneSem (H16 & H17)" (do
    let chains : Array (String × Option UInt16 × Option UInt16 × Option UInt16) := #[
      ("inScale-only", some 0x4200, none, none),               -- 3.0
      ("bias-only", none, some 0xbc00, none),                  -- -1.0
      ("scale-only", none, none, some 0x3800),                 -- 0.5
      ("linear", some 0x4000, some 0x3c00, none),              -- 2x + 1
      ("all3", some 0x4000, some 0xb800, some 0x4200),         -- (2x - 0.5) * 3
      ("subnormal-mid", some 0x0400, some 0x0001, some 0x7400),-- 2^-14, minSubnormal, 2^14
      ("large-mid", some 0x6400, some 0x6800, some 0x1400)     -- 1024, 2048, 2^-10 (intermediate > 65504)
    ]
    let d : TensorDims := { c := 4, h := 3, w := 11 }
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      for (tag, ins, b, sc) in chains do
        let prog := mkUnaryAne tgt (.chain ins b sc) d
        checks := checks.push fun () =>
          checkPeEndToEnd s!"{tgt.name}/chain/{tag}" prog 7
    runChecks parallel checks
  ))

  -- 3. Positive: all 5 binary ops × rev ∈ {false, true} × 8 broadcast patterns on H16 & H17
  tasks := tasks.push (fun () => checkOk "v2-pe positive: all 5 binary ops x rev x broadcast patterns match peAneSem (H16 & H17)" (do
    let bcastPatterns : Array (String × TensorDims × TensorDims) := #[
      ("equal",       { c := 3, h := 4, w := 5 }, { c := 3, h := 4, w := 5 }),
      ("c-bcast-l",   { c := 1, h := 4, w := 5 }, { c := 3, h := 4, w := 5 }),
      ("c-bcast-r",   { c := 3, h := 4, w := 5 }, { c := 1, h := 4, w := 5 }),
      ("h-bcast",     { c := 3, h := 1, w := 5 }, { c := 3, h := 4, w := 5 }),
      ("w-bcast",     { c := 3, h := 4, w := 1 }, { c := 3, h := 4, w := 5 }),
      ("scalar-l",    { c := 1, h := 1, w := 1 }, { c := 3, h := 4, w := 5 }),
      ("scalar-r",    { c := 3, h := 4, w := 5 }, { c := 1, h := 1, w := 1 }),
      ("cross-cx1xw", { c := 3, h := 1, w := 5 }, { c := 1, h := 4, w := 1 })
    ]
    let ops : Array PeBinOp := #[.add, .sub, .mul, .max, .min]
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      for op in ops do
        for rev in #[false, true] do
          for (ptag, dx, dz) in bcastPatterns do
            let prog := mkBinaryAne tgt op rev dx dz
            checks := checks.push fun () =>
              checkPeEndToEnd s!"{tgt.name}/{op.name}/rev={rev}/{ptag}" prog 13
    runChecks parallel checks
  ))

  -- 4. Positive: Rat PeScalar instance sanity check + multi-node validator no-op check
  tasks := tasks.push (fun () => checkOk "v2-pe positive: Rat PeScalar semantics & multi-node no-op" (do
    let d : TensorDims := { c := 1, h := 1, w := 2 }
    let prog := mkUnaryAne .h17 (.chain (some f16PosOne) (some 0x4000) none) d
    if h : SinglePeAneProgram prog then
      let xs : PeAneInputs Rat prog h := mkRatInputsForDesc (singlePeAneDesc prog h)
      if hc : 0 < (peAneOutDims prog h).c ∧ 0 < (peAneOutDims prog h).h ∧ 1 < (peAneOutDims prog h).w then
        let out0 := peAneSem prog h xs ⟨0, hc.1⟩ ⟨0, hc.2.1⟩ ⟨0, by omega⟩
        let out1 := peAneSem prog h xs ⟨0, hc.1⟩ ⟨0, hc.2.1⟩ ⟨1, hc.2.2⟩
        if out0 != some (Rat.ofInt 3) || out1 != some (Rat.ofInt 4) then
          throw s!"unexpected Rat chain results: {repr out0}, {repr out1}"
      else
        throw s!"unexpected outDims {repr (peAneOutDims prog h)}"
    else
      throw "expected SinglePeAneProgram"
    -- Multi-node PE graph must be a validator no-op (returns .ok ())
    let ty : TensorType := { shape := #[1, 2, 2, 4], dtype := .fp16 }
    let multiProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "n1", op := .pe (.unary .square) none, inputs := #[1], outputs := #[(2, ty)] }
        ]
        outputs := #[2]
      }
    }
    let (aneOut, cm) ← compileAneProgram multiProg .off true
    if SinglePeAneProgram aneOut then
      throw "multi-node graph must not match SinglePeAneProgram"
    validateSinglePeHwx aneOut cm.hwx cm.info
  ))

  -- 5. Negative tamper tests: validateSinglePeHwx rejects corrupted HWX
  tasks := tasks.push (fun () => checkOk "v2-pe negative: validateSinglePeHwx rejects tampered HWX (op, BAR/rev, bcast, dims, stride, extra reg)" (do
    let d : TensorDims := { c := 3, h := 4, w := 5 }
    let absProg := mkUnaryAne .h17 .abs d
    let (absOut, absCm) ← compileAneProgram absProg .off true

    -- 5a. Wrong unary op word (`abs` tampered to `square`)
    let opOff ← findRegFileOffset absCm.hwx absCm.info regPeOp
    let badOpHwx ← putU32LE absCm.hwx opOff peOpSquareValue
    let badOpInfo ← validateHwx badOpHwx
    match validateSinglePeHwx absOut badOpHwx badOpInfo with
    | .ok () => throw "tampered unary peOp (abs -> square) was not rejected"
    | .error _ => pure ()

    -- 5b. Wrong chain constant (non-widened f32 word)
    let chainProg := mkUnaryAne .h17 (.chain none (some 0x3c00) none) d
    let (chainOut, chainCm) ← compileAneProgram chainProg .off true
    let biasOff ← findRegFileOffset chainCm.hwx chainCm.info regPeBias
    let badBiasHwx ← putU32LE chainCm.hwx biasOff 0x3f800001
    let badBiasInfo ← validateHwx badBiasHwx
    match validateSinglePeHwx chainOut badBiasHwx badBiasInfo with
    | .ok () => throw "tampered chain bias constant was not rejected"
    | .error _ => pure ()

    -- 5c. Wrong dims (`Win` tampered from 5 to 4)
    let winOff ← findRegFileOffset absCm.hwx absCm.info regWin
    let badWinHwx ← putU32LE absCm.hwx winOff 4
    let badWinInfo ← validateHwx badWinHwx
    match validateSinglePeHwx absOut badWinHwx badWinInfo with
    | .ok () => throw "tampered Win dimension was not rejected"
    | .error _ => pure ()

    -- 5d. Wrong stride (`src1DmaRowStride` tampered from 64 to 128)
    let rowOff ← findRegFileOffset absCm.hwx absCm.info regSrc1DmaRowStride
    let badRowHwx ← putU32LE absCm.hwx rowOff 128
    let badRowInfo ← validateHwx badRowHwx
    match validateSinglePeHwx absOut badRowHwx badRowInfo with
    | .ok () => throw "tampered src1DmaRowStride was not rejected"
    | .error _ => pure ()

    -- 5e. Extra unknown register (`regNeScale` injected into unary `abs` task)
    let (extraHwx, extraInfo) ← rebuildSingleTaskHwx absCm fun t =>
      rebuildTaskWithExtraWrites t 1 #[{ byteAddr := regNeScale, value := neScaleOne }]
    match validateSinglePeHwx absOut extraHwx extraInfo with
    | .ok () => throw "extra unknown register (regNeScale) was not rejected"
    | .error _ => pure ()

    -- 5f. Binary: swapped BAR slots / `rev` mismatch
    let dx : TensorDims := { c := 3, h := 1, w := 5 }
    let dz : TensorDims := { c := 1, h := 4, w := 1 }
    let subProgF := mkBinaryAne .h16 .sub false dx dz
    let subProgT := mkBinaryAne .h16 .sub true dx dz
    let (subOutF, subCmF) ← compileAneProgram subProgF .off true
    let (subOutT, _) ← compileAneProgram subProgT .off true
    match validateSinglePeHwx subOutT subCmF.hwx subCmF.info with
    | .ok () => throw "rev mismatch (rev=false HWX validated against rev=true prog) was not rejected"
    | .error _ => pure ()
    -- Directly swapping BAR slots on equal-shape `sub rev=false` HWX must also fail
    let subEqProg := mkBinaryAne .h17 .sub false d d
    let (subEqOut, subEqCm) ← compileAneProgram subEqProg .off true
    let (swapHwx, swapInfo) ← rebuildSingleTaskHwx subEqCm fun t => do
      let td ← rebuildTaskWithExtraWrites t 1 #[]
      let swappedBars := td.barWrites.map fun br =>
        if br.baseByteAddr == regSrc1BaseLo then { br with barSlot := 7 }
        else if br.baseByteAddr == regSrc2BaseLo then { br with barSlot := 6 }
        else br
      pure { td with barWrites := swappedBars }
    match validateSinglePeHwx subEqOut swapHwx swapInfo with
    | .ok () => throw "swapped src1/src2 BAR slots were not rejected"
    | .error _ => pure ()

    -- 5g. Binary: wrong broadcast flag (`peBcast` tampered)
    let bcastOff ← findRegFileOffset subCmF.hwx subCmF.info regPeBcast
    let badBcastHwx ← putU32LE subCmF.hwx bcastOff 0
    let badBcastInfo ← validateHwx badBcastHwx
    match validateSinglePeHwx subOutF badBcastHwx badBcastInfo with
    | .ok () => throw "tampered peBcast register was not rejected"
    | .error _ => pure ()

    -- 5h. Binary: wrong binary op word (`sub` tampered to `add`)
    let binOpOff ← findRegFileOffset subCmF.hwx subCmF.info regPeOp
    let badBinOpHwx ← putU32LE subCmF.hwx binOpOff peOpAddValue
    let badBinOpInfo ← validateHwx badBinOpHwx
    match validateSinglePeHwx subOutF badBinOpHwx badBinOpInfo with
    | .ok () => throw "tampered binary peOp (sub -> add) was not rejected"
    | .error _ => pure ()

    pure ()
  ))

  runTasks parallel tasks

end V2BackendPeTests
