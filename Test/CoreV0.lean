import Test.Harness
import Vane.Spec.Frozen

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
open Vane.Conv1x1
open Vane.Conv3x3
open Vane.View
open Vane.Matmul
open Vane.Frontend.SafeTensors
open Vane.Frontend.Onnx
open Vane.Frontend.Lower

-- ===========================================================================
-- Core v0 Tests: machine model, fp16 instance and supported domain
-- ===========================================================================

namespace CoreV0Tests

open Vane.Spec.Machine (F16Exact PeScalar Fp16Codec UnaryOp)

/-- Device-golden edge words (device probe of 2026-11-29): `(input, abs, square)`, H16 and H17. -/
private def edgeGolden : Array (UInt16 × UInt16 × UInt16) := #[
  (0x0000, 0x0000, 0x0000), (0x0001, 0x0001, 0x0000), (0x03ff, 0x03ff, 0x0000),
  (0x0400, 0x0400, 0x0000), (0x3800, 0x3800, 0x3400), (0x3c00, 0x3c00, 0x3c00),
  (0x3c01, 0x3c01, 0x3c02), (0x3e00, 0x3e00, 0x4080), (0x4000, 0x4000, 0x4400),
  (0x4200, 0x4200, 0x4880), (0x4900, 0x4900, 0x5640), (0x5640, 0x5640, 0x70e2),
  (0x7bff, 0x7bff, 0x7c00), (0x7c00, 0x7c00, 0x7c00), (0x7d00, 0x7c00, 0x7c00),
  (0x7e00, 0x7c00, 0x7c00), (0x7fff, 0x7c00, 0x7c00), (0x8000, 0x0000, 0x0000),
  (0x8001, 0x0001, 0x0000), (0x83ff, 0x03ff, 0x0000), (0x8400, 0x0400, 0x0000),
  (0xb800, 0x3800, 0x3400), (0xbc00, 0x3c00, 0x3c00), (0xbc01, 0x3c01, 0x3c02),
  (0xbe00, 0x3e00, 0x4080), (0xc000, 0x4000, 0x4400), (0xc200, 0x4200, 0x4880),
  (0xc900, 0x4900, 0x5640), (0xd640, 0x5640, 0x70e2), (0xfbff, 0x7bff, 0x7c00),
  (0xfc00, 0x7c00, 0x7c00), (0xfd00, 0x7c00, 0x7c00)
]

/-- Device-golden subnormal squares where one-step rounding is wrong (same probe). -/
private def subnormalSquareGolden : Array (UInt16 × UInt16) := #[
  (0x14a3, 0x0016), (0x1784, 0x0039), (0x186e, 0x004f), (0x1c3f, 0x0121), (0x1c7f, 0x0144),
  (0x1ce2, 0x017e), (0x1cef, 0x0186), (0x1d39, 0x01b5), (0x1e2c, 0x0262), (0x1e48, 0x0278),
  (0x1e5b, 0x0287), (0x1e74, 0x029b), (0x1f31, 0x033c), (0x1f51, 0x0359), (0x1f5d, 0x0364),
  (0x1f5f, 0x0366), (0x1f6b, 0x0371), (0x1fb5, 0x03b7), (0x992f, 0x006c), (0x9c4e, 0x0129),
  (0x9c6d, 0x013a), (0x9cf7, 0x018b), (0x9db8, 0x020c), (0x9ddc, 0x0226), (0x9df7, 0x023a),
  (0x9e35, 0x0269), (0x9e5f, 0x028a), (0x9eb1, 0x02cd), (0x9f3b, 0x0345), (0x9fb2, 0x03b4),
  (0x9fd5, 0x03d6)
]

private def simWord (op : UnaryOp) (w : UInt16) : UInt16 :=
  Fp16Codec.toF16 (op.apply (Fp16Codec.ofF16 w : F16Exact))

/-- Independent Float reference for the PE datapath, written
    with `Float` / `frexp` instead of the model's integer arithmetic. -/
private def refWord (op : UnaryOp) (w : UInt16) : UInt16 :=
  let v : Float :=
    if (w &&& 0x7c00) == 0x7c00 then
      let mag := (1.0 + (w &&& 0x3ff).toNat.toFloat / 1024.0) * 65536.0
      if (w &&& 0x8000) != 0 then -mag else mag
    else f16ToFloat w
  let y := match op with | .abs => Float.abs v | .square => v * v
  let h :=
    if y != 0.0 && Float.abs y < 6.103515625e-05 then
      let (m, e) := frexpPos (Float.abs y)
      let q := Float.floor (m * 2048.0 + 0.5)
      floatToF16Rounded (Vane.Float16.ldexp q (e - 11)) true
    else floatToF16Rounded y true
  if h == 0x8000 then 0 else h

/-- Deterministic pseudo-random fp16 words; every 7th element is a device edge word. -/
private def inputWord (i : Nat) : UInt16 :=
  if i % 7 == 3 then (edgeGolden[(i / 7) % edgeGolden.size]!).1
  else ((i * 2654435761 + 12345) / 65536 % 65536).toUInt16

private def compilerSurface (d : TensorDims) : ByteArray := Id.run do
  let row := alignUp (2 * d.w) 64
  let mut bs := zeroBytes (d.c * d.h * row)
  for ch in [:d.c] do
    for y in [:d.h] do
      for x in [:d.w] do
        let off := ch * d.h * row + y * row + 2 * x
        let wd := inputWord ((ch * d.h + y) * d.w + x)
        bs := bs.set! off wd.toUInt8
        bs := bs.set! (off + 1) (wd >>> 8).toUInt8
  return bs

private def opOf : PeOp → UnaryOp
  | .square => .square
  | _ => .abs

/-- Run `compilePe` output through `sim` and compare every byte with the Float reference. -/
private def checkSimAgainstRef (tgt : Target) (op : PeOp) (d : TensorDims)
    (ov : Option PeTiling := none) : Except String Unit := do
  let c ← compilePe tgt op d ov
  let input := compilerSurface d
  let outs ← Vane.Spec.Machine.runBytes c.hwx #[input]
  let some out := outs[0]? | throw "no output"
  if outs.size != 1 || out.size != input.size then
    throw s!"output {out.size}B, expected {input.size}B"
  let row := alignUp (2 * d.w) 64
  for ch in [:d.c] do
    for y in [:d.h] do
      for x in [:row / 2] do
        let off := ch * d.h * row + y * row + 2 * x
        let got := (out.get! off).toUInt16 ||| ((out.get! (off + 1)).toUInt16 <<< 8)
        let exp := if x < d.w then refWord (opOf op) (inputWord ((ch * d.h + y) * d.w + x)) else 0
        if got != exp then
          throw s!"{tgt.name} {op.opName} {repr d}: ({ch},{y},{x}) got {toHex got.toNat}, expected {toHex exp.toNat}"

/-- Check the `S_v0` conclusion on one compiled program for a given scalar instance. -/
private def checkS {α : Type} [PeScalar α] [DecidableEq α] (tgt : Target) (op : PeOp) (d : TensorDims)
    (ov : Option PeTiling) (x : Vane.Spec.Tensor α d) : Except String Unit := do
  let c ← compilePe tgt op d ov
  let outs ← Vane.Spec.Machine.run c.hwx c.info #[Vane.Spec.surfaceOf d x]
  let #[y] := outs | throw s!"expected one output surface, got {outs.size}"
  for ch in List.finRange d.c do
    for r in List.finRange d.h do
      for col in List.finRange d.w do
        if Vane.Spec.elem d y ch r col != Vane.Spec.peUnarySem op (x ch r col) then
          throw s!"S fails at ({ch},{r},{col}) for {tgt.name} {op.opName} {repr d}"

private def isUnsupported {α : Type} (name what : String) (r : Except String α) : TestResult :=
  checkErr name r s!"unsupported by the core machine model: {what}"

private def supported (tgt : Target) (op : PeOp) (d : TensorDims) : Bool :=
  decide (Vane.Spec.PeCoreSupported tgt op d)

/-- Largest `n ∈ [lo, hi]` with `p n`, assuming `p` is downward closed and `p lo`. -/
private def maxTrue (p : Nat → Bool) (lo hi : Nat) : Nat := Id.run do
  let mut a := lo
  let mut b := hi
  while a < b do
    let m := (a + b + 1) / 2
    if p m then a := m else b := m - 1
  return a

private def agree (tgt : Target) (op : PeOp) (d : TensorDims) : Except String Unit :=
  let spec := supported tgt op d
  let ok := (compilePe tgt op d).isOk
  if spec == ok then .ok ()
  else .error s!"{tgt.name} {op.opName} {repr d}: PeCoreSupported={spec} but compilePe ok={ok}"

def runCoreV0Tests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  tasks := tasks.push (fun () => checkOk "core-v0: fp16 instance matches all 32 device edge words (abs, square)" (do
    for (w, a, sq) in edgeGolden do
      if simWord .abs w != a then throw s!"abs {toHex w.toNat}: {toHex (simWord .abs w).toNat} != {toHex a.toNat}"
      if simWord .square w != sq then throw s!"square {toHex w.toNat}: {toHex (simWord .square w).toNat} != {toHex sq.toNat}"))

  tasks := tasks.push (fun () => checkOk "core-v0: fp16 instance rounds subnormal squares in two steps (31 device cases)" (do
    for (w, sq) in subnormalSquareGolden do
      if simWord .square w != sq then throw s!"square {toHex w.toNat}: {toHex (simWord .square w).toNat} != {toHex sq.toNat}"))

  tasks := tasks.push (fun () => checkOk "core-v0: fp16 instance agrees with the Float reference on all 65536 words" (do
    for i in [:65536] do
      let w := i.toUInt16
      for op in [UnaryOp.abs, .square] do
        if simWord op w != refWord op w then
          throw s!"{repr op} {toHex i}: sim {toHex (simWord op w).toNat} != ref {toHex (refWord op w).toNat}"))

  let simShapes : Array TensorDims := #[
    { c := 1, h := 1, w := 1 }, { c := 1, h := 1, w := 7 }, { c := 1, h := 200, w := 3 },
    { c := 3, h := 5, w := 513 }, { c := 2, h := 3, w := 2000 }, { c := 1, h := 1, w := 4096 },
    { c := 64, h := 8, w := 8 }, { c := 8, h := 16, w := 32 }, { c := 1024, h := 16, w := 64 }
  ]
  for tgt in Target.all do
    for op in [PeOp.abs, .square] do
      tasks := tasks.push (fun () => checkOk s!"core-v0 ({tgt.name}): sim {op.opName} matches the Float reference (one/many strips, H=1/H>1, C=1/C>1)" (do
        for d in simShapes do
          checkSimAgainstRef tgt op d))
  tasks := tasks.push (fun () => checkOk "core-v0 (h16): sim matches the Float reference on a staged k=5 tiling" (do
    for op in [PeOp.abs, .square] do
      checkSimAgainstRef .h16 op { c := 4, h := 8, w := 56 } (some { k := 5, tileHeight := 8 })))

  tasks := tasks.push (fun () => checkOk "core-v0: S_v0 conclusion holds on compiled programs (fp16 and exact instances)" (do
    let shapes : Array TensorDims := #[{ c := 1, h := 1, w := 1 }, { c := 3, h := 5, w := 33 }, { c := 2, h := 2, w := 600 }]
    for tgt in Target.all do
      for op in [PeOp.abs, .square] do
        for d in shapes do
          checkS tgt op d none (fun ch y x => F16Exact.ofBits (inputWord ((ch.val * d.h + y.val) * d.w + x.val)))
          checkS tgt op d none (fun ch y x => ((ch.val * 7 + y.val * 3 + x.val : Nat) : Rat) - 20)
    checkS .h16 .abs { c := 4, h := 8, w := 56 } (some { k := 5, tileHeight := 8 })
      (fun ch y x => ((ch.val + y.val + x.val : Nat) : Rat) - 9)))

  tasks := tasks.push (fun () => isUnsupported "core-v0 neg: two-source PE program is unsupported" "two-source PE task" (do
    let d : TensorDims := { c := 4, h := 8, w := 16 }
    let c ← compilePe .h17 (.binary .add d d false) d
    let z := zeroBytes (4 * 8 * 64)
    Vane.Spec.Machine.runBytes c.hwx #[z, z]))

  tasks := tasks.push (fun () => isUnsupported "core-v0 neg: NE conv program is unsupported" "task is not a PE elementwise task" (do
    let sh : Conv1x1Shape := { h := 8, w := 16, cin := 16, cout := 16 }
    let c ← compileConv1x1 .h17 sh (mkTaggedWeights sh.cout sh.cin)
    Vane.Spec.Machine.runBytes c.hwx #[zeroBytes (16 * 8 * 64)]))

  tasks := tasks.push (fun () => isUnsupported "core-v0 neg: PE chain program is unsupported" "PE chain op" (do
    let c ← compilePe .h17 (PeOp.scalarAdd 0x3c00) { c := 1, h := 1, w := 8 }
    Vane.Spec.Machine.runBytes c.hwx #[zeroBytes 64]))

  tasks := tasks.push (fun () => isUnsupported "core-v0 neg: multi-task program is unsupported" "2 tasks" (do
    let g ← Vane.Graph.compileGraph {
      target := .h17
      defaultPlacement := .auto
      inputs := #[{ name := "x", shape := { c := 4, h := 4, w := 16 } }]
      nodes := #[
        { id := "p1", inputs := #["x"], op := .pe1 .abs },
        { id := "p2", inputs := #["p1"], op := .pe1 .square }
      ]
    }
    Vane.Spec.Machine.runBytes g.hwx #[zeroBytes (4 * 4 * 64)]))

  tasks := tasks.push (fun () => checkErr "core-v0 neg: input surface of the wrong size is rejected" (do
    let c ← compilePe .h17 .abs { c := 1, h := 2, w := 8 }
    Vane.Spec.Machine.runBytes c.hwx #[zeroBytes 64]) "needs 64")

  tasks := tasks.push (fun () => checkOk "core-v0: PeCoreSupported agrees with compilePe at the L2 and address-space boundaries" (do
    let widths : List Nat := [1, 8, 9, 16, 17, 24, 25, 32, 33, 48, 49, 56, 57, 64, 88, 100, 120, 152, 513, 4096, 65535]
    for tgt in Target.all do
      for w in widths do
        let cMax := maxTrue (fun c => supported tgt .abs { c := c, h := 1, w := w }) 1 65535
        for c in [1, cMax, cMax + 1, 65535] do
          if c ≤ 65535 then agree tgt .abs { c := c, h := 1, w := w }
        let hMax := maxTrue (fun h => supported tgt .square { c := 1, h := h, w := w }) 1 65535
        for h in [hMax, hMax + 1, 65535] do
          if h ≤ 65535 then agree tgt .square { c := 1, h := h, w := w }
        let hMax3 := maxTrue (fun h => supported tgt .abs { c := 3, h := h, w := w }) 1 65535
        for h in [hMax3, hMax3 + 1] do
          if h ≤ 65535 then agree tgt .abs { c := 3, h := h, w := w }
      for d in [({ c := 0, h := 1, w := 1 } : TensorDims), { c := 1, h := 0, w := 1 }, { c := 1, h := 1, w := 0 },
                { c := 65536, h := 1, w := 1 }, { c := 1, h := 65536, w := 1 }, { c := 1, h := 1, w := 65536 }] do
        agree tgt .abs d
    -- The H16 staged band where `k = 6` is the only legal tiling.
    for c in [16384, 16385, 18706, 18707] do
      agree .h16 .abs { c := c, h := 1, w := 56 }
      agree .h17 .abs { c := c, h := 1, w := 56 }))

  runTasks parallel tasks

end CoreV0Tests
