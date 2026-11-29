import Vane.Proofs.Core.MachinePort

/-!
# `Machine.run` on a single PE task

`Vane.Spec.Machine.run` is followed through its success path once per stage:

* `PeTaskDecoded` holds what `run` checks before it looks at the op: the text section decodes
  to one task, no register is written twice, and the task is a PE elementwise task in the
  one-source or the two-source mode. `run_unary`, `run_chain` and `run_binary` then give the
  body `run` dispatches to: `runOneSrc` with the register set and the element function of the
  op, or `runTwoSrc`.
* `runOneSrc_ok` and `runTwoSrc_ok` run a body whose ports resolve and pass `checkPort`. Both
  read the dimension block and the port configuration through `PeTaskRegs`, and both return a
  `portTable` through the result port.

Every stage enters as one hypothesis, each discharged by a lemma of `MachineRegs` or
`MachinePort`. Nothing here knows where the task came from.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Hwx
open Vane.Verify
open Vane.Spec.Machine
open Vane.Proofs.HwxRoundTrip

theorem allCoords_of_forall (c h w : Nat) (f : Nat → Nat → Nat → Bool)
    (hf : ∀ ch y x, ch < c → y < h → x < w → f ch y x = true) : allCoords c h w f = true := by
  simp only [allCoords, List.all_eq_true, List.mem_range]
  exact fun ch hch y hy x hx => hf ch y x hch hy hx

/-! ## Dispatch -/

/-- What `run` establishes before it dispatches on the op: `hwx` holds the single task `task`,
    a PE elementwise task with no register written twice, one-source or two-source by `twoSrc`. -/
structure PeTaskDecoded (hwx : ByteArray) (info : HwxInfo) (task : DecodedTask) (twoSrc : Bool) : Prop where
  text : ∃ text, readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text ∧
    decodeTaskStream info.target text = .ok #[task]
  nodup : (task.writes.map (·.byteAddr)).toList.Nodup
  kind : classifyTask task = .peOp
  peCommon : Writes task.writes regPeCommon (peCommonWord twoSrc) none

namespace PeTaskDecoded

variable {α : Type} [PeScalar α] {hwx : ByteArray} {info : HwxInfo} {task : DecodedTask} {twoSrc : Bool}

/-- `run` up to its dispatch on the PE mode. -/
theorem run_eq (hD : PeTaskDecoded hwx info task twoSrc) (inputs : Array (Surface α)) :
    run hwx info inputs =
      if twoSrc then runTwoSrc info task.writes inputs
      else match task.writes.find? (·.byteAddr == regPeOp) with
        | none => do
          let inScale ← chainConst task.writes regPeInScale "peInScale"
          let bias ← chainConst task.writes regPeBias "peBias"
          let scale ← chainConst task.writes regPeScale "peScale"
          if inScale.isNone && bias.isNone && scale.isNone then .error "PE chain task without a constant"
          runOneSrc info task.writes inputs chainRegs (chainApply inScale bias scale)
        | some w =>
          if w.value == peOpAbsValue then runOneSrc info task.writes inputs knownRegs UnaryOp.abs.apply
          else if w.value == peOpSquareValue then
            runOneSrc info task.writes inputs knownRegs UnaryOp.square.apply
          else unsupported s!"peOp {toHex w.value.toNat}" := by
  obtain ⟨text, hText, hDec⟩ := hD.text
  have hN : (List.map (fun x => x.byteAddr) task.writes.toList).Nodup := by simpa using hD.nodup
  have hKind : (TaskKind.peOp != TaskKind.peOp) = false := rfl
  unfold run
  simp [hText, hDec, hN, hD.kind, hKind, hD.peCommon.reg, decodeFieldChecked_peCommon, bind, Except.bind]
  cases twoSrc <;> simp (decide := true) <;> rfl

/-- A two-source task runs `runTwoSrc`. -/
theorem run_binary (hD : PeTaskDecoded hwx info task true) (inputs : Array (Surface α)) :
    run hwx info inputs = runTwoSrc info task.writes inputs := by
  rw [hD.run_eq]; rfl

/-- A one-source task with a unary `peOp` word runs `runOneSrc` on the unary register set. -/
theorem run_unary (hD : PeTaskDecoded hwx info task false) (uop : UnaryOp) {s : Option UInt8}
    (hOp : Writes task.writes regPeOp (unaryOpWord uop) s) (inputs : Array (Surface α)) :
    run hwx info inputs = runOneSrc info task.writes inputs knownRegs uop.apply := by
  obtain ⟨w, hF, hV, -⟩ := hOp
  rw [hD.run_eq]
  cases uop <;> simp (decide := true) [hF, hV, unaryOpWord]

/-- A one-source task without a `peOp` word and with at least one constant runs `runOneSrc` on
    the chain register set. -/
theorem run_chain (hD : PeTaskDecoded hwx info task false)
    (hOp : task.writes.find? (fun w => w.byteAddr == regPeOp) = none) (inScale bias scale : Option α)
    (hI : chainConst task.writes regPeInScale "peInScale" = .ok inScale)
    (hB : chainConst task.writes regPeBias "peBias" = .ok bias)
    (hS : chainConst task.writes regPeScale "peScale" = .ok scale)
    (hSome : (inScale.isNone && bias.isNone && scale.isNone) = false) (inputs : Array (Surface α)) :
    run hwx info inputs = runOneSrc info task.writes inputs chainRegs (chainApply inScale bias scale) := by
  rw [hD.run_eq]
  simp [hOp, hI, hB, hS, hSome, bind, Except.bind]

end PeTaskDecoded

/-! ## The one-source body -/

/-- **`runOneSrc`** on a task whose two ports resolve and pass `checkPort`: every output element
    is `f` of the input element at the same coordinate. -/
theorem runOneSrc_ok {α : Type} (info : HwxInfo) (ws : Array DecodedWrite) (c h w : Nat) (direct : Bool)
    (known : List Nat) (f : α → α) (sIn sOut : ValidatedSurface) (src dst : Port) (inp : Surface α)
    (hT : PeTaskRegs ws c h w false direct)
    (hKnown : ws.find? (fun w => !known.contains w.byteAddr) = none)
    (hIns : (info.surfaces.filter (·.direction == .input)).size = 1)
    (hOuts : (info.surfaces.filter (·.direction == .output)).size = 1)
    (hSrc : decodePort info ws regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride
      regSrc1DmaPlaneStride .input "source port" = .ok (sIn, src))
    (hDst : decodePort info ws regResBaseLo regResBaseHi regResDmaRowStride
      regResDmaPlaneStride .output "result port" = .ok (sOut, dst))
    (hcSrc : checkPort sIn src c h w "source port" = .ok ())
    (hcDst : checkPort sOut dst c h w "result port" = .ok ())
    (hSize : inp.size = sIn.span.toNat / 2)
    (hRead : allCoords c h w (fun ch y x => (inp.getD (src.offset ch y x / 2) none).isSome) = true) :
    runOneSrc info ws #[inp] known f = .ok #[portTable dst c h w (sOut.span.toNat / 2) fun ch y x =>
      (inp.getD (src.offset ch y x / 2) none).map f] := by
  obtain ⟨wS2, hS2F, hS2V, -⟩ := hT.src2Cfg
  have hK : ws.find? (fun w => !decide (w.byteAddr ∈ known)) = none := by simpa using hKnown
  have hR : (allCoords c h w fun ch y x => (inp[src.offset ch y x / 2]?.getD none).isSome) = true := by
    simpa using hRead
  simp [runOneSrc, hK, hT.decodeDims, hT.checkIo, hS2F, hS2V, hIns, hOuts, hSrc, hDst, hcSrc, hcDst, hSize, hR,
    portTable, bind, Except.bind, pure, Except.pure]
  rfl

/-! ## The two-source body -/

/-- **`runTwoSrc`** on a task whose three ports resolve and pass `checkPort`: every output
    element is the op of the two source elements at the broadcast index. `c1 × h1 × w1` and
    `c2 × h2 × w2` are the source shapes the broadcast flags give. -/
theorem runTwoSrc_ok {α : Type} [PeScalar α] (info : HwxInfo) (ws : Array DecodedWrite)
    (c h w c1 h1 w1 c2 h2 w2 : Nat) (direct : Bool) (bop : BinaryOp) (bcast : UInt32)
    (s1 s2 sOut : ValidatedSurface) (p1 p2 dst : Port) (inputs : Array (Surface α)) (inp1 inp2 : Surface α)
    (hT : PeTaskRegs ws c h w true direct)
    (hOp : Writes ws regPeOp (binaryOpWord bop) none)
    (hKnown : ws.find? (fun w => !binaryRegs.contains w.byteAddr) = none)
    (hBcast : Writes ws regPeBcast bcast none)
    (hD1 : srcDims bcast "src1" c h w = .ok (c1, h1, w1))
    (hD2 : srcDims bcast "src2" c h w = .ok (c2, h2, w2))
    (hFmt2 : Writes ws regSrc2Fmt srcFmtWordP1 none)
    (hIns : (info.surfaces.filter (·.direction == .input)).size = 2)
    (hOuts : (info.surfaces.filter (·.direction == .output)).size = 1)
    (hP1 : decodePort info ws regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride
      regSrc1DmaPlaneStride .input "source 1 port" = .ok (s1, p1))
    (hP2 : decodePort info ws regSrc2BaseLo regSrc2BaseHi regSrc2DmaRowStride
      regSrc2DmaPlaneStride .input "source 2 port" = .ok (s2, p2))
    (hDst : decodePort info ws regResBaseLo regResBaseHi regResDmaRowStride
      regResDmaPlaneStride .output "result port" = .ok (sOut, dst))
    (hc1 : checkPort s1 p1 c1 h1 w1 "source 1 port" = .ok ())
    (hc2 : checkPort s2 p2 c2 h2 w2 "source 2 port" = .ok ())
    (hcDst : checkPort sOut dst c h w "result port" = .ok ())
    (hSize : inputs.size = 2)
    (hCells : ((info.surfaces.filter (·.direction == .input)).zip inputs).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true)
    (hI1 : inputFor (info.surfaces.filter (·.direction == .input)) inputs s1 = .ok inp1)
    (hI2 : inputFor (info.surfaces.filter (·.direction == .input)) inputs s2 = .ok inp2)
    (hRead : allCoords c h w (fun ch y x =>
      (inp1.getD (p1.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none).isSome &&
      (inp2.getD (p2.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).isSome) = true) :
    runTwoSrc info ws inputs = .ok #[portTable dst c h w (sOut.span.toNat / 2) fun ch y x =>
      (inp1.getD (p1.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none).bind fun a =>
        (inp2.getD (p2.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).map fun b =>
          bop.apply a b] := by
  obtain ⟨wOp, hOpF, hOpV, -⟩ := hOp
  have hK : ws.find? (fun w => !decide (w.byteAddr ∈ binaryRegs)) = none := by simpa using hKnown
  have hR : (allCoords c h w fun ch y x =>
      (inp1[p1.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2]?.getD none).isSome &&
      (inp2[p2.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2]?.getD none).isSome) = true := by
    simpa using hRead
  have hC : Array.all ((info.surfaces.filter (·.direction == .input)).zip inputs)
      (fun p => p.2.size == p.1.span.toNat / 2) 0 2 = true := by simpa [hIns, hSize] using hCells
  simp [runTwoSrc, hOpF, hOpV, binaryOp_ofWord, hK, hT.decodeDims, hBcast.reg, hD1, hD2, hT.checkIo, hT.src2Cfg.reg,
    hFmt2.reg, hIns, hOuts, hP1, hP2, hDst, hc1, hc2, hcDst, hSize, hC, hI1, hI2, hR, portTable, bind,
    Except.bind, pure, Except.pure]
  rfl

end Vane.Proofs.Core
