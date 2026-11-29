import Vane.Proofs.Core.MachinePort

/-!
# `Machine.run` on a one-source unary task

`run_unaryTask` follows `Vane.Spec.Machine.run` through its success path once, for any program
whose single decoded task satisfies `UnaryTask` and whose two ports resolve and pass
`checkPort`. Every stage of `run` enters as one hypothesis, each discharged by a lemma of
`MachineRegs` or `MachinePort`; the result is the output surface `unaryOut`.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Hwx
open Vane.Verify
open Vane.Spec.Machine
open Vane.Proofs.HwxRoundTrip

/-- The output surface `run` tabulates: cell `i` holds the op applied to the input element
    whose result-port offset is byte `2 * i`, and no value outside the port's coordinates. -/
def unaryOut {α : Type} [PeScalar α] (uop : UnaryOp) (src dst : Port) (c h w n : Nat) (inp : Surface α) :
    Surface α :=
  Array.ofFn (n := n) fun i =>
    match dst.coordOf c h w (2 * i.val) with
    | some (ch, y, x) => (inp.getD (src.offset ch y x / 2) none).map uop.apply
    | none => none

/-- A cell of `unaryOut` that the result port maps to a coordinate. -/
theorem unaryOut_getD {α : Type} [PeScalar α] (uop : UnaryOp) (src dst : Port) (c h w n : Nat)
    (inp : Surface α) {i ch y x : Nat} (hi : i < n) (hc : dst.coordOf c h w (2 * i) = some (ch, y, x)) :
    (unaryOut uop src dst c h w n inp).getD i none = (inp.getD (src.offset ch y x / 2) none).map uop.apply := by
  unfold unaryOut
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [hi, hc]

theorem allCoords_of_forall (c h w : Nat) (f : Nat → Nat → Nat → Bool)
    (hf : ∀ ch y x, ch < c → y < h → x < w → f ch y x = true) : allCoords c h w f = true := by
  simp only [allCoords, List.all_eq_true, List.mem_range]
  exact fun ch hch y hy x hx => hf ch y x hch hy hx

/-- **`Machine.run` on a one-source unary task.** -/
theorem run_unaryTask {α : Type} [PeScalar α] (hwx : ByteArray) (info : HwxInfo) (text : ByteArray)
    (task : DecodedTask) (c h w : Nat) (uop : UnaryOp) (direct : Bool) (sIn sOut : ValidatedSurface)
    (src dst : Port) (inp : Surface α)
    (hText : readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text)
    (hDec : decodeTaskStream info.target text = .ok #[task])
    (hClass : classifyTask task = .peOp)
    (hT : UnaryTask task.writes c h w uop direct)
    (hIns : (info.surfaces.filter (·.direction == .input)).size = 1)
    (hOuts : (info.surfaces.filter (·.direction == .output)).size = 1)
    (hSrc : decodePort info task.writes regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride
      regSrc1DmaPlaneStride .input "source port" = .ok (sIn, src))
    (hDst : decodePort info task.writes regResBaseLo regResBaseHi regResDmaRowStride
      regResDmaPlaneStride .output "result port" = .ok (sOut, dst))
    (hcSrc : checkPort sIn src c h w "source port" = .ok ())
    (hcDst : checkPort sOut dst c h w "result port" = .ok ())
    (hSize : inp.size = sIn.span.toNat / 2)
    (hRead : allCoords c h w (fun ch y x => (inp.getD (src.offset ch y x / 2) none).isSome) = true) :
    run hwx info #[inp] = .ok #[unaryOut uop src dst c h w (sOut.span.toNat / 2) inp] := by
  obtain ⟨wOp, hOpF, hOpV, -⟩ := hT.peOp
  obtain ⟨wB, hBF, hBV, -⟩ := hT.batch
  obtain ⟨wS2, hS2F, hS2V, -⟩ := hT.src2Cfg
  have hw := u32_toNat_of_le w (by have := hT.w_le; unfold maxU32Nat; omega)
  have hh := u32_toNat_of_le h (by have := hT.h_le; unfold maxU32Nat; omega)
  have hc := u32_toNat_of_le c hT.c_le
  have hw0 : w ≠ 0 := by have := hT.w_pos; omega
  have hh0 : h ≠ 0 := by have := hT.h_pos; omega
  have hc0 : c ≠ 0 := by have := hT.c_pos; omega
  have hN : (List.map (fun x => x.byteAddr) task.writes.toList).Nodup := by simpa using hT.nodup
  have hK : task.writes.find? (fun w => !decide (w.byteAddr ∈ knownRegs)) = none := by simpa using hT.known
  have hR : (allCoords c h w fun ch y x => (inp[src.offset ch y x / 2]?.getD none).isSome) = true := by
    simpa using hRead
  have hKind : (TaskKind.peOp != TaskKind.peOp) = false := rfl
  have hMode : peCommonOneSrcValue ≠ peCommonTwoSrcValue := by decide
  have hWord : peOpSquareValue ≠ peOpAbsValue := by decide
  unfold run
  cases uop <;> (
    simp [hText, hDec, hN, hClass, hKind, hMode, hWord, hT.peCommon.reg, decodeFieldChecked_peCommon_oneSrc,
      hOpF, hOpV, unaryOpWord, hK, hT.win.reg, hT.hin.reg, hT.cin.reg, hT.wout.reg, hT.hout.reg, hT.cout.reg,
      decodeFieldChecked_dim _ _ hT.w_le, decodeFieldChecked_dim _ _ hT.h_le, hw, hh, hc, hw0, hh0, hc0,
      hBF, hBV, hT.src1Cfg.reg, decodeFieldChecked_src1Cfg_mode, decodeFieldChecked_src1Cfg_P, hT.resCfg.reg,
      decodeFieldChecked_resCfg_mode, decodeFieldChecked_resCfg_P, hS2F, hS2V, hT.src1Fmt.reg, hT.resFmt.reg,
      hIns, hOuts, hSrc, hDst, hcSrc, hcDst, hSize, hR, unaryOut, runOneSrc, decodeDims, checkIo, bind, Except.bind,
      pure, Except.pure]
    rfl)

end Vane.Proofs.Core
