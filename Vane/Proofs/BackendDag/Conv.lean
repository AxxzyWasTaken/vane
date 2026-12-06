module

public import Vane.Proofs.BackendDag.Core
import all Vane.Backend.ValidateDag
import Vane.Proofs.BackendNeAct

public section

/-!
# Soundness of Verified NE Convolution Validator (`validateDagNeConv_sound`)

Proves single-task soundness of `validateDagNeConv` against `Vane.Spec.Machine.stepNeConv`,
together with conv-specific helper lemmas (`convPhaseTapSlots_mem_lt`, `evalNeConvPixel_congr`,
`weightsMatch_macProd`, and `convHinReg`/`convWinReg` crop-equivalence bounds).
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Lut
open Vane.Pe
open Vane.Pool
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine

private theorem decodeNeConvResStage_none_of_l2 {ws : Array DecodedWrite}
    {dst : MemRegion} {f effOcg fat th hx vy : Nat} {label : String} {r? : Option L2Range}
    (hDec : decodeNeConvResStage ws dst f effOcg fat th label hx vy = .ok r?) (hL2 : dst.target = .l2) :
    r? = none := by
  unfold decodeNeConvResStage at hDec; rw [hL2] at hDec
  simp only [pure, Except.pure, Except.ok.injEq] at hDec; exact hDec.symm

private theorem alignUp_ge_pos {n k : Nat} (hk : 0 < k) : n ≤ alignUp n k := by
  unfold alignUp
  have hne : (k == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split <;> omega

theorem convPhaseTapSlots_mem_lt {kh kw sy sx tp : Nat}
    (hMem : some tp ∈ (convPhaseTapSlots kh kw sy sx).toList) :
    tp / kw < kh ∧ tp % kw < kw ∧ tp < kh * kw := by
  unfold convPhaseTapSlots at hMem
  simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hMem
  rcases hMem with ⟨p, _, q, _, r, _, c, _, hIf⟩
  split at hIf
  · rename_i hCond
    cases hIf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
    rcases hCond with ⟨hky, hkx⟩
    have hkwPos : 0 < kw := Nat.lt_of_le_of_lt (Nat.zero_le _) hkx
    have hDiv : ((r * sy + p) * kw + (c * sx + q)) / kw = r * sy + p := by
      rw [Nat.mul_comm (r * sy + p) kw, Nat.mul_add_div hkwPos, Nat.div_eq_of_lt hkx, Nat.add_zero]
    have hMod : ((r * sy + p) * kw + (c * sx + q)) % kw = c * sx + q := by
      rw [Nat.mul_comm (r * sy + p) kw, Nat.mul_add_mod, Nat.mod_eq_of_lt hkx]
    have hProd : (r * sy + p) * kw + (c * sx + q) < kh * kw := by
      have h1 : (r * sy + p + 1) * kw ≤ kh * kw := Nat.mul_le_mul_right kw hky
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact ⟨by rw [hDiv]; exact hky, by rw [hMod]; exact hkx, hProd⟩
  · cases hIf


private theorem array_foldl_congr {α β : Type} {f g : β → α → β}
    {arr : Array α} {init : β}
    (h : ∀ acc, ∀ x ∈ arr.toList, f acc x = g acc x) :
    arr.foldl f init = arr.foldl g init := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact list_foldl_congr h

/-- Congruence lemma for `evalNeConvPixel`, bridging cropped hardware extents (`hinReg`/`winReg`),
    `zeroNormF16` sparse weights, `ProgState` buffer reads, `Tensor UInt16`, and `TensorVal UInt16`. -/
theorem evalNeConvPixel_congr
    {hin1 win1 hin2 win2 cinW kh kw sy sx pt pl : Nat} {isDw : Bool}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16}
    {weightAt1 weightAt2 : Nat → Nat → Nat → UInt16}
    {biasAt1 biasAt2 : Nat → UInt16}
    {oc oy ox : Nat}
    (hBias : biasAt1 oc = biasAt2 oc)
    (hWeight : ∀ ci < cinW, ∀ tp < kh * kw, ∀ x : UInt16,
      macProd x (weightAt1 oc ci tp) = macProd x (weightAt2 oc ci tp))
    (hBoundY : ∀ ky < kh,
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)) ↔
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)))
    (hBoundX : ∀ kx < kw,
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)) ↔
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)))
    (hRead : ∀ ci < cinW, ∀ y < hin1, ∀ x < win1,
      readIn1 (if isDw then oc else ci) y x = readIn2 (if isDw then oc else ci) y x) :
    evalNeConvPixel hin1 win1 cinW kh kw sy sx pt pl isDw readIn1 weightAt1 biasAt1 oc oy ox =
    evalNeConvPixel hin2 win2 cinW kh kw sy sx pt pl isDw readIn2 weightAt2 biasAt2 oc oy ox := by
  unfold evalNeConvPixel
  dsimp only
  rw [hBias]
  congr 1
  apply list_foldl_congr
  intro accCi ci hci
  rw [List.mem_range] at hci
  apply array_foldl_congr
  intro accTp tpOpt htpMem
  cases tpOpt with
  | none => rfl
  | some tp =>
    have ⟨hky, hkx, htpLt⟩ := convPhaseTapSlots_mem_lt htpMem
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hby := hBoundY (tp / kw) hky
    have hbx := hBoundX (tp % kw) hkx
    have hEqX :
        (if 0 ≤ ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) ∧
            ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) < (hin1 : Int) ∧
            0 ≤ ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) < (win1 : Int)
          then readIn1 (if isDw then oc else ci)
            ((((oy * sy + tp / kw : Nat) : Int) - (pt : Int)).toNat)
            ((((ox * sx + tp % kw : Nat) : Int) - (pl : Int)).toNat)
          else 0x0000) =
        (if 0 ≤ ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) ∧
            ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) < (hin2 : Int) ∧
            0 ≤ ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) < (win2 : Int)
          then readIn2 (if isDw then oc else ci)
            ((((oy * sy + tp / kw : Nat) : Int) - (pt : Int)).toNat)
            ((((ox * sx + tp % kw : Nat) : Int) - (pl : Int)).toNat)
          else 0x0000) := by
      by_cases h1 : 0 ≤ ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) ∧
          ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) < (hin1 : Int) ∧
          0 ≤ ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) ∧
          ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) < (win1 : Int)
      · have h2y := hby.mp ⟨h1.1, h1.2.1⟩
        have h2x := hbx.mp ⟨h1.2.2.1, h1.2.2.2⟩
        have h2 : 0 ≤ ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) ∧
            ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) < (hin2 : Int) ∧
            0 ≤ ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) < (win2 : Int) :=
          ⟨h2y.1, h2y.2, h2x.1, h2x.2⟩
        simp only [h1, h2]
        exact hRead ci hci _ (by omega) _ (by omega)
      · have h2 : ¬(0 ≤ ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) ∧
            ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) < (hin2 : Int) ∧
            0 ≤ ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) < (win2 : Int)) := by
          intro h2'
          have h1y := hby.mpr ⟨h2'.1, h2'.2.1⟩
          have h1x := hbx.mpr ⟨h2'.2.2.1, h2'.2.2.2⟩
          exact h1 ⟨h1y.1, h1y.2, h1x.1, h1x.2⟩
        simp only [h1, h2, ↓reduceIte]
    rw [hEqX, hWeight ci hci tp htpLt]

/-- Generalized congruence lemma for `evalNeConvPixel` supporting both zero-padding (`edgePad = false`)
    and edge-replicate clamping (`edgePad = true`). -/
theorem evalNeConvPixel_congr_gen
    {hin1 win1 hin2 win2 cinW kh kw sy sx pt pl : Nat} {isDw edgePad : Bool}
    {readIn1 readIn2 : Nat → Nat → Nat → UInt16}
    {weightAt1 weightAt2 : Nat → Nat → Nat → UInt16}
    {biasAt1 biasAt2 : Nat → UInt16}
    {oc oy ox : Nat}
    (hBias : biasAt1 oc = biasAt2 oc)
    (hWeight : ∀ ci < cinW, ∀ tp < kh * kw, ∀ x : UInt16,
      macProd x (weightAt1 oc ci tp) = macProd x (weightAt2 oc ci tp))
    (hBoundY : ∀ ky < kh,
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin1 : Int)) ↔
      (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧ ((oy * sy + ky : Nat) : Int) - (pt : Int) < (hin2 : Int)))
    (hBoundX : ∀ kx < kw,
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win1 : Int)) ↔
      (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧ ((ox * sx + kx : Nat) : Int) - (pl : Int) < (win2 : Int)))
    (hEdgeDims : edgePad = true → hin1 = hin2 ∧ win1 = win2 ∧ 0 < hin1 ∧ 0 < win1)
    (hRead : ∀ ci < cinW, ∀ y < hin1, ∀ x < win1,
      readIn1 (if isDw then oc else ci) y x = readIn2 (if isDw then oc else ci) y x) :
    evalNeConvPixel hin1 win1 cinW kh kw sy sx pt pl isDw readIn1 weightAt1 biasAt1 oc oy ox edgePad =
    evalNeConvPixel hin2 win2 cinW kh kw sy sx pt pl isDw readIn2 weightAt2 biasAt2 oc oy ox edgePad := by
  cases edgePad with
  | false => exact evalNeConvPixel_congr hBias hWeight hBoundY hBoundX hRead
  | true =>
    obtain ⟨rfl, rfl, hHinPos, hWinPos⟩ := hEdgeDims rfl
    unfold evalNeConvPixel
    dsimp only
    rw [hBias]
    congr 1
    apply list_foldl_congr
    intro accCi ci hci
    rw [List.mem_range] at hci
    apply array_foldl_congr
    intro accTp tpOpt htpMem
    cases tpOpt with
    | none => rfl
    | some tp =>
      have ⟨_, _, htpLt⟩ := convPhaseTapSlots_mem_lt htpMem
      have hNe0 : (hin1 == 0 || win1 == 0) = false := by simp; omega
      dsimp only
      simp only [hNe0, Bool.false_eq_true, ↓reduceIte]
      have hCy : (if ((oy * sy + tp / kw : Nat) : Int) - (pt : Int) < 0 then 0
          else min (hin1 - 1) (((oy * sy + tp / kw : Nat) : Int) - (pt : Int)).toNat) < hin1 := by
        split <;> omega
      have hCx : (if ((ox * sx + tp % kw : Nat) : Int) - (pl : Int) < 0 then 0
          else min (win1 - 1) (((ox * sx + tp % kw : Nat) : Int) - (pl : Int)).toNat) < win1 := by
        split <;> omega
      rw [hRead ci hci _ hCy _ hCx, hWeight ci hci tp htpLt]

private theorem macProd_zeroNorm (x w : UInt16) :
    macProd x (zeroNormF16 w) = macProd x w := by
  unfold zeroNormF16
  split
  · rename_i hz
    unfold macProd
    simp [hz]
  · rfl

private theorem weightsMatch_macProd {a b : Array UInt16} (h : weightsMatch a b = true)
    (idx : Nat) (x : UInt16) :
    macProd x (a.getD idx 0x0000) = macProd x (b.getD idx 0x0000) := by
  unfold weightsMatch at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  rcases h with ⟨hsz, hall⟩
  by_cases hi : idx < a.size
  · have hEq := hall idx hi
    rw [← macProd_zeroNorm x (a.getD idx 0x0000), hEq, macProd_zeroNorm]
  · have h1 : a.getD idx 0x0000 = 0x0000 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    have h2 : b.getD idx 0x0000 = 0x0000 := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl
    rw [h1, h2]

private theorem convHinReg_le (h kh sy pt ho : Nat) (edgePad : Bool := false) :
    convHinReg h kh sy pt ho edgePad ≤ h := by
  unfold convHinReg; split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

private theorem convWinReg_le (w kw sx pl wo : Nat) (edgePad : Bool := false) :
    convWinReg w kw sx pl wo edgePad ≤ w := by
  unfold convWinReg; split
  · exact Nat.le_refl _
  · exact Nat.min_le_left _ _

private theorem convHinReg_bound_iff {h kh sy pt ho oy ky : Nat} {edgePad : Bool}
    (hsy : sy = 1 ∨ sy = 2) (hoy : oy < ho) (hky : ky < kh) :
    (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
      ((oy * sy + ky : Nat) : Int) - (pt : Int) < (convHinReg h kh sy pt ho edgePad : Int)) ↔
    (0 ≤ ((oy * sy + ky : Nat) : Int) - (pt : Int) ∧
      ((oy * sy + ky : Nat) : Int) - (pt : Int) < (h : Int)) := by
  unfold convHinReg
  cases edgePad with
  | true => simp
  | false =>
    rcases hsy with rfl | rfl
    · simp
    · simp only [show ((2 : Nat) == 1) = false from rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hAlign : kh ≤ alignUp kh 2 := alignUp_ge_pos (by omega)
      have hle : oy * 2 ≤ (ho - 1) * 2 := Nat.mul_le_mul_right 2 (by omega)
      omega

private theorem convWinReg_bound_iff {w kw sx pl wo ox kx : Nat} {edgePad : Bool}
    (hsx : sx = 1 ∨ sx = 2) (hox : ox < wo) (hkx : kx < kw) :
    (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
      ((ox * sx + kx : Nat) : Int) - (pl : Int) < (convWinReg w kw sx pl wo edgePad : Int)) ↔
    (0 ≤ ((ox * sx + kx : Nat) : Int) - (pl : Int) ∧
      ((ox * sx + kx : Nat) : Int) - (pl : Int) < (w : Int)) := by
  unfold convWinReg
  cases edgePad with
  | true => simp
  | false =>
    rcases hsx with rfl | rfl
    · simp
    · simp only [show ((2 : Nat) == 1) = false from rfl, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hAlign : kw ≤ alignUp kw 2 := alignUp_ge_pos (by omega)
      have hle : ox * 2 ≤ (wo - 1) * 2 := Nat.mul_le_mul_right 2 (by omega)
      omega

private theorem decodeNeConvDims_hin_win_pos {ws : Array DecodedWrite}
    {cin hin win cout hout wout : Nat}
    (h : Machine.decodeNeConvDims ws = .ok (cin, hin, win, cout, hout, wout)) :
    0 < hin ∧ 0 < win := by
  unfold Machine.decodeNeConvDims at h
  obtain ⟨_, _, h⟩ := except_bind_ok_dag h
  obtain ⟨wWin, _, h⟩ := except_bind_ok_dag h
  obtain ⟨_, _, h⟩ := except_bind_ok_dag h
  obtain ⟨wHin, _, h⟩ := except_bind_ok_dag h
  obtain ⟨wCin, _, h⟩ := except_bind_ok_dag h
  obtain ⟨_, _, h⟩ := except_bind_ok_dag h
  obtain ⟨wWout, _, h⟩ := except_bind_ok_dag h
  obtain ⟨_, _, h⟩ := except_bind_ok_dag h
  obtain ⟨wHout, _, h⟩ := except_bind_ok_dag h
  obtain ⟨wCout, _, h⟩ := except_bind_ok_dag h
  cases hb : (wWin.toNat == 0 || wHin.toNat == 0 || wCin.toNat == 0 || wWout.toNat == 0 || wHout.toNat == 0 || wCout.toNat == 0) with
  | true => simp [hb, bind, Except.bind] at h
  | false =>
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    have hEq : wHin.toNat = hin ∧ wWin.toNat = win := by
      cases hbn : ws.find? (·.byteAddr == regBatchN) with
      | none =>
        simp only [hbn, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨h.2.1, h.2.2.1⟩
      | some b =>
        simp only [hbn] at h
        split at h
        · simp [unsupported, Functor.map, Except.map] at h
        · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          exact ⟨h.2.1, h.2.2.1⟩
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hb
    exact ⟨hEq.1 ▸ Nat.pos_of_ne_zero hb.1.1.1.1.2, hEq.2 ▸ Nat.pos_of_ne_zero hb.1.1.1.1.1⟩

theorem validateDagNeConv_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat} {isDw : Bool}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {hx vy : Nat} {edgePad : Bool}
    {effBias? : Option (Array UInt16)}
    {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hSy : sy = 1 ∨ sy = 2) (hSx : sx = 1 ∨ sx = 2)
    (hDwC : isDw = true → inDims.c = outDims.c ∧ 1 < inDims.c ∧ ¬(kh = 1 ∧ kw = 1 ∧ sy = 1 ∧ sx = 1))
    (hActV : act.Valid)
    (hEff : effectiveConvBias? (outDims.c * (hx * vy)) bias? act = some effBias?)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagNeConv hwx info out0 totalTasks taskId ws inDims outDims kh kw sy sx pt pl
      isDw weights bias? act srcReg hx vy edgePad = .ok (dst, stages)) :
    let cinW := if isDw then 1 else inDims.c
    let taps := kh * kw
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let weightAt (lane ci tp : Nat) : UInt16 :=
      weights.getD ((lane * cinW + ci) * taps + tp) 0x0000
    let biasAt (lane : Nat) : UInt16 :=
      match (generalizing := false) effBias? with
      | none => 0x0000
      | some b => b.getD lane 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let qy := r.val / vy
      let py := r.val % vy
      let qx := col.val / hx
      let px := col.val % hx
      let lane := (ch.val * vy + py) * hx + px
      act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw sy sx pt pl isDw
        readIn (fun _ ci tp => weightAt lane ci tp) (fun _ => biasAt lane) ch.val qy qx edgePad)
    RegionValid dst outDims ∧
    ∃ st', Machine.stepNeConv hwx info totalTasks taskId ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst outDims outT ∧
      OutputsPreservedOutside out0 dst outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro cinW taps readIn weightAt biasAt outT
  unfold validateDagNeConv at hVal
  obtain ⟨_, hKnown, hVal0⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨_, hHvMod, hVal0b⟩ := except_bind_ok_dag hVal0
  have hHvMod := guardOk_ok_dag hHvMod
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hHvMod
  rcases hHvMod with ⟨⟨⟨hHx12, hVy12⟩, hModY⟩, hModX⟩
  have hHxPos : 0 < hx := by rcases hHx12 with rfl | rfl <;> omega
  have hVyPos : 0 < vy := by rcases hVy12 with rfl | rfl <;> omega
  have hOutHEq : outDims.h / vy * vy = outDims.h := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hModY)
  have hOutWEq : outDims.w / hx * hx = outDims.w := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hModX)
  obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, hDims, hVal1⟩ := except_bind_ok_dag hVal0b; dsimp only at hVal1
  have ⟨hHinPos, hWinPos⟩ := decodeNeConvDims_hin_win_pos hDims
  obtain ⟨_, hDimsEq, hVal2⟩ := except_bind_ok_dag hVal1
  have hDimsEq := guardOk_ok_dag hDimsEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨rfl, hHinEq⟩, hWinEq⟩, rfl⟩, hHoutEq⟩, hWoutEq⟩
  obtain ⟨⟨dkh, dkw, dsy, dsx, dpt, dpl, dhx, dvy⟩, hCfg, hVal3⟩ := except_bind_ok_dag hVal2; dsimp only at hVal3
  obtain ⟨_, hCfgEq, hVal4⟩ := except_bind_ok_dag hVal3
  have hCfgEq := guardOk_ok_dag hCfgEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hCfgEq
  rcases hCfgEq with ⟨⟨⟨⟨⟨⟨⟨hKhEq, hKwEq⟩, hSyEq⟩, hSxEq⟩, hPtEq⟩, hPlEq⟩, hHxEq⟩, hVyEq⟩
  subst dkh dkw dsy dsx dpt dpl dhx dvy
  obtain ⟨th, hTh, hVal5⟩ := except_bind_ok_dag hVal4
  obtain ⟨_, hSrc2, hVal6⟩ := except_bind_ok_dag hVal5
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨neComW, hNeComReg, hVal7⟩ := except_bind_ok_dag hVal6
  obtain ⟨kindV, hKindDec, hVal8⟩ := except_bind_ok_dag hVal7
  obtain ⟨wideV, hWideDec, hVal9⟩ := except_bind_ok_dag hVal8
  obtain ⟨_, hNcOk, hVal10⟩ := except_bind_ok_dag hVal9
  have hNcOk := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
  rcases hNcOk with ⟨rfl, rfl⟩
  obtain ⟨fU32, hFDec, hVal11⟩ := except_bind_ok_dag hVal10
  obtain ⟨neTileW, hNeTileReg, hVal12⟩ := except_bind_ok_dag hVal11
  obtain ⟨ocgU32, hOcgDec, hVal13⟩ := except_bind_ok_dag hVal12
  obtain ⟨fatU32, hFatDec, hVal14⟩ := except_bind_ok_dag hVal13
  obtain ⟨wuU32, hWuDec, hVal15⟩ := except_bind_ok_dag hVal14
  obtain ⟨_, hDwCheck, hVal16⟩ := except_bind_ok_dag hVal15
  obtain ⟨kern, hKern, hVal17⟩ := except_bind_ok_dag hVal16
  obtain ⟨_, hQuantNone, hVal17b⟩ := except_bind_ok_dag hVal17
  have hQuantNone : kern.quant? = none := Option.isNone_iff_eq_none.mp (guardOk_ok_dag hQuantNone)
  obtain ⟨_, hEdgeEq, hVal17c⟩ := except_bind_ok_dag hVal17b
  have hEdgeEq : kern.edgePad = edgePad := beq_iff_eq.mp (guardOk_ok_dag hEdgeEq)
  obtain ⟨_, hWMatch, hVal18⟩ := except_bind_ok_dag hVal17c; have hWMatch := guardOk_ok_dag hWMatch
  obtain ⟨effBias?', hEffReq, hVal18b⟩ := except_bind_ok_dag hVal18
  have hEffReq := requireSome_ok_dag hEffReq
  have hEffEq : effBias?' = effBias? := Option.some.inj (hEffReq.symm.trans hEff)
  subst effBias?'
  obtain ⟨_, hBiasEq, hVal19⟩ := except_bind_ok_dag hVal18b; have hBiasEq := beq_iff_eq.mp (guardOk_ok_dag hBiasEq)
  obtain ⟨_, hActOk, hVal20⟩ := except_bind_ok_dag hVal19
  have hPostEq : ∀ u : UInt16, neConvPostOp kern.relu kern.lut? kern.neScale u = act.eval u := by
    intro u
    unfold checkDagNeConvAct at hActOk
    cases act with
    | none =>
      have h := guardOk_ok_dag hActOk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp [neConvPostOp, ConvActDesc.eval, h.1.1, h.1.2]
    | relu =>
      have h := guardOk_ok_dag hActOk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp [neConvPostOp, ConvActDesc.eval, h.1.1, h.1.2]
    | lut actOp =>
      obtain ⟨⟨expTbl, expPreScale, expShift?⟩, hExpCfg, hLutCheck⟩ := except_bind_ok_dag hActOk
      have hExpCfg := requireSome_ok_dag hExpCfg
      have h := guardOk_ok_dag hLutCheck
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [neConvPostOp, ConvActDesc.eval, h.1.2, h.2]
      exact lutTable_eval_eq_opPostConv hActV.1 hExpCfg u
  obtain ⟨src, hDecSrc, hVal21⟩ := except_bind_ok_dag hVal20
  obtain ⟨_, hSrcEq, hVal22⟩ := except_bind_ok_dag hVal21
  have hSrcEq := guardOk_ok_dag hSrcEq
  obtain ⟨_, _, hVal23⟩ := except_bind_ok_dag hVal22
  obtain ⟨dst', hDecDst, hVal24⟩ := except_bind_ok_dag hVal23
  obtain ⟨_, hOutMatch, hVal25⟩ := except_bind_ok_dag hVal24; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hSrcDstDisj, hVal26⟩ := except_bind_ok_dag hVal25
  obtain ⟨srcStage?, hDecSrcSt, hVal27⟩ := except_bind_ok_dag hVal26
  obtain ⟨dstStage?, hDecDstSt, hVal28⟩ := except_bind_ok_dag hVal27
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal28
  cases hPure
  have hHoutMul : hout * vy = outDims.h := by rw [hHoutEq]; exact hOutHEq
  have hWoutMul : wout * hx = outDims.w := by rw [hWoutEq]; exact hOutWEq
  have ⟨hDstStr, hNotIn⟩ := decodeResMemPort_props_dag hDecDst
  have hDstV : RegionValid dst outDims := ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, hDstStr⟩
  rcases hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := by
    rw [(memRegionEquiv_elim hSrcEq).1]; exact hReadSrc0
  have hHinLe : hin ≤ inDims.h := hHinEq ▸ convHinReg_le inDims.h kh sy pt (outDims.h / vy) edgePad
  have hWinLe : win ≤ inDims.w := hWinEq ▸ convWinReg_le inDims.w kw sx pl (outDims.w / hx) edgePad
  have hSrcElem : ∀ (ch : Nat) (hch : ch < inDims.c) (y : Nat) (hy : y < hin) (x : Nat) (hx' : x < win),
      srcBuf.getD (src.port.offset ch y x / 2) none =
        some (t ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx' hWinLe⟩) := by
    intro ch hch y hy x hx'
    rw [memRegionEquiv_offset (d := { c := inDims.c, h := hin, w := win }) hSrcEq hch hy]
    exact hSrcElem0 ⟨ch, hch⟩ ⟨y, Nat.lt_of_lt_of_le hy hHinLe⟩ ⟨x, Nat.lt_of_lt_of_le hx' hWinLe⟩
  have hAllRead : Machine.allCoords inDims.c hin win
      (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx' => by
      rw [hSrcElem ch hch y hy x hx']; rfl
  have hPixelEq : ∀ (oc : Fin outDims.c) (oy : Fin outDims.h) (ox : Fin outDims.w),
      some (neConvPostOp kern.relu kern.lut? kern.neScale
        (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw
          (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).getD 0x0000)
          (fun _ ci tp => kern.weights.getD ((((oc.val * vy + oy.val % vy) * hx + ox.val % hx) * cinW + ci) * taps + tp) 0x0000)
          (fun _ => kern.bias.getD ((oc.val * vy + oy.val % vy) * hx + ox.val % hx) 0x0000)
          oc.val (oy.val / vy) (ox.val / hx) kern.edgePad)) =
      some (outT oc oy ox) := by
    intro oc oy ox
    congr 1
    rw [hPostEq, hEdgeEq]
    dsimp only [outT]
    congr 1
    have hQyLt : oy.val / vy < outDims.h / vy := by
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hOutHEq]; exact oy.isLt)
    have hQxLt : ox.val / hx < outDims.w / hx := by
      exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, hOutWEq]; exact ox.isLt)
    apply evalNeConvPixel_congr_gen
    · rw [hBiasEq]
      cases hbi : effBias? with
      | none =>
        simp only [biasAt, hbi]
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
        split <;> rfl
      | some b => simp [biasAt, hbi]
    · intro ci _ tp _ x
      exact weightsMatch_macProd hWMatch ((((oc.val * vy + oy.val % vy) * hx + ox.val % hx) * cinW + ci) * taps + tp) x
    · intro ky hky
      rw [hHinEq]; exact convHinReg_bound_iff hSy hQyLt hky
    · intro kx hkx
      rw [hWinEq]; exact convWinReg_bound_iff hSx hQxLt hkx
    · intro hEp
      have hHinFull : hin = inDims.h := by rw [hHinEq, hEp]; simp [convHinReg]
      have hWinFull : win = inDims.w := by rw [hWinEq, hEp]; simp [convWinReg]
      exact ⟨hHinFull, hWinFull, hHinPos, hWinPos⟩
    · intro ci hci y hy x hx'
      have hChLt : (if isDw then oc.val else ci) < inDims.c := by
        cases hdw : isDw with
        | false => simpa [cinW, hdw] using hci
        | true => have ⟨hcc, _, _⟩ := hDwC hdw; simp only [↓reduceIte]; omega
      have hyFull : y < inDims.h := Nat.lt_of_lt_of_le hy hHinLe
      have hxFull : x < inDims.w := Nat.lt_of_lt_of_le hx' hWinLe
      rw [hSrcElem _ hChLt y hy x hx']
      simp [readIn, hChLt, hyFull, hxFull]
  obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch outT
    (fun oc oy ox =>
      some (neConvPostOp kern.relu kern.lut? kern.neScale
        (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw
          (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).getD 0x0000)
          (fun _ ci tp => kern.weights.getD ((((oc * vy + oy % vy) * hx + ox % hx) * cinW + ci) * taps + tp) 0x0000)
          (fun _ => kern.bias.getD ((oc * vy + oy % vy) * hx + ox % hx) 0x0000)
          oc (oy / vy) (ox / hx) kern.edgePad)))
    hPixelEq
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : dst.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent outDims.c outDims.h outDims.w } = true := by
    intro hL2 r hr
    have hDstNone := decodeNeConvResStage_none_of_l2 hDecDstSt hL2
    subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hSplit : neConvL2Accesses src inDims.c hin win dst outDims.c outDims.h outDims.w (some r) none =
          ((l2AccessOfRegion src inDims.c hin win false).toList ++ [L2Access.mk r true]) ++
          (l2AccessOfRegion dst outDims.c outDims.h outDims.w true).toList := by
        simp [neConvL2Accesses, List.append_assoc]
      rw [hss, hSplit] at hL2Ok
      have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent outDims.c outDims.h outDims.w)) true ∈
          (l2AccessOfRegion dst outDims.c outDims.h outDims.w true).toList := by
        simp [l2AccessOfRegion, hL2]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        hDstMem (Or.inl rfl)
  refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
    regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
  · unfold Machine.stepNeConv
    unfold checkDagNeConvDw at hDwCheck
    cases isDw with
    | false =>
      dsimp only [cinW, taps] at hWb
      simp only [Bool.false_eq_true, ↓reduceIte] at hDwCheck hDecDstSt hWb
      have hNoDw := requireNone_ok_dag hDwCheck
      cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
      | none =>
        simp only [hKnown, hDims, hCfg, hHoutMul, hWoutMul, hTh, hNeComReg, hKindDec, hWideDec, hFDec, hNeTileReg,
          hOcgDec, hFatDec, hWuDec, hNoDw, hKern, hQuantNone, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
          hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages']
      | some s2 =>
        have hv := hSrc2Val s2 hs2
        simp only [hKnown, hDims, hCfg, hHoutMul, hWoutMul, hTh, hv, hNeComReg, hKindDec, hWideDec, hFDec, hNeTileReg,
          hOcgDec, hFatDec, hWuDec, hNoDw, hKern, hQuantNone, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
          hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages']
    | true =>
      dsimp only [cinW, taps] at hWb
      simp only [↓reduceIte] at hDwCheck hDecDstSt hWb
      obtain ⟨wDw, hDwFind, hRest0⟩ := except_bind_ok_dag hDwCheck
      have hDwFind := requireSome_ok_dag hDwFind
      obtain ⟨pgi, hPgiDec, hRest1⟩ := except_bind_ok_dag hRest0
      have hDwCond := guardOk_ok_dag hRest1
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hDwCond
      rcases hDwCond with ⟨⟨⟨⟨hPgi1, hCC⟩, hCGt1⟩, hOcg0⟩, hNot1x1⟩
      have hCCb : (inDims.c != outDims.c) = false := by simp [hCC]
      have hOcg0b : (ocgU32.toNat != 0) = false := by simp [hOcg0]
      have hLe1 : decide (inDims.c ≤ 1) = false := by simp; omega
      cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
      | none =>
        simp only [hKnown, hDims, hCfg, hHoutMul, hWoutMul, hTh, hNeComReg, hKindDec, hWideDec, hFDec, hNeTileReg,
          hOcgDec, hFatDec, hWuDec, hDwFind, hPgiDec, hPgi1, hCCb, hOcg0b, hLe1, hNot1x1,
          hKern, hQuantNone, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllRead,
          bne_self_eq_false, Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          bind, Except.bind, pure, Except.pure, hWb, stages']
      | some s2 =>
        have hv := hSrc2Val s2 hs2
        simp only [hKnown, hDims, hCfg, hHoutMul, hWoutMul, hTh, hv, hNeComReg, hKindDec, hWideDec, hFDec, hNeTileReg,
          hOcgDec, hFatDec, hWuDec, hDwFind, hPgiDec, hPgi1, hCCb, hOcg0b, hLe1, hNot1x1,
          hKern, hQuantNone, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadSrc, hAllRead,
          bne_self_eq_false, Bool.or_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          bind, Except.bind, pure, Except.pure, hWb, stages']
  · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj

-- ============================================================================
-- Quantized & Palettized NE Convolution Soundness (`validateDagNeConvQuant_sound`)
-- ============================================================================

theorem neNorm_evalNeConvQuantIntPixel
    (hin win cin kh kw pt pl : Nat)
    (wKind : UInt32) (hasZP biasInKernel : Bool)
    (scalePexp biasShift : Nat) (relu : Bool)
    (readIn : Nat → Nat → Nat → UInt16)
    (codeAt : Nat → Nat → Nat → UInt8)
    (zpAt : Nat → UInt8)
    (scaleAt : Nat → UInt16)
    (biasAt : Nat → UInt16)
    (oc oy ox : Nat) :
    neNorm (evalNeConvQuantIntPixel hin win cin kh kw pt pl wKind hasZP biasInKernel
      scalePexp biasShift relu readIn codeAt zpAt scaleAt biasAt oc oy ox) =
    evalNeConvQuantIntPixel hin win cin kh kw pt pl wKind hasZP biasInKernel
      scalePexp biasShift relu readIn codeAt zpAt scaleAt biasAt oc oy ox := by
  unfold evalNeConvQuantIntPixel
  dsimp only
  cases relu with
  | false => exact neNorm_extToF16_extMul_quant _ _ _
  | true => exact neNorm_neRelu _

private theorem list_foldl_congr_quant {α β : Type} {f g : β → α → β} :
    ∀ {xs : List α} {init : β},
      (∀ acc, ∀ x ∈ xs, f acc x = g acc x) →
      xs.foldl f init = xs.foldl g init
  | [], _, _ => rfl
  | x :: rest, init, h => by
    simp only [List.foldl_cons, h init x (List.mem_cons_self ..)]
    exact list_foldl_congr_quant fun acc y hy => h acc y (List.mem_cons_of_mem _ hy)

theorem evalNeConvQuantIntPixel_congr
    {hin1 win1 hin2 win2 cin kh kw pt1 pl1 pt2 pl2 : Nat}
    {wKind : UInt32} {hasZP biasInKernel : Bool}
    {scalePexp biasShift : Nat} {relu : Bool}
    {read1 read2 : Nat → Nat → Nat → UInt16}
    {code1 code2 : Nat → Nat → Nat → UInt8}
    {zp1 zp2 : Nat → UInt8}
    {sc1 sc2 bias1 bias2 : Nat → UInt16}
    {oc oy1 ox1 oy2 ox2 : Nat}
    (hBias : biasInKernel = true → bias1 oc = bias2 oc)
    (hSc : sc1 oc = sc2 oc)
    (hInBounds : ∀ ky < kh, ∀ kx < kw,
      (0 ≤ ((oy1 + ky : Nat) : Int) - (pt1 : Int) ∧ ((oy1 + ky : Nat) : Int) - (pt1 : Int) < (hin1 : Int) ∧
       0 ≤ ((ox1 + kx : Nat) : Int) - (pl1 : Int) ∧ ((ox1 + kx : Nat) : Int) - (pl1 : Int) < (win1 : Int)) ↔
      (0 ≤ ((oy2 + ky : Nat) : Int) - (pt2 : Int) ∧ ((oy2 + ky : Nat) : Int) - (pt2 : Int) < (hin2 : Int) ∧
       0 ≤ ((ox2 + kx : Nat) : Int) - (pl2 : Int) ∧ ((ox2 + kx : Nat) : Int) - (pl2 : Int) < (win2 : Int)))
    (hRead : ∀ ci < cin, ∀ ky < kh, ∀ kx < kw,
      (h1 : 0 ≤ ((oy1 + ky : Nat) : Int) - (pt1 : Int) ∧ ((oy1 + ky : Nat) : Int) - (pt1 : Int) < (hin1 : Int) ∧
            0 ≤ ((ox1 + kx : Nat) : Int) - (pl1 : Int) ∧ ((ox1 + kx : Nat) : Int) - (pl1 : Int) < (win1 : Int)) →
      (h2 : 0 ≤ ((oy2 + ky : Nat) : Int) - (pt2 : Int) ∧ ((oy2 + ky : Nat) : Int) - (pt2 : Int) < (hin2 : Int) ∧
            0 ≤ ((ox2 + kx : Nat) : Int) - (pl2 : Int) ∧ ((ox2 + kx : Nat) : Int) - (pl2 : Int) < (win2 : Int)) →
      macProdQuant (read1 ci (((oy1 + ky : Nat) : Int) - (pt1 : Int)).toNat (((ox1 + kx : Nat) : Int) - (pl1 : Int)).toNat)
        (quantDecodeDiff wKind hasZP (code1 oc ci (ky * kw + kx)) (zp1 oc)) =
      macProdQuant (read2 ci (((oy2 + ky : Nat) : Int) - (pt2 : Int)).toNat (((ox2 + kx : Nat) : Int) - (pl2 : Int)).toNat)
        (quantDecodeDiff wKind hasZP (code2 oc ci (ky * kw + kx)) (zp2 oc))) :
    evalNeConvQuantIntPixel hin1 win1 cin kh kw pt1 pl1 wKind hasZP biasInKernel
      scalePexp biasShift relu read1 code1 zp1 sc1 bias1 oc oy1 ox1 =
    evalNeConvQuantIntPixel hin2 win2 cin kh kw pt2 pl2 wKind hasZP biasInKernel
      scalePexp biasShift relu read2 code2 zp2 sc2 bias2 oc oy2 ox2 := by
  unfold evalNeConvQuantIntPixel
  dsimp only
  have hAcc0 : (if biasInKernel = true then biasToQ15Quant (bias1 oc) biasShift
                else { val := 0, posInf := false, negInf := false }) =
               (if biasInKernel = true then biasToQ15Quant (bias2 oc) biasShift
                else { val := 0, posInf := false, negInf := false }) := by
    cases biasInKernel with
    | false => rfl
    | true => simp [hBias rfl]
  have hAccEq :
      (List.range cin).foldl (fun accCi ci =>
        (convPhaseTapSlots kh kw 1 1).foldl (fun accTp tpOpt =>
          match tpOpt with
          | none => accTp
          | some tp =>
            if 0 ≤ ((oy1 + tp / kw : Nat) : Int) - (pt1 : Int) ∧
                ((oy1 + tp / kw : Nat) : Int) - (pt1 : Int) < (hin1 : Int) ∧
                0 ≤ ((ox1 + tp % kw : Nat) : Int) - (pl1 : Int) ∧
                ((ox1 + tp % kw : Nat) : Int) - (pl1 : Int) < (win1 : Int) then
              macAdd accTp (macProdQuant
                (read1 ci (((oy1 + tp / kw : Nat) : Int) - (pt1 : Int)).toNat
                  (((ox1 + tp % kw : Nat) : Int) - (pl1 : Int)).toNat)
                (quantDecodeDiff wKind hasZP (code1 oc ci tp) (zp1 oc)))
            else accTp) accCi)
        (if biasInKernel = true then biasToQ15Quant (bias1 oc) biasShift
         else { val := 0, posInf := false, negInf := false }) =
      (List.range cin).foldl (fun accCi ci =>
        (convPhaseTapSlots kh kw 1 1).foldl (fun accTp tpOpt =>
          match tpOpt with
          | none => accTp
          | some tp =>
            if 0 ≤ ((oy2 + tp / kw : Nat) : Int) - (pt2 : Int) ∧
                ((oy2 + tp / kw : Nat) : Int) - (pt2 : Int) < (hin2 : Int) ∧
                0 ≤ ((ox2 + tp % kw : Nat) : Int) - (pl2 : Int) ∧
                ((ox2 + tp % kw : Nat) : Int) - (pl2 : Int) < (win2 : Int) then
              macAdd accTp (macProdQuant
                (read2 ci (((oy2 + tp / kw : Nat) : Int) - (pt2 : Int)).toNat
                  (((ox2 + tp % kw : Nat) : Int) - (pl2 : Int)).toNat)
                (quantDecodeDiff wKind hasZP (code2 oc ci tp) (zp2 oc)))
            else accTp) accCi)
        (if biasInKernel = true then biasToQ15Quant (bias2 oc) biasShift
         else { val := 0, posInf := false, negInf := false }) := by
    rw [hAcc0]
    apply list_foldl_congr_quant
    intro accCi ci hciMem
    have hci : ci < cin := List.mem_range.mp hciMem
    rw [← Array.foldl_toList, ← Array.foldl_toList]
    apply list_foldl_congr_quant
    intro accTp tpOpt htpMem
    cases tpOpt with
    | none => rfl
    | some tp =>
      have ⟨hky, hkx, _⟩ := convPhaseTapSlots_mem_lt htpMem
      have hTpEq : (tp / kw) * kw + tp % kw = tp := by
        rw [Nat.mul_comm, Nat.div_add_mod]
      dsimp only
      by_cases h1 : 0 ≤ ((oy1 + tp / kw : Nat) : Int) - (pt1 : Int) ∧
          ((oy1 + tp / kw : Nat) : Int) - (pt1 : Int) < (hin1 : Int) ∧
          0 ≤ ((ox1 + tp % kw : Nat) : Int) - (pl1 : Int) ∧
          ((ox1 + tp % kw : Nat) : Int) - (pl1 : Int) < (win1 : Int)
      · have h2 := (hInBounds (tp / kw) hky (tp % kw) hkx).mp h1
        simp only [h1, h2, and_self, ↓reduceIte]
        have hP := hRead ci hci (tp / kw) hky (tp % kw) hkx h1 h2
        rw [hTpEq] at hP
        rw [hP]
      · have h2 : ¬(0 ≤ ((oy2 + tp / kw : Nat) : Int) - (pt2 : Int) ∧
            ((oy2 + tp / kw : Nat) : Int) - (pt2 : Int) < (hin2 : Int) ∧
            0 ≤ ((ox2 + tp % kw : Nat) : Int) - (pl2 : Int) ∧
            ((ox2 + tp % kw : Nat) : Int) - (pl2 : Int) < (win2 : Int)) :=
          fun hc => h1 ((hInBounds (tp / kw) hky (tp % kw) hkx).mpr hc)
        simp only [h1, h2, ↓reduceIte]
  cases relu
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg extToF16
      (congr (congrArg extMul (congrArg q15QuantToExtF16 hAccEq)) (congrArg (fun s => scaleToExt s scalePexp) hSc))
  · simp only [↓reduceIte]
    exact congrArg neRelu (congrArg extToF16
      (congr (congrArg extMul (congrArg q15QuantToExtF16 hAccEq)) (congrArg (fun s => scaleToExt s scalePexp) hSc)))

private theorem array_extract_getD {α : Type} (a : Array α) (start stop i : Nat) (d : α)
    (hStop : stop ≤ a.size) (hi : i < stop - start) :
    (a.extract start stop).getD i d = a.getD (start + i) d := by
  have h1 : i < (a.extract start stop).size := by rw [Array.size_extract]; omega
  have h2 : start + i < a.size := by omega
  simp only [Array.getD, h1, h2, ↓reduceDIte]
  exact Array.getElem_extract (by omega)

theorem foldQuantBiasesExact_slice
    {storedScales biasWords : Array UInt16} {scalePexp bShift : Nat}
    {forcedShift? : Option Nat} {folded : Array UInt16}
    {cOff dc : Nat}
    (hFold : Vane.Quant.foldQuantBiasesExact storedScales scalePexp biasWords forcedShift? =
      .ok (bShift, folded))
    (hDcPos : 0 < dc)
    (hBound : cOff + dc ≤ biasWords.size) :
    let scSlice := if storedScales.size > 1 then storedScales.extract cOff (cOff + dc) else storedScales
    Vane.Quant.foldQuantBiasesExact scSlice scalePexp (biasWords.extract cOff (cOff + dc)) (some bShift) =
      .ok (bShift, folded.extract cOff (cOff + dc)) := by
  intro scSlice
  unfold Vane.Quant.foldQuantBiasesExact at hFold ⊢
  dsimp only at hFold ⊢
  have hSzOk : (storedScales.size != 1 && storedScales.size != biasWords.size) = false := by
    cases hb : (storedScales.size != 1 && storedScales.size != biasWords.size) with
    | false => rfl
    | true => simp [hb] at hFold
  simp only [hSzOk, Bool.false_eq_true, ↓reduceIte] at hFold
  have hPexpOk : ¬(scalePexp > maxQuantScalePexp) := by
    intro hc; simp [hc] at hFold
  simp only [hPexpOk, ↓reduceIte] at hFold ⊢
  have hScFin : storedScales.all (fun s => f16IsFinite s && s != 0 && (s &&& 0x8000) == 0) = true := by
    cases hb : storedScales.all (fun s => f16IsFinite s && s != 0 && (s &&& 0x8000) == 0) with
    | true => rfl
    | false => simp [hb] at hFold
  have hBFin : biasWords.all f16IsFinite = true := by
    cases hb : biasWords.all f16IsFinite with
    | true => rfl
    | false => simp [hScFin, hb] at hFold
  simp only [hScFin, hBFin, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hFold
  have hScSzCases : storedScales.size = 1 ∨ storedScales.size = biasWords.size := by
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hSzOk
    exact hSzOk
  have hBSliceSz : (biasWords.extract cOff (cOff + dc)).size = dc := by
    rw [Array.size_extract]; omega
  have hScSliceSz : scSlice.size = 1 ∨ scSlice.size = dc := by
    dsimp only [scSlice]
    rcases hScSzCases with h1 | hEq
    · simp only [h1, show ¬(1 > 1) by omega, ↓reduceIte]; exact Or.inl trivial
    · by_cases hgt : storedScales.size > 1
      · simp only [hgt, ↓reduceIte, Array.size_extract]; right; omega
      · simp only [hgt, ↓reduceIte]; left; omega
  have hSzOk' : (scSlice.size != 1 && scSlice.size != (biasWords.extract cOff (cOff + dc)).size) = false := by
    rw [hBSliceSz]
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]
    exact hScSliceSz
  have hScFin' : scSlice.all (fun s => f16IsFinite s && s != 0 && (s &&& 0x8000) == 0) = true := by
    rw [Array.all_eq_true] at hScFin ⊢
    intro i hi
    dsimp only [scSlice] at hi ⊢
    by_cases hgt : storedScales.size > 1
    · simp only [hgt, ↓reduceIte] at hi ⊢
      rw [Array.getElem_extract]
      exact hScFin (cOff + i) (by rw [Array.size_extract] at hi; omega)
    · simp only [hgt, ↓reduceIte] at hi ⊢
      exact hScFin i hi
  have hBFin' : (biasWords.extract cOff (cOff + dc)).all f16IsFinite = true := by
    rw [Array.all_eq_true] at hBFin ⊢
    intro i hi
    rw [Array.getElem_extract]
    exact hBFin (cOff + i) (by rw [hBSliceSz] at hi; omega)
  have hFoldSplit :
      bShift ≤ maxQuantBiasShift ∧
      (Array.ofFn (n := biasWords.size) fun o =>
        let s := if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD o.val 0x3c00
        Vane.Quant.divExactToF16Rne biasWords[o] s scalePexp bShift).all Option.isSome = true ∧
      (Array.ofFn (n := biasWords.size) fun o =>
        let s := if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD o.val 0x3c00
        Vane.Quant.divExactToF16Rne biasWords[o] s scalePexp bShift).map (·.getD 0x0000) = folded := by
    cases forcedShift? with
    | some fs =>
      by_cases hgt : fs > maxQuantBiasShift
      · simp [hgt] at hFold
      · simp only [hgt, ↓reduceIte] at hFold
        by_cases hAll :
            (Array.ofFn (n := biasWords.size) fun o =>
              let s := if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD o.val 0x3c00
              Vane.Quant.divExactToF16Rne biasWords[o] s scalePexp fs).all Option.isSome = true
        · simp only [hAll, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hFold
          rcases hFold with ⟨rfl, rfl⟩
          exact ⟨by omega, hAll, rfl⟩
        · simp only [hAll] at hFold
          cases hFold
    | none =>
      dsimp only at hFold
      by_cases hAll :
          (Array.ofFn (n := biasWords.size) fun o =>
            let s := if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD o.val 0x3c00
            Vane.Quant.divExactToF16Rne biasWords[o] s scalePexp
              (Vane.Quant.computeBiasShiftExact storedScales scalePexp biasWords)).all Option.isSome = true
      · simp only [hAll, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hFold
        rcases hFold with ⟨rfl, rfl⟩
        have hLe : Vane.Quant.computeBiasShiftExact storedScales scalePexp biasWords ≤ maxQuantBiasShift := by
          unfold Vane.Quant.computeBiasShiftExact
          split
          · exact Nat.zero_le _
          · have hAux : ∀ cur, cur ≤ maxQuantBiasShift →
                Vane.Quant.computeBiasShiftExactAux storedScales scalePexp biasWords cur ≤ maxQuantBiasShift := by
              intro cur
              fun_induction Vane.Quant.computeBiasShiftExactAux storedScales scalePexp biasWords cur with
              | case1 _ _ => intro _; exact Nat.le_refl _
              | case2 _ _ _ => intro hle; exact hle
              | case3 _ hng _ ih => intro _; exact ih (by omega)
            exact hAux 0 (Nat.zero_le _)
        exact ⟨hLe, hAll, rfl⟩
      · simp only [hAll] at hFold
        cases hFold
  rcases hFoldSplit with ⟨hBShiftLe, hOptsAll, hFoldedEq⟩
  have hScaleAtEq : ∀ (i : Nat) (hi : i < dc),
      (if scSlice.size == 1 then scSlice.getD 0 0x3c00 else scSlice.getD i 0x3c00) =
      (if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD (cOff + i) 0x3c00) := by
    intro i hi
    rcases hScSzCases with h1 | hEq
    · have hScEq : scSlice = storedScales := by
        dsimp only [scSlice]; simp [h1]
      rw [hScEq, h1]; rfl
    · by_cases hgt : storedScales.size > 1
      · have hScEx : scSlice = storedScales.extract cOff (cOff + dc) := by
          dsimp only [scSlice]; simp [hgt]
        have hScExSz : scSlice.size = dc := by rw [hScEx, Array.size_extract]; omega
        have hNot1 : (storedScales.size == 1) = false := beq_false_of_ne (by omega)
        simp only [hNot1, Bool.false_eq_true, ↓reduceIte]
        by_cases hdc1 : dc = 1
        · subst hdc1
          have hi0 : i = 0 := by omega
          subst hi0
          rw [hScExSz]
          simp only [beq_self_eq_true, ↓reduceIte, hScEx]
          simpa using array_extract_getD storedScales cOff (cOff + 1) 0 0x3c00 (by omega) (by omega)
        · have hNot1' : (scSlice.size == 1) = false := beq_false_of_ne (by omega)
          rw [hNot1']
          simp only [Bool.false_eq_true, ↓reduceIte, hScEx]
          exact array_extract_getD storedScales cOff (cOff + dc) i 0x3c00 (by omega) (by omega)
      · have hSc1 : storedScales.size = 1 := by omega
        have hScEq : scSlice = storedScales := by dsimp only [scSlice]; simp [hSc1]
        rw [hScEq, hSc1]; rfl
  have hNotGt : ¬(bShift > maxQuantBiasShift) := by omega
  simp only [hSzOk', hScFin', hBFin', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNotGt]
  have hOptsAll' :
      (Array.ofFn (n := (biasWords.extract cOff (cOff + dc)).size) fun o =>
        let s := if scSlice.size == 1 then scSlice.getD 0 0x3c00 else scSlice.getD o.val 0x3c00
        Vane.Quant.divExactToF16Rne (biasWords.extract cOff (cOff + dc))[o] s scalePexp bShift).all Option.isSome = true := by
    rw [Array.all_eq_true] at hOptsAll ⊢
    intro i hi
    simp only [Array.size_ofFn] at hi
    rw [Array.getElem_ofFn]
    dsimp only
    simp only [Fin.getElem_fin, Array.getElem_extract]
    rw [hScaleAtEq i (by omega)]
    have hFull := hOptsAll (cOff + i) (by simp only [Array.size_ofFn]; omega)
    simpa only [Array.getElem_ofFn, Fin.getElem_fin] using hFull
  simp only [hOptsAll', ↓reduceIte]
  congr 2
  rw [← hFoldedEq]
  apply Array.ext
  · simp [Array.size_extract, Nat.min_eq_left hBound]
  · intro i hi1 hi2
    simp only [Array.size_map, Array.size_ofFn] at hi1
    rw [Array.getElem_map, Array.getElem_ofFn, Array.getElem_extract, Array.getElem_map, Array.getElem_ofFn]
    dsimp only
    simp only [Fin.getElem_fin, Array.getElem_extract]
    rw [hScaleAtEq i (by omega)]

private theorem expectedLutConfig_preScale {actOp : NeActOpDesc} {tbl : LutTable}
    {preSc : UInt16} {sh? : Option UInt16}
    (h : expectedLutConfig? actOp = some (tbl, preSc, sh?)) :
    preSc = actOp.preScale := by
  cases actOp <;>
    simp only [expectedLutConfig?, expectedPwlLut?, Option.map_none, Option.map_some,
      Option.some.injEq, Prod.mk.injEq, NeActOpDesc.preScale] at h ⊢
  all_goals first | exact h.2.1.symm | cases h

theorem neNorm_evalNeConvQuantTensor
    {inDims outDims : TensorDims} {kh kw pt pl : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {t : Tensor UInt16 inDims} {outT : Tensor UInt16 outDims}
    (hActV : act.Valid)
    (h : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act t = some outT) :
    TensorNormed outDims outT := by
  intro ch r col
  unfold evalNeConvQuantTensor at h
  cases qWeights with
  | pal wWidth pal codes =>
    simp only [Option.some.injEq] at h
    rw [← h]
    exact neNorm_convActDesc hActV (neNorm_q15ToFp16 _)
  | int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? =>
    cases bias? with
    | none =>
      simp only [Option.some.injEq] at h
      rw [← h]
      exact neNorm_convActDesc hActV (neNorm_evalNeConvQuantIntPixel ..)
    | some b =>
      dsimp only at h
      cases hf : Vane.Quant.foldQuantBiasesExact storedScales scalePexp b forcedBiasShift? with
      | error _ => simp [hf] at h
      | ok p =>
        simp only [hf, Option.some.injEq] at h
        rw [← h]
        exact neNorm_convActDesc hActV (neNorm_evalNeConvQuantIntPixel ..)

theorem validateDagNeConvQuant_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks taskId : Nat} {ws : Array DecodedWrite}
    {inDims outDims : TensorDims} {kh kw pt pl : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {srcReg dst : MemRegion} {stages : List L2Range}
    {st : ProgState} {t : Tensor UInt16 inDims}
    {outT : Tensor UInt16 outDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hActV : act.Valid)
    (hEvalQ : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act t = some outT)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg inDims t)
    (hVal : validateDagNeConvQuant hwx info out0 totalTasks taskId ws inDims outDims kh kw pt pl
      qWeights bias? act srcReg = .ok (dst, stages)) :
    RegionValid dst outDims ∧
    ∃ st', Machine.stepNeConv hwx info totalTasks taskId ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst outDims outT ∧
      OutputsPreservedOutside out0 dst outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  unfold validateDagNeConvQuant at hVal
  obtain ⟨_, hKnown, hVal0⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨⟨cin, hin, win, cout, hout, wout⟩, hDims, hVal1⟩ := except_bind_ok_dag hVal0; dsimp only at hVal1
  obtain ⟨_, hDimsEq, hVal2⟩ := except_bind_ok_dag hVal1
  have hDimsEq := guardOk_ok_dag hDimsEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  obtain ⟨⟨dkh, dkw, dsy, dsx, dpt, dpl, dhx, dvy⟩, hCfg, hVal3⟩ := except_bind_ok_dag hVal2; dsimp only at hVal3
  obtain ⟨_, hCfgEq, hVal4⟩ := except_bind_ok_dag hVal3
  have hCfgEq := guardOk_ok_dag hCfgEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hCfgEq
  rcases hCfgEq with ⟨⟨⟨⟨⟨⟨⟨hKhEq, hKwEq⟩, hSyEq⟩, hSxEq⟩, hPtEq⟩, hPlEq⟩, hHxEq⟩, hVyEq⟩
  subst dkh dkw dsy dsx dpt dpl dhx dvy
  obtain ⟨th, hTh, hVal5⟩ := except_bind_ok_dag hVal4
  obtain ⟨_, hSrc2, hVal6⟩ := except_bind_ok_dag hVal5
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨neComW, hNeComReg, hVal7⟩ := except_bind_ok_dag hVal6
  obtain ⟨kindV, hKindDec, hVal8⟩ := except_bind_ok_dag hVal7
  obtain ⟨wideV, hWideDec, hVal9⟩ := except_bind_ok_dag hVal8
  obtain ⟨_, hNcOk, hVal10⟩ := except_bind_ok_dag hVal9
  have hNcOk := guardOk_ok_dag hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
  rcases hNcOk with ⟨rfl, rfl⟩
  obtain ⟨fU32, hFDec, hVal11⟩ := except_bind_ok_dag hVal10
  obtain ⟨neTileW, hNeTileReg, hVal12⟩ := except_bind_ok_dag hVal11
  obtain ⟨ocgU32, hOcgDec, hVal13⟩ := except_bind_ok_dag hVal12
  obtain ⟨fatU32, hFatDec, hVal14⟩ := except_bind_ok_dag hVal13
  obtain ⟨wuU32, hWuDec, hVal15⟩ := except_bind_ok_dag hVal14
  obtain ⟨_, hDwCheck, hVal16⟩ := except_bind_ok_dag hVal15
  have hNoDw : ws.find? (·.byteAddr == regDwGroups) = none := by
    unfold checkDagNeConvDw at hDwCheck
    simp only [Bool.false_eq_true, ↓reduceIte] at hDwCheck
    exact requireNone_ok_dag hDwCheck
  obtain ⟨kern, hKern, hVal17⟩ := except_bind_ok_dag hVal16
  obtain ⟨_, hActSup, hVal17b⟩ := except_bind_ok_dag hVal17
  have hActSup := guardOk_ok_dag hActSup
  obtain ⟨_, hActOk, hVal18⟩ := except_bind_ok_dag hVal17b
  have hPostEq : ∀ u : UInt16, neConvPostOp kern.relu kern.lut? kern.neScale u = act.eval u := by
    intro u
    unfold checkDagNeConvAct at hActOk
    cases act with
    | none =>
      have h := guardOk_ok_dag hActOk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp [neConvPostOp, ConvActDesc.eval, h.1.1, h.1.2]
    | relu =>
      have h := guardOk_ok_dag hActOk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp [neConvPostOp, ConvActDesc.eval, h.1.1, h.1.2]
    | lut actOp =>
      obtain ⟨⟨expTbl, expPreScale, expShift?⟩, hExpCfg, hLutCheck⟩ := except_bind_ok_dag hActOk
      have hExpCfg := requireSome_ok_dag hExpCfg
      have h := guardOk_ok_dag hLutCheck
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp only [neConvPostOp, ConvActDesc.eval, h.1.2, h.2]
      exact lutTable_eval_eq_opPostConv hActV.1 hExpCfg u
  have hPostEqInt : qWeights.isPalette = false →
      ∀ u : UInt16, neConvPostOp kern.relu kern.lut? fp16OneBits.toUInt16 u = act.eval u := by
    intro hNotPal u
    rw [hNotPal] at hActSup
    unfold checkDagNeConvAct at hActOk
    cases act with
    | none =>
      have h := guardOk_ok_dag hActOk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp [neConvPostOp, ConvActDesc.eval, h.1.1, h.1.2]
    | relu =>
      have h := guardOk_ok_dag hActOk
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      simp [neConvPostOp, ConvActDesc.eval, h.1.1, h.1.2]
    | lut actOp =>
      obtain ⟨⟨expTbl, expPreScale, expShift?⟩, hExpCfg, hLutCheck⟩ := except_bind_ok_dag hActOk
      have hExpCfg := requireSome_ok_dag hExpCfg
      have h := guardOk_ok_dag hLutCheck
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      unfold ConvActDesc.quantSupported at hActSup
      simp only [Bool.and_eq_true, Bool.false_or, beq_iff_eq] at hActSup
      have hPre1 : expPreScale = fp16OneBits.toUInt16 :=
        (expectedLutConfig_preScale hExpCfg).trans hActSup.2
      simp only [neConvPostOp, ConvActDesc.eval, h.1.2, ← hPre1]
      exact lutTable_eval_eq_opPostConv hActV.1 hExpCfg u
  obtain ⟨_, hQuantOk, hVal19⟩ := except_bind_ok_dag hVal18
  obtain ⟨src, hDecSrc, hVal20⟩ := except_bind_ok_dag hVal19
  obtain ⟨_, hSrcEq, hVal21⟩ := except_bind_ok_dag hVal20; have hSrcEq := guardOk_ok_dag hSrcEq
  obtain ⟨dst', hDecDst, hVal22⟩ := except_bind_ok_dag hVal21
  obtain ⟨_, hOutMatch, hVal23⟩ := except_bind_ok_dag hVal22; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hSrcDstDisj, hVal24⟩ := except_bind_ok_dag hVal23
  obtain ⟨srcStage?, hDecSrcSt, hVal25⟩ := except_bind_ok_dag hVal24
  obtain ⟨dstStage?, hDecDstSt, hVal26⟩ := except_bind_ok_dag hVal25
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hVal26
  cases hPure
  have ⟨hDstStr, hNotIn⟩ := decodeResMemPort_props_dag hDecDst
  have hDstV : RegionValid dst outDims := ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, hDstStr⟩
  rcases hSrcM with ⟨srcBuf, hReadSrc0, hSrcElem0⟩
  have hReadSrc : st.readBuf src.target = .ok srcBuf := by
    rw [(memRegionEquiv_elim hSrcEq).1]; exact hReadSrc0
  have hSrcElem : ∀ (ch : Nat) (hch : ch < inDims.c) (y : Nat) (hy : y < inDims.h) (x : Nat) (hx : x < inDims.w),
      srcBuf.getD (src.port.offset ch y x / 2) none = some (t ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩) := by
    intro ch hch y hy x hx
    rw [memRegionEquiv_offset (d := inDims) hSrcEq hch hy]
    exact hSrcElem0 ⟨ch, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩
  have hAllRead : Machine.allCoords inDims.c inDims.h inDims.w
      (fun ch y x => (srcBuf.getD (src.port.offset ch y x / 2) none).isSome) = true :=
    allCoords_true_dag _ _ _ _ fun ch hch y hy x hx => by
      rw [hSrcElem ch hch y hy x hx]; rfl
  let readBufIn (ch y x : Nat) : UInt16 := (srcBuf.getD (src.port.offset ch y x / 2) none).getD 0x0000
  let readIn (ch y x : Nat) : UInt16 :=
    if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
      t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
    else 0x0000
  have hReadEq : ∀ ci < inDims.c, ∀ y < inDims.h, ∀ x < inDims.w, readBufIn ci y x = readIn ci y x := by
    intro ci hci y hy x hx
    dsimp only [readBufIn, readIn]
    rw [hSrcElem ci hci y hy x hx]
    simp [hci, hy, hx]
  let stages' := srcStage?.toList ++ dstStage?.toList
  have hDstStageDisj : dst.target = .l2 →
      ∀ r ∈ stages',
        r.disjoint { lo := dst.port.base, hi := dst.port.base + dst.port.extent outDims.c outDims.h outDims.w } = true := by
    intro hL2 r hr
    have hDstNone := decodeNeConvResStage_none_of_l2 hDecDstSt hL2
    subst hDstNone
    simp only [stages', Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hSplit : neConvL2Accesses src inDims.c inDims.h inDims.w dst outDims.c outDims.h outDims.w (some r) none =
          ((l2AccessOfRegion src inDims.c inDims.h inDims.w false).toList ++ [L2Access.mk r true]) ++
          (l2AccessOfRegion dst outDims.c outDims.h outDims.w true).toList := by
        simp [neConvL2Accesses, List.append_assoc]
      rw [hss, hSplit] at hL2Ok
      have hDstMem : L2Access.mk (L2Range.mk dst.port.base (dst.port.base + dst.port.extent outDims.c outDims.h outDims.w)) true ∈
          (l2AccessOfRegion dst outDims.c outDims.h outDims.w true).toList := by
        simp [l2AccessOfRegion, hL2]
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        hDstMem (Or.inl rfl)
  -- Dispatch on `(qWeights, kern.quant?)`
  unfold checkNeConvQuantKernel at hQuantOk
  cases hQW : qWeights with
  | pal wWidth pal codes =>
    cases hKQ : kern.quant? with
    | none => simp [hQW, hKQ] at hQuantOk
    | some qk =>
      cases qk with
      | int _ _ _ _ _ _ _ _ => simp [hQW, hKQ] at hQuantOk
      | pal dkWidth dkPal dkCodes =>
        simp only [hQW, hKQ] at hQuantOk
        obtain ⟨_, _, hQ1⟩ := except_bind_ok_dag hQuantOk
        obtain ⟨_, hPalW, hQ2⟩ := except_bind_ok_dag hQ1
        have hPalW := beq_iff_eq.mp (guardOk_ok_dag hPalW)
        have hPalB := beq_iff_eq.mp (guardOk_ok_dag hQ2)
        unfold evalNeConvQuantTensor at hEvalQ
        simp only [hQW, Option.some.injEq] at hEvalQ
        have hPixelEq : ∀ (oc : Fin outDims.c) (oy : Fin outDims.h) (ox : Fin outDims.w),
            some (neConvPostOp kern.relu kern.lut? kern.neScale
              (evalNeConvPixel inDims.h inDims.w inDims.c kh kw 1 1 pt pl false
                readBufIn
                (fun o ci tp => kern.weights.getD ((o * inDims.c + ci) * (kh * kw) + tp) 0x0000)
                (fun o => kern.bias.getD o 0x0000)
                oc.val oy.val ox.val)) =
            some (outT oc oy ox) := by
          intro oc oy ox
          rw [← hEvalQ]
          congr 1
          rw [hPostEq]
          apply congrArg act.eval
          apply evalNeConvPixel_congr
          · rw [hPalB]
            cases bias? with
            | none =>
              rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
              split <;> rfl
            | some b => rfl
          · intro ci hci tp htp x
            rw [hPalW]
            unfold expectedPalWeights
            have hIdxLt : (oc.val * inDims.c + ci) * (kh * kw) + tp < outDims.c * inDims.c * (kh * kw) := by
              have h1 : oc.val * inDims.c + ci < outDims.c * inDims.c := by
                have h2 : (oc.val + 1) * inDims.c ≤ outDims.c * inDims.c := Nat.mul_le_mul_right _ oc.isLt
                rw [Nat.add_mul, Nat.one_mul] at h2; omega
              have h3 : (oc.val * inDims.c + ci + 1) * (kh * kw) ≤ outDims.c * inDims.c * (kh * kw) :=
                Nat.mul_le_mul_right _ h1
              rw [Nat.add_mul, Nat.one_mul] at h3; omega
            simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some]
          · intro _ _; exact Iff.rfl
          · intro _ _; exact Iff.rfl
          · intro ci hci y hy x hx; exact hReadEq ci hci y hy x hx
        obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch outT
          (fun oc oy ox =>
            some (neConvPostOp kern.relu kern.lut? kern.neScale
              (evalNeConvPixel inDims.h inDims.w inDims.c kh kw 1 1 pt pl false
                readBufIn
                (fun o ci tp => kern.weights.getD ((o * inDims.c + ci) * (kh * kw) + tp) 0x0000)
                (fun o => kern.bias.getD o 0x0000)
                oc oy ox)))
          hPixelEq
        refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
          regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
        · unfold Machine.stepNeConv
          cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
          | none =>
            simp only [hKnown, hDims, hCfg, Nat.mul_one, hTh, hNeComReg, hKindDec, hWideDec, hFDec, hNeTileReg,
              hOcgDec, hFatDec, hWuDec, hNoDw, hKern, hKQ, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
              hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages', readBufIn]
          | some s2 =>
            have hv := hSrc2Val s2 hs2
            simp only [hKnown, hDims, hCfg, Nat.mul_one, hTh, hv, hNeComReg, hKindDec, hWideDec, hFDec, hNeTileReg,
              hOcgDec, hFatDec, hWuDec, hNoDw, hKern, hKQ, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
              hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages', readBufIn]
        · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
          exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj
  | int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? =>
    cases hKQ : kern.quant? with
    | none => simp [hQW, hKQ] at hQuantOk
    | some qk =>
      cases qk with
      | pal _ _ _ => simp [hQW, hKQ] at hQuantOk
      | int dkKind dkHasZP dkBiasInKernel dkCodes dkScales dkPexp dkZps dkBiasShift =>
        simp only [hQW, hKQ] at hQuantOk
        obtain ⟨_, hMeta, hQ1⟩ := except_bind_ok_dag hQuantOk
        have hMeta := guardOk_ok_dag hMeta
        simp only [Bool.and_eq_true, beq_iff_eq] at hMeta
        rcases hMeta with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        obtain ⟨_, hScEq, hQ2⟩ := except_bind_ok_dag hQ1
        have hScEq := beq_iff_eq.mp (guardOk_ok_dag hScEq)
        obtain ⟨_, hZpEq, hQ3⟩ := except_bind_ok_dag hQ2
        have hZpEq := beq_iff_eq.mp (guardOk_ok_dag hZpEq)
        have hScAt : ∀ (oc : Fin outDims.c),
            dkScales.getD oc.val 0x3c00 =
              (if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc.val 0x3c00) := by
          intro oc
          rw [hScEq]
          by_cases h1 : storedScales.size == 1
          · simp only [h1, ↓reduceIte, Array.getD_eq_getD_getElem?, Array.getElem?_replicate, oc.isLt, Option.getD_some]
          · simp [h1]
        have hZpAt : ∀ (oc : Fin outDims.c),
            dkZps.getD oc.val 0 = match (generalizing := false) zeroPoints? with | none => 0 | some zps => zps.getD oc.val 0 := by
          intro oc
          rw [hZpEq]
          cases zeroPoints? with
          | none =>
            simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, oc.isLt, ↓reduceIte, Option.getD_some]
          | some zps => rfl
        have hPixelEq : ∀ (oc : Fin outDims.c) (oy : Fin outDims.h) (ox : Fin outDims.w),
            some (neConvPostOp kern.relu kern.lut? fp16OneBits.toUInt16
              (evalNeConvQuantIntPixel inDims.h inDims.w inDims.c kh kw pt pl dkKind zeroPoints?.isSome bias?.isSome
                dkPexp dkBiasShift false readBufIn
                (fun o ci tp => dkCodes.getD ((o * inDims.c + ci) * (kh * kw) + tp) 0)
                (fun o => dkZps.getD o 0)
                (fun o => dkScales.getD o 0x3c00)
                (fun o => kern.bias.getD o 0x0000)
                oc.val oy.val ox.val)) =
            some (outT oc oy ox) := by
          intro oc oy ox
          have hPostInt := hPostEqInt (by simp [hQW, QuantConvWeights.isPalette])
          unfold evalNeConvQuantTensor at hEvalQ
          simp only [hQW] at hEvalQ
          cases bias? with
          | none =>
            have hBSh0 : dkBiasShift = 0 := beq_iff_eq.mp (guardOk_ok_dag hQ3)
            cases hEvalQ
            congr 1
            rw [hPostInt, hBSh0]
            apply congrArg act.eval
            apply evalNeConvQuantIntPixel_congr
            · intro hc; cases hc
            · exact hScAt oc
            · intro _ _ _ _; exact Iff.rfl
            · intro ci hci ky hky kx hkx h1 _
              have hyLt : (((oy.val + ky : Nat) : Int) - (pt : Int)).toNat < inDims.h := by omega
              have hxLt : (((ox.val + kx : Nat) : Int) - (pl : Int)).toNat < inDims.w := by omega
              rw [hReadEq ci hci _ hyLt _ hxLt, hZpAt oc]; rfl
          | some b =>
            obtain ⟨⟨expBShift, expFolded⟩, hFold, hBMatch⟩ := except_bind_ok_dag hQ3
            have hBMatch := guardOk_ok_dag hBMatch
            simp only [Bool.and_eq_true, beq_iff_eq] at hBMatch
            rcases hBMatch with ⟨hBShEq, hBiasEq⟩
            dsimp only at hEvalQ
            rw [hFold] at hEvalQ
            cases hEvalQ
            congr 1
            rw [hPostInt, hBShEq]
            apply congrArg act.eval
            apply evalNeConvQuantIntPixel_congr
            · intro _; rw [hBiasEq]
            · exact hScAt oc
            · intro _ _ _ _; exact Iff.rfl
            · intro ci hci ky hky kx hkx h1 _
              have hyLt : (((oy.val + ky : Nat) : Int) - (pt : Int)).toNat < inDims.h := by omega
              have hxLt : (((ox.val + kx : Nat) : Int) - (pl : Int)).toNat < inDims.w := by omega
              rw [hReadEq ci hci _ hyLt _ hxLt, hZpAt oc]; rfl
        obtain ⟨st', hWb, hOuts', hDstM, hOutPres, hFrame⟩ := writeBuf_step hOuts hDstV hNotIn hOutMatch outT
          (fun oc oy ox =>
            some (neConvPostOp kern.relu kern.lut? fp16OneBits.toUInt16
              (evalNeConvQuantIntPixel inDims.h inDims.w inDims.c kh kw pt pl dkKind zeroPoints?.isSome bias?.isSome
                dkPexp dkBiasShift false readBufIn
                (fun o ci tp => dkCodes.getD ((o * inDims.c + ci) * (kh * kw) + tp) 0)
                (fun o => dkZps.getD o 0)
                (fun o => dkScales.getD o 0x3c00)
                (fun o => kern.bias.getD o 0x0000)
                oc oy ox)))
          hPixelEq
        refine ⟨hDstV, { st' with l2 := poisonRanges st'.l2 stages' }, ?_, hOuts',
          regionMatches_poisonL2 hDstV hDstM hDstStageDisj, hOutPres, ?_⟩
        · unfold Machine.stepNeConv
          cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
          | none =>
            simp only [hKnown, hDims, hCfg, Nat.mul_one, hTh, hNeComReg, hKindDec, hWideDec, hFDec, hNeTileReg,
              hOcgDec, hFatDec, hWuDec, hNoDw, hKern, hKQ, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
              hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages', readBufIn]
          | some s2 =>
            have hv := hSrc2Val s2 hs2
            simp only [hKnown, hDims, hCfg, Nat.mul_one, hTh, hv, hNeComReg, hKindDec, hWideDec, hFDec, hNeTileReg,
              hOcgDec, hFatDec, hWuDec, hNoDw, hKern, hKQ, hDecSrc, hDecDst, hSrcDstDisj, hDecSrcSt,
              hDecDstSt, hL2Ok, hReadSrc, hAllRead, bne_self_eq_false, Bool.or_self, Bool.not_true,
              Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWb, stages', readBufIn]
        · intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
          exact regionMatches_poisonL2 hLiveV (hFrame liveReg liveD liveT hLiveV hLiveM hDisj) hStDisj

end Vane.Proofs
