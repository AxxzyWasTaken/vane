module

public import Vane.Spec.FrozenStripE2E
import all Vane.Backend.SyncAndEmit
import all Vane.Backend.ValidateDag
import Vane.Proofs.CoreIR
import Vane.Proofs.BackendDag
import Vane.Proofs.BackendNeAct
import Vane.Proofs.BackendWStripDag
import Vane.Proofs.ConcurrentSync.Core
import Vane.Proofs.CoreToHwx
import Vane.Proofs.DonatedConcurrent
import Vane.Proofs.MachineFootprint.Refinement
public import Vane.Backend.ValidateStripDag
public import Vane.Backend.ValidateWStripDag

public section

/-!
# Verified End-to-End Spatial H-Strip Splitting Soundness Proof

Proves:
1. Row-band coverage (`ceilDiv_mul_ge`, `stripOutBand_lt_full`) and multi-channel strip write
   preservation (`writeRegion_preserves_other_strip_rows`) via `MemPort.inWrittenRow`.
2. Exact 1x1 and 3x3 strip-slice convolution equivalence (`strip_neConv_eval_eq`).
3. Single-strip soundness (`validateStripSteps_sound`) and outer strip induction
   (`validateStripLoop_sound` → `validateStripDagHwx_sound`).
4. Top-level theorems:
   - `backend_strip_dag_sound : Vane.Spec.S_c2_strip_dag`
   - `s_c2_strip_dag_unfolded`
   - `e2e_core_to_hwx_strip_concurrent_sound : Vane.Spec.S_e2e_core_to_hwx_strip_concurrent`
   - `s_e2e_core_to_hwx_strip_concurrent_unfolded`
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
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Backend.Cascade
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

-- ============================================================================
-- 1. Row-Band Geometry, Strip Coverage & Multi-Channel Frame Preservation
-- ============================================================================

private theorem guard_bind {c : Bool} {msg : String} {β : Type} {f : Unit → Except String β} {b : β}
    (h : (guardOk c msg >>= f) = .ok b) : c = true ∧ f () = .ok b := by
  obtain ⟨⟨⟩, hc, hf⟩ := except_bind_ok_dag h; exact ⟨guardOk_ok_dag hc, hf⟩

private theorem reqSome_bind {α β : Type} {o : Option α} {msg : String} {f : α → Except String β} {b : β}
    (h : (requireSome o msg >>= f) = .ok b) : ∃ a, o = some a ∧ f a = .ok b := by
  obtain ⟨a, ha, hf⟩ := except_bind_ok_dag h; exact ⟨a, requireSome_ok_dag ha, hf⟩

private theorem reqNone_bind {α β : Type} {o : Option α} {msg : α → String} {f : Unit → Except String β} {b : β}
    (h : (requireNone o msg >>= f) = .ok b) : o = none ∧ f () = .ok b := by
  obtain ⟨⟨⟩, hn, hf⟩ := except_bind_ok_dag h; exact ⟨requireNone_ok_dag hn, hf⟩

private theorem tensorDims_eq_of_with_h {d1 d2 : TensorDims} {h' : Nat}
    (h1 : { d1 with h := h' } = { d2 with h := h' }) (hh : d1.h = d2.h) : d1 = d2 := by
  cases d1; cases d2; simp only [TensorDims.mk.injEq] at h1 ⊢; exact ⟨h1.1, hh, h1.2.2⟩

theorem ceilDiv_mul_ge {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have hne : (b == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hdm := Nat.div_add_mod (a + b - 1) b
  have hmod : (a + b - 1) % b < b := Nat.mod_lt _ hb
  rw [Nat.mul_comm b] at hdm
  omega

theorem stripOutBand_lt_full {hFull hOut s : Nat} (hb : 0 < hOut)
    (hs : s < ceilDiv hFull hOut) : s * hOut < hFull := by
  unfold ceilDiv at hs
  have hne : (hOut == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte] at hs
  have h1 : s + 1 ≤ (hFull + hOut - 1) / hOut := hs
  have h2 : (s + 1) * hOut ≤ (hFull + hOut - 1) / hOut * hOut := Nat.mul_le_mul_right hOut h1
  have h3 := Nat.div_add_mod (hFull + hOut - 1) hOut
  rw [Nat.mul_comm hOut] at h3
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

private theorem surfOffset_even (d : TensorDims) (ch r col : Nat) :
    surfOffset d ch r col % 2 = 0 := by
  have hr64 : surfRow d % 64 = 0 := alignUp64_dvd _
  have hp64 : surfPlane d % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
  have hr2 : surfRow d % 2 = 0 := by omega
  have hp2 : surfPlane d % 2 = 0 := by omega
  unfold surfOffset
  have h1 : (ch * surfPlane d) % 2 = 0 := by rw [Nat.mul_mod, hp2]; simp
  have h2 : (r * surfRow d) % 2 = 0 := by rw [Nat.mul_mod, hr2]; simp
  omega

private theorem surfOffset_sub_mod_ge (d : TensorDims) {y0 y1 ch r col : Nat}
    (hy01 : y0 < y1) (hy1 : y1 ≤ d.h) (hr : r < d.h) (hcol : col < d.w)
    (hOther : r < y0 ∨ y1 ≤ r) (hge : y0 * surfRow d ≤ surfOffset d ch r col) :
    (y1 - y0) * surfRow d ≤ (surfOffset d ch r col - y0 * surfRow d) % surfPlane d := by
  have hrowGe : 2 * d.w ≤ surfRow d := alignUp64_ge _
  have hcolLt : 2 * col < surfRow d := by omega
  have hPlane : surfPlane d = d.h * surfRow d := rfl
  have hOff : surfOffset d ch r col = ch * (d.h * surfRow d) + r * surfRow d + 2 * col := rfl
  rw [hOff] at hge; rw [hPlane, hOff]
  rcases hOther with hrLt | hrGe
  · have hchPos : 0 < ch := Nat.pos_of_ne_zero fun hc0 => by
      rw [hc0, Nat.zero_mul, Nat.zero_add] at hge
      have h1 : r * surfRow d + 2 * col < (r + 1) * surfRow d := by rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (r + 1) * surfRow d ≤ y0 * surfRow d := Nat.mul_le_mul_right _ hrLt
      omega
    have hchMul : ch * (d.h * surfRow d) = (ch - 1) * (d.h * surfRow d) + d.h * surfRow d := by
      have h1 := Nat.add_mul (ch - 1) 1 (d.h * surfRow d)
      rw [Nat.one_mul, Nat.sub_add_cancel hchPos] at h1; exact h1
    have hRowMul : d.h * surfRow d + r * surfRow d - y0 * surfRow d = (d.h + r - y0) * surfRow d := by
      rw [← Nat.add_mul, ← Nat.sub_mul]
    have hy0Le : y0 * surfRow d ≤ d.h * surfRow d := Nat.mul_le_mul_right _ (by omega)
    have hDiff : ch * (d.h * surfRow d) + r * surfRow d + 2 * col - y0 * surfRow d =
        (ch - 1) * (d.h * surfRow d) + ((d.h + r - y0) * surfRow d + 2 * col) := by
      rw [hchMul]
      have hAdd : (ch - 1) * (d.h * surfRow d) + d.h * surfRow d + r * surfRow d + 2 * col - y0 * surfRow d =
          (ch - 1) * (d.h * surfRow d) + (d.h * surfRow d + r * surfRow d - y0 * surfRow d) + 2 * col := by omega
      rw [hAdd, hRowMul]; omega
    have hRemLt : (d.h + r - y0) * surfRow d + 2 * col < d.h * surfRow d :=
      calc (d.h + r - y0) * surfRow d + 2 * col
          < (d.h + r - y0 + 1) * surfRow d := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ d.h * surfRow d := Nat.mul_le_mul_right _ (by omega)
    rw [hDiff, (div_mod_linear (a := ch - 1) hRemLt).2]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_add_right _ _)
  · have hy0Le : y0 * surfRow d ≤ r * surfRow d := Nat.mul_le_mul_right _ (by omega)
    have hDiff : ch * (d.h * surfRow d) + r * surfRow d + 2 * col - y0 * surfRow d =
        ch * (d.h * surfRow d) + ((r - y0) * surfRow d + 2 * col) := by
      have hAdd : ch * (d.h * surfRow d) + r * surfRow d + 2 * col - y0 * surfRow d =
          ch * (d.h * surfRow d) + (r * surfRow d - y0 * surfRow d) + 2 * col := by omega
      rw [hAdd, ← Nat.sub_mul]; omega
    have hRemLt : (r - y0) * surfRow d + 2 * col < d.h * surfRow d :=
      calc (r - y0) * surfRow d + 2 * col
          < (r - y0 + 1) * surfRow d := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ d.h * surfRow d := Nat.mul_le_mul_right _ (by omega)
    rw [hDiff, (div_mod_linear (a := ch) hRemLt).2]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (Nat.le_add_right _ _)

private theorem outputStripSurfRegion_other_row_outside
    (out0 : ValidatedSurface) (d : TensorDims)
    {y0 y1 ch r col : Nat}
    (hy01 : y0 < y1) (hy1 : y1 ≤ d.h)
    (hr : r < d.h) (hcol : col < d.w)
    (hOther : r < y0 ∨ y1 ≤ r) :
    let p := (outputStripSurfRegion out0 d y0).port
    let b := surfOffset d ch r col
    p.coordOf d.c (y1 - y0) d.w b = none ∧
    p.inWrittenRow d.c (y1 - y0) d.w (p.extent d.c (y1 - y0) d.w) b = false := by
  intro p b
  by_cases hltBase : b < p.base
  · exact ⟨by unfold MemPort.coordOf; simp [hltBase],
           by unfold MemPort.inWrittenRow; simp [p, outputStripSurfRegion, show b < y0 * surfRow d from hltBase]⟩
  · have hrowGe : 2 * d.w ≤ surfRow d := alignUp64_ge _
    have hRowPos : 0 < surfRow d := by omega
    have hge : y0 * surfRow d ≤ surfOffset d ch r col := by
      have : p.base ≤ b := by omega
      exact this
    have hRemGe := surfOffset_sub_mod_ge d hy01 hy1 hr hcol hOther hge
    have hNotLt : ¬((b - y0 * surfRow d) % surfPlane d / surfRow d < y1 - y0) := by
      have hDivGe : y1 - y0 ≤ (b - y0 * surfRow d) % surfPlane d / surfRow d :=
        (Nat.le_div_iff_mul_le hRowPos).mpr hRemGe
      omega
    refine ⟨?_, ?_⟩
    · unfold MemPort.coordOf
      simp only [p, outputStripSurfRegion, show ¬(b < y0 * surfRow d) from hltBase, ↓reduceIte,
        hNotLt, false_and, and_false]
    · dsimp only [MemPort.inWrittenRow, p, outputStripSurfRegion]
      split
      · rfl
      · simp [decide_eq_false hNotLt]

/-- Writing a horizontal strip `[y0, y1)` through `outputStripSurfRegion` preserves every element
    at all other rows `r < y0 ∨ y1 ≤ r` across ALL channels `0 .. d.c - 1`. -/
theorem writeRegion_preserves_other_strip_rows
    (buf : Surface UInt16) (out0 : ValidatedSurface) (d : TensorDims)
    {y0 y1 : Nat} (hy01 : y0 < y1) (hy1 : y1 ≤ d.h)
    (val : Nat → Nat → Nat → Option UInt16)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w)
    (hOther : r.val < y0 ∨ y1 ≤ r.val) :
    let p := (outputStripSurfRegion out0 d y0).port
    (writeRegion buf p d.c (y1 - y0) d.w (p.extent d.c (y1 - y0) d.w) val).getD
      (surfOffset d ch.val r.val col.val / 2) none =
    buf.getD (surfOffset d ch.val r.val col.val / 2) none := by
  have ⟨hCoord, hRow⟩ :=
    outputStripSurfRegion_other_row_outside out0 d (ch := ch.val) hy01 hy1 r.isLt col.isLt hOther
  exact read_writeRegion_outside_cell buf (surfOffset_even d ch.val r.val col.val) hCoord hRow val

/-- Slice rows `[lo, hi)` out of a global fp16 tensor `t : Tensor UInt16 fullD`. -/
def sliceTensor (fullD : TensorDims) (t : Tensor UInt16 fullD) (lo hi : Nat)
    (hHi : hi ≤ fullD.h) : Tensor UInt16 { fullD with h := hi - lo } :=
  fun ch oy col => t ch ⟨lo + oy.val, by have := oy.isLt; dsimp only at this; omega⟩ col

private theorem surfaceOf_getD_stripInputPort (s : ValidatedSurface) (fullD : TensorDims)
    (t : Tensor UInt16 fullD) {inLo inHi : Nat} (hHi : inHi ≤ fullD.h)
    (ch : Fin fullD.c) (oy : Fin (inHi - inLo)) (col : Fin fullD.w) :
    (surfaceOf fullD t).getD
      ((inputStripSurfRegion s fullD inLo).port.offset ch.val oy.val col.val / 2) none =
    some (sliceTensor fullD t inLo inHi hHi ch oy col) := by
  have hOffEq : (inputStripSurfRegion s fullD inLo).port.offset ch.val oy.val col.val =
      ({ layout := .chw, base := 0, chanStride := surfPlane fullD, rowStride := surfRow fullD } : MemPort).offset
        ch.val (inLo + oy.val) col.val := by
    simp only [inputStripSurfRegion, MemPort.offset, Nat.zero_add, Nat.add_mul]
    omega
  rw [hOffEq]
  exact surfaceOf_getD_inputPort fullD t ch ⟨inLo + oy.val, by omega⟩ col

-- ============================================================================
-- 2. Strip-Slice 1x1 & 3x3 `neConv` Exact Equivalence
-- ============================================================================

private theorem array_foldl_congr_sd {α β : Type} {f g : β → α → β}
    {arr : Array α} {init : β}
    (h : ∀ acc, ∀ x ∈ arr.toList, f acc x = g acc x) :
    arr.foldl f init = arr.foldl g init := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact list_foldl_congr h

private theorem strip_halo_row_bridge
    {hFull outLo outHi inLo inHi kh kw pt pl oy ky : Nat}
    (hOutBounds : outLo < outHi ∧ outHi ≤ hFull)
    (hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1))
    (hHalo : (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi)
    (hoy : oy < outHi - outLo) (hky : ky < kh) :
    let stripPt := if kh == 3 then stripPadTop outLo else 0
    ((0 ≤ ((oy + ky : Nat) : Int) - (stripPt : Int) ∧
      ((oy + ky : Nat) : Int) - (stripPt : Int) < ((inHi - inLo : Nat) : Int)) ↔
     (0 ≤ (((outLo + oy) + ky : Nat) : Int) - (pt : Int) ∧
      (((outLo + oy) + ky : Nat) : Int) - (pt : Int) < (hFull : Int))) ∧
    (0 ≤ ((oy + ky : Nat) : Int) - (stripPt : Int) →
      ((oy + ky : Nat) : Int) - (stripPt : Int) < ((inHi - inLo : Nat) : Int) →
      inLo + (((oy + ky : Nat) : Int) - (stripPt : Int)).toNat =
      ((((outLo + oy) + ky : Nat) : Int) - (pt : Int)).toNat) := by
  rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · simp only [show ((1 : Nat) == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      haloInBand, Nat.sub_zero, Nat.add_zero, Prod.mk.injEq] at hHalo ⊢
    rw [Nat.min_eq_right hOutBounds.2] at hHalo
    rcases hHalo with ⟨rfl, rfl⟩; constructor <;> omega
  · simp only [show ((3 : Nat) == 3) = true from rfl, ↓reduceIte, haloInBand, Prod.mk.injEq] at hHalo ⊢
    rcases hHalo with ⟨hInLoEq, hInHiEq⟩
    unfold stripPadTop
    by_cases h0 : outLo = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, show ¬(0 ≥ 1) by omega] at hInLoEq ⊢
      subst hInLoEq; subst hInHiEq; constructor <;> omega
    · simp only [beq_eq_false_iff_ne.mpr h0, Bool.false_eq_true, ↓reduceIte,
        show outLo ≥ 1 by omega] at hInLoEq ⊢
      subst hInLoEq; subst hInHiEq; constructor <;> omega

private theorem sliceTensor_read_eq {inDims : TensorDims} {inLo inHi ch yL yG x : Nat}
    (t : Tensor UInt16 inDims) (hInHiLe : inHi ≤ inDims.h)
    (hyL : yL < inHi - inLo) (hyG : yG < inDims.h) (hx : x < inDims.w)
    (hIdx : inLo + yL = yG) :
    (if hc : ch < inDims.c ∧ yL < inHi - inLo ∧ x < inDims.w then
      sliceTensor inDims t inLo inHi hInHiLe ⟨ch, hc.1⟩ ⟨yL, hc.2.1⟩ ⟨x, hc.2.2⟩
     else 0x0000) =
    (if hc : ch < inDims.c ∧ yG < inDims.h ∧ x < inDims.w then
      t ⟨ch, hc.1⟩ ⟨yG, hc.2.1⟩ ⟨x, hc.2.2⟩
     else 0x0000) := by
  by_cases hch : ch < inDims.c
  · simp only [hch, hyL, hyG, hx, and_self, ↓reduceDIte, sliceTensor]
    congr 1; exact Fin.ext hIdx
  · simp only [hch, false_and, ↓reduceDIte]

/-- Exact fp16 MAC equivalence between a locally-padded H-strip convolution (`1x1` or `3x3`,
    `sy = sx = 1`, `inLo/inHi = haloInBand`, `stripPt = stripPadTop outLo`) and the global
    full-frame convolution at output row `outLo + oy`. -/
theorem strip_neConv_eval_eq
    {inDims : TensorDims} {hFull outLo outHi inLo inHi kh kw pt pl cinW : Nat}
    {isDw : Bool} (t : Tensor UInt16 inDims)
    {weightAt : Nat → Nat → Nat → UInt16} {biasAt : Nat → UInt16}
    (hInH : inDims.h = hFull)
    (hOutBounds : outLo < outHi ∧ outHi ≤ hFull)
    (hInHiLe : inHi ≤ inDims.h)
    (hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1))
    (hHalo : (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi)
    (oc oy ox : Nat) (hoy : oy < outHi - outLo) :
    let stripPt := if kh == 3 then stripPadTop outLo else 0
    let tSlice := sliceTensor inDims t inLo inHi hInHiLe
    let readLocal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inHi - inLo ∧ x < inDims.w then
        tSlice ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let readGlobal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    evalNeConvPixel (inHi - inLo) inDims.w cinW kh kw 1 1 stripPt pl isDw
      readLocal weightAt biasAt oc oy ox =
    evalNeConvPixel inDims.h inDims.w cinW kh kw 1 1 pt pl isDw
      readGlobal weightAt biasAt oc (outLo + oy) ox := by
  intro stripPt tSlice readLocal readGlobal
  unfold evalNeConvPixel; dsimp only; congr 1
  apply list_foldl_congr; intro accCi ci _
  apply array_foldl_congr_sd; intro accTp tpOpt htpMem
  cases tpOpt with
  | none => rfl
  | some tp =>
    have ⟨hky, _, _⟩ := convPhaseTapSlots_mem_lt htpMem
    dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, Nat.mul_one]
    have hRowBridge := hInH ▸ strip_halo_row_bridge hOutBounds hKernel hHalo hoy hky
    congr 1; congr 1
    by_cases h1 : 0 ≤ ((oy + tp / kw : Nat) : Int) - (stripPt : Int) ∧
        ((oy + tp / kw : Nat) : Int) - (stripPt : Int) < ((inHi - inLo : Nat) : Int) ∧
        0 ≤ ((ox + tp % kw : Nat) : Int) - (pl : Int) ∧
        ((ox + tp % kw : Nat) : Int) - (pl : Int) < (inDims.w : Int)
    · have h2y := hRowBridge.1.mp ⟨h1.1, h1.2.1⟩
      have h2 : 0 ≤ (((outLo + oy) + tp / kw : Nat) : Int) - (pt : Int) ∧
          (((outLo + oy) + tp / kw : Nat) : Int) - (pt : Int) < (inDims.h : Int) ∧
          0 ≤ ((ox + tp % kw : Nat) : Int) - (pl : Int) ∧
          ((ox + tp % kw : Nat) : Int) - (pl : Int) < (inDims.w : Int) := ⟨h2y.1, h2y.2, h1.2.2⟩
      simp only [h1, h2]
      exact sliceTensor_read_eq t hInHiLe (by omega) (by omega) (by omega) (hRowBridge.2 h1.1 h1.2.1)
    · have h2 : ¬(0 ≤ (((outLo + oy) + tp / kw : Nat) : Int) - (pt : Int) ∧
          (((outLo + oy) + tp / kw : Nat) : Int) - (pt : Int) < (inDims.h : Int) ∧
          0 ≤ ((ox + tp % kw : Nat) : Int) - (pl : Int) ∧
          ((ox + tp % kw : Nat) : Int) - (pl : Int) < (inDims.w : Int)) := fun h2' =>
        have h1y := hRowBridge.1.mpr ⟨h2'.1, h2'.2.1⟩
        h1 ⟨h1y.1, h1y.2, h2'.2.2⟩
      simp only [h1, h2, ↓reduceIte]

/-- Exact quantized integer MAC equivalence between a locally-padded H-strip convolution (`1x1` or `3x3`,
    `sy = sx = 1`, `inLo/inHi = haloInBand`, `stripPt = stripPadTop outLo`) and the global
    full-frame convolution at output row `outLo + oy`. -/
theorem strip_neConvQuantInt_eval_eq
    {inDims : TensorDims} {hFull outLo outHi inLo inHi kh kw pt pl : Nat}
    {wKind : UInt32} {hasZP biasInKernel : Bool} {scalePexp biasShift : Nat} {relu : Bool}
    (t : Tensor UInt16 inDims)
    {codeAt : Nat → Nat → Nat → UInt8} {zpAt : Nat → UInt8}
    {scAt biasAt : Nat → UInt16}
    (hInH : inDims.h = hFull)
    (hOutBounds : outLo < outHi ∧ outHi ≤ hFull)
    (hInHiLe : inHi ≤ inDims.h)
    (hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1))
    (hHalo : (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi)
    (oc oy ox : Nat) (hoy : oy < outHi - outLo) :
    let stripPt := if kh == 3 then stripPadTop outLo else 0
    let tSlice := sliceTensor inDims t inLo inHi hInHiLe
    let readLocal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inHi - inLo ∧ x < inDims.w then
        tSlice ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let readGlobal (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    evalNeConvQuantIntPixel (inHi - inLo) inDims.w inDims.c kh kw stripPt pl
      wKind hasZP biasInKernel scalePexp biasShift relu readLocal codeAt zpAt scAt biasAt oc oy ox =
    evalNeConvQuantIntPixel inDims.h inDims.w inDims.c kh kw pt pl
      wKind hasZP biasInKernel scalePexp biasShift relu readGlobal codeAt zpAt scAt biasAt oc (outLo + oy) ox := by
  intro stripPt tSlice readLocal readGlobal
  apply evalNeConvQuantIntPixel_congr (fun _ => rfl) rfl
  · intro ky hky _ _
    have hb := (hInH ▸ strip_halo_row_bridge hOutBounds hKernel hHalo hoy hky).1
    exact ⟨fun h1 => let hy := hb.mp ⟨h1.1, h1.2.1⟩; ⟨hy.1, hy.2, h1.2.2⟩,
           fun h2 => let hy := hb.mpr ⟨h2.1, h2.2.1⟩; ⟨hy.1, hy.2, h2.2.2⟩⟩
  · intro ci _ ky hky kx _ h1 h2
    have hIdx := (hInH ▸ strip_halo_row_bridge hOutBounds hKernel hHalo hoy hky).2 h1.1 h1.2.1
    dsimp only [readLocal, readGlobal, tSlice]
    rw [sliceTensor_read_eq t hInHiLe (by omega) (by omega) (by omega) hIdx]

-- ============================================================================
-- 3. Single-Strip Invariant & Step Soundness
-- ============================================================================

/-- Graph inputs in `inMap` hold full-frame `surfaceOf` tensors matching `vEnv`. -/
def StripInputMatch (hFull wFull : Nat) (vEnv : DagEnv) (inMap : StripInputMap)
    (st : ProgState) : Prop :=
  ∀ v surf fullD, (v, surf, fullD) ∈ inMap →
    0 < fullD.c ∧ fullD.h = hFull ∧ fullD.w = wFull ∧
    ∃ t : Tensor UInt16 fullD, lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      st.readBuf (.inputSurf surf.sect.addr surf.span.toNat) = .ok (surfaceOf fullD t)

/-- Output surface 0 already matches the final mathematical tensor `tOut` on all rows `r < rowBound`. -/
def OutputRowsMatch (out0 : ValidatedSurface) (outDims : TensorDims)
    (tOut : Tensor UInt16 outDims) (rowBound : Nat) (st : ProgState) : Prop :=
  ∃ y, st.outputs = #[(out0, y)] ∧
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      r.val < rowBound →
      elem outDims y ch r col = some (tOut ch r col)

/-- Core single-strip translation-validation invariant over `stripLoc`. -/
def StripLiveStateMatch (out0 : ValidatedSurface) (hFull wFull : Nat)
    (vEnv : DagEnv) (inMap : StripInputMap) (stripLoc : StripLiveLocMap)
    (st : ProgState) : Prop :=
  (∃ y, st.outputs = #[(out0, y)]) ∧
  StripInputMatch hFull wFull vEnv inMap st ∧
  ∀ v reg d lo hi, (v, reg, d, lo, hi) ∈ stripLoc →
    lo < hi ∧ hi ≤ hFull ∧
    RegionValid reg d ∧
    ∃ (fullD : TensorDims) (hHi : hi ≤ fullD.h) (t : Tensor UInt16 fullD),
      fullD.h = hFull ∧
      d = { fullD with h := hi - lo } ∧
      lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      RegionMatches st reg { fullD with h := hi - lo } (sliceTensor fullD t lo hi hHi)

private theorem lookupStripInput_mem {inMap : StripInputMap} {v : ValueId}
    {s : ValidatedSurface} {d : TensorDims}
    (h : lookupStripInput inMap v = some (s, d)) : (v, s, d) ∈ inMap := by
  induction inMap with
  | nil => cases h
  | cons hd rest ih =>
    rcases hd with ⟨k, sk, dk⟩; unfold lookupStripInput at h
    split at h
    · rename_i hEq; cases h; rw [beq_iff_eq.mp hEq]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

private theorem lookupStripLoc_mem {loc : StripLiveLocMap} {v : ValueId}
    {reg : MemRegion} {d : TensorDims} {lo hi : Nat}
    (h : lookupStripLoc loc v = some (reg, d, lo, hi)) : (v, reg, d, lo, hi) ∈ loc := by
  induction loc with
  | nil => cases h
  | cons hd rest ih =>
    rcases hd with ⟨k, rk, dk, lok, hik⟩; unfold lookupStripLoc at h
    split at h
    · rename_i hEq; cases h; rw [beq_iff_eq.mp hEq]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

private theorem resolveStripInput_sound
    {out0 : ValidatedSurface} {hFull wFull inLo inHi taskId : Nat}
    {vEnv : DagEnv} {inMap : StripInputMap} {stripLoc : StripLiveLocMap} {st : ProgState}
    {v : ValueId} {fullD : TensorDims} {srcReg : MemRegion}
    (hInv : StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st)
    (hInH : fullD.h = hFull)
    (hHi : inHi ≤ fullD.h)
    (hRes : resolveStripInput inMap stripLoc v { fullD with h := inHi - inLo } inLo inHi taskId = .ok srcReg) :
    ∃ t : Tensor UInt16 fullD,
      lookupDagVal vEnv v = some ⟨fullD, t⟩ ∧
      RegionMatches st srcReg { fullD with h := inHi - inLo } (sliceTensor fullD t inLo inHi hHi) := by
  unfold resolveStripInput at hRes
  cases hIn : lookupStripInput inMap v with
  | some pair =>
    rcases pair with ⟨surf, inFullD⟩; simp only [hIn] at hRes
    obtain ⟨hDimsB, hPure⟩ := guard_bind hRes; cases hPure
    have ⟨_, hInFullH, _, t, htLookup, hRead⟩ := hInv.2.1 v surf inFullD (lookupStripInput_mem hIn)
    have hFullEq : inFullD = fullD :=
      tensorDims_eq_of_with_h (of_decide_eq_true hDimsB) (by omega)
    rcases hFullEq with rfl
    exact ⟨t, htLookup, surfaceOf inFullD t, hRead, fun ch oy col =>
      surfaceOf_getD_stripInputPort surf inFullD t hHi ch oy col⟩
  | none =>
    simp only [hIn] at hRes
    obtain ⟨⟨locReg, d, vLo, vHi⟩, hLoc, hRest⟩ := reqSome_bind hRes; dsimp only at hRest
    obtain ⟨hCond, hPure⟩ := guard_bind hRest; cases hPure
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
    rcases hCond with ⟨⟨rfl, rfl⟩, rfl⟩
    have ⟨_, _, _, fullD', _, t, hFull'H, hDEq2, htLookup, hRegM⟩ :=
      hInv.2.2 v srcReg { fullD with h := vHi - vLo } vLo vHi (lookupStripLoc_mem hLoc)
    have hFullEq : fullD' = fullD := tensorDims_eq_of_with_h hDEq2.symm (by omega)
    rcases hFullEq with rfl
    exact ⟨t, htLookup, hRegM⟩

private theorem strip_bcastValid {d outD : TensorDims} {stripH : Nat}
    (hPos : 0 < stripH) (hb : BcastValid d outD) :
    BcastValid { d with h := stripH } { outD with h := stripH } :=
  ⟨hb.1, hPos, hb.2.2.1, hb.2.2.2.1, Or.inr rfl, hb.2.2.2.2.2⟩

private theorem sliceTensor_bget {d outD : TensorDims} {lo hi : Nat}
    (hFullGt1 : 1 < outD.h) (hdH : d.h = outD.h)
    (hLoHi : lo < hi) (hHi : hi ≤ outD.h)
    (hbFull : BcastValid d outD)
    (hbStrip : BcastValid { d with h := hi - lo } { outD with h := hi - lo })
    (t : Tensor UInt16 d)
    (ch : Fin outD.c) (oy : Fin (hi - lo)) (col : Fin outD.w) :
    (sliceTensor d t lo hi (by omega)).bget hbStrip ch oy col =
      t.bget hbFull ch ⟨lo + oy.val, by omega⟩ col := by
  unfold Tensor.bget sliceTensor; congr 1; apply Fin.ext; dsimp only; unfold Machine.bcastIdx
  have hne : (d.h == 1) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h1; have := beq_iff_eq.mp h1; omega
  · rfl

private theorem stripLiveStateMatch_after_step
    {out0 : ValidatedSurface} {hFull wFull : Nat}
    {vEnv : DagEnv} {inMap : StripInputMap} {stripLoc : StripLiveLocMap} {st st' : ProgState}
    {lastUse : ValueId → Nat} {taskId localIdx outLo outHi : Nat}
    {outId : ValueId} {fullOutD : TensorDims} {dst : MemRegion} {stages : List L2Range}
    {outT : Tensor UInt16 fullOutD}
    (hInv : StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st)
    (hFresh : lookupDagVal vEnv outId = none)
    (hFullH : fullOutD.h = hFull)
    (hLoHi : outLo < outHi) (hHiLe : outHi ≤ hFull)
    (hOuts' : ∃ y', st'.outputs = #[(out0, y')])
    (hInEq : st'.inputs = st.inputs)
    (hDstV : RegionValid dst { fullOutD with h := outHi - outLo })
    (hDstM : RegionMatches st' dst { fullOutD with h := outHi - outLo }
      (sliceTensor fullOutD outT outLo outHi (by omega)))
    (hFrame : ∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
      regionDisjointFromWrite dst { fullOutD with h := outHi - outLo } liveReg liveD = true →
      (liveReg.target = .l2 →
        ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
      RegionMatches st' liveReg liveD liveT)
    (hDisjAll : checkDisjointAll dst { fullOutD with h := outHi - outLo } taskId (stripLocToLiveLoc stripLoc) = .ok ())
    (hStageAll : checkStageDisjointAll stages taskId (stripLocToLiveLoc stripLoc) = .ok ()) :
    StripLiveStateMatch out0 hFull wFull ((outId, ⟨fullOutD, outT⟩) :: vEnv) inMap
      ((outId, dst, { fullOutD with h := outHi - outLo }, outLo, outHi) ::
        (stripLoc.filter fun e => lastUse e.1 > localIdx)) st' := by
  refine ⟨hOuts', ?_, ?_⟩
  · intro v surf inD hm
    have ⟨hc, hh, hw, t, htLookup, hRead⟩ := hInv.2.1 v surf inD hm
    have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFresh] at htLookup; cases htLookup
    refine ⟨hc, hh, hw, t, by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htLookup], ?_⟩
    simpa [ProgState.readBuf, hInEq] using hRead
  · intro v reg d lo hi hm
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq
      exact ⟨hLoHi, hHiLe, hDstV, fullOutD, by omega, outT, hFullH, rfl, by simp [lookupDagVal], hDstM⟩
    · have hmLoc := (List.mem_filter.mp hm').1
      have ⟨hlo, hhi, hRegV, fullD', hHi', t', hFull'H, hDEq, htLookup, hRegM⟩ :=
        hInv.2.2 v reg d lo hi hmLoc
      have hMemLive : (v, reg, d, false) ∈ stripLocToLiveLoc stripLoc :=
        List.mem_map.mpr ⟨(v, reg, d, lo, hi), hmLoc, rfl⟩
      have hDisj := checkDisjointAll_elim hDisjAll v reg d false hMemLive
      have hStDisj := checkStageDisjointAll_elim hStageAll v reg d false hMemLive
      have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFresh] at htLookup; cases htLookup
      refine ⟨hlo, hhi, hRegV, fullD', hHi', t', hFull'H, hDEq,
        by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htLookup], ?_⟩
      subst hDEq
      exact hFrame reg { fullD' with h := hi - lo } (sliceTensor fullD' t' lo hi hHi')
        hRegV hRegM hDisj hStDisj

private theorem outputRowsMatch_after_step
    {out0 : ValidatedSurface} {descOutId : ValueId} {fullOutDims : TensorDims}
    {tOut : Tensor UInt16 fullOutDims} {y0 y1 outLo outHi : Nat}
    {nd : DagAneNode} {dst : MemRegion} {st st' : ProgState}
    (hOutPrev : OutputRowsMatch out0 fullOutDims tOut y0 st)
    (hOuts' : ∃ y', st'.outputs = #[(out0, y')])
    (hOutPres : OutputsPreservedOutside out0 dst { nd.outDims with h := outHi - outLo } st st')
    (hY01 : y0 < y1) (hY1Le : y1 ≤ fullOutDims.h)
    (hOutGate :
      if nd.outId == descOutId then
        outLo = y0 ∧ outHi = y1 ∧
        { nd.outDims with h := outHi - outLo } = { fullOutDims with h := y1 - y0 } ∧
        dst = outputStripSurfRegion out0 fullOutDims y0
      else ∀ a sp, dst.target ≠ .outputSurf a sp) :
    OutputRowsMatch out0 fullOutDims tOut y0 st' := by
  rcases hOutPrev with ⟨y, hy, hMatch⟩
  rcases hOuts' with ⟨y', hy'⟩
  by_cases hIsOut : (nd.outId == descOutId) = true
  · simp only [hIsOut, ↓reduceIte] at hOutGate
    rcases hOutGate with ⟨rfl, rfl, hDimsEq, rfl⟩
    refine ⟨y', hy', fun ch r col hrLt => ?_⟩
    have ⟨hCoord, hRow⟩ :=
      outputStripSurfRegion_other_row_outside out0 fullOutDims (ch := ch.val) hY01 hY1Le r.isLt col.isLt (Or.inl hrLt)
    have hPres := hOutPres.2.2 y y' hy hy' (surfOffset fullOutDims ch.val r.val col.val)
      (surfOffset_even fullOutDims ch.val r.val col.val)
    rw [hDimsEq] at hPres
    unfold elem
    rw [hPres hCoord hRow]
    exact hMatch ch r col hrLt
  · simp only [hIsOut, Bool.false_eq_true, ↓reduceIte] at hOutGate
    have hEq := hOutPres.2.1 hOutGate
    rw [hy] at hEq
    exact ⟨y, hEq, hMatch⟩

private theorem unpack_strip_conv_kernel_halo
    {out0 : ValidatedSurface} {inMap : StripInputMap} {stripLoc : StripLiveLocMap}
    {st : ProgState} {vEnv : DagEnv} {hFull wFull taskId outLo outHi inLo inHi kh kw pt pl : Nat}
    {inId : ValueId} {inDims : TensorDims} {task : DecodedTask} {β : Type}
    {m1 m2 m3 : String} {k : Bool → MemRegion → Except String β} {res : β}
    (hInv : StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st)
    (hInH : inDims.h = hFull) (hInHiLe : inHi ≤ hFull)
    (hBody :
      (do
        guardOk ((kh == 1 && kw == 1 && pt == 0 && pl == 0) ||
                 (kh == 3 && kw == 3 && pt == 1 && pl == 1)) m1
        guardOk (decide ((inLo, inHi) =
          haloInBand hFull (if kh == 3 && kw == 3 && pt == 1 && pl == 1 then 1 else 0) outLo outHi)) m2
        let srcReg ← resolveStripInput inMap stripLoc inId { inDims with h := inHi - inLo } inLo inHi taskId
        guardOk (classifyTask task == TaskKind.neConv) m3
        k (kh == 3 && kw == 3 && pt == 1 && pl == 1) srcReg) = .ok res) :
    ∃ (srcReg : MemRegion) (t : Tensor UInt16 inDims),
      ((kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1)) ∧
      (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi ∧
      classifyTask task = .neConv ∧
      lookupDagVal vEnv inId = some ⟨inDims, t⟩ ∧
      RegionMatches st srcReg { inDims with h := inHi - inLo }
        (sliceTensor inDims t inLo inHi (by omega)) ∧
      k (kh == 3) srcReg = .ok res := by
  obtain ⟨hKOk, hBody⟩ := guard_bind hBody
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hKOk
  have hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1) := by
    rcases hKOk with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · exact Or.inl ⟨h1, h2, h3, h4⟩
    · exact Or.inr ⟨h1, h2, h3, h4⟩
  have hIs3x3 : (kh == 3 && kw == 3 && pt == 1 && pl == 1) = (kh == 3) := by
    rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rfl
  obtain ⟨hHaloB, hBody⟩ := guard_bind hBody
  have hHalo : (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi := by
    simpa [hIs3x3] using of_decide_eq_true hHaloB
  obtain ⟨srcReg, hResIn, hBody⟩ := except_bind_ok_dag hBody
  obtain ⟨hClsB, hk⟩ := guard_bind hBody
  obtain ⟨t, htLookup, hSrcM⟩ := resolveStripInput_sound hInv hInH (by omega) hResIn
  exact ⟨srcReg, t, hKernel, hHalo, taskKind_eq_of_beq hClsB, htLookup, hSrcM, by simpa [hIs3x3] using hk⟩

private theorem validateStripNodeTask_peOp_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {dims : TensorDims} {outLo outHi totalTasks taskId : Nat}
    {task : DecodedTask} {srcReg dst : MemRegion}
    {stages : List L2Range} {st : ProgState} {t : Tensor UInt16 dims}
    {opVal : UInt32} {uop : UnaryOp} {m1 m2 m3 m4 : String}
    (hOp : (opVal = peOpAbsValue ∧ uop = .abs) ∨ (opVal = peOpSquareValue ∧ uop = .square))
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hStripPos : 0 < dims.c ∧ 0 < outHi - outLo ∧ 0 < dims.w)
    (hHiDim : outHi ≤ dims.h)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg { dims with h := outHi - outLo } (sliceTensor dims t outLo outHi hHiDim))
    (hBody :
      (do
        guardOk (classifyTask task == TaskKind.peOp) m1
        let peComW ← Machine.reg task.writes regPeCommon "peCommon"
        let mode ← decodeFieldChecked peCommonLayout peComW "mode"
        guardOk (mode == peCommonOneSrcValue) m2
        let wOp ← requireSome (task.writes.find? (fun w : DecodedWrite => w.byteAddr == regPeOp)) m3
        guardOk (wOp.value == opVal) m4
        validateDagOneSrc info out0 task.writes Machine.knownRegs false
          { dims with h := outHi - outLo } srcReg taskId) = .ok (dst, stages)) :
    ∃ st',
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst { dims with h := outHi - outLo } ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst { dims with h := outHi - outLo }
        (sliceTensor dims (fun ch r col => peF16Unary uop (t ch r col)) outLo outHi hHiDim) ∧
      OutputsPreservedOutside out0 dst { dims with h := outHi - outLo } st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst { dims with h := outHi - outLo } liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  obtain ⟨hClsB, hBody⟩ := guard_bind hBody; have hCls := taskKind_eq_of_beq hClsB
  obtain ⟨_, hPeComReg, hBody⟩ := except_bind_ok_dag hBody
  obtain ⟨_, hModeDec, hBody⟩ := except_bind_ok_dag hBody
  obtain ⟨hModeEq, hBody⟩ := guard_bind hBody; have hModeEq := beq_iff_eq.mp hModeEq
  obtain ⟨_, hOpFind, hBody⟩ := reqSome_bind hBody
  obtain ⟨hOpVal, hOne⟩ := guard_bind hBody; have hOpVal := beq_iff_eq.mp hOpVal
  obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
    validateDagOneSrc_sound hStripPos hOuts hSrcM hOne (peF16Unary uop)
  refine ⟨st', ?_, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
  unfold Machine.stepTask
  rcases hOp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq, hOpFind, hOpVal,
      Bool.not_true, Bool.false_eq_true, bne_self_eq_false, beq_self_eq_true,
      show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
      ↓reduceIte, bind, Except.bind]; exact hStep
  · simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq, hOpFind, hOpVal,
      Bool.not_true, Bool.false_eq_true, bne_self_eq_false, beq_self_eq_true,
      show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
      show (peOpSquareValue == peOpAbsValue) = false from rfl,
      ↓reduceIte, bind, Except.bind]; exact hStep

private theorem validateStripNodeTask_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {inMap : StripInputMap}
    {hFull wFull totalTasks taskId outLo outHi inLo inHi : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {task : DecodedTask} {stripLoc : StripLiveLocMap} {st : ProgState}
    {dst : MemRegion} {stages : List L2Range}
    (hFullGt1 : 1 < hFull)
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hNdV : nd.Valid sEnv)
    (hInv : StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st)
    (hBody : validateStripNodeTask hwx info out0 inMap hFull wFull totalTasks taskId
      nd task outLo outHi inLo inHi stripLoc = .ok (dst, stages)) :
    ∃ (outT : Tensor UInt16 nd.outDims) (st' : ProgState)
      (_ : outLo < outHi) (hHiLe : outHi ≤ hFull) (hOutH : nd.outDims.h = hFull),
      evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv) ∧
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst { nd.outDims with h := outHi - outLo } ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst { nd.outDims with h := outHi - outLo }
        (sliceTensor nd.outDims outT outLo outHi (hOutH.symm ▸ hHiLe)) ∧
      TensorNormed { nd.outDims with h := outHi - outLo }
        (sliceTensor nd.outDims outT outLo outHi (hOutH.symm ▸ hHiLe)) ∧
      OutputsPreservedOutside out0 dst { nd.outDims with h := outHi - outLo } st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst { nd.outDims with h := outHi - outLo } liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  unfold validateStripNodeTask at hBody
  obtain ⟨hOutIv, hBody⟩ := guard_bind hBody
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv; rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩
  obtain ⟨hInIv, hBody⟩ := guard_bind hBody
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hInIv; rcases hInIv with ⟨hInLoHi, hInHiLe⟩
  cases nd with
  | unary inId outId dims op =>
    rcases hNdV with ⟨hc0, hh0, hw0, _, _, hOpV⟩
    obtain ⟨hSpat, hBody⟩ := guard_bind hBody
    simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨hDimH, _⟩, hInLoEq⟩, hInHiEq⟩
    subst inLo; subst inHi
    obtain ⟨srcReg, hResIn, hBody⟩ := except_bind_ok_dag hBody
    have hHiDim : outHi ≤ dims.h := by omega
    obtain ⟨t, htLookup, hSrcM⟩ := resolveStripInput_sound hInv hDimH hHiDim hResIn
    let outT : Tensor UInt16 dims := fun ch r col => evalDagUnaryOp op (t ch r col)
    have hEval : evalDagNode vEnv (.unary inId outId dims op) =
        some ((outId, ⟨dims, outT⟩) :: vEnv) := by simp [evalDagNode, htLookup, outT]
    have hStripPos : 0 < dims.c ∧ 0 < outHi - outLo ∧ 0 < dims.w := ⟨hc0, by omega, hw0⟩
    have hNormOut : TensorNormed { dims with h := outHi - outLo } (sliceTensor dims outT outLo outHi hHiDim) :=
      fun _ _ _ => neNorm_evalDagUnaryOp hOpV _
    cases op with
    | peAbs =>
      obtain ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateStripNodeTask_peOp_sound (Or.inl ⟨rfl, rfl⟩) hNodupB hStripPos hHiDim hInv.1 hSrcM hBody
      exact ⟨outT, st', hOutLoHi, hOutHiLe, hDimH, hEval, hStep, hDstV, hOuts', hDstM, hNormOut, hOutPres, hFrame⟩
    | peSquare =>
      obtain ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateStripNodeTask_peOp_sound (Or.inr ⟨rfl, rfl⟩) hNodupB hStripPos hHiDim hInv.1 hSrcM hBody
      exact ⟨outT, st', hOutLoHi, hOutHiLe, hDimH, hEval, hStep, hDstV, hOuts', hDstM, hNormOut, hOutPres, hFrame⟩
    | peChain inScale bias scale =>
      obtain ⟨hClsB, hBody⟩ := guard_bind hBody; have hCls := taskKind_eq_of_beq hClsB
      obtain ⟨_, hPeComReg, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hModeDec, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨hModeEq, hBody⟩ := guard_bind hBody; have hModeEq := beq_iff_eq.mp hModeEq
      obtain ⟨hNoOp, hBody⟩ := reqNone_bind hBody
      obtain ⟨hAnyC, hBody⟩ := guard_bind hBody
      obtain ⟨_, hInS, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hBias, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨_, hScale, hOne⟩ := except_bind_ok_dag hBody
      have hNotAllNone :
          ((inScale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone &&
           (bias.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone &&
           (scale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone) = false := by
        cases inScale <;> cases bias <;> cases scale <;> simp at hAnyC ⊢
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagOneSrc_sound hStripPos hInv.1 hSrcM hOne
          (peF16Chain
            (inScale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
            (bias.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
            (scale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)))
      refine ⟨outT, st', hOutLoHi, hOutHiLe, hDimH, hEval, ?_, hDstV, hOuts', hDstM, hNormOut, hOutPres, hFrame⟩
      unfold Machine.stepTask
      simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq, hNoOp,
        checkChainReg_sound_dag hInS, checkChainReg_sound_dag hBias, checkChainReg_sound_dag hScale,
        hNotAllNone, Bool.not_true, Bool.false_eq_true, bne_self_eq_false,
        show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
        ↓reduceIte, bind, Except.bind]; exact hStep
    | neAct actOp =>
      have hNeBody := hBody
      dsimp only at hNeBody
      by_cases hView : (actOp == .copy && classifyTask task == .neView) = true
      · simp only [hView, ↓reduceIte] at hNeBody
        simp only [Bool.and_eq_true] at hView
        have hCopy : actOp = .copy := by cases actOp <;> first | rfl | cases hView.1
        have hCls : classifyTask task = .neView := taskKind_eq_of_beq hView.2
        subst hCopy
        obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
          validateDagNeViewCopy_sound hStripPos hInv.1 hSrcM hNeBody
        refine ⟨outT, st', hOutLoHi, hOutHiLe, hDimH, hEval, ?_, hDstV, hOuts', hDstM, hNormOut, hOutPres, hFrame⟩
        unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep
      · simp only [hView, Bool.false_eq_true, ↓reduceIte] at hNeBody
        obtain ⟨hClsB, hNeBody⟩ := guard_bind hNeBody; have hCls := taskKind_eq_of_beq hClsB
        obtain ⟨_, hDwReg, hNeBody⟩ := except_bind_ok_dag hNeBody
        obtain ⟨_, hDwDec, hNeBody⟩ := except_bind_ok_dag hNeBody
        obtain ⟨hPgi, hNeBody⟩ := guard_bind hNeBody; have hPgi := beq_iff_eq.mp hPgi
        obtain ⟨_, hNcReg, hNeBody⟩ := except_bind_ok_dag hNeBody
        obtain ⟨_, hKindDec, hNeBody⟩ := except_bind_ok_dag hNeBody
        obtain ⟨_, hWideDec, hNeBody⟩ := except_bind_ok_dag hNeBody
        obtain ⟨hNcOk, hNeBody⟩ := guard_bind hNeBody; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
        obtain ⟨_, hNtReg, hNeBody⟩ := except_bind_ok_dag hNeBody
        obtain ⟨_, hOcgDec, hNeBody⟩ := except_bind_ok_dag hNeBody
        obtain ⟨hOcg, hNeBody⟩ := guard_bind hNeBody; have hOcg := beq_iff_eq.mp hOcg
        obtain ⟨_, hOpReg, hNeBody⟩ := except_bind_ok_dag hNeBody
        obtain ⟨_, hNoShDec, hNeBody⟩ := except_bind_ok_dag hNeBody
        obtain ⟨_, hReluDec, hNeBody⟩ := except_bind_ok_dag hNeBody
        obtain ⟨_, hLutDec, hNeBody⟩ := except_bind_ok_dag hNeBody
        obtain ⟨_, hScReg, hNeBody⟩ := except_bind_ok_dag hNeBody
        obtain ⟨_, hScDec, hNeBody⟩ := except_bind_ok_dag hNeBody
        cases hExp : expectedLutConfig? actOp with
        | none =>
          simp only [hExp] at hNeBody
          obtain ⟨hBits, hNeBody⟩ := guard_bind hNeBody; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
          rcases hBits with ⟨⟨hNoSh, hLut0⟩, hReluEq⟩
          obtain ⟨hSc, hOne⟩ := guard_bind hNeBody; have hSc := beq_iff_eq.mp hSc
          cases hop : actOp with
          | copy =>
            simp only [hop] at hReluEq
            obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
              validateDagOneSrc_sound hStripPos hInv.1 hSrcM hOne neNorm
            refine ⟨fun ch r col => neNorm (t ch r col), st', hOutLoHi, hOutHiLe, hDimH,
              by simpa [hop, outT, evalDagUnaryOp, NeActOpDesc.eval, DagAneNode.outId, DagAneNode.outDims] using hEval,
              ?_, hDstV, hOuts', hDstM, fun _ _ _ => neNorm_neNorm _, hOutPres, hFrame⟩
            unfold Machine.stepTask
            simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut0, hReluEq, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
              Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((0 : UInt32) == 1) = false from rfl, ↓reduceIte, bind, Except.bind]; exact hStep
          | relu =>
            simp only [hop] at hReluEq
            obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
              validateDagOneSrc_sound hStripPos hInv.1 hSrcM hOne neRelu
            refine ⟨fun ch r col => neRelu (t ch r col), st', hOutLoHi, hOutHiLe, hDimH,
              by simpa [hop, outT, evalDagUnaryOp, NeActOpDesc.eval, DagAneNode.outId, DagAneNode.outDims] using hEval,
              ?_, hDstV, hOuts', hDstM, fun _ _ _ => neNorm_neRelu _, hOutPres, hFrame⟩
            unfold Machine.stepTask
            simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut0, hReluEq, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
              Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
              Bool.and_false, ↓reduceIte, bind, Except.bind]; exact hStep
          | _ => simp [hop, expectedLutConfig?, expectedPwlLut?] at hExp
        | some cfg =>
          rcases cfg with ⟨expTbl, expPreScale, expShift?⟩
          simp only [hExp] at hNeBody
          obtain ⟨hBits, hNeBody⟩ := guard_bind hNeBody; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
          rcases hBits with ⟨hLut1, hRelu0⟩
          obtain ⟨hSc, hNeBody⟩ := guard_bind hNeBody; simp only [Bool.and_eq_true, beq_iff_eq] at hSc
          rcases hSc with ⟨hScEq, hScFin⟩
          obtain ⟨tbl, hLutTbl, hNeBody⟩ := except_bind_ok_dag hNeBody
          obtain ⟨hTblEq, hBodyAfterTbl⟩ := guard_bind hNeBody
          have hTblEq := beq_iff_eq.mp hTblEq; subst hTblEq
          have mkFunEq (sh : Option UInt16) (hSh : expShift? = sh) :
              (fun ch oy col => tbl.eval expPreScale sh (sliceTensor dims t outLo outHi hHiDim ch oy col) false) =
              sliceTensor dims outT outLo outHi hHiDim :=
            funext fun ch => funext fun oy => funext fun col =>
              lutTable_eval_eq_op hOpV (hSh ▸ hExp)
                (t ch ⟨outLo + oy.val, by have := oy.isLt; dsimp only at this; omega⟩ col)
          cases hSh : expShift? with
          | none =>
            simp only [hSh] at hBodyAfterTbl
            obtain ⟨hNoSh, hOne⟩ := guard_bind hBodyAfterTbl; have hNoSh := beq_iff_eq.mp hNoSh
            obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
              validateDagOneSrc_sound hStripPos hInv.1 hSrcM hOne (fun u => tbl.eval expPreScale none u false)
            rw [mkFunEq none hSh] at hDstM
            refine ⟨outT, st', hOutLoHi, hOutHiLe, hDimH, hEval, ?_, hDstV, hOuts', hDstM, hNormOut, hOutPres, hFrame⟩
            unfold Machine.stepTask
            simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut1, hRelu0, hScReg, hScDec, hScEq, hScFin, hLutTbl, bne_self_eq_false,
              beq_self_eq_true, Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
              Bool.false_and, ↓reduceIte, bind, Except.bind]; exact hStep
          | some expShift =>
            simp only [hSh] at hBodyAfterTbl
            obtain ⟨hNoSh, hBodyAfterTbl⟩ := guard_bind hBodyAfterTbl; have hNoSh := beq_iff_eq.mp hNoSh
            obtain ⟨_, hSeReg, hBodyAfterTbl⟩ := except_bind_ok_dag hBodyAfterTbl
            obtain ⟨_, hSeDec, hBodyAfterTbl⟩ := except_bind_ok_dag hBodyAfterTbl
            obtain ⟨hSe1, hBodyAfterTbl⟩ := guard_bind hBodyAfterTbl; have hSe1 := beq_iff_eq.mp hSe1
            obtain ⟨_, hSbReg, hBodyAfterTbl⟩ := except_bind_ok_dag hBodyAfterTbl
            obtain ⟨_, hSbDec, hBodyAfterTbl⟩ := except_bind_ok_dag hBodyAfterTbl
            obtain ⟨hSb, hOne⟩ := guard_bind hBodyAfterTbl; simp only [Bool.and_eq_true, beq_iff_eq] at hSb
            rcases hSb with ⟨hSbEq, hSbFin⟩
            obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
              validateDagOneSrc_sound hStripPos hInv.1 hSrcM hOne (fun u => tbl.eval expPreScale (some expShift) u false)
            rw [mkFunEq (some expShift) hSh] at hDstM
            refine ⟨outT, st', hOutLoHi, hOutHiLe, hDimH, hEval, ?_, hDstV, hOuts', hDstM, hNormOut, hOutPres, hFrame⟩
            unfold Machine.stepTask
            simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut1, hRelu0, hScReg, hScDec, hScEq, hScFin, hLutTbl, hSeReg, hSeDec, hSe1,
              hSbReg, hSbDec, hSbEq, hSbFin, bne_self_eq_false, beq_self_eq_true, Bool.not_true,
              Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
              Bool.false_and, ↓reduceIte, bind, Except.bind]; exact hStep
  | binary xId zId outId xDims zDims outDims binOp rev =>
    rcases hNdV with ⟨hc0, _, hw0, _, _, _, houtEq, hbx, hbz⟩
    obtain ⟨hSpat, hBody⟩ := guard_bind hBody; simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨⟨⟨⟨⟨hxH, _⟩, hzH⟩, _⟩, hoH⟩, _⟩, hInLoEq⟩, hInHiEq⟩
    subst inLo; subst inHi
    obtain ⟨xReg, hResX, hBody⟩ := except_bind_ok_dag hBody
    obtain ⟨zReg, hResZ, hBody⟩ := except_bind_ok_dag hBody
    obtain ⟨hClsB, hBody⟩ := guard_bind hBody; have hCls := taskKind_eq_of_beq hClsB
    obtain ⟨_, hPeComReg, hBody⟩ := except_bind_ok_dag hBody
    obtain ⟨_, hModeDec, hBody⟩ := except_bind_ok_dag hBody
    obtain ⟨hModeEq, hTwo⟩ := guard_bind hBody; have hModeEq := beq_iff_eq.mp hModeEq
    have hxHi : outHi ≤ xDims.h := by omega
    have hzHi : outHi ≤ zDims.h := by omega
    have hoHi : outHi ≤ outDims.h := by omega
    obtain ⟨tx, htxLookup, hxM⟩ := resolveStripInput_sound hInv hxH hxHi hResX
    obtain ⟨tz, htzLookup, hzM⟩ := resolveStripInput_sound hInv hzH hzHi hResZ
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let a := tx.bget hbx ch r col; let b := tz.bget hbz ch r col
      if rev then peF16Binary (peBinOpToMachine binOp) b a else peF16Binary (peBinOpToMachine binOp) a b
    have hEval : evalDagNode vEnv (.binary xId zId outId xDims zDims outDims binOp rev) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [htxLookup, htzLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl, houtEq⟩), dite_eq_left_of_eq_true (eq_true ⟨hbx, hbz⟩)]
    have hStripHPos : 0 < outHi - outLo := by omega
    have hbxS := strip_bcastValid hStripHPos hbx; have hbzS := strip_bcastValid hStripHPos hbz
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagTwoSrc_sound (dx := { xDims with h := outHi - outLo })
        (dz := { zDims with h := outHi - outLo }) (dout := { outDims with h := outHi - outLo })
        ⟨hc0, hStripHPos, hw0⟩ hbxS hbzS hInv.1 hxM hzM hTwo
    have hOutTEq :
        (fun ch oy col =>
          let a := (sliceTensor xDims tx outLo outHi hxHi).bget hbxS ch oy col
          let b := (sliceTensor zDims tz outLo outHi hzHi).bget hbzS ch oy col
          if rev then peF16Binary (peBinOpToMachine binOp) b a
          else peF16Binary (peBinOpToMachine binOp) a b) =
        sliceTensor outDims outT outLo outHi hoHi := by
      funext ch oy col; dsimp only [sliceTensor, outT]
      rw [sliceTensor_bget (by omega) (by omega) hOutLoHi hoHi hbx hbxS tx ch oy col,
          sliceTensor_bget (by omega) (by omega) hOutLoHi hoHi hbz hbzS tz ch oy col]
    dsimp only at hDstM; rw [hOutTEq] at hDstM
    refine ⟨outT, st', hOutLoHi, hOutHiLe, hoH, hEval, ?_, hDstV, hOuts', hDstM,
      fun _ _ _ => by dsimp only [sliceTensor, outT]; split <;> exact neNorm_peF16Binary _ _ _,
      hOutPres, hFrame⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq,
      Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, bind, Except.bind]; exact hStep
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    rcases hNdV with ⟨hc0, _, hw0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hDwC, _, _, _, _, hActV, hEffSome⟩
    obtain ⟨hSpat, hBody1⟩ := guard_bind hBody
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨⟨⟨⟨⟨⟨hInH, _⟩, hOutH⟩, _⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    simp only [Nat.mul_one] at hEffSome
    cases hEff : effectiveConvBias? outDims.c bias? act with
    | none => simp [hEff] at hEffSome
    | some effBias? =>
    obtain ⟨srcReg, t, hKernel, hHalo, hCls, htLookup, hSrcM, hConv⟩ :=
      unpack_strip_conv_kernel_halo
        (k := fun is3 srcReg => validateDagNeConv hwx info out0 totalTasks taskId task.writes
          { inDims with h := inHi - inLo } { outDims with h := outHi - outLo }
          kh kw 1 1 (if is3 then stripPadTop outLo else 0) pl isDw weights bias? act srcReg)
        hInv hInH hInHiLe hBody1
    have hInHiDim : inHi ≤ inDims.h := by omega
    have hOutHiDim : outHi ≤ outDims.h := by omega
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeConv_sound (inDims := { inDims with h := inHi - inLo })
        (outDims := { outDims with h := outHi - outLo }) (hx := 1) (vy := 1) (edgePad := false)
        ⟨hc0, by dsimp only; omega, hw0⟩ (Or.inl rfl) (Or.inl rfl) hDwC hActV
        (by simpa [Nat.mul_one] using hEff) hInv.1 hSrcM hConv
    let cinW := if isDw then 1 else inDims.c
    let readGlobal (c y x : Nat) : UInt16 :=
      if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
    let weightAt (oc ci tp : Nat) : UInt16 := weights.getD ((oc * cinW + ci) * (kh * kw) + tp) 0x0000
    let biasAt (oc : Nat) : UInt16 := match (generalizing := false) effBias? with | none => 0x0000 | some b => b.getD oc 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw 1 1 pt pl isDw readGlobal weightAt biasAt ch.val r.val col.val)
    have hEval : evalDagNode vEnv (.neConv inId outId inDims outDims kh kw 1 1 pt pl isDw weights bias? act 1 1 false) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      simp only [evalDagNode, htLookup, Nat.mul_one, hEff, ↓reduceDIte, Nat.div_one, Nat.mod_one, Nat.add_zero]; rfl
    rcases hDstM with ⟨dstBuf, hReadDst, hDstElem⟩
    have hDstM' : RegionMatches st' dst { outDims with h := outHi - outLo }
        (sliceTensor outDims outT outLo outHi hOutHiDim) :=
      ⟨dstBuf, hReadDst, fun ch oy col => by
        rw [hDstElem ch oy col]; dsimp only [sliceTensor, outT]
        simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero]
        exact congrArg (fun x => some (act.eval x))
          (strip_neConv_eval_eq t hInH ⟨hOutLoHi, hOutHiLe⟩ hInHiDim hKernel hHalo ch.val oy.val col.val oy.isLt)⟩
    refine ⟨outT, st', hOutLoHi, hOutHiLe, hOutH, hEval, ?_, hDstV, hOuts', hDstM',
      fun _ _ _ => neNorm_convActDesc hActV (neNorm_q15ToFp16 _), hOutPres, hFrame⟩
    unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    rcases hNdV with ⟨hc0, _, hw0, _, _, _, _, _, _, _, _, _, hBiasOk, hActV, _⟩
    obtain ⟨hSpat, hBody1⟩ := guard_bind hBody; simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨hInH, _⟩, hOutH⟩, _⟩
    obtain ⟨srcReg, t, hKernel, hHalo, hCls, htLookup, hSrcM, hConv⟩ :=
      unpack_strip_conv_kernel_halo
        (k := fun is3 srcReg => validateDagNeConvQuant hwx info out0 totalTasks taskId task.writes
          { inDims with h := inHi - inLo } { outDims with h := outHi - outLo }
          kh kw (if is3 then stripPadTop outLo else 0) pl qWeights bias? act srcReg)
        hInv hInH hInHiLe hBody1
    have hInHiDim : inHi ≤ inDims.h := by omega
    have hOutHiDim : outHi ≤ outDims.h := by omega
    obtain ⟨outT, hEvalQ⟩ := evalNeConvQuantTensor_isSome (inDims := inDims) (outDims := outDims)
      (kh := kh) (kw := kw) (pt := pt) (pl := pl) (act := act) hBiasOk t
    have hEval : evalDagNode vEnv (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by simp only [evalDagNode, htLookup, hEvalQ, ↓reduceDIte]
    have hStripEval : evalNeConvQuantTensor { inDims with h := inHi - inLo } { outDims with h := outHi - outLo }
        kh kw (if kh == 3 then stripPadTop outLo else 0) pl qWeights bias? act
        (sliceTensor inDims t inLo inHi hInHiDim) =
        some (sliceTensor outDims outT outLo outHi hOutHiDim) := by
      unfold evalNeConvQuantTensor at hEvalQ ⊢
      cases hQW : qWeights with
      | pal wWidth pal codes =>
        simp only [hQW, Option.some.injEq] at hEvalQ ⊢; rw [← hEvalQ]
        funext oc oy ox; dsimp only [sliceTensor]
        exact congrArg act.eval (strip_neConv_eval_eq (isDw := false) (cinW := inDims.c)
          (weightAt := fun o ci tp => pal.getD (codes.getD ((o * inDims.c + ci) * (kh * kw) + tp) 0).toNat 0x0000)
          (biasAt := fun o => match (generalizing := false) bias? with | none => 0x0000 | some b => b.getD o 0x0000)
          t hInH ⟨hOutLoHi, hOutHiLe⟩ hInHiDim hKernel hHalo oc.val oy.val ox.val oy.isLt)
      | int wKind codes storedScales scalePexp zeroPoints? fbs? =>
        simp only [hQW] at hEvalQ ⊢
        cases hbi : bias? with
        | none =>
          simp only [hbi, Option.some.injEq] at hEvalQ ⊢; rw [← hEvalQ]
          funext oc oy ox; dsimp only [sliceTensor]
          exact congrArg act.eval (strip_neConvQuantInt_eval_eq t hInH ⟨hOutLoHi, hOutHiLe⟩ hInHiDim hKernel hHalo
            oc.val oy.val ox.val oy.isLt)
        | some b =>
          simp only [hbi] at hEvalQ ⊢
          cases hf : Vane.Quant.foldQuantBiasesExact storedScales scalePexp b fbs? with
          | error _ => simp [hf] at hEvalQ
          | ok p =>
            simp only [hf, Option.some.injEq] at hEvalQ ⊢; rw [← hEvalQ]
            funext oc oy ox; dsimp only [sliceTensor]
            exact congrArg act.eval (strip_neConvQuantInt_eval_eq t hInH ⟨hOutLoHi, hOutHiLe⟩ hInHiDim hKernel hHalo
              oc.val oy.val ox.val oy.isLt)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeConvQuant_sound (inDims := { inDims with h := inHi - inLo })
        (outDims := { outDims with h := outHi - outLo })
        ⟨hc0, by dsimp only; omega, hw0⟩ hActV hStripEval hInv.1 hSrcM hConv
    refine ⟨outT, st', hOutLoHi, hOutHiLe, hOutH, hEval, ?_, hDstV, hOuts', hDstM,
      neNorm_evalNeConvQuantTensor hActV hStripEval, hOutPres, hFrame⟩
    unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep
  | _ => cases hBody

private theorem validateStripStep_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {descOutId : ValueId} {fullOutDims : TensorDims} {tOut : Tensor UInt16 fullOutDims}
    {inMap : StripInputMap} {lastUse : ValueId → Nat}
    {hFull wFull y0 y1 totalTasks taskId localIdx outLo outHi inLo inHi : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {task : DecodedTask} {stripLoc stripLoc' : StripLiveLocMap} {st : ProgState}
    (hFullGt1 : 1 < hFull)
    (hY01 : y0 < y1) (hY1Le : y1 ≤ fullOutDims.h)
    (hNdV : nd.Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st)
    (hOutPrev : OutputRowsMatch out0 fullOutDims tOut y0 st)
    (hVal : validateStripStep hwx info out0 descOutId fullOutDims inMap lastUse
      hFull wFull y0 y1 totalTasks taskId localIdx nd task outLo outHi inLo inHi stripLoc = .ok stripLoc') :
    ∃ vEnv' st', evalDagNode vEnv nd = some vEnv' ∧
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      (∀ k, (lookupDagVal vEnv' k).isSome = (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome) ∧
      StripLiveStateMatch out0 hFull wFull vEnv' inMap stripLoc' st' ∧
      OutputRowsMatch out0 fullOutDims tOut y0 st' := by
  unfold validateStripStep at hVal
  obtain ⟨hNodupB, hVal⟩ := guard_bind hVal
  obtain ⟨⟨dst, stages⟩, hBody, hTail⟩ := except_bind_ok_dag hVal; dsimp only at hTail
  have hGate :
      (if nd.outId == descOutId then
        outLo = y0 ∧ outHi = y1 ∧
        { nd.outDims with h := outHi - outLo } = { fullOutDims with h := y1 - y0 } ∧
        dst = outputStripSurfRegion out0 fullOutDims y0
      else ∀ a sp, dst.target ≠ .outputSurf a sp) ∧
      (do
        let liveLoc := stripLocToLiveLoc stripLoc
        checkDisjointAll dst { nd.outDims with h := outHi - outLo } taskId liveLoc
        checkStageDisjointAll stages taskId liveLoc
        pure ((nd.outId, dst, { nd.outDims with h := outHi - outLo }, outLo, outHi) ::
          (stripLoc.filter fun e => lastUse e.1 > localIdx))) = .ok stripLoc' := by
    by_cases hIsOut : (nd.outId == descOutId) = true
    · simp only [hIsOut, ↓reduceIte] at hTail ⊢
      obtain ⟨hBand, hTail⟩ := guard_bind hTail; simp only [Bool.and_eq_true, beq_iff_eq] at hBand
      obtain ⟨hDims, hTail⟩ := guard_bind hTail
      obtain ⟨hReg, hTail⟩ := guard_bind hTail
      exact ⟨⟨hBand.1, hBand.2, of_decide_eq_true hDims, of_decide_eq_true hReg⟩, hTail⟩
    · simp only [hIsOut, Bool.false_eq_true, ↓reduceIte] at hTail ⊢
      obtain ⟨hNotOut, hTail⟩ := guard_bind hTail
      exact ⟨(fun a sp hEq => by rw [hEq] at hNotOut; cases hNotOut), hTail⟩
  rcases hGate with ⟨hOutGate, hTail⟩
  obtain ⟨_, hDisjAll, hTail⟩ := except_bind_ok_dag hTail
  obtain ⟨_, hStageAll, hPure⟩ := except_bind_ok_dag hTail; cases hPure
  have hFreshV := lookupDagVal_none_of_shape_none hDom hNdV.fresh
  obtain ⟨outT, st', hOutLoHi, hOutHiLe, hOutH, hEval, hStep, hDstV, hOuts', hDstM, _, hOutPres, hFrame⟩ :=
    validateStripNodeTask_sound hFullGt1 hNodupB hNdV hInv hBody
  have hDom' : ∀ k, (lookupDagVal ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv) k).isSome =
      (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome := fun k => by
    unfold lookupDagVal lookupShape; by_cases hk : nd.outId == k <;> simp [hk, hDom k]
  exact ⟨_, st', hEval, hStep, hDom',
    stripLiveStateMatch_after_step hInv hFreshV hOutH hOutLoHi hOutHiLe hOuts' hOutPres.1
      hDstV hDstM hFrame hDisjAll hStageAll,
    outputRowsMatch_after_step hOutPrev hOuts' hOutPres hY01 hY1Le hOutGate⟩

private theorem validateStripSteps_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {descOutId : ValueId} {fullOutDims : TensorDims} {tOut : Tensor UInt16 fullOutDims}
    {inMap : StripInputMap} {lastUse : ValueId → Nat}
    {hFull wFull y0 y1 totalTasks : Nat}
    (hFullGt1 : 1 < hFull) (hY01 : y0 < y1) (hY1Le : y1 ≤ fullOutDims.h) :
    ∀ {taskId localIdx : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
      {nodes : List DagAneNode} {tasks : List DecodedTask}
      {ivs : List ((Nat × Nat) × (Nat × Nat))}
      {stripLoc stripLocFinal : StripLiveLocMap} {st : ProgState},
      DagNodesValid sEnv nodes sEnvOut →
      (∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) →
      StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st →
      OutputRowsMatch out0 fullOutDims tOut y0 st →
      validateStripSteps hwx info out0 descOutId fullOutDims inMap lastUse
        hFull wFull y0 y1 totalTasks taskId localIdx nodes tasks ivs stripLoc = .ok stripLocFinal →
      ∃ vEnvFinal stFinal, evalDagNodes vEnv nodes = some vEnvFinal ∧
        Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        StripLiveStateMatch out0 hFull wFull vEnvFinal inMap stripLocFinal stFinal ∧
        OutputRowsMatch out0 fullOutDims tOut y0 stFinal
  | _, _, _, _, vEnv, [], [], [], _, _, st, _, _, hInv, hOutPrev, hVal => by
    cases hVal; exact ⟨vEnv, st, rfl, rfl, hInv, hOutPrev⟩
  | taskId, localIdx, _, _, _, nd :: nds, task :: tasks, ((outLo, outHi), (inLo, inHi)) :: ivs,
      _, _, _, ⟨hndV, hrestV⟩, hDom, hInv, hOutPrev, hVal => by
    unfold validateStripSteps at hVal
    obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hVal
    obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hOutPrev'⟩ :=
      validateStripStep_sound hFullGt1 hY01 hY1Le hndV hDom hInv hOutPrev hStepVal
    obtain ⟨vEnvF, stF, hEvRest, hRunRest, hInvF, hOutPrevF⟩ :=
      validateStripSteps_sound hFullGt1 hY01 hY1Le hrestV hDom' hInv' hOutPrev' hRestVal
    exact ⟨vEnvF, stF, by simp [evalDagNodes, hEv1, hEvRest],
      by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind], hInvF, hOutPrevF⟩
  | _, _, _, _, _, [], _ :: _, _, _, _, _, _, _, _, _, hVal
  | _, _, _, _, _, [], [], _ :: _, _, _, _, _, _, _, _, hVal
  | _, _, _, _, _, _ :: _, [], _, _, _, _, _, _, _, _, hVal
  | _, _, _, _, _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, hVal => by cases hVal

-- ============================================================================
-- 4. Outer Strip Induction, `validateStripDagHwx_sound`, and `S_c2_strip_dag`
-- ============================================================================

private theorem initStripInputMap_props (hFull wFull : Nat) :
    ∀ {ss : List ValidatedSurface} {inps : List DagAneInput} {inMap : StripInputMap},
      initStripInputMap hFull wFull ss inps = .ok inMap →
      (∀ (s : ValidatedSurface) (inp : DagAneInput), (s, inp) ∈ ss.zip inps → s.span.toNat = surfSpan inp.dims) ∧
      (∀ v s d, (v, s, d) ∈ inMap →
        (s, { id := v, dims := d : DagAneInput }) ∈ ss.zip inps ∧ d.h = hFull ∧ d.w = wFull)
  | [], [], _, h => by cases h; exact ⟨fun _ _ hm => by simp at hm, fun _ _ _ hm => by simp at hm⟩
  | s :: ss, inp :: inps, _, h => by
    unfold initStripInputMap at h
    obtain ⟨hSpan, h⟩ := guard_bind h; have hSpan := beq_iff_eq.mp hSpan
    obtain ⟨hDims, h⟩ := guard_bind h; simp only [Bool.and_eq_true, beq_iff_eq] at hDims
    obtain ⟨rest, hRest, hPure⟩ := except_bind_ok_dag h; cases hPure
    have ⟨hSpRest, hMapRest⟩ := initStripInputMap_props hFull wFull hRest
    refine ⟨fun s' inp' hm => ?_, fun v s' d hm => ?_⟩
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact hSpan
      · exact hSpRest s' inp' hm'
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact ⟨List.mem_cons_self .., hDims.1, hDims.2⟩
      · obtain ⟨hm', hh', hw'⟩ := hMapRest v s' d hm'
        exact ⟨List.mem_cons_of_mem _ hm', hh', hw'⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

private theorem ofFn_dagEnv_dom_sd {n : Nat} (f : Fin n → DagAneInput)
    (g : (i : Fin n) → Tensor UInt16 (f i).dims) (k : ValueId) :
    (lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) k).isSome =
    (lookupShape (dagInputShapeEnv (List.ofFn f)) k).isSome := by
  induction n with
  | zero => simp [List.ofFn, lookupDagVal, dagInputShapeEnv, lookupShape]
  | succ _ ih =>
    rw [List.ofFn_succ, List.ofFn_succ, dagInputShapeEnv, lookupDagVal, lookupShape]
    by_cases hEq : (f 0).id == k
    · simp [hEq]
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih (fun i => f i.succ) (fun i => g i.succ)

private theorem initDagEnv_dom_sd (desc : DagAneDesc) (xs : desc.Inputs) (k : ValueId) :
    (lookupDagVal (initDagEnv desc xs) k).isSome =
    (lookupShape (dagInputShapeEnv desc.inputs.toList) k).isSome := by
  rw [show desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) from
    List.ext_getElem (by simp) (by simp)]
  exact ofFn_dagEnv_dom_sd (fun i => desc.inputs[i]) xs k

private theorem evalDagNodes_preserves_lookup_sd :
    ∀ {sE sEO : List (ValueId × TensorDims)} {vE vEO : DagEnv} {nds : List DagAneNode},
      DagNodesValid sE nds sEO →
      (∀ k, (lookupDagVal vE k).isSome = (lookupShape sE k).isSome) →
      evalDagNodes vE nds = some vEO →
      ∀ k val, lookupDagVal vE k = some val → lookupDagVal vEO k = some val
  | _, _, _, _, [], _, _, hEv, _, _, hl => by cases hEv; exact hl
  | sE, _, vE, _, nd :: rest, ⟨hnd, hrest⟩, hD, hEv, k, val, hl => by
    unfold evalDagNodes at hEv
    cases h1 : evalDagNode vE nd with
    | none => simp [h1] at hEv
    | some vE' =>
      simp only [h1] at hEv
      have hFreshV := lookupDagVal_none_of_shape_none hD hnd.fresh
      obtain ⟨val', rfl⟩ := evalDagNode_eq_cons h1
      have hD' : ∀ k', (lookupDagVal ((nd.outId, val') :: vE) k').isSome =
          (lookupShape ((nd.outId, nd.outDims) :: sE) k').isSome := fun k' => by
        unfold lookupDagVal lookupShape; by_cases hk : nd.outId == k' <;> simp [hk, hD k']
      have hNe : nd.outId ≠ k := fun hEq => by subst hEq; rw [hFreshV] at hl; cases hl
      exact evalDagNodes_preserves_lookup_sd hrest hD' hEv k val
        (by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, hl])

private theorem filter_singleton_of_size_one_head {α : Type} {a : Array α} {x : α}
    (hSz : a.size = 1) (h0 : a[0]? = some x) : a = #[x] := by
  cases a with
  | mk l =>
    cases l with
    | nil => simp at hSz
    | cons hd tl =>
      cases tl with
      | nil => simp at h0; subst h0; rfl
      | cons _ _ => simp at hSz

private theorem all_inputSurf_size_eq
    {info : HwxInfo} {inputs : Array DagAneInput}
    {xs : (i : Fin inputs.size) → Tensor UInt16 inputs[i].dims}
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = inputs.size)
    (hSpans : ∀ s inp, (s, inp) ∈ (info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList →
      s.span.toNat = surfSpan inp.dims) :
    ((info.surfaces.filter (·.direction == .input)).zip
      (Array.ofFn fun i : Fin inputs.size => surfaceOf inputs[i].dims (xs i))).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true := by
  rw [Array.all_eq_true]; intro idx hidx
  have hidx1 : idx < (info.surfaces.filter (·.direction == .input)).size := by simp at hidx; omega
  have hidx2 : idx < inputs.size := by omega
  have hlenZ : idx < ((info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList).length := by
    rw [List.length_zip, Array.length_toList, Array.length_toList]; omega
  have hMem : ((info.surfaces.filter (·.direction == .input))[idx], inputs[idx]) ∈
      (info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList := by
    have hGet : ((info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList)[idx]'hlenZ =
        ((info.surfaces.filter (·.direction == .input))[idx], inputs[idx]) := by rw [List.getElem_zip]; rfl
    rw [← hGet]; exact List.getElem_mem hlenZ
  simp [surfaceOf, hSpans _ _ hMem]

private theorem strip_init_inputs_match
    {info : HwxInfo} {inputs : Array DagAneInput}
    {xs : (i : Fin inputs.size) → Tensor UInt16 inputs[i].dims}
    {hFull wFull : Nat} {inMap : StripInputMap}
    {outs0 : Array (ValidatedSurface × Machine.Surface UInt16)}
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = inputs.size)
    (hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hInPos : ∀ inp ∈ inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hInMapMem : ∀ v s d, (v, s, d) ∈ inMap →
      (s, { id := v, dims := d : DagAneInput }) ∈
        (info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList ∧
      d.h = hFull ∧ d.w = wFull) :
    StripInputMatch hFull wFull
      (List.ofFn fun i : Fin inputs.size => (inputs[i].id, (⟨inputs[i].dims, xs i⟩ : DagVal))) inMap
      { inputs := (info.surfaces.filter (·.direction == .input)).zip
          (Array.ofFn fun i : Fin inputs.size => surfaceOf inputs[i].dims (xs i))
        outputs := outs0, l2 := #[], scratch := #[] } := by
  let inSurfs := Array.ofFn fun i : Fin inputs.size => surfaceOf inputs[i].dims (xs i)
  have hSurfToList : inSurfs.toList = List.ofFn (fun i : Fin inputs.size => surfaceOf inputs[i].dims (xs i)) := by
    apply List.ext_getElem <;> simp [inSurfs]
  have hInpToList : inputs.toList = List.ofFn (fun i : Fin inputs.size => inputs[i]) := by
    apply List.ext_getElem <;> simp
  have hEnvNd : ((List.ofFn fun i : Fin inputs.size => (inputs[i].id, (⟨inputs[i].dims, xs i⟩ : DagVal))).map Prod.fst).Nodup := by
    have hmap : (List.ofFn fun i : Fin inputs.size => (inputs[i].id, (⟨inputs[i].dims, xs i⟩ : DagVal))).map Prod.fst =
        inputs.toList.map (·.id) := by apply List.ext_getElem <;> simp
    rw [hmap]; exact hIdNd
  intro v s d hm
  obtain ⟨hsMem, hdH, hdW⟩ := hInMapMem v s d hm
  rw [hInpToList] at hsMem
  obtain ⟨i, hd, hid, hSurfMem, hEnvMem⟩ :=
    mem_zip_ofFn_find (info.surfaces.filter (·.direction == .input)).toList
      (fun j : Fin inputs.size => inputs[j]) xs (by rw [Array.length_toList]; exact hInSz) hsMem
  have hPosI := hInPos inputs[i] (Array.getElem_mem_toList i.isLt)
  have hReadBuf : ProgState.readBuf
      { inputs := (info.surfaces.filter (·.direction == .input)).zip inSurfs
        outputs := outs0, l2 := #[], scratch := #[] }
      (.inputSurf s.sect.addr s.span.toNat) = .ok (surfaceOf inputs[i].dims (xs i)) := by
    have hZip : ((info.surfaces.filter (·.direction == .input)).zip inSurfs).toList =
        (info.surfaces.filter (·.direction == .input)).toList.zip inSurfs.toList := by
      apply List.ext_getElem <;> simp
    have hFind : ∀ {α : Type} (a : Array α) (p : α → Bool), a.find? p = a.toList.find? p := fun a _ => by cases a; simp
    dsimp only [ProgState.readBuf]
    rw [hFind, hZip, hSurfToList, find_zip_nodup (f := fun s : ValidatedSurface => s.sect.addr) hInNdList hSurfMem]
  rw [← hd, ← hid]
  exact ⟨hPosI.1, hd ▸ hdH, hd ▸ hdW, xs i, lookupDagVal_of_mem_nodup hEnvNd hEnvMem, hReadBuf⟩

private theorem strip_runProgram_of_runTasksFrom
    {hwx : ByteArray} {info : HwxInfo} {text : ByteArray} {tasks : Array DecodedTask}
    {inputs : Array (Machine.Surface UInt16)} {out0 : ValidatedSurface}
    {y : Machine.Surface UInt16} {stFinal : ProgState}
    (hSlice : readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text)
    (hDecode : decodeTaskStream info.target text = .ok tasks)
    (hTGe : 1 ≤ tasks.size)
    (hInNdB : decide ((info.surfaces.filter (·.direction == .input)).map (·.sect.addr)).toList.Nodup = true)
    (hOutNdB : decide ((info.surfaces.filter (·.direction == .output)).map (·.sect.addr)).toList.Nodup = true)
    (hInSurfSz : inputs.size = (info.surfaces.filter (·.direction == .input)).size)
    (hAllSurfSize : ((info.surfaces.filter (·.direction == .input)).zip inputs).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true)
    (hRunAll : Machine.runTasksFrom hwx info tasks.size 0 tasks.toList
      { inputs := (info.surfaces.filter (·.direction == .input)).zip inputs
        outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
        l2 := #[], scratch := #[] } = .ok stFinal)
    (hyEq : stFinal.outputs = #[(out0, y)]) :
    Machine.runProgram hwx info inputs = .ok #[y] := by
  unfold Machine.runProgram
  simp only [hSlice, hDecode, show ¬(tasks.size < 1) by omega, hInNdB, hOutNdB, hInSurfSz,
    hAllSurfSize, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]
  rw [hRunAll]; simp only [hyEq, Array.map_singleton]

private theorem validateStripLoop_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {desc : DagAneDesc} {radii : Array Nat} {inMap : StripInputMap}
    {lastUse : ValueId → Nat} {hFull wFull hOut sCount totalTasks : Nat}
    {xs : desc.Inputs} {envFinal : List (ValueId × TensorDims)} {vEnvOut : DagEnv}
    {tOut : Tensor UInt16 desc.outDims}
    (hOutH : desc.outDims.h = hFull)
    (hFullGt1 : 1 < hFull) (hOutGe1 : 1 ≤ hOut) (hSCountEq : sCount = ceilDiv hFull hOut)
    (hNodesV : DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal)
    (hEvOut : evalDagNodes (initDagEnv desc xs) desc.nodes.toList = some vEnvOut)
    (hLookupOut : lookupDagVal vEnvOut desc.outId = some ⟨desc.outDims, tOut⟩) :
    ∀ (rem s : Nat) (tasks : List DecodedTask) (st : ProgState),
      rem = sCount - s →
      StripInputMatch hFull wFull (initDagEnv desc xs) inMap st →
      OutputRowsMatch out0 desc.outDims tOut (min hFull (s * hOut)) st →
      validateStripLoop hwx info out0 desc radii inMap lastUse hFull wFull hOut sCount totalTasks
        s tasks = .ok () →
      ∃ stFinal,
        Machine.runTasksFrom hwx info totalTasks (s * desc.nodes.size) tasks st = .ok stFinal ∧
        OutputRowsMatch out0 desc.outDims tOut (min hFull (sCount * hOut)) stFinal
  | 0, s, tasks, st, hRem, _, hOutM, hLoop => by
    have hsGe : sCount ≤ s := by omega
    unfold validateStripLoop at hLoop; simp only [hsGe, ↓reduceIte] at hLoop
    have hEmpty := guardOk_ok_dag hLoop
    have hNil : tasks = [] := by cases tasks with | nil => rfl | cons _ _ => simp at hEmpty
    subst hNil
    have hMinEq : min hFull (s * hOut) = min hFull (sCount * hOut) := by
      have h1 : hFull ≤ sCount * hOut := hSCountEq ▸ ceilDiv_mul_ge hOutGe1
      have h2 : sCount * hOut ≤ s * hOut := Nat.mul_le_mul_right hOut hsGe
      omega
    rw [hMinEq] at hOutM; exact ⟨st, rfl, hOutM⟩
  | rem + 1, s, tasks, st, hRem, hInM, hOutM, hLoop => by
    have hsLt : s < sCount := by omega
    unfold validateStripLoop at hLoop; simp only [show ¬(s ≥ sCount) by omega, ↓reduceIte] at hLoop
    obtain ⟨hTakeLen, hLoop⟩ := guard_bind hLoop; have hTakeLen := beq_iff_eq.mp hTakeLen
    obtain ⟨hBandOk, hLoop⟩ := guard_bind hLoop; simp only [Bool.and_eq_true, decide_eq_true_eq] at hBandOk
    obtain ⟨⟨_, _⟩, _, hLoop⟩ := except_bind_ok_dag hLoop; dsimp only at hLoop
    obtain ⟨_, hLoop⟩ := guard_bind hLoop
    obtain ⟨stripLocFinal, hStripSteps, hLoop⟩ := except_bind_ok_dag hLoop
    obtain ⟨⟨outReg, outDims, outLo, outHi⟩, hOutLoc, hLoop⟩ := reqSome_bind hLoop; dsimp only at hLoop
    obtain ⟨hOutBandEq, hLoop⟩ := guard_bind hLoop; simp only [Bool.and_eq_true, beq_iff_eq] at hOutBandEq
    obtain ⟨hOutDimsG, hLoop⟩ := guard_bind hLoop
    obtain ⟨hOutRegG, hRestLoop⟩ := guard_bind hLoop
    have hy0Eq : (stripOutBand hFull hOut s).1 = s * hOut := rfl
    have hy1Eq : (stripOutBand hFull hOut s).2 = min hFull (s * hOut + hOut) := rfl
    have hy0Lt : s * hOut < hFull := stripOutBand_lt_full hOutGe1 (hSCountEq ▸ hsLt)
    rw [Nat.min_eq_right (by omega : s * hOut ≤ hFull)] at hOutM
    have hInv0 : StripLiveStateMatch out0 hFull wFull (initDagEnv desc xs) inMap [] st :=
      ⟨⟨hOutM.choose, hOutM.choose_spec.1⟩, hInM, fun _ _ _ _ _ hm => by cases hm⟩
    obtain ⟨vEnvS, stAfter, hEvS, hRunStrip, hInvAfter, hOutAfter⟩ :=
      validateStripSteps_sound hFullGt1 hBandOk.1 (by omega)
        hNodesV (initDagEnv_dom_sd desc xs) hInv0 (by simpa [hy0Eq] using hOutM) hStripSteps
    have hvEq : vEnvS = vEnvOut := Option.some.inj (hEvS.symm.trans hEvOut); subst hvEq
    rcases hOutBandEq with ⟨rfl, rfl⟩
    have hOutDimsEq : outDims = { desc.outDims with h := (stripOutBand hFull hOut s).2 - (stripOutBand hFull hOut s).1 } :=
      of_decide_eq_true hOutDimsG
    have hOutRegEq : outReg = outputStripSurfRegion out0 desc.outDims (stripOutBand hFull hOut s).1 :=
      of_decide_eq_true hOutRegG
    subst hOutDimsEq; subst hOutRegEq
    have ⟨_, _, _, fullD', _, t', _, _, ht'Lookup, hRegOutM⟩ :=
      hInvAfter.2.2 desc.outId _ _ _ _ (lookupStripLoc_mem hOutLoc)
    have hSigEq : (⟨fullD', t'⟩ : DagVal) = ⟨desc.outDims, tOut⟩ :=
      Option.some.inj (ht'Lookup.symm.trans hLookupOut)
    have hFullDEq : fullD' = desc.outDims := congrArg Sigma.fst hSigEq; subst hFullDEq
    have ht'Eq : t' = tOut := eq_of_heq (Sigma.mk.inj hSigEq).2; subst t'
    rcases hOutAfter with ⟨yAfter, hyAfter, hRowsPrev⟩
    rcases hRegOutM with ⟨bufOut, hReadOut, hStripElems⟩
    simp only [outputStripSurfRegion, ProgState.readBuf, hyAfter, beq_self_eq_true,
      Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hReadOut; subst hReadOut
    have hOutNext : OutputRowsMatch out0 desc.outDims tOut (min hFull ((s + 1) * hOut)) stAfter := by
      refine ⟨yAfter, hyAfter, fun ch r col hrLt => ?_⟩
      by_cases hlt0 : r.val < s * hOut
      · exact hRowsPrev ch r col (by simpa [hy0Eq] using hlt0)
      · have hNextEq : (s + 1) * hOut = s * hOut + hOut := by rw [Nat.add_mul, Nat.one_mul]
        have hoyLt : r.val - s * hOut < (stripOutBand hFull hOut s).2 - (stripOutBand hFull hOut s).1 := by
          rw [hy0Eq, hy1Eq]; omega
        have hOffEq : (outputStripSurfRegion out0 desc.outDims (stripOutBand hFull hOut s).1).port.offset
            ch.val (r.val - s * hOut) col.val = surfOffset desc.outDims ch.val r.val col.val := by
          simp only [outputStripSurfRegion, MemPort.offset, surfOffset, hy0Eq]
          have : s * hOut * surfRow desc.outDims + (r.val - s * hOut) * surfRow desc.outDims =
              r.val * surfRow desc.outDims := by rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
          omega
        unfold elem; rw [← hOffEq, hStripElems ch ⟨r.val - s * hOut, hoyLt⟩ col]; dsimp only [sliceTensor]
        congr 2; apply Fin.ext; dsimp only; rw [hy0Eq]; omega
    have hInNext : StripInputMatch hFull wFull (initDagEnv desc xs) inMap stAfter := by
      intro v surf inD hm
      have ⟨hc, hh, hw, t, htLookup, _⟩ := hInM v surf inD hm
      have ⟨_, _, _, t2, ht2Lookup, hRead2⟩ := hInvAfter.2.1 v surf inD hm
      have htLookupOut := evalDagNodes_preserves_lookup_sd hNodesV (initDagEnv_dom_sd desc xs) hEvOut v ⟨inD, t⟩ htLookup
      have htEq : t = t2 := eq_of_heq (Sigma.mk.inj (Option.some.inj (htLookupOut.symm.trans ht2Lookup))).2
      subst htEq; exact ⟨hc, hh, hw, t, htLookup, hRead2⟩
    obtain ⟨stFinal, hRunRest, hOutFinal⟩ :=
      validateStripLoop_sound hOutH hFullGt1 hOutGe1 hSCountEq hNodesV hEvOut hLookupOut
        rem (s + 1) (tasks.drop desc.nodes.size) stAfter (by omega) hInNext hOutNext hRestLoop
    refine ⟨stFinal, ?_, hOutFinal⟩
    rw [← List.take_append_drop desc.nodes.size tasks, runTasksFrom_append_dag, hRunStrip]
    simp only [bind, Except.bind, hTakeLen]
    rw [show s * desc.nodes.size + desc.nodes.size = (s + 1) * desc.nodes.size by rw [Nat.add_mul, Nat.one_mul]]
    exact hRunRest

private theorem validateStripDagHwx_sound_desc
    (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (desc : DagAneDesc) (hValid : desc.Valid)
    (hDesc : extractDagAne? aneIn = some desc)
    {strict : Bool}
    (hVal : validateStripDagHwx aneIn aneOut hwx info strict = .ok ())
    (xs : desc.Inputs) :
    ∃ y, Machine.runProgram hwx info (desc.inputSurfaces xs) = .ok #[y] ∧
      ∀ (ch : Fin desc.outDims.c) (r : Fin desc.outDims.h) (col : Fin desc.outDims.w),
        elem desc.outDims y ch r col = some (desc.eval hValid xs ch r col) := by
  unfold validateStripDagHwx at hVal; rw [hDesc] at hVal
  obtain ⟨_, hVal⟩ := guard_bind hVal
  obtain ⟨_, hVal⟩ := guard_bind hVal
  obtain ⟨hOutGe1B, hVal⟩ := guard_bind hVal; have hOutGe1 : 1 ≤ aneOut.stripHeight := by simpa using hOutGe1B
  obtain ⟨hFullDimsOk, hVal⟩ := guard_bind hVal; simp only [Bool.and_eq_true, decide_eq_true_eq] at hFullDimsOk
  obtain ⟨hSCountEqB, hVal⟩ := guard_bind hVal; have hSCountEq := beq_iff_eq.mp hSCountEqB
  obtain ⟨text, hSlice, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨tasks, hDecode, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨hTGeB, hVal⟩ := guard_bind hVal; have hTGe : 1 ≤ tasks.size := by simpa using hTGeB
  obtain ⟨_, hVal⟩ := guard_bind hVal
  obtain ⟨hInSzB, hVal⟩ := guard_bind hVal; have hInSz := beq_iff_eq.mp hInSzB
  obtain ⟨hOutSzB, hVal⟩ := guard_bind hVal; have hOutSz := beq_iff_eq.mp hOutSzB
  obtain ⟨hInNdB, hVal⟩ := guard_bind hVal
  obtain ⟨hOutNdB, hVal⟩ := guard_bind hVal
  obtain ⟨out0, hOut0, hVal⟩ := reqSome_bind hVal
  obtain ⟨_, hVal⟩ := guard_bind hVal
  obtain ⟨inMap, hInMap, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨radii, _, hLoop⟩ := except_bind_ok_dag hVal
  have hOutsEq : info.surfaces.filter (·.direction == .output) = #[out0] :=
    filter_singleton_of_size_one_head hOutSz hOut0
  have ⟨hSpans, hInMapMem⟩ := initStripInputMap_props desc.outDims.h desc.outDims.w hInMap
  have hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup := by
    simpa using of_decide_eq_true hInNdB
  have hAllSurfSize := all_inputSurf_size_eq (xs := xs) hInSz hSpans
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  rcases hValid with ⟨hI1, hI3, hN1, hIdNd, hInPos, envFinal, hNodesV, hOutNone0, hOutShape⟩
  obtain ⟨vEnvOut, hEvOut, hShapesOut⟩ := evalDagNodes_valid (initDagEnv_shapesMatch desc xs) hNodesV
  obtain ⟨tOut, hLookupOut⟩ := hShapesOut desc.outId desc.outDims hOutShape
  have hEvalGet : desc.eval ⟨hI1, hI3, hN1, hIdNd, hInPos, envFinal, hNodesV, hOutNone0, hOutShape⟩ xs = tOut := by
    unfold DagAneDesc.eval DagAneDesc.evalTensor; simp [hEvOut, hLookupOut]
  have hInM0 : StripInputMatch desc.outDims.h desc.outDims.w (initDagEnv desc xs) inMap st0 :=
    strip_init_inputs_match hInSz hInNdList hIdNd hInPos hInMapMem
  have hOutM0 : OutputRowsMatch out0 desc.outDims tOut (min desc.outDims.h (0 * aneOut.stripHeight)) st0 :=
    ⟨Array.replicate (out0.span.toNat / 2) none, by simp [st0, hOutsEq], fun _ _ _ hr => by simp at hr⟩
  obtain ⟨stFinal, hRunAll, ⟨y, hyEq, hAllRows⟩⟩ :=
    validateStripLoop_sound rfl hFullDimsOk.1 hOutGe1 hSCountEq hNodesV hEvOut hLookupOut
      aneOut.stripCount 0 tasks.toList st0 (by omega) hInM0 hOutM0 hLoop
  rw [Nat.min_eq_left (hSCountEq ▸ ceilDiv_mul_ge hOutGe1)] at hAllRows
  refine ⟨y, ?_, fun ch r col => by rw [hEvalGet]; exact hAllRows ch r col r.isLt⟩
  exact strip_runProgram_of_runTasksFrom hSlice hDecode hTGe hInNdB hOutNdB
    (by simp [DagAneDesc.inputSurfaces, hInSz]) hAllSurfSize (by simpa using hRunAll) hyEq

/-- Reusable Translation Validator soundness theorem for spatially H-stripped multi-task DAGs. -/
theorem validateStripDagHwx_sound
    (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    {strict : Bool}
    (hVal : validateStripDagHwx aneIn aneOut hwx info strict = .ok ())
    (h : DagAneProgram aneIn) (xs : DagAneInputs aneIn h) :
    ∃ y, Machine.runProgram hwx info (dagAneInputSurfaces aneIn h xs) = .ok #[y] ∧
      ∀ (ch : Fin (dagAneOutDims aneIn h).c) (r : Fin (dagAneOutDims aneIn h).h)
        (col : Fin (dagAneOutDims aneIn h).w),
        elem (dagAneOutDims aneIn h) y ch r col = some (dagAneSem aneIn h xs ch r col) :=
  validateStripDagHwx_sound_desc aneIn aneOut hwx info (dagAneDesc aneIn h) (dagAneDesc_valid aneIn h)
    (Option.some_get h).symm hVal xs

-- ============================================================================
-- 4B. Multi-Output Packed Spatial H-Strip Soundness (`validateMultiStripDagHwx_sound`)
-- ============================================================================

private theorem forIn_list_except_yield_sd {α : Type} {f : α → Except String (ForInStep Unit)}
    (hYield : ∀ x s, f x = .ok s → s = .yield ()) :
    ∀ (l : List α),
      forIn (m := Except String) l () (fun x _ => f x) = .ok () →
      ∀ x ∈ l, f x = .ok (.yield ())
  | [], _, _, hm => nomatch hm
  | a :: rest, h, x, hm => by
    rw [List.forIn_cons] at h
    obtain ⟨step, hFa, hRest⟩ := except_bind_ok_dag h
    obtain rfl := hYield a step hFa
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hFa
    · exact forIn_list_except_yield_sd hYield rest hRest x hm'

private theorem checkL2Pairwise_elim_sd {a : L2Access} :
    ∀ {xs : List L2Access},
      checkL2Pairwise a xs = .ok () →
      ∀ b ∈ xs, (a.isWrite = true ∨ b.isWrite = true) → a.range.disjoint b.range = true
  | [], _, _, hm, _ => nomatch hm
  | b :: rest, h, x, hm, hW => by
    unfold checkL2Pairwise at h
    split at h
    · cases h
    · rename_i hNot
      rcases List.mem_cons.mp hm with rfl | hm'
      · have hW' : (a.isWrite || x.isWrite) = true := by
          rcases hW with ha | hx
          · simp [ha]
          · simp [hx]
        simp only [hW', Bool.true_and, Bool.not_eq_true'] at hNot
        cases hd : a.range.disjoint x.range with
        | true => rfl
        | false => exact absurd hd hNot
      · exact checkL2Pairwise_elim_sd h x hm' hW

private theorem l2Range_disjoint_symm_sd {r1 r2 : L2Range} (h : r1.disjoint r2 = true) :
    r2.disjoint r1 = true := by
  unfold L2Range.disjoint at h ⊢; simp only [Bool.or_eq_true, decide_eq_true_eq] at h ⊢; exact h.symm

private theorem decodeNeViewSrcPort_l2_props_sd
    {info : HwxInfo} {ws : Array DecodedWrite} {c h w : Nat} {src : NeViewSrcPort}
    (hPos : 0 < c ∧ 0 < h ∧ 0 < w)
    (hOk : Machine.decodeNeViewSrcPort info ws 1 c h w = .ok src) :
    (src.isL2 = false → src.target ≠ .l2) ∧
    (src.isL2 = true →
      src.target = .l2 ∧
      RegionValid (src.toMemRegion3D c h w) ⟨c, h, w⟩ ∧
      (src.toMemRegion3D c h w).target = .l2 ∧
      (src.toMemRegion3D c h w).port.base = src.base ∧
      (src.toMemRegion3D c h w).port.extent c h w = src.extent 1 c h w) := by
  unfold Machine.decodeNeViewSrcPort at hOk
  obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨mode, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
  have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
  cases hModeL2 : (mode == portModeL2) with
  | true =>
    simp only [hModeL2, ↓reduceIte] at hOk
    have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
    have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
    obtain ⟨wBase, _, hOk⟩ := except_bind_ok_dag hOk
    have ⟨hBaseMod, hOk⟩ := ex_ite_bind_err_dag hOk
    obtain ⟨wChs, _, hOk⟩ := except_bind_ok_dag hOk
    obtain ⟨wRow, _, hOk⟩ := except_bind_ok_dag hOk
    have ⟨hChsEq, hOk⟩ := ex_ite_bind_err_dag hOk
    have ⟨hRowEq, hOk⟩ := ex_ite_bind_err_dag hOk
    have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk; cases hOk
    refine ⟨(fun h => by cases h), fun _ => ?_⟩
    have hBaseMod0 : wBase.toNat % 64 = 0 := by simpa using hBaseMod
    have hChs0 : wChs.toNat = 2 * alignUp w 8 := by simpa using hChsEq
    have hRow0 : wRow.toNat = c * (2 * alignUp w 8) := by simpa using hRowEq
    have hAlGe := alignUp8_ge_dag w; have hAlDvd := alignUp8_dvd_dag w
    refine ⟨rfl, ⟨hPos.1, hPos.2.1, hPos.2.2, ?_⟩, rfl, rfl, rfl⟩
    dsimp only [NeViewSrcPort.toMemRegion3D, memPortStridesOk]; simp only [↓reduceIte]; rw [hChs0, hRow0]
    have h16 : (2 * alignUp w 8) % 16 = 0 := by omega
    exact ⟨hBaseMod0, h16, by rw [Nat.mul_mod, h16]; simp, by omega, Nat.le_refl _⟩
  | false =>
    simp only [hModeL2, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hModeDma : (mode == portModeDma) with
    | false => simp only [hModeDma, Bool.false_eq_true, ↓reduceIte, unsupported] at hOk; cases hOk
    | true =>
      simp only [hModeDma, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
      split at hOk <;> try cases hOk
      split at hOk <;> try cases hOk
      split at hOk <;> try cases hOk
      have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
      have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      obtain ⟨bt, _, hOk⟩ := except_bind_ok_dag hOk
      cases bt with
      | surface _ | scratch _ =>
        have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
        have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
        cases hOk; exact ⟨(fun _ h => by cases h), fun h => by cases h⟩
      | kernel _ | configZero => cases hOk

private theorem mem_stage_l2Access {srcStage? dstStage? : Option L2Range} {r : L2Range}
    (hrMem : r ∈ srcStage?.toList ++ dstStage?.toList) :
    ({ range := r, isWrite := true : L2Access } ∈
      (srcStage?.map fun x => { range := x, isWrite := true : L2Access }).toList) ∨
    ({ range := r, isWrite := true : L2Access } ∈
      (dstStage?.map fun x => { range := x, isWrite := true : L2Access }).toList) := by
  rcases List.mem_append.mp hrMem with hm | hm
  · left; cases srcStage? with | none => cases hm | some rs => simp at hm; subst hm; simp
  · right; cases dstStage? with | none => cases hm | some rd => simp at hm; subst hm; simp

/-- For `pack_out` (`validateDagViewCopy info out0 packTask dims dst taskId`), when
    `dst.target ≠ .outputSurf _ _` and `packDst` matches `outputStripSurfRegionAt`,
    there exists a decoded `src` equivalent to `dst` that is preserved by `packTask`
    (so `dst` itself is preserved via `memRegionEquiv_regionMatches`). -/
private theorem validateDagViewCopy_preserves_src
    {info : HwxInfo} {out0 : ValidatedSurface} {packTask : DecodedTask}
    {dims : TensorDims} {dst packDst : MemRegion} {packStages : List L2Range} {taskId : Nat}
    {fullD : TensorDims} {slotOff y0 : Nat}
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hDstV : RegionValid dst dims)
    (hCopy : validateDagViewCopy info out0 packTask dims dst taskId = .ok (packDst, packStages))
    (hDstNotOut : ∀ a sp, dst.target ≠ .outputSurf a sp)
    (hPackEquiv : memRegionEquiv dims packDst (outputStripSurfRegionAt out0 fullD slotOff y0) = true) :
    ∃ src : MemRegion,
      RegionValid src dims ∧
      memRegionEquiv dims src dst = true ∧
      regionDisjointFromWrite packDst dims src dims = true ∧
      (src.target = .l2 →
        ∀ r ∈ packStages,
          r.disjoint { lo := src.port.base, hi := src.port.base + src.port.extent dims.c dims.h dims.w } = true) := by
  have hPackTgt : packDst.target = .outputSurf out0.sect.addr out0.span.toNat := by
    unfold memRegionEquiv at hPackEquiv; simp only [outputStripSurfRegionAt, Bool.and_eq_true] at hPackEquiv
    exact memTarget_eq_of_beq hPackEquiv.1.1.1.1
  unfold validateDagViewCopy at hCopy
  obtain ⟨_, hCopy⟩ := guard_bind hCopy
  by_cases hView : (classifyTask packTask == .neView) = true
  · simp only [hView, ↓reduceIte] at hCopy
    unfold validateDagNeViewCopy at hCopy
    obtain ⟨_, _, hC1⟩ := except_bind_ok_dag hCopy
    obtain ⟨⟨batchN, c, h, w⟩, _, hC2⟩ := except_bind_ok_dag hC1; dsimp only at hC2
    obtain ⟨hDimEq, hC3⟩ := guard_bind hC2; simp only [Bool.and_eq_true, beq_iff_eq] at hDimEq
    rcases hDimEq with ⟨⟨⟨rfl, hcEq⟩, hhEq⟩, hwEq⟩
    have hDimsMk : dims = ⟨c, h, w⟩ := by cases dims; dsimp only at hcEq hhEq hwEq; simp [hcEq, hhEq, hwEq]
    obtain ⟨_, _, hC4⟩ := except_bind_ok_dag hC3; obtain ⟨_, _, hC5⟩ := except_bind_ok_dag hC4
    obtain ⟨_, _, hC6⟩ := except_bind_ok_dag hC5; obtain ⟨_, _, hC7⟩ := except_bind_ok_dag hC6
    obtain ⟨srcPort, hDecSrc, hC8⟩ := except_bind_ok_dag hC7
    obtain ⟨hSrcEq, hC9⟩ := guard_bind hC8
    obtain ⟨dstPort, _, hC10⟩ := except_bind_ok_dag hC9
    obtain ⟨_, _, hC11⟩ := except_bind_ok_dag hC10; obtain ⟨_, _, hC12⟩ := except_bind_ok_dag hC11
    obtain ⟨_, _, hC13⟩ := except_bind_ok_dag hC12
    obtain ⟨srcStage?, _, hC14⟩ := except_bind_ok_dag hC13
    obtain ⟨dstStage?, _, hC15⟩ := except_bind_ok_dag hC14
    obtain ⟨_, hIntra, hPure⟩ := except_bind_ok_dag hC15; cases hPure
    have ⟨hNotL2Props, hL2Props⟩ := decodeNeViewSrcPort_l2_props_sd (by rw [hDimsMk] at hPos; exact hPos) hDecSrc
    cases hL2 : srcPort.isL2 with
    | false =>
      have hDstNotL2 : dst.target ≠ .l2 := by
        unfold memRegionEquiv at hSrcEq; simp only [Bool.and_eq_true] at hSrcEq
        rw [← memTarget_eq_of_beq hSrcEq.1.1.1.1]; unfold NeViewSrcPort.toMemRegion3D
        simp only [hL2]; exact hNotL2Props hL2
      have hDisj : regionDisjointFromWrite (dstPort.toMemRegion3D c h w) dims dst dims = true := by
        unfold regionDisjointFromWrite targetsAlias; rw [hPackTgt]
        cases hdt : dst.target with
        | outputSurf a sp => exact absurd hdt (hDstNotOut a sp)
        | l2 => exact absurd hdt hDstNotL2
        | _ => rfl
      have hDstEquivSelf : memRegionEquiv dims dst dst = true := by
        unfold memRegionEquiv; cases dst.target <;> cases dst.port.layout <;>
          simp [BEq.beq, instBEqMemTarget.beq, instBEqMemLayout.beq]
      exact ⟨dst, hDstV, hDstEquivSelf, hDisj, fun h => absurd h hDstNotL2⟩
    | true =>
      obtain ⟨hSrcPortTgtL2, hSrcV3, hSrcTgtL2, hSrcBaseEq, hSrcExtEq⟩ := hL2Props hL2
      have hDisj : regionDisjointFromWrite (dstPort.toMemRegion3D c h w) dims (srcPort.toMemRegion3D c h w) dims = true := by
        unfold regionDisjointFromWrite targetsAlias; rw [hPackTgt, hSrcTgtL2]; rfl
      refine ⟨srcPort.toMemRegion3D c h w, hDimsMk ▸ hSrcV3, hSrcEq, hDisj, fun _ r hrMem => ?_⟩
      unfold neViewL2Accesses at hIntra; simp only [hSrcPortTgtL2, List.cons_append] at hIntra
      unfold checkIntraTaskL2 at hIntra; obtain ⟨_, hPair, _⟩ := except_bind_ok_dag hIntra
      rw [hDimsMk, hSrcBaseEq, hSrcExtEq]
      exact l2Range_disjoint_symm_sd <|
        checkL2Pairwise_elim_sd hPair { range := r, isWrite := true }
          (by rcases mem_stage_l2Access hrMem with hm | hm <;> simp [hm]) (Or.inr rfl)
  · simp only [hView, Bool.false_eq_true, ↓reduceIte] at hCopy
    have hOne : validateDagOneSrc info out0 packTask.writes Machine.neActRegs true dims dst taskId =
        .ok (packDst, packStages) := by
      repeat first | exact hCopy | obtain ⟨_, _, hCopy⟩ := except_bind_ok_dag hCopy
    unfold validateDagOneSrc at hOne
    obtain ⟨_, _, hOne⟩ := except_bind_ok_dag hOne
    obtain ⟨⟨c, h, w⟩, _, hOne⟩ := except_bind_ok_dag hOne; dsimp only at hOne
    obtain ⟨hDimEq, hOne⟩ := guard_bind hOne; simp only [Bool.and_eq_true, beq_iff_eq] at hDimEq
    rcases hDimEq with ⟨⟨hcEq, hhEq⟩, hwEq⟩
    have hDimsMk : dims = ⟨c, h, w⟩ := by cases dims; dsimp only at hcEq hhEq hwEq; simp [hcEq, hhEq, hwEq]
    obtain ⟨_, _, hOne⟩ := except_bind_ok_dag hOne; obtain ⟨_, _, hOne⟩ := except_bind_ok_dag hOne
    obtain ⟨src, hDecSrc, hOne⟩ := except_bind_ok_dag hOne
    obtain ⟨hSrcEq, hOne⟩ := guard_bind hOne
    obtain ⟨_, _, hOne⟩ := except_bind_ok_dag hOne; obtain ⟨_, _, hOne⟩ := except_bind_ok_dag hOne
    obtain ⟨_, _, hOne⟩ := except_bind_ok_dag hOne
    obtain ⟨srcStage?, _, hOne⟩ := except_bind_ok_dag hOne
    obtain ⟨dstStage?, _, hOne⟩ := except_bind_ok_dag hOne
    obtain ⟨_, hIntra, hPure⟩ := except_bind_ok_dag hOne; cases hPure
    have hSrcTgt : src.target = dst.target := by
      unfold memRegionEquiv at hSrcEq; simp only [Bool.and_eq_true] at hSrcEq
      exact memTarget_eq_of_beq hSrcEq.1.1.1.1
    have hDisj : regionDisjointFromWrite packDst dims src dims = true := by
      unfold regionDisjointFromWrite targetsAlias; rw [hPackTgt, hSrcTgt]
      cases hdt : dst.target with
      | outputSurf a sp => exact absurd hdt (hDstNotOut a sp)
      | _ => rfl
    have hSrcV : RegionValid src dims := by
      rw [hDimsMk]; have hP := hDimsMk ▸ hPos
      exact ⟨hP.1, hP.2.1, hP.2.2, (decodeSrcMemPort_props hDecSrc).1⟩
    refine ⟨src, hSrcV, hSrcEq, hDisj, fun hSrcL2 r hrMem => ?_⟩
    unfold oneSrcL2Accesses l2AccessOfRegion at hIntra; rw [hSrcL2] at hIntra
    dsimp only [Option.toList, List.cons_append] at hIntra
    unfold checkIntraTaskL2 at hIntra; obtain ⟨_, hPair, _⟩ := except_bind_ok_dag hIntra
    rw [hDimsMk]
    exact l2Range_disjoint_symm_sd <|
      checkL2Pairwise_elim_sd hPair { range := r, isWrite := true }
        (by rcases mem_stage_l2Access hrMem with hm | hm <;> simp [Option.toList] at hm ⊢ <;> simp [hm])
        (Or.inr rfl)

private theorem alignUp64_add_mul64_sd (a b : Nat) (ha : a % 64 = 0) :
    alignUp (a + b) 64 = a + alignUp b 64 := by
  unfold alignUp
  simp only [show ((64 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [show (a + b) % 64 = b % 64 by rw [Nat.add_mod, ha, Nat.zero_add, Nat.mod_mod]]
  split <;> omega

/-- Extent and base properties of any region `memRegionEquiv` to `outputStripSurfRegionAt`. -/
private theorem outputStripAt_extent_bound
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff y0 y1 : Nat}
    (hcPos : 0 < d.c) (hy01 : y0 < y1) (hy1 : y1 ≤ d.h)
    (hEquiv : memRegionEquiv { d with h := y1 - y0 } dst (outputStripSurfRegionAt out0 d slotOff y0) = true) :
    dst.port.base = slotOff + y0 * surfRow d ∧
    dst.port.layout = .chw ∧
    (1 < y1 - y0 → dst.port.rowStride = surfRow d) ∧
    (1 < d.c → dst.port.chanStride = surfPlane d) ∧
    dst.port.extent d.c (y1 - y0) d.w = (d.c - 1) * dst.port.chanStride + (y1 - y0) * surfRow d ∧
    dst.port.base + dst.port.extent d.c (y1 - y0) d.w ≤ slotOff + surfSpan d := by
  unfold memRegionEquiv at hEquiv
  simp only [outputStripSurfRegionAt, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hEquiv
  rcases hEquiv with ⟨⟨⟨⟨_, hLayB⟩, hBase⟩, hRow⟩, hChan⟩
  have hLay : dst.port.layout = .chw := memLayout_eq_of_beq hLayB
  have hRowGt1 : 1 < y1 - y0 → dst.port.rowStride = surfRow d := fun hgt => hRow.resolve_left (by omega)
  have hChanGt1 : 1 < d.c → dst.port.chanStride = surfPlane d := fun hgt => hChan.resolve_left (by omega)
  have hr64 : surfRow d % 64 = 0 := alignUp64_dvd _
  have hRowTerm : (y1 - y0 - 1) * dst.port.rowStride + surfRow d = (y1 - y0) * surfRow d := by
    by_cases h1 : y1 - y0 = 1
    · rw [h1]; simp
    · rw [hRowGt1 (by omega)]
      have hMul := Nat.add_mul (y1 - y0 - 1) 1 (surfRow d)
      rw [Nat.one_mul, Nat.sub_add_cancel (by omega)] at hMul; exact hMul.symm
  have hRowDvd : ((y1 - y0 - 1) * dst.port.rowStride) % 64 = 0 := by
    by_cases h1 : y1 - y0 = 1
    · rw [h1]; simp
    · rw [hRowGt1 (by omega), Nat.mul_mod, hr64]; simp
  have hChanDvd : ((d.c - 1) * dst.port.chanStride) % 64 = 0 := by
    by_cases hc1 : d.c = 1
    · rw [hc1]; simp
    · rw [hChanGt1 (by omega), Nat.mul_mod]
      have hp64 : surfPlane d % 64 = 0 := by unfold surfPlane; rw [Nat.mul_mod, hr64]; simp
      rw [hp64]; simp
  have hExtEq : dst.port.extent d.c (y1 - y0) d.w =
      (d.c - 1) * dst.port.chanStride + (y1 - y0) * surfRow d := by
    unfold MemPort.extent; rw [hLay]
    have hComm : 2 * d.w + (y1 - y0 - 1) * dst.port.rowStride + (d.c - 1) * dst.port.chanStride =
        ((d.c - 1) * dst.port.chanStride + (y1 - y0 - 1) * dst.port.rowStride) + 2 * d.w := by omega
    rw [hComm, alignUp64_add_mul64_sd _ _ (by omega), Nat.add_assoc]; exact congrArg _ hRowTerm
  have hExtLe : y0 * surfRow d + dst.port.extent d.c (y1 - y0) d.w ≤ surfSpan d := by
    rw [hExtEq]
    have hySum : y0 * surfRow d + (y1 - y0) * surfRow d = y1 * surfRow d := by
      rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
    have hyLePlane : y1 * surfRow d ≤ surfPlane d := Nat.mul_le_mul_right _ hy1
    by_cases hc1 : d.c = 1
    · rw [hc1]; unfold surfSpan; rw [hc1]; simp; omega
    · rw [hChanGt1 (by omega)]
      have hDc : surfSpan d = (d.c - 1) * surfPlane d + surfPlane d := by
        unfold surfSpan; have h1 := Nat.add_mul (d.c - 1) 1 (surfPlane d)
        rw [Nat.one_mul, Nat.sub_add_cancel hcPos] at h1; exact h1
      omega
  exact ⟨hBase, hLay, hRowGt1, hChanGt1, hExtEq, by rw [hBase]; omega⟩

/-- Writing a packed H-strip `[y0, y1)` into slot `slotOff` via any `dst` equivalent to
    `outputStripSurfRegionAt out0 d slotOff y0` leaves EVERY byte outside `[slotOff, slotOff + surfSpan d)`
    untouched. -/
private theorem outputStripAt_outside_slot
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff y0 y1 b : Nat}
    (hy01 : y0 < y1) (hy1 : y1 ≤ d.h)
    (hDstV : RegionValid dst { d with h := y1 - y0 })
    (hEquiv : memRegionEquiv { d with h := y1 - y0 } dst (outputStripSurfRegionAt out0 d slotOff y0) = true)
    (hOut : b < slotOff ∨ slotOff + surfSpan d ≤ b) :
    dst.port.coordOf d.c (y1 - y0) d.w b = none ∧
    dst.port.inWrittenRow d.c (y1 - y0) d.w (dst.port.extent d.c (y1 - y0) d.w) b = false := by
  dsimp only [RegionValid] at hDstV
  have ⟨hBase, _, _, _, _, hHi⟩ := outputStripAt_extent_bound hDstV.1 hy01 hy1 hEquiv
  have hDisj : b < dst.port.base ∨ dst.port.base + dst.port.extent d.c (y1 - y0) d.w ≤ b := by
    rcases hOut with h | h
    · left; omega
    · right; omega
  exact ⟨memPort_coordOf_disjoint hDstV.2.2.2 hDstV.1 (by omega) hDstV.2.2.1 hDisj,
    memPort_inWrittenRow_false_of_disjoint dst.port d.c (y1 - y0) d.w _ b hDisj⟩

/-- Writing a packed H-strip `[y0, y1)` into slot `slotOff` via any `dst` equivalent to
    `outputStripSurfRegionAt out0 d slotOff y0` preserves EVERY row `r < y0 ∨ y1 ≤ r`
    of that same output slot across ALL channels. -/
private theorem outputStripAt_outside_row
    {out0 : ValidatedSurface} {d : TensorDims} {dst : MemRegion} {slotOff y0 y1 ch r col : Nat}
    (hy01 : y0 < y1) (hy1 : y1 ≤ d.h)
    (hDstV : RegionValid dst { d with h := y1 - y0 })
    (hEquiv : memRegionEquiv { d with h := y1 - y0 } dst (outputStripSurfRegionAt out0 d slotOff y0) = true)
    (hch : ch < d.c) (hr : r < d.h) (hcol : col < d.w)
    (hOther : r < y0 ∨ y1 ≤ r) :
    let b := slotOff + surfOffset d ch r col
    dst.port.coordOf d.c (y1 - y0) d.w b = none ∧
    dst.port.inWrittenRow d.c (y1 - y0) d.w (dst.port.extent d.c (y1 - y0) d.w) b = false := by
  intro b
  dsimp only [RegionValid] at hDstV
  have ⟨hBase, hLay, hRowGt1, hChanGt1, hExtEq, _⟩ := outputStripAt_extent_bound hDstV.1 hy01 hy1 hEquiv
  have hrowGe : 2 * d.w ≤ surfRow d := alignUp64_ge _
  by_cases hltBase : b < dst.port.base
  · exact ⟨by unfold MemPort.coordOf; simp [hltBase],
           by unfold MemPort.inWrittenRow; rw [hLay]; simp [hltBase]⟩
  · have hgeBase : dst.port.base ≤ b := by omega
    by_cases hc1 : d.c = 1
    · have hch0 : ch = 0 := by omega
      subst hch0
      have hbEq : b = slotOff + r * surfRow d + 2 * col := by
        simp only [b, surfOffset, Nat.zero_mul, Nat.zero_add]; omega
      rcases hOther with hrLt | hrGe
      · exfalso
        have h1 : r * surfRow d + 2 * col < (r + 1) * surfRow d := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (r + 1) * surfRow d ≤ y0 * surfRow d := Nat.mul_le_mul_right _ hrLt
        omega
      · have hExt : dst.port.extent d.c (y1 - y0) d.w = (y1 - y0) * surfRow d := by rw [hExtEq, hc1]; simp
        have hSum : y0 * surfRow d + (y1 - y0) * surfRow d = y1 * surfRow d := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
        have hLeR : y1 * surfRow d ≤ r * surfRow d := Nat.mul_le_mul_right _ hrGe
        have hDisj : dst.port.base + dst.port.extent d.c (y1 - y0) d.w ≤ b := by omega
        exact ⟨memPort_coordOf_disjoint hDstV.2.2.2 hDstV.1 (by omega) hDstV.2.2.1 (Or.inr hDisj),
          memPort_inWrittenRow_false_of_disjoint dst.port d.c (y1 - y0) d.w _ b (Or.inr hDisj)⟩
    · have hRemGe : (y1 - y0) * surfRow d ≤ (b - dst.port.base) % dst.port.chanStride := by
        rw [hChanGt1 (by omega), hBase]
        change (y1 - y0) * surfRow d ≤ (slotOff + surfOffset d ch r col - (slotOff + y0 * surfRow d)) % surfPlane d
        rw [Nat.add_sub_add_left]
        exact surfOffset_sub_mod_ge d hy01 hy1 hr hcol hOther (by omega)
      let rem := (b - dst.port.base) % dst.port.chanStride
      have hNotBoth : ¬(rem / dst.port.rowStride < y1 - y0 ∧ rem % dst.port.rowStride < alignUp (2 * d.w) 64) := by
        intro ⟨hy, hxb⟩
        by_cases h1 : y1 - y0 = 1
        · have hy0 : rem / dst.port.rowStride = 0 := Nat.lt_one_iff.mp (h1 ▸ hy)
          have hdm := Nat.div_add_mod rem dst.port.rowStride
          rw [hy0, Nat.mul_zero, Nat.zero_add] at hdm
          rw [h1, Nat.one_mul] at hRemGe
          change alignUp (2 * d.w) 64 ≤ rem at hRemGe; omega
        · rw [hRowGt1 (by omega)] at hy
          have hDivGe : y1 - y0 ≤ rem / surfRow d :=
            (Nat.le_div_iff_mul_le (by have := hDstV.2.2.1; omega)).mpr hRemGe
          omega
      refine ⟨?_, ?_⟩
      · unfold MemPort.coordOf; simp only [hltBase, ↓reduceIte, hLay]
        have hCondFalse : ¬((b - dst.port.base) / dst.port.chanStride < d.c ∧
            rem / dst.port.rowStride < y1 - y0 ∧
            rem % dst.port.rowStride % 2 = 0 ∧ rem % dst.port.rowStride / 2 < d.w) := fun ⟨_, hy, _, hx⟩ =>
          hNotBoth ⟨hy, by change rem % dst.port.rowStride < surfRow d; omega⟩
        change (if (b - dst.port.base) / dst.port.chanStride < d.c ∧ rem / dst.port.rowStride < y1 - y0 ∧
            rem % dst.port.rowStride % 2 = 0 ∧ rem % dst.port.rowStride / 2 < d.w then some _ else none) = none
        simp only [hCondFalse, ↓reduceIte]
      · unfold MemPort.inWrittenRow; rw [hLay]; dsimp only
        split
        · rfl
        · change (decide ((b - dst.port.base) / dst.port.chanStride < d.c) &&
            decide (rem / dst.port.rowStride < y1 - y0) &&
            decide (rem % dst.port.rowStride < alignUp (2 * d.w) 64)) = false
          by_cases hy : rem / dst.port.rowStride < y1 - y0
          · simp [show ¬(rem % dst.port.rowStride < alignUp (2 * d.w) 64) from fun h => hNotBoth ⟨hy, h⟩]
          · simp [hy]

/-- Multi-output H-strip invariant: every logical output `oi` already matches on all rows `< y0`,
    and every logical output whose producer node has ALREADY run in the current strip
    (`(lookupDagVal vEnvCur outputs[oi].id).isSome = true`) ALSO matches on `[y0, y1)`. -/
private def MultiOutputBandMatch (out0 : ValidatedSurface) (outputs : Array DagAneOutput)
    (vEnvFull vEnvCur : DagEnv) (y0 y1 : Nat) (st : ProgState) : Prop :=
  ∃ y, st.outputs = #[(out0, y)] ∧
    ∀ (oi : Fin outputs.size) (t : Tensor UInt16 outputs[oi].dims),
      lookupDagVal vEnvFull outputs[oi].id = some ⟨outputs[oi].dims, t⟩ →
      ∀ (ch : Fin outputs[oi].dims.c) (r : Fin outputs[oi].dims.h) (col : Fin outputs[oi].dims.w),
        (r.val < y0 ∨ ((lookupDagVal vEnvCur outputs[oi].id).isSome = true ∧ r.val < y1)) →
        elemAt outputs[oi].dims (packedOutOffset outputs oi.val) y ch r col = some (t ch r col)

private theorem list_nodup_getElem_inj_sd {α : Type} :
    ∀ {l : List α}, l.Nodup → ∀ {i j : Nat} (hi : i < l.length) (hj : j < l.length), l[i] = l[j] → i = j
  | [], _, _, _, hi, _, _ => nomatch hi
  | _ :: _, _, 0, 0, _, _, _ => rfl
  | _ :: _, hNd, 0, _ + 1, _, hj, hEq => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
    exact False.elim ((List.nodup_cons.mp hNd).1 (hEq ▸ List.getElem_mem (by simp at hj; omega)))
  | _ :: _, hNd, _ + 1, 0, hi, _, hEq => by
    simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hEq
    exact False.elim ((List.nodup_cons.mp hNd).1 (hEq.symm ▸ List.getElem_mem (by simp at hi; omega)))
  | _ :: _, hNd, _ + 1, _ + 1, hi, hj, hEq =>
    congrArg (· + 1) (list_nodup_getElem_inj_sd (List.nodup_cons.mp hNd).2 (by simp at hi; omega) (by simp at hj; omega) hEq)

/-- Updating `MultiOutputBandMatch` after a task writes `outT` for output slot `oi` on `[y0, y1)`
    through any region `wDst` `memRegionEquiv` to `outputStripSurfRegionAt out0 outSpec.dims slotOff y0`. -/
private theorem multiOutputBandMatch_after_write
    {out0 : ValidatedSurface} {outputs : Array DagAneOutput}
    {vEnvFull vEnvCur : DagEnv} {y0 y1 hFull oi : Nat}
    {outSpec : DagAneOutput} {outId : ValueId} {outDims : TensorDims}
    {outT : Tensor UInt16 outDims} {wDst : MemRegion} {stPrev stNext : ProgState}
    (hOutNd : (outputs.toList.map (·.id)).Nodup)
    (hAllOutsH : ∀ j : Fin outputs.size, outputs[j].dims.h = hFull)
    (hY01 : y0 < y1) (hY1Le : y1 ≤ hFull)
    (hOiLt : oi < outputs.size)
    (hSpecEq : outputs[oi]'hOiLt = outSpec)
    (hIdEq : outSpec.id = outId)
    (hDimsEq : { outDims with h := y1 - y0 } = { outSpec.dims with h := y1 - y0 })
    (hOutFullH : outDims.h = hFull)
    (hSubFull : lookupDagVal vEnvFull outId = some ⟨outDims, outT⟩)
    (hPrevM : MultiOutputBandMatch out0 outputs vEnvFull vEnvCur y0 y1 stPrev)
    (hOutsNext : ∃ y', stNext.outputs = #[(out0, y')])
    (hDstV : RegionValid wDst { outDims with h := y1 - y0 })
    (hDstM : RegionMatches stNext wDst { outDims with h := y1 - y0 }
      (sliceTensor outDims outT y0 y1 (by omega)))
    (hEquiv : memRegionEquiv { outDims with h := y1 - y0 } wDst
      (outputStripSurfRegionAt out0 outSpec.dims (packedOutOffset outputs oi) y0) = true)
    (hOutPres : OutputsPreservedOutside out0 wDst { outDims with h := y1 - y0 } stPrev stNext) :
    MultiOutputBandMatch out0 outputs vEnvFull ((outId, ⟨outDims, outT⟩) :: vEnvCur) y0 y1 stNext := by
  have hSpecH : outSpec.dims.h = hFull := hSpecEq ▸ hAllOutsH ⟨oi, hOiLt⟩
  have hFullDimsEq : outDims = outSpec.dims := tensorDims_eq_of_with_h hDimsEq (by omega)
  subst hFullDimsEq
  rcases hPrevM with ⟨y, hy, hCells⟩
  rcases hOutsNext with ⟨y', hy'⟩
  refine ⟨y', hy', fun j tj htjLu ch r col hCond => ?_⟩
  have hEvenB : (packedOutOffset outputs j.val + surfOffset outputs[j].dims ch.val r.val col.val) % 2 = 0 := by
    have := packedOutOffset_dvd_64 outputs j.val
    have := surfOffset_even outputs[j].dims ch.val r.val col.val; omega
  by_cases hjEq : j.val = oi
  · let oiFin : Fin outputs.size := ⟨oi, hOiLt⟩
    have hFinEq : j = oiFin := Fin.ext hjEq; subst hFinEq
    have hDimEq : outputs[oiFin].dims = outSpec.dims := by simpa [oiFin] using congrArg DagAneOutput.dims hSpecEq
    have hIdJ : outputs[oiFin].id = outId := by simpa [oiFin, hIdEq] using congrArg DagAneOutput.id hSpecEq
    by_cases hrLt0 : r.val < y0
    · have ⟨hCoord, hRow⟩ := outputStripAt_outside_row (out0 := out0) (d := outSpec.dims)
        (ch := ch.val) (r := r.val) (col := col.val) hY01 (by omega) hDstV hEquiv
        (hDimEq ▸ ch.isLt) (hDimEq ▸ r.isLt) (hDimEq ▸ col.isLt) (Or.inl hrLt0)
      have hPres := hOutPres.2.2 y y' hy hy'
        (packedOutOffset outputs oi + surfOffset outputs[oiFin].dims ch.val r.val col.val) hEvenB
      have hBEq : packedOutOffset outputs oi + surfOffset outputs[oiFin].dims ch.val r.val col.val =
          packedOutOffset outputs oi + surfOffset outSpec.dims ch.val r.val col.val := by
        let cv := ch.val; let rv := r.val; let colv := col.val
        change packedOutOffset outputs oi + surfOffset outputs[oiFin].dims cv rv colv =
          packedOutOffset outputs oi + surfOffset outSpec.dims cv rv colv; rw [hDimEq]
      unfold elemAt
      have hP' : y'.getD ((packedOutOffset outputs oi + surfOffset outputs[oiFin].dims ch.val r.val col.val) / 2) none =
          y.getD ((packedOutOffset outputs oi + surfOffset outputs[oiFin].dims ch.val r.val col.val) / 2) none := by
        rw [hBEq] at hPres ⊢; exact hPres hCoord hRow
      rw [hP']
      exact hCells oiFin tj htjLu ch r col (Or.inl hrLt0)
    · have hrLt1 : r.val < y1 := by rcases hCond with h | ⟨_, h⟩ <;> omega
      rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hEquiv) hDstM with ⟨bufOut, hReadOut, hElemsOut⟩
      simp only [outputStripSurfRegionAt, ProgState.readBuf, hy', beq_self_eq_true,
        Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hReadOut; subst hReadOut
      have hOffEq : (outputStripSurfRegionAt out0 outSpec.dims (packedOutOffset outputs oi) y0).port.offset
          ch.val (r.val - y0) col.val =
          packedOutOffset outputs oi + surfOffset outputs[oiFin].dims ch.val r.val col.val := by
        simp only [outputStripSurfRegionAt, MemPort.offset, surfOffset, hDimEq]
        have : y0 * surfRow outSpec.dims + (r.val - y0) * surfRow outSpec.dims = r.val * surfRow outSpec.dims := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
        let a := ch.val * surfPlane outSpec.dims
        change packedOutOffset outputs oi + y0 * surfRow outSpec.dims + a + (r.val - y0) * surfRow outSpec.dims + 2 * col.val =
          packedOutOffset outputs oi + (a + r.val * surfRow outSpec.dims + 2 * col.val); omega
      unfold elemAt
      rw [← hOffEq, hElemsOut ⟨ch.val, hDimEq ▸ ch.isLt⟩ ⟨r.val - y0, by dsimp only; omega⟩ ⟨col.val, hDimEq ▸ col.isLt⟩]
      congr 1; dsimp only [sliceTensor]; rw [hIdJ] at htjLu
      have hSigEq : (⟨outSpec.dims, outT⟩ : DagVal) = ⟨outputs[oiFin].dims, tj⟩ :=
        Option.some.inj (hSubFull.symm.trans htjLu)
      have hSub : ∀ (d1 d2 : TensorDims) (hd : d1 = d2) (t1 : Tensor UInt16 d1) (t2 : Tensor UInt16 d2),
          (⟨d1, t1⟩ : DagVal) = ⟨d2, t2⟩ → ∀ (c' : Fin d2.c) (r' : Fin d2.h) (x' : Fin d2.w),
            t1 ⟨c'.val, hd ▸ c'.isLt⟩ ⟨r'.val, hd ▸ r'.isLt⟩ ⟨x'.val, hd ▸ x'.isLt⟩ = t2 c' r' x' := by
        intro _ _ rfl _ _ hS _ _ _; cases eq_of_heq (Sigma.mk.inj hS).2; rfl
      rw [← hSub outSpec.dims outputs[oiFin].dims hDimEq.symm outT tj hSigEq ch r col]
      congr 1; apply Fin.ext; dsimp only; omega
  · have hOutSlot :
        packedOutOffset outputs j.val + surfOffset outputs[j].dims ch.val r.val col.val <
          packedOutOffset outputs oi ∨
        packedOutOffset outputs oi + surfSpan outSpec.dims ≤
          packedOutOffset outputs j.val + surfOffset outputs[j].dims ch.val r.val col.val := by
      have hOffLt := surfOffset_lt_surfSpan ch.isLt r.isLt col.isLt
      simp only [Fin.getElem_fin] at hOffLt ⊢
      by_cases hjLt : j.val < oi
      · left; have := packedOutOffset_slot_le (outs := outputs) hjLt (by omega); omega
      · right; have hLe := packedOutOffset_slot_le (outs := outputs) (show oi < j.val by omega) (by omega)
        rw [hSpecEq] at hLe; omega
    have ⟨hCoord, hRow⟩ := outputStripAt_outside_slot (out0 := out0) (d := outSpec.dims)
      hY01 (by omega) hDstV hEquiv hOutSlot
    unfold elemAt; rw [hOutPres.2.2 y y' hy hy' _ hEvenB hCoord hRow]
    have hIdNe : outId ≠ outputs[j].id := fun hEq => hjEq <|
      list_nodup_getElem_inj_sd hOutNd (i := j.val) (j := oi) (by simp) (by simp [hOiLt])
        (by simp [hSpecEq, hIdEq, hEq])
    have hPrevCond : r.val < y0 ∨ ((lookupDagVal vEnvCur outputs[j].id).isSome = true ∧ r.val < y1) := by
      rcases hCond with h | ⟨hSome, h1⟩
      · exact Or.inl h
      · unfold lookupDagVal at hSome
        simp only [beq_eq_false_iff_ne.mpr hIdNe, Bool.false_eq_true, ↓reduceIte] at hSome
        exact Or.inr ⟨hSome, h1⟩
    exact hCells j tj htjLu ch r col hPrevCond

private theorem validateMultiStripSteps_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {outputs : Array DagAneOutput} {inMap : StripInputMap} {lastUse : ValueId → Nat}
    {hFull wFull y0 y1 totalTasks : Nat} {vEnvFull : DagEnv}
    (hFullGt1 : 1 < hFull) (hY01 : y0 < y1) (hY1Le : y1 ≤ hFull)
    (hOutNd : (outputs.toList.map (·.id)).Nodup)
    (hAllOutsH : ∀ j : Fin outputs.size, outputs[j].dims.h = hFull) :
    ∀ {taskId localIdx nextTaskId : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)}
      {vEnv : DagEnv} {nodes : List DagAneNode} {tasks remTasks : List DecodedTask}
      {ivs : List ((Nat × Nat) × (Nat × Nat))} {stripLoc : StripLiveLocMap} {st : ProgState},
      DagNodesValid sEnv nodes sEnvOut →
      (∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) →
      evalDagNodes vEnv nodes = some vEnvFull →
      StripLiveStateMatch out0 hFull wFull vEnv inMap stripLoc st →
      MultiOutputBandMatch out0 outputs vEnvFull vEnv y0 y1 st →
      validateMultiStripSteps hwx info out0 outputs inMap lastUse
        hFull wFull y0 y1 totalTasks taskId localIdx nodes tasks ivs stripLoc =
        .ok (nextTaskId, remTasks) →
      ∃ stFinal tsConsumed,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        stFinal.inputs = st.inputs ∧
        MultiOutputBandMatch out0 outputs vEnvFull vEnvFull y0 y1 stFinal
  | _, _, _, _, _, _, [], _, _, [], _, st, _, _, hEvFull, _, hOutM, hVal => by
    cases hVal; cases hEvFull; exact ⟨st, [], rfl, rfl, rfl, rfl, hOutM⟩
  | taskId, localIdx, nextTaskId, sEnv, sEnvOut, vEnv, nd :: nds, task :: restTasks, remTasks,
      ((outLo, outHi), (inLo, inHi)) :: ivs, stripLoc, st,
      ⟨hNdV, hRestV⟩, hDom, hEvFull, hInv, hOutM, hVal => by
    unfold validateMultiStripSteps at hVal
    obtain ⟨hNodupB, hVal⟩ := guard_bind hVal
    obtain ⟨⟨dst, stages⟩, hBody, hVal⟩ := except_bind_ok_dag hVal; dsimp only at hVal
    obtain ⟨_, hDisjAll, hVal⟩ := except_bind_ok_dag hVal
    obtain ⟨_, hStageAll, hVal⟩ := except_bind_ok_dag hVal
    obtain ⟨outT, st1, hOutLoHi, hOutHiLe, hOutH, hEv1, hStep1, hDstV, hOuts1, hDstM1, hNorm1, hOutPres1, hFrame1⟩ :=
      validateStripNodeTask_sound hFullGt1 hNodupB hNdV hInv hBody
    have hFreshV := lookupDagVal_none_of_shape_none hDom hNdV.fresh
    let vEnv1 : DagEnv := (nd.outId, ⟨nd.outDims, outT⟩) :: vEnv
    have hEvRest : evalDagNodes vEnv1 nds = some vEnvFull := by
      unfold evalDagNodes at hEvFull; rw [hEv1] at hEvFull; exact hEvFull
    have hDom1 : ∀ k, (lookupDagVal vEnv1 k).isSome = (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome := fun k => by
      unfold lookupDagVal lookupShape; by_cases hk : nd.outId == k <;> simp [hk, hDom k]
    have hFullLookupNd : lookupDagVal vEnvFull nd.outId = some ⟨nd.outDims, outT⟩ :=
      evalDagNodes_preserves_lookup_sd hRestV hDom1 hEvRest nd.outId ⟨nd.outDims, outT⟩ (by simp [vEnv1, lookupDagVal])
    have hInv1WithNd : StripLiveStateMatch out0 hFull wFull vEnv1 inMap
        ((nd.outId, dst, { nd.outDims with h := outHi - outLo }, outLo, outHi) ::
          (stripLoc.filter fun e => lastUse e.1 > localIdx)) st1 :=
      stripLiveStateMatch_after_step hInv hFreshV hOutH hOutLoHi hOutHiLe hOuts1 hOutPres1.1
        hDstV hDstM1 hFrame1 hDisjAll hStageAll
    have hInv1Pruned : StripLiveStateMatch out0 hFull wFull vEnv1 inMap
        (stripLoc.filter fun e => lastUse e.1 > localIdx) st1 :=
      ⟨hInv1WithNd.1, hInv1WithNd.2.1, fun v reg d lo hi hm =>
        hInv1WithNd.2.2 v reg d lo hi (List.mem_cons_of_mem _ hm)⟩
    cases hFind : outputs.findIdx? (fun o => o.id == nd.outId) with
    | none =>
      simp only [hFind] at hVal
      obtain ⟨hNotOutB, hRestVal⟩ := guard_bind hVal
      have hOutEq1 : st1.outputs = st.outputs := hOutPres1.2.1 fun a sp hEq => by rw [hEq] at hNotOutB; cases hNotOutB
      have hOutM1 : MultiOutputBandMatch out0 outputs vEnvFull vEnv1 y0 y1 st1 := by
        rcases hOutM with ⟨y, hy, hCells⟩
        refine ⟨y, hOutEq1.trans hy, fun j tj htjLu ch r col hCond => ?_⟩
        have hNoId : (outputs[j].id == nd.outId) = false := by
          have := Array.findIdx?_eq_none_iff.mp hFind outputs[j] (Array.getElem_mem j.isLt); simpa using this
        have hNe : nd.outId ≠ outputs[j].id := fun hEq => by simp [hEq] at hNoId
        exact hCells j tj htjLu ch r col <| by
          rcases hCond with h | ⟨hSome, h1⟩
          · exact Or.inl h
          · unfold vEnv1 lookupDagVal at hSome
            simp only [beq_eq_false_iff_ne.mpr hNe, Bool.false_eq_true, ↓reduceIte] at hSome
            exact Or.inr ⟨hSome, h1⟩
      obtain ⟨stFinal, tsRest, hSplitRest, hNextId, hRunRest, hInRest, hOutF⟩ :=
        validateMultiStripSteps_sound hFullGt1 hY01 hY1Le hOutNd hAllOutsH
          hRestV hDom1 hEvRest hInv1WithNd hOutM1 hRestVal
      exact ⟨stFinal, task :: tsRest, by simp [hSplitRest], by simp [hNextId]; omega,
        by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
        hInRest.trans hOutPres1.1, hOutF⟩
    | some oi =>
      simp only [hFind] at hVal
      obtain ⟨outSpec, hSpecReq, hVal⟩ := reqSome_bind hVal
      obtain ⟨hBand, hVal⟩ := guard_bind hVal; simp only [Bool.and_eq_true, beq_iff_eq] at hBand
      rcases hBand with ⟨hLoEq, hHiEq⟩; subst outLo; subst outHi
      obtain ⟨hDimsB, hVal⟩ := guard_bind hVal
      have hDimsEq : { nd.outDims with h := y1 - y0 } = { outSpec.dims with h := y1 - y0 } := of_decide_eq_true hDimsB
      obtain ⟨hOiLt, hOiIdB, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp hFind
      have hSpecEq : outputs[oi]'hOiLt = outSpec := by rw [Array.getElem?_eq_getElem hOiLt] at hSpecReq; exact Option.some.inj hSpecReq
      have hIdEq : outSpec.id = nd.outId := by rw [← hSpecEq]; exact beq_iff_eq.mp hOiIdB
      by_cases hDir : memRegionEquiv { nd.outDims with h := y1 - y0 } dst
          (outputStripSurfRegionAt out0 outSpec.dims (packedOutOffset outputs oi) y0) = true
      · simp only [hDir, ↓reduceIte] at hVal
        have hOutM1 := multiOutputBandMatch_after_write hOutNd hAllOutsH hY01 hY1Le hOiLt hSpecEq hIdEq
          hDimsEq hOutH hFullLookupNd hOutM hOuts1 hDstV hDstM1 hDir hOutPres1
        have hNextInv : StripLiveStateMatch out0 hFull wFull vEnv1 inMap
            (if lastUse nd.outId > localIdx then
              (nd.outId, dst, { nd.outDims with h := y1 - y0 }, y0, y1) :: (stripLoc.filter fun e => lastUse e.1 > localIdx)
            else stripLoc.filter fun e => lastUse e.1 > localIdx) st1 := by
          split
          · exact hInv1WithNd
          · exact hInv1Pruned
        obtain ⟨stFinal, tsRest, hSplitRest, hNextId, hRunRest, hInRest, hOutF⟩ :=
          validateMultiStripSteps_sound hFullGt1 hY01 hY1Le hOutNd hAllOutsH
            hRestV hDom1 hEvRest hNextInv hOutM1 hVal
        exact ⟨stFinal, task :: tsRest, by simp [hSplitRest], by simp [hNextId]; omega,
          by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
          hInRest.trans hOutPres1.1, hOutF⟩
      · simp only [hDir, Bool.false_eq_true, ↓reduceIte] at hVal
        obtain ⟨hNotOutB, hVal⟩ := guard_bind hVal
        have hNotOut : ∀ a sp, dst.target ≠ .outputSurf a sp := fun a sp hEq => by rw [hEq] at hNotOutB; cases hNotOutB
        have hOutEq1 : st1.outputs = st.outputs := hOutPres1.2.1 hNotOut
        cases restTasks with
        | nil => cases hVal
        | cons packTask restAfterPack =>
          obtain ⟨⟨packDst, packStages⟩, hPackCopy, hVal⟩ := except_bind_ok_dag hVal; dsimp only at hVal
          obtain ⟨hPackEquiv, hVal⟩ := guard_bind hVal
          obtain ⟨_, hPackDisj, hVal⟩ := except_bind_ok_dag hVal
          obtain ⟨_, hPackStage, hRestVal⟩ := except_bind_ok_dag hVal
          have hPosStrip : 0 < ({ nd.outDims with h := y1 - y0 } : TensorDims).c ∧
              0 < ({ nd.outDims with h := y1 - y0 } : TensorDims).h ∧
              0 < ({ nd.outDims with h := y1 - y0 } : TensorDims).w := ⟨hDstV.1, hDstV.2.1, hDstV.2.2.1⟩
          obtain ⟨hPackDstV, st2, hStep2, hOuts2, hPackDstM, hOutPres2, hFrame2⟩ :=
            validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks) hPosStrip hNorm1 hOuts1 hDstM1 hPackCopy
          have hOutM_st1 : MultiOutputBandMatch out0 outputs vEnvFull vEnv y0 y1 st1 := by
            rcases hOutM with ⟨y, hy, hCells⟩; exact ⟨y, hOutEq1.trans hy, hCells⟩
          have hOutM2 := multiOutputBandMatch_after_write hOutNd hAllOutsH hY01 hY1Le hOiLt hSpecEq hIdEq
            hDimsEq hOutH hFullLookupNd hOutM_st1 hOuts2 hPackDstV hPackDstM hPackEquiv hOutPres2
          obtain ⟨packSrc, hPackSrcV, hPackSrcEq, hSrcDisj, hSrcStDisj⟩ :=
            validateDagViewCopy_preserves_src hPosStrip hDstV hPackCopy hNotOut hPackEquiv
          have hNextInv : StripLiveStateMatch out0 hFull wFull vEnv1 inMap
              (if lastUse nd.outId > localIdx then
                (nd.outId, dst, { nd.outDims with h := y1 - y0 }, y0, y1) :: (stripLoc.filter fun e => lastUse e.1 > localIdx)
              else stripLoc.filter fun e => lastUse e.1 > localIdx) st2 := by
            refine ⟨hOuts2, fun v surf inD hm => ?_, fun v reg d lo hi hm => ?_⟩
            · have ⟨hc, hh, hw, t, htLu, hRead⟩ := hInv1WithNd.2.1 v surf inD hm
              exact ⟨hc, hh, hw, t, htLu, by simpa [ProgState.readBuf, hOutPres2.1] using hRead⟩
            · have hCase : (v = nd.outId ∧ reg = dst ∧ d = { nd.outDims with h := y1 - y0 } ∧ lo = y0 ∧ hi = y1) ∨
                  (v, reg, d, lo, hi) ∈ stripLoc.filter (fun e => lastUse e.1 > localIdx) := by
                split at hm
                · rcases List.mem_cons.mp hm with hEq | hm'
                  · cases hEq; exact Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩
                  · exact Or.inr hm'
                · exact Or.inr hm
              rcases hCase with ⟨hv, hreg, hd, hlo, hhi⟩ | hmPruned
              · subst v; subst reg; subst d; subst lo; subst hi
                have hSrcM2 := hFrame2 packSrc { nd.outDims with h := y1 - y0 }
                  (sliceTensor nd.outDims outT y0 y1 (hOutH.symm ▸ hOutHiLe))
                  hPackSrcV (memRegionEquiv_regionMatches hPackSrcEq hDstM1) hSrcDisj hSrcStDisj
                exact ⟨hOutLoHi, hOutHiLe, hDstV, nd.outDims, hOutH.symm ▸ hOutHiLe, outT, hOutH, rfl,
                  by simp [vEnv1, lookupDagVal], memRegionEquiv_regionMatches (memRegionEquiv_symm hPackSrcEq) hSrcM2⟩
              · have ⟨hlo, hhi, hRegV, fullD', hHi', t', hFull'H, hDEq, htLu, hRegM⟩ :=
                  hInv1Pruned.2.2 v reg d lo hi hmPruned
                have hMemLive : (v, reg, d, false) ∈ stripLocToLiveLoc (stripLoc.filter fun e => lastUse e.1 > localIdx) :=
                  List.mem_map.mpr ⟨(v, reg, d, lo, hi), hmPruned, rfl⟩
                refine ⟨hlo, hhi, hRegV, fullD', hHi', t', hFull'H, hDEq, htLu, ?_⟩
                subst hDEq
                exact hFrame2 reg { fullD' with h := hi - lo } (sliceTensor fullD' t' lo hi hHi') hRegV hRegM
                  (checkDisjointAll_elim hPackDisj v reg _ false hMemLive)
                  (checkStageDisjointAll_elim hPackStage v reg _ false hMemLive)
          obtain ⟨stFinal, tsRest, hSplitRest, hNextId, hRunRest, hInRest, hOutF⟩ :=
            validateMultiStripSteps_sound hFullGt1 hY01 hY1Le hOutNd hAllOutsH
              hRestV hDom1 hEvRest hNextInv hOutM2 hRestVal
          refine ⟨stFinal, task :: packTask :: tsRest, by simp [hSplitRest], by simp [hNextId]; omega, ?_,
            hInRest.trans (hOutPres2.1.trans hOutPres1.1), hOutF⟩
          simp only [Machine.runTasksFrom, hStep1, hStep2, bind, Except.bind]
          rw [show taskId + 1 + 1 = taskId + 2 by omega]; exact hRunRest
  | _, _, _, _, _, _, [], _, _, _ :: _, _, _, _, _, _, _, _, hVal
  | _, _, _, _, _, _, _ :: _, [], _, _, _, _, _, _, _, _, _, hVal
  | _, _, _, _, _, _, _ :: _, _ :: _, _, [], _, _, _, _, _, _, _, hVal => by cases hVal

private theorem initMultiDagEnv_dom_sd (desc : MultiDagAneDesc) (xs : desc.Inputs) (k : ValueId) :
    (lookupDagVal (initMultiDagEnv desc xs) k).isSome =
    (lookupShape (dagInputShapeEnv desc.inputs.toList) k).isSome := by
  rw [show desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) from
    List.ext_getElem (by simp) (by simp)]
  exact ofFn_dagEnv_dom_sd (fun i => desc.inputs[i]) xs k

private theorem initMultiDagEnv_shapesMatch_sd (desc : MultiDagAneDesc) (xs : desc.Inputs) :
    EnvShapesMatch (dagInputShapeEnv desc.inputs.toList) (initMultiDagEnv desc xs) := by
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims)
      (v : ValueId) (d : TensorDims),
      lookupShape (dagInputShapeEnv (List.ofFn f)) v = some d →
      ∃ t : Tensor UInt16 d,
        lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) v = some ⟨d, t⟩ := by
    intro n; induction n with
    | zero => intro _ _ _ _ hl; simp [List.ofFn, dagInputShapeEnv, lookupShape] at hl
    | succ _ ih =>
      intro f g v d hl
      rw [List.ofFn_succ, dagInputShapeEnv, lookupShape] at hl; rw [List.ofFn_succ, lookupDagVal]
      by_cases hEq : (f 0).id == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢; subst hl; exact ⟨g 0, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢; exact ih (fun i => f i.succ) (fun i => g i.succ) v d hl
  intro v d hl
  rw [show desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) from
    List.ext_getElem (by simp) (by simp)] at hl
  exact hAux (fun i => desc.inputs[i]) xs v d hl

private theorem validateMultiStripLoop_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {desc : MultiDagAneDesc} {radii : Array Nat} {inMap : StripInputMap}
    {lastUse : ValueId → Nat} {hFull wFull hOut sCount totalTasks : Nat}
    {xs : desc.Inputs} {envFinal : List (ValueId × TensorDims)} {vEnvOut : DagEnv}
    (hFullGt1 : 1 < hFull) (hOutGe1 : 1 ≤ hOut) (hSCountEq : sCount = ceilDiv hFull hOut)
    (hOutNd : (desc.outputs.toList.map (·.id)).Nodup)
    (hAllOutsH : ∀ j : Fin desc.outputs.size, desc.outputs[j].dims.h = hFull)
    (hOutsNone0 : ∀ j : Fin desc.outputs.size, lookupShape (dagInputShapeEnv desc.inputs.toList) desc.outputs[j].id = none)
    (hNodesV : DagNodesValid (dagInputShapeEnv desc.inputs.toList) desc.nodes.toList envFinal)
    (hEvOut : evalDagNodes (initMultiDagEnv desc xs) desc.nodes.toList = some vEnvOut) :
    ∀ (rem s taskId : Nat) (tasks : List DecodedTask) (st : ProgState),
      rem = sCount - s →
      StripInputMatch hFull wFull (initMultiDagEnv desc xs) inMap st →
      MultiOutputBandMatch out0 desc.outputs vEnvOut (initMultiDagEnv desc xs)
        (min hFull (s * hOut)) (min hFull (s * hOut)) st →
      validateMultiStripLoop hwx info out0 desc radii inMap lastUse hFull wFull hOut sCount totalTasks
        s taskId tasks = .ok () →
      ∃ stFinal,
        Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        MultiOutputBandMatch out0 desc.outputs vEnvOut vEnvOut
          (min hFull (sCount * hOut)) (min hFull (sCount * hOut)) stFinal
  | 0, s, _, tasks, st, hRem, _, hOutM, hLoop => by
    have hsGe : sCount ≤ s := by omega
    unfold validateMultiStripLoop at hLoop; simp only [hsGe, ↓reduceIte] at hLoop
    have hEmpty := guardOk_ok_dag hLoop
    have hNil : tasks = [] := by cases tasks with | nil => rfl | cons _ _ => simp at hEmpty
    subst hNil
    have hMinEq : min hFull (s * hOut) = min hFull (sCount * hOut) := by
      have h1 : hFull ≤ sCount * hOut := hSCountEq ▸ ceilDiv_mul_ge hOutGe1
      have h2 : sCount * hOut ≤ s * hOut := Nat.mul_le_mul_right hOut hsGe; omega
    rcases hOutM with ⟨y, hy, hCells⟩
    refine ⟨st, rfl, y, hy, fun oi t htLu ch r col hCond => hCells oi t htLu ch r col <| Or.inl ?_⟩
    rw [hMinEq]; rcases hCond with h | ⟨_, h⟩ <;> exact h
  | rem + 1, s, taskId, tasks, st, hRem, hInM, hOutM, hLoop => by
    have hsLt : s < sCount := by omega
    unfold validateMultiStripLoop at hLoop; simp only [show ¬(s ≥ sCount) by omega, ↓reduceIte] at hLoop
    obtain ⟨hBandOk, hLoop⟩ := guard_bind hLoop; simp only [Bool.and_eq_true, decide_eq_true_eq] at hBandOk
    obtain ⟨⟨_, _⟩, _, hLoop⟩ := except_bind_ok_dag hLoop; dsimp only at hLoop
    obtain ⟨_, hLoop⟩ := guard_bind hLoop
    obtain ⟨⟨nextTaskId, remTasks⟩, hStripSteps, hRestLoop⟩ := except_bind_ok_dag hLoop; dsimp only at hRestLoop
    let y0 := (stripOutBand hFull hOut s).1; let y1 := (stripOutBand hFull hOut s).2
    have hy0Lt : s * hOut < hFull := stripOutBand_lt_full hOutGe1 (hSCountEq ▸ hsLt)
    have hMinPrev : min hFull (s * hOut) = y0 := Nat.min_eq_right (by omega)
    have hInv0 : StripLiveStateMatch out0 hFull wFull (initMultiDagEnv desc xs) inMap [] st :=
      ⟨⟨hOutM.choose, hOutM.choose_spec.1⟩, hInM, fun _ _ _ _ _ hm => by cases hm⟩
    have hOutM0 : MultiOutputBandMatch out0 desc.outputs vEnvOut (initMultiDagEnv desc xs) y0 y1 st := by
      rcases hOutM with ⟨y, hy, hCells⟩
      refine ⟨y, hy, fun oi t htLu ch r col hCond => ?_⟩
      rcases hCond with hLt0 | ⟨hSome0, _⟩
      · exact hCells oi t htLu ch r col (Or.inl (hMinPrev.symm ▸ hLt0))
      · have hDom0 := initMultiDagEnv_dom_sd desc xs desc.outputs[oi].id
        rw [hOutsNone0 oi, hSome0] at hDom0; cases hDom0
    obtain ⟨stAfter, tsConsumed, hSplit, hNextEq, hRunStrip, hInAfter, hOutAfter⟩ :=
      validateMultiStripSteps_sound hFullGt1 hBandOk.1 hBandOk.2 hOutNd hAllOutsH
        hNodesV (initMultiDagEnv_dom_sd desc xs) hEvOut hInv0 hOutM0 hStripSteps
    have hInNext : StripInputMatch hFull wFull (initMultiDagEnv desc xs) inMap stAfter := fun v surf inD hm =>
      let ⟨hc, hh, hw, t, htLu, hRead⟩ := hInM v surf inD hm
      ⟨hc, hh, hw, t, htLu, by simpa [ProgState.readBuf, hInAfter] using hRead⟩
    have hMinNext : min hFull ((s + 1) * hOut) = y1 := by
      rw [show (s + 1) * hOut = s * hOut + hOut by rw [Nat.add_mul, Nat.one_mul]]; rfl
    have hOutNext : MultiOutputBandMatch out0 desc.outputs vEnvOut (initMultiDagEnv desc xs)
        (min hFull ((s + 1) * hOut)) (min hFull ((s + 1) * hOut)) stAfter := by
      rcases hOutAfter with ⟨y', hy', hCells'⟩
      refine ⟨y', hy', fun oi t htLu ch r col hCond => hCells' oi t htLu ch r col (Or.inr ⟨by rw [htLu]; rfl, ?_⟩)⟩
      rw [hMinNext] at hCond; rcases hCond with h | ⟨_, h⟩ <;> exact h
    obtain ⟨stFinal, hRunRest, hOutFinal⟩ :=
      validateMultiStripLoop_sound hFullGt1 hOutGe1 hSCountEq hOutNd hAllOutsH hOutsNone0
        hNodesV hEvOut rem (s + 1) nextTaskId remTasks stAfter (by omega) hInNext hOutNext hRestLoop
    refine ⟨stFinal, ?_, hOutFinal⟩
    rw [hSplit, runTasksFrom_append_dag, hRunStrip]; simp only [bind, Except.bind, ← hNextEq]; exact hRunRest

private theorem multiStrip_unpack_header
    {aneIn aneOut : AneProgram} {hwx : ByteArray} {info : HwxInfo} {strict : Bool}
    {desc : MultiDagAneDesc}
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hVal : validateMultiStripDagHwx aneIn aneOut hwx info strict = .ok ()) :
    ∃ (out0Spec : DagAneOutput) (text : ByteArray) (tasks : Array DecodedTask) (out0 : ValidatedSurface)
      (inMap : StripInputMap) (radii : Array Nat),
      1 ≤ aneOut.stripHeight ∧
      1 < out0Spec.dims.h ∧
      aneOut.stripCount = ceilDiv out0Spec.dims.h aneOut.stripHeight ∧
      (desc.outputs.toList.map (·.id)).Nodup ∧
      (∀ oi : Fin desc.outputs.size, desc.outputs[oi].dims.h = out0Spec.dims.h ∧ desc.outputs[oi].dims.w = out0Spec.dims.w) ∧
      readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text ∧
      decodeTaskStream info.target text = .ok tasks ∧
      1 ≤ tasks.size ∧
      (info.surfaces.filter (·.direction == .input)).size = desc.inputs.size ∧
      info.surfaces.filter (·.direction == .output) = #[out0] ∧
      decide ((info.surfaces.filter (·.direction == .input)).map (·.sect.addr)).toList.Nodup = true ∧
      decide ((info.surfaces.filter (·.direction == .output)).map (·.sect.addr)).toList.Nodup = true ∧
      initStripInputMap out0Spec.dims.h out0Spec.dims.w
        (info.surfaces.filter (·.direction == .input)).toList desc.inputs.toList = .ok inMap ∧
      validateMultiStripLoop hwx info out0 desc radii inMap (lastInStripUseOf desc.nodes.toList)
        out0Spec.dims.h out0Spec.dims.w aneOut.stripHeight aneOut.stripCount tasks.size 0 0 tasks.toList = .ok () := by
  unfold validateMultiStripDagHwx at hVal; rw [hDesc] at hVal
  obtain ⟨_, hVal⟩ := guard_bind hVal
  obtain ⟨_, hVal⟩ := guard_bind hVal
  obtain ⟨hOutGe1B, hVal⟩ := guard_bind hVal; have hOutGe1 : 1 ≤ aneOut.stripHeight := by simpa using hOutGe1B
  obtain ⟨hOutNdB, hVal⟩ := guard_bind hVal
  obtain ⟨out0Spec, _, hVal⟩ := reqSome_bind hVal
  obtain ⟨hFullOk, hVal⟩ := guard_bind hVal; simp only [Bool.and_eq_true, decide_eq_true_eq] at hFullOk
  obtain ⟨_, hOutsLoop, hVal⟩ := except_bind_ok_dag hVal
  rw [← Array.forIn_toList] at hOutsLoop
  have hAllOutsHW : ∀ oi : Fin desc.outputs.size,
      desc.outputs[oi].dims.h = out0Spec.dims.h ∧ desc.outputs[oi].dims.w = out0Spec.dims.w := by
    have hAll := forIn_list_except_yield_sd (fun _ _ h => by obtain ⟨_, h⟩ := guard_bind h; cases h; rfl)
      desc.outputs.toList hOutsLoop
    intro oi
    obtain ⟨hg, _⟩ := guard_bind (hAll desc.outputs[oi] (Array.getElem_mem_toList oi.isLt))
    simp only [Bool.and_eq_true, beq_iff_eq] at hg; exact hg
  obtain ⟨hSCountEqB, hVal⟩ := guard_bind hVal
  obtain ⟨text, hSlice, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨tasks, hDecode, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨hTGeB, hVal⟩ := guard_bind hVal
  obtain ⟨hInSzB, hVal⟩ := guard_bind hVal
  obtain ⟨hOutSzB, hVal⟩ := guard_bind hVal
  obtain ⟨hInNdB, hVal⟩ := guard_bind hVal
  obtain ⟨hOutNdSB, hVal⟩ := guard_bind hVal
  obtain ⟨out0, hOut0, hVal⟩ := reqSome_bind hVal
  have hAfterSpan :
      (do
        let inMap ← initStripInputMap out0Spec.dims.h out0Spec.dims.w
          (info.surfaces.filter (fun s : ValidatedSurface => s.direction == SurfaceDirection.input)).toList desc.inputs.toList
        let radii ← collectStripRadii out0Spec.dims.h out0Spec.dims.w desc.nodes
        let lastUse := lastInStripUseOf desc.nodes.toList
        validateMultiStripLoop hwx info out0 desc radii inMap lastUse
          out0Spec.dims.h out0Spec.dims.w aneOut.stripHeight aneOut.stripCount tasks.size 0 0 tasks.toList) = .ok () := by
    dsimp only at hVal; split at hVal <;> exact (guard_bind hVal).2
  obtain ⟨inMap, hInMap, hAfterSpan⟩ := except_bind_ok_dag hAfterSpan
  obtain ⟨radii, _, hLoop⟩ := except_bind_ok_dag hAfterSpan
  exact ⟨out0Spec, text, tasks, out0, inMap, radii, hOutGe1, hFullOk.1, beq_iff_eq.mp hSCountEqB,
    of_decide_eq_true hOutNdB, hAllOutsHW, hSlice, hDecode, by simpa using hTGeB, beq_iff_eq.mp hInSzB,
    filter_singleton_of_size_one_head (beq_iff_eq.mp hOutSzB) hOut0, hInNdB, hOutNdSB, hInMap, hLoop⟩

/-- Reusable Translation Validator soundness theorem for multi-output packed spatially H-stripped
    (`stripAxis = 2`, `stripCount > 1`, `outputs.size ≥ 1`) DAGs (`validateMultiStripDagHwx`). -/
theorem validateMultiStripDagHwx_sound
    (aneIn aneOut : AneProgram) (hwx : ByteArray) (info : HwxInfo)
    (strict : Bool := false)
    (desc : MultiDagAneDesc)
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hVal : validateMultiStripDagHwx aneIn aneOut hwx info strict = .ok ())
    (xs : desc.Inputs) :
    ∃ y, Machine.runProgram hwx info (desc.inputSurfaces xs) = .ok #[y] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h)
        (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) y ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  have hValid := extractMultiDagAne_valid hDesc
  obtain ⟨out0Spec, text, tasks, out0, inMap, radii, hOutGe1, hFullGt1, hSCountEq, hOutNd,
    hAllOutsHW, hSlice, hDecode, hTGe, hInSz, hOutsEq, hInNdB, hOutNdSB, hInMap, hLoop⟩ :=
    multiStrip_unpack_header hDesc hVal
  have ⟨hSpans, hInMapMem⟩ := initStripInputMap_props out0Spec.dims.h out0Spec.dims.w hInMap
  have hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup := by
    simpa using of_decide_eq_true hInNdB
  have hAllSurfSize := all_inputSurf_size_eq (xs := xs) hInSz hSpans
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  rcases hValid with ⟨_, _, _, _, hIdNd, hInPos, envFinal, hNodesV, hOutsSpec⟩
  obtain ⟨vEnvOut, hEvOut, hShapesOut⟩ := evalDagNodes_valid (initMultiDagEnv_shapesMatch_sd desc xs) hNodesV
  have hInM0 : StripInputMatch out0Spec.dims.h out0Spec.dims.w (initMultiDagEnv desc xs) inMap st0 :=
    strip_init_inputs_match hInSz hInNdList hIdNd hInPos hInMapMem
  have hOutM0 : MultiOutputBandMatch out0 desc.outputs vEnvOut (initMultiDagEnv desc xs)
      (min out0Spec.dims.h (0 * aneOut.stripHeight)) (min out0Spec.dims.h (0 * aneOut.stripHeight)) st0 :=
    ⟨Array.replicate (out0.span.toNat / 2) none, by simp [st0, hOutsEq],
      fun _ _ _ _ _ _ hCond => by rcases hCond with h | ⟨_, h⟩ <;> simp at h⟩
  obtain ⟨stFinal, hRunAll, ⟨y, hyEq, hAllRows⟩⟩ :=
    validateMultiStripLoop_sound hFullGt1 hOutGe1 hSCountEq hOutNd
      (fun j => (hAllOutsHW j).1) (fun j => (hOutsSpec desc.outputs[j] (Array.getElem_mem_toList j.isLt)).1)
      hNodesV hEvOut aneOut.stripCount 0 0 tasks.toList st0 (by omega) hInM0 hOutM0 hLoop
  rw [Nat.min_eq_left (hSCountEq ▸ ceilDiv_mul_ge hOutGe1)] at hAllRows
  refine ⟨y, ?_, fun oi ch r col => ?_⟩
  · exact strip_runProgram_of_runTasksFrom hSlice hDecode hTGe hInNdB hOutNdSB
      (by simp [MultiDagAneDesc.inputSurfaces, hInSz]) hAllSurfSize hRunAll hyEq
  · obtain ⟨tOut, htOutLu⟩ := hShapesOut desc.outputs[oi].id desc.outputs[oi].dims
      (hOutsSpec desc.outputs[oi] (Array.getElem_mem_toList oi.isLt)).2
    have hEvalEq : desc.evalTensor xs oi = some tOut := by
      unfold MultiDagAneDesc.evalTensor; rw [hEvOut]; dsimp only; rw [htOutLu]; simp
    have hEvalGet : desc.eval (extractMultiDagAne_valid hDesc) xs oi = tOut := by
      unfold MultiDagAneDesc.eval; simp [hEvalEq]
    rw [hEvalGet]
    exact hAllRows oi tOut htOutLu ch r col (Or.inl ((hAllOutsHW oi).1 ▸ r.isLt))

/-- When `validateMultiStripDagHwx` succeeds with `strict = true`, `aneIn` is guaranteed to be a
    `MultiDagAneProgram`. -/
theorem validateMultiStripDagHwx_strict_extract
    {aneIn aneOut : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hVal : validateMultiStripDagHwx aneIn aneOut hwx info true = .ok ()) :
    MultiDagAneProgram aneIn := by
  unfold validateMultiStripDagHwx at hVal
  cases hExt : extractMultiDagAne? aneIn with
  | none => simp [hExt] at hVal
  | some _ => simp [MultiDagAneProgram, hExt]

-- ============================================================================
-- 5. `compileAneProgram` Strip Gate & End-to-End Theorems
-- ============================================================================

/-- Soundness of `validateScratchDepDistFresh`: whenever `validateScratchDepDistFresh hwx info`
    succeeds and `verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)`,
    `ScratchDepDistFresh fps` holds. -/
theorem validateScratchDepDistFresh_sound
    {hwx : ByteArray} {info : HwxInfo}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    (hVal : validateScratchDepDistFresh hwx info = .ok ())
    (hFp : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)) :
    ScratchDepDistFresh fps := by
  unfold validateScratchDepDistFresh at hVal; rw [hFp] at hVal; simp only [bind, Except.bind] at hVal
  have hCheck : checkAllScratchDepDistFresh fps = true := by
    split at hVal
    · assumption
    · cases hVal
  intro i hi b hb hbRes hbWr p hp a ha haRes haPort haWr hOv
  have hbAll := List.all_eq_true.mp (List.all_eq_true.mp hCheck i (List.mem_range.mpr hi)) b hb
  unfold checkScratchReadDepDistFresh at hbAll
  simp only [show (b.resource != .scratch || b.isWrite) = false by rw [hbRes, hbWr]; rfl,
    Bool.false_eq_true, ↓reduceIte] at hbAll
  have haAll := List.all_eq_true.mp (List.all_eq_true.mp hbAll p (List.mem_range.mpr hp)) a ha
  simp only [show (a.resource == .scratch && a.port == .resDma && a.isWrite &&
      vIntervalsOverlap a.lo a.hi b.lo b.hi) = true by rw [haRes, haPort, haWr, hOv]; rfl,
    ↓reduceIte, Bool.and_eq_true] at haAll
  exact ⟨fun hbPort => by
           have h1 := haAll.1; rw [hbPort] at h1
           simp only [show (DramAccessPort.src1Dma == DramAccessPort.src1Dma) = true from rfl,
             ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.2,
         fun hbPort => by
           have h2 := haAll.2; rw [hbPort] at h2
           simp only [show (DramAccessPort.src2Dma == DramAccessPort.src2Dma) = true from rfl,
             ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h2; exact h2.2⟩

private theorem finalizeAneCompile_strict_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c = .ok (aneOut, cm)) :
    validateDonationsHwx aneIn cm = .ok () ∧
    validateScratchDepDistFresh cm.hwx cm.info = .ok () ∧
    validateNeMatmulKeepLive cm.hwx cm.info = .ok () ∧
    ((aneOut.stripCount = 1 ∧ validateMultiDagHwx aneIn cm.hwx cm.info true = .ok ()) ∨
     (aneOut.stripAxis = 2 ∧ aneOut.stripCount > 1 ∧
        validateMultiStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ()) ∨
     (aneOut.stripAxis = 3 ∧ aneOut.stripCount > 1 ∧
        validateWStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ())) := by
  unfold finalizeAneCompile at h
  have hAfter1 :
      (do
        validateDonationsHwx aneIn c
        validateScratchDepDistFresh c.hwx c.info
        validateNeMatmulKeepLive c.hwx c.info
        if a.stripCount == 1 then
          validateMultiDagHwx aneIn c.hwx c.info true
        else if a.stripAxis == 2 && a.stripCount > 1 && c.verifySummary.total > aneIn.graph.nodes.size then
          validateMultiStripDagHwx aneIn a c.hwx c.info true
        else if a.stripAxis == 3 && a.stripCount > 1 && c.verifySummary.total > aneIn.graph.nodes.size then
          validateWStripDagHwx aneIn a c.hwx c.info true
        else
          throw s!"verified compile: unsupported strip/task configuration (stripAxis={a.stripAxis}, stripCount={a.stripCount}, total={c.verifySummary.total}, nodes={aneIn.graph.nodes.size})"
        pure (a, c)) = .ok (aneOut, cm) := by
    by_cases h1 : (c.verifySummary.total == 1) = true
    · simp only [h1, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := except_bind_ok_dag h; obtain ⟨_, _, h⟩ := except_bind_ok_dag h; exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h; exact h
  obtain ⟨_, hDon, hAfter1⟩ := except_bind_ok_dag hAfter1
  obtain ⟨_, hDepFresh, hAfter1⟩ := except_bind_ok_dag hAfter1
  obtain ⟨_, hKeepLive, hAfter1⟩ := except_bind_ok_dag hAfter1
  split at hAfter1
  · rename_i h1; obtain ⟨_, hVal, hPure⟩ := except_bind_ok_dag hAfter1; cases hPure
    exact ⟨hDon, hDepFresh, hKeepLive, Or.inl ⟨beq_iff_eq.mp h1, hVal⟩⟩
  · split at hAfter1
    · rename_i h2; obtain ⟨_, hVal, hPure⟩ := except_bind_ok_dag hAfter1; cases hPure
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
      exact ⟨hDon, hDepFresh, hKeepLive, Or.inr (Or.inl ⟨h2.1.1, h2.1.2, hVal⟩)⟩
    · split at hAfter1
      · rename_i h3; obtain ⟨_, hVal, hPure⟩ := except_bind_ok_dag hAfter1; cases hPure
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h3
        exact ⟨hDon, hDepFresh, hKeepLive, Or.inr (Or.inr ⟨h3.1.1, h3.1.2, hVal⟩)⟩
      · obtain ⟨_, hE, _⟩ := except_bind_ok_dag hAfter1; cases hE

/-- Fail-closed gate: every `.ok (aneOut, cm)` returned by `compileAneProgram aneIn`
    has passed `validateDonationsHwx`, `validateScratchDepDistFresh`, `validateNeMatmulKeepLive`,
    AND one of the three strict multi-output validators (`validateMultiDagHwx`,
    `validateMultiStripDagHwx`, or `validateWStripDagHwx`). -/
theorem compileAneProgram_strict_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm)) :
    validateDonationsHwx aneIn cm = .ok () ∧
    validateScratchDepDistFresh cm.hwx cm.info = .ok () ∧
    validateNeMatmulKeepLive cm.hwx cm.info = .ok () ∧
    ((aneOut.stripCount = 1 ∧ validateMultiDagHwx aneIn cm.hwx cm.info true = .ok ()) ∨
     (aneOut.stripAxis = 2 ∧ aneOut.stripCount > 1 ∧
        validateMultiStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ()) ∨
     (aneOut.stripAxis = 3 ∧ aneOut.stripCount > 1 ∧
        validateWStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ())) := by
  unfold compileAneProgram at h
  obtain ⟨_, _, h⟩ := except_bind_ok_dag h
  cases stripMode <;> dsimp only at h
  all_goals
    repeat
      first
        | exact finalizeAneCompile_strict_sound h
        | (cases h; exact finalizeAneCompile_strict_sound ‹_›)
        | (obtain ⟨_, _, h⟩ := except_bind_ok_dag h)
        | split at h

private theorem extractDagAne_to_multi_sd {prog : AneProgram} {desc : DagAneDesc}
    (h : extractDagAne? prog = some desc) :
    extractMultiDagAne? prog = some {
      inputs := desc.inputs
      nodes := desc.nodes
      outputs := #[{ id := desc.outId, dims := desc.outDims }]
    } := by
  unfold extractDagAne? at h; unfold extractMultiDagAne?
  split at h; · cases h
  split at h; · cases h
  rename_i _ hSz
  cases hOuts : prog.graph.outputs.toList with
  | nil => rw [hOuts] at h; cases h
  | cons outId tl =>
    cases tl with
    | cons _ _ => rw [hOuts] at h; cases h
    | nil =>
      rw [hOuts] at h
      have hOutSz : prog.graph.outputs.size = 1 := by simpa using congrArg List.length hOuts
      have hCond : (prog.graph.nodes.size < 1 || prog.graph.inputs.size < 1 ||
          prog.graph.inputs.size > 3 || prog.graph.outputs.size < 1) = false := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hSz
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      cases hIn : extractDagInputs prog.graph.inputs.toList with
      | none => rw [hIn] at h; cases h
      | some inps =>
        rw [hIn] at h; dsimp only at h ⊢
        cases hNd : extractDagNodes (dagInputShapeEnv inps) prog.graph.nodes.toList with
        | none => rw [hNd] at h; cases h
        | some pair =>
          rcases pair with ⟨dNodes, envFinal⟩; rw [hNd] at h; dsimp only at h ⊢
          split at h; · cases h
          split at h; · cases h
          rename_i hNotIn0
          cases hLu : lookupShape envFinal outId with
          | none => rw [hLu] at h; cases h
          | some outDims => rw [hLu] at h; cases h; simp [extractDagOutputs, hNotIn0, hLu]

/-- End-to-end soundness of C2's `compileAneProgram` with Spatial H-Strip Splitting
    (`StripMode.off`, `StripMode.fixed`, `StripMode.auto`, `stripAxis = 2`, `stripCount ≥ 1`). -/
theorem backend_strip_dag_sound : Vane.Spec.S_c2_strip_dag := by
  intro aneIn stripMode allowW aneOut cm hComp hAxis hGe1 htot hDag xs
  by_cases h1 : aneOut.stripCount = 1
  · have htot1 : cm.verifySummary.total = aneIn.graph.nodes.size := by
      rw [h1, Nat.one_mul] at htot; exact htot
    exact backend_dag_sound aneIn stripMode allowW aneOut cm hComp htot1 hDag xs
  · have hGt1 : aneOut.stripCount > 1 := by omega
    obtain ⟨_, _, _, hBranch⟩ := compileAneProgram_strict_validated aneIn stripMode allowW aneOut cm hComp
    have hStripVal : validateMultiStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok () := by
      rcases hBranch with ⟨hC1, _⟩ | ⟨_, _, hVal⟩ | ⟨hA3, _, _⟩
      · omega
      · exact hVal
      · omega
    have hExt : extractDagAne? aneIn = some (dagAneDesc aneIn hDag) := (Option.some_get hDag).symm
    let mdesc : MultiDagAneDesc := {
      inputs := (dagAneDesc aneIn hDag).inputs
      nodes := (dagAneDesc aneIn hDag).nodes
      outputs := #[{ id := (dagAneDesc aneIn hDag).outId, dims := (dagAneDesc aneIn hDag).outDims }]
    }
    have hExtM : extractMultiDagAne? aneIn = some mdesc := extractDagAne_to_multi_sd hExt
    obtain ⟨y, hRun, hOut⟩ := validateMultiStripDagHwx_sound aneIn aneOut cm.hwx cm.info true mdesc hExtM hStripVal xs
    refine ⟨y, hRun, fun ch r col => ?_⟩
    have h0 := hOut ⟨0, by simp [mdesc]⟩ ch r col
    rw [packedOutOffset_zero] at h0
    have hEvalEq : mdesc.eval (extractMultiDagAne_valid hExtM) xs ⟨0, by simp [mdesc]⟩ ch r col =
        dagAneSem aneIn hDag xs ch r col := by
      unfold MultiDagAneDesc.eval MultiDagAneDesc.evalTensor dagAneSem DagAneDesc.eval DagAneDesc.evalTensor
      simp [mdesc, initMultiDagEnv, initDagEnv]
    rw [hEvalEq] at h0
    simpa [elemAt, elem, dagAneOutDims, mdesc] using h0

/-- Unfolded monomorphic form of `backend_strip_dag_sound` (registered in `Test/Audit.lean`). -/
theorem s_c2_strip_dag_unfolded :
    ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
      (aneOut : AneProgram) (cm : CompiledMachineProgram),
      compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm) →
      aneOut.stripAxis = 2 →
      aneOut.stripCount ≥ 1 →
      cm.verifySummary.total = aneOut.stripCount * aneIn.graph.nodes.size →
      (h : DagAneProgram aneIn) →
      ∀ (xs : DagAneInputs aneIn h),
        ∃ y, Machine.runProgram cm.hwx cm.info (dagAneInputSurfaces aneIn h xs) = .ok #[y] ∧
          ∀ (ch : Fin (dagAneOutDims aneIn h).c) (r : Fin (dagAneOutDims aneIn h).h)
            (col : Fin (dagAneOutDims aneIn h).w),
            elem (dagAneOutDims aneIn h) y ch r col = some (dagAneSem aneIn h xs ch r col) :=
  backend_strip_dag_sound

private theorem e2e_strict_core_pipeline
    {g0 : SSAGraph CoreOp} {fuel : Nat} {env : Env UInt16} {ysCore : List (TensorVal UInt16)}
    (hwf0 : WellFormed g0)
    (hEval0 : evalCoreFp16Outputs g0 env = some ysCore) :
    evalCoreFp16Outputs (viewSimplify (dce g0) fuel) env = some ysCore :=
  evalCoreFp16Outputs_viewSimplify (dce g0) (wellFormed_dce g0 hwf0) fuel env ysCore
    (evalCoreFp16Outputs_dce g0 hwf0 env ysCore hEval0)

private theorem e2e_strict_run_dispatch
    {aneProg aneOut : AneProgram} {cm : CompiledMachineProgram}
    {desc : MultiDagAneDesc} {xs : desc.Inputs}
    (hExt : extractMultiDagAne? aneProg = some desc)
    (hBranch :
      (aneOut.stripCount = 1 ∧ validateMultiDagHwx aneProg cm.hwx cm.info true = .ok ()) ∨
      (aneOut.stripAxis = 2 ∧ aneOut.stripCount > 1 ∧
        validateMultiStripDagHwx aneProg aneOut cm.hwx cm.info true = .ok ()) ∨
      (aneOut.stripAxis = 3 ∧ aneOut.stripCount > 1 ∧
        validateWStripDagHwx aneProg aneOut cm.hwx cm.info true = .ok ()))
    (hNonNaN : aneOut.stripAxis = 3 →
      ∀ (ii : Fin desc.inputs.size) (ch : Fin desc.inputs[ii].dims.c)
        (r : Fin desc.inputs[ii].dims.h) (col : Fin desc.inputs[ii].dims.w),
        isF16NaN (xs ii ch r col) = false)
    (hInputsNorm : desc.needsInputNeNorm = true →
      ∀ (ii : Fin desc.inputs.size) (ch : Fin desc.inputs[ii].dims.c)
        (r : Fin desc.inputs[ii].dims.h) (col : Fin desc.inputs[ii].dims.w),
        neNorm (xs ii ch r col) = xs ii ch r col) :
    ∃ yHwx,
      Machine.runProgram cm.hwx cm.info (desc.inputSurfaces xs) = .ok #[yHwx] ∧
      ∀ (oi : Fin desc.outputs.size) (ch : Fin desc.outputs[oi].dims.c)
        (r : Fin desc.outputs[oi].dims.h) (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) yHwx ch r col =
          some (desc.eval (extractMultiDagAne_valid hExt) xs oi ch r col) := by
  rcases hBranch with ⟨_, hMultiVal⟩ | ⟨_, _, hStripVal⟩ | ⟨hAxis3, _, hWStripVal⟩
  · exact validateMultiDagHwx_sound aneProg cm.hwx cm.info true desc hExt hMultiVal xs hInputsNorm
  · exact validateMultiStripDagHwx_sound aneProg aneOut cm.hwx cm.info true desc hExt hStripVal xs
  · exact validateWStripDagHwx_sound aneProg aneOut cm.hwx cm.info true desc hExt hWStripVal xs (hNonNaN hAxis3)

private theorem packedOutOffset_congr_dims
    {outs1 outs2 : Array DagAneOutput}
    (hSz : outs1.size = outs2.size)
    (hDims : ∀ i : Fin outs2.size, (outs1[i.val]'(hSz.symm ▸ i.isLt)).dims = outs2[i].dims) :
    ∀ k, k ≤ outs2.size → packedOutOffset outs1 k = packedOutOffset outs2 k := by
  intro k hk
  induction k with
  | zero => rw [packedOutOffset_zero, packedOutOffset_zero]
  | succ m ih =>
    rw [packedOutOffset_succ (by omega), packedOutOffset_succ (by omega), ih (by omega), hDims ⟨m, by omega⟩]
    simp only [Fin.getElem_fin]

private theorem strict_donated_cellNone
    {aneProg : AneProgram} {desc : MultiDagAneDesc}
    {hwx : ByteArray} {info : HwxInfo} {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    {xs : desc.Inputs} {yHwx : Machine.Surface UInt16}
    (hDesc : extractMultiDagAne? aneProg = some desc)
    (hDon : validateDonationsHwxRaw aneProg hwx info machineDonations = .ok ())
    (hFp : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps))
    (hElems : ∀ (oi : Fin desc.outputs.size)
      (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h) (col : Fin desc.outputs[oi].dims.w),
      elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) yHwx ch r col =
        some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col)) :
    ∀ inIdx outIdx, (inIdx, outIdx) ∈ aneProg.donations.toList →
      ∀ idx, yHwx.getD idx none = none →
        (desc.inputSurfaces xs)[inIdx]!.getD idx none = none := by
  intro inIdx outIdx hMem idx hNone
  rcases validateDonationsHwxRaw_elim hDon hFp with ⟨hEmpty, _⟩ | hSingle
  · simp [hEmpty] at hMem
  · rcases hSingle with ⟨_, _, hDesc', _, hDonList, _, _, _, _, hinD', _, houtD', _, hDimsEq, _⟩
    rw [hDesc] at hDesc'; cases hDesc'
    rw [hDonList, List.mem_singleton, Prod.mk.injEq] at hMem; rcases hMem with ⟨rfl, rfl⟩
    rw [show (desc.inputSurfaces xs)[inIdx]! = surfaceOf desc.inputs[inIdx].dims (xs ⟨inIdx, hinD'⟩) by
      simp [MultiDagAneDesc.inputSurfaces, getElem!_pos, hinD']]
    have hDefIn : ∀ (ch : Fin desc.inputs[inIdx].dims.c) (r : Fin desc.inputs[inIdx].dims.h)
        (col : Fin desc.inputs[inIdx].dims.w), (elem desc.inputs[inIdx].dims yHwx ch r col).isSome = true := by
      rw [hDimsEq]; intro ch r col
      have hE := hElems ⟨0, houtD'⟩ ch r col; rw [packedOutOffset_zero, elemAt_zero_eq_elem] at hE
      exact Option.isSome_iff_exists.mpr ⟨_, hE⟩
    exact surfaceOf_none_outside_defined (xs ⟨inIdx, hinD'⟩) hDefIn idx hNone

private theorem e2e_strict_map_outputs
    {g2 : SSAGraph CoreOp} {aneProg : AneProgram}
    {hCore : MultiCoreDagGraph g2} {hDag : MultiDagAneProgram aneProg}
    {ysCore : List (TensorVal UInt16)}
    {xs : (multiDagAneDesc aneProg hDag).Inputs} {yHwx : Machine.Surface UInt16}
    (hExtA : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hDag))
    (hOutSz : (multiDagAneDesc aneProg hDag).outputs.size = (multiCoreDagOuts g2 hCore).size)
    (hDims : ∀ oi : Fin (multiCoreDagOuts g2 hCore).size,
      ((multiDagAneDesc aneProg hDag).outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims =
        (multiCoreDagOuts g2 hCore)[oi].dims)
    (hLen : ysCore.length = (multiCoreDagOuts g2 hCore).size)
    (hHwxEq : ∀ (oi : Fin (multiDagAneDesc aneProg hDag).outputs.size)
      (ch : Fin (multiDagAneDesc aneProg hDag).outputs[oi].dims.c)
      (r : Fin (multiDagAneDesc aneProg hDag).outputs[oi].dims.h)
      (col : Fin (multiDagAneDesc aneProg hDag).outputs[oi].dims.w),
      elemAt (multiDagAneDesc aneProg hDag).outputs[oi].dims
        (packedOutOffset (multiDagAneDesc aneProg hDag).outputs oi.val) yHwx ch r col =
        some ((multiDagAneDesc aneProg hDag).eval (extractMultiDagAne_valid hExtA) xs oi ch r col))
    (hOutAll : ∀ oi : Fin (multiCoreDagOuts g2 hCore).size,
      let outSpec := (multiCoreDagOuts g2 hCore)[oi]
      let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
      ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
        ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
          (multiDagAneDesc aneProg hDag).eval (multiDagAneDesc_valid aneProg hDag) xs
            ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
            ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
            ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
            ⟨col.val, (hDims oi).symm ▸ col.isLt⟩ =
          yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
            flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) :
    ∀ (oi : Fin (multiCoreDagOuts g2 hCore).size),
      let outSpec := (multiCoreDagOuts g2 hCore)[oi]
      let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
      let byteOff := packedOutOffset (multiCoreDagOuts g2 hCore) oi.val
      ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
        ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
          elemAt outSpec.dims byteOff yHwx ch r col =
            some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
              flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) := by
  intro oi; obtain ⟨hsh, hCoreElem⟩ := hOutAll oi; refine ⟨hsh, fun ch r col => ?_⟩
  let aDesc := multiDagAneDesc aneProg hDag
  let oiA : Fin aDesc.outputs.size := ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
  have hDimOi : aDesc.outputs[oiA].dims = (multiCoreDagOuts g2 hCore)[oi].dims := by simpa [aDesc, oiA] using hDims oi
  have h1 := hHwxEq oiA ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩
    ⟨r.val, by rw [hDimOi]; exact r.isLt⟩ ⟨col.val, by rw [hDimOi]; exact col.isLt⟩
  have hEvalEq : aDesc.eval (extractMultiDagAne_valid hExtA) xs oiA
      ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩ ⟨r.val, by rw [hDimOi]; exact r.isLt⟩
      ⟨col.val, by rw [hDimOi]; exact col.isLt⟩ =
      (ysCore[oi.val]'(hLen.symm ▸ oi.isLt)).data
        ⟨flatIdx4D (multiCoreDagOuts g2 hCore)[oi].dims ch.val r.val col.val,
          flatIdx4D_lt_of_logicalToDims hsh ch r col⟩ := by simpa [aDesc, oiA] using hCoreElem ch r col
  rw [hEvalEq] at h1
  have hOffEq := packedOutOffset_congr_dims hOutSz hDims oi.val (by omega)
  have hElemEq : elemAt (multiCoreDagOuts g2 hCore)[oi].dims
      (packedOutOffset (multiCoreDagOuts g2 hCore) oi.val) yHwx ch r col =
      elemAt aDesc.outputs[oiA].dims (packedOutOffset aDesc.outputs oiA.val) yHwx
        ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩ ⟨r.val, by rw [hDimOi]; exact r.isLt⟩
        ⟨col.val, by rw [hDimOi]; exact col.isLt⟩ := by
    unfold elemAt; dsimp only [oiA]; let cv := ch.val; let rv := r.val; let colv := col.val
    change yHwx.getD ((packedOutOffset (multiCoreDagOuts g2 hCore) oi.val +
        surfOffset (multiCoreDagOuts g2 hCore)[oi].dims cv rv colv) / 2) none =
      yHwx.getD ((packedOutOffset aDesc.outputs oi.val + surfOffset aDesc.outputs[oiA].dims cv rv colv) / 2) none
    rw [hDimOi, hOffEq]
  rw [hElemEq, h1]

private theorem compileAneProgram_strict_bundle
    {aneIn aneOut : AneProgram} {stripMode : StripMode} {allowW : Bool} {cm : CompiledMachineProgram}
    (hComp : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm)) :
    ∃ summary fps,
      verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
      fps.size = cm.verifySummary.total ∧
      validateDonationsHwxRaw aneIn cm.hwx cm.info
        (cm.machine.donations.map fun d => (d.inputSurfIdx, d.outputSurfIdx)) = .ok () ∧
      ScratchDepDistFresh fps ∧
      cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneIn.donations ∧
      ((aneOut.stripCount = 1 ∧ validateMultiDagHwx aneIn cm.hwx cm.info true = .ok ()) ∨
       (aneOut.stripAxis = 2 ∧ aneOut.stripCount > 1 ∧
          validateMultiStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ()) ∨
       (aneOut.stripAxis = 3 ∧ aneOut.stripCount > 1 ∧
          validateWStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok ())) := by
  obtain ⟨summary, fps, hFp, hSz, _, _, _⟩ := compileAneProgram_verifyFootprints aneIn stripMode allowW aneOut cm hComp
  obtain ⟨hDon, hDepFresh, _, hBranch⟩ := compileAneProgram_strict_validated aneIn stripMode allowW aneOut cm hComp
  unfold validateDonationsHwx at hDon
  have hDonEq : cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneIn.donations := by
    rcases validateDonationsHwxRaw_elim hDon hFp with ⟨hE1, hE2⟩ | ⟨_, _, _, hEq, _⟩
    · rw [hE1, hE2]
    · exact hEq
  exact ⟨summary, fps, hFp, hSz, hDon, validateScratchDepDistFresh_sound hDepFresh hFp, hDonEq, hBranch⟩

private theorem e2e_strict_core_direct_aux
    (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram)
    (hLower : lowerCoreToAne g opts = .ok aneProg)
    (hComp : compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm)) :
    ∃ (hCore : MultiCoreDagGraph g) (summary : TaskVerifySummary)
      (fps : Array VerifiedTaskFootprint),
      verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
      fps.size = cm.verifySummary.total ∧
      ScratchDepDistFresh fps ∧
      cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneProg.donations ∧
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        (aneOut.stripAxis = 3 → EnvNonNaN env) →
        ((multiCoreDagDesc g hCore).needsInputNeNorm = true → EnvNeNorm env) →
        evalCoreFp16Outputs g env = some ysCore →
        ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
          multiCoreInputSurfaces g hCore env = some inSurfs ∧
          (∀ (tr : List MicroOp) (stEnd : ConcState),
            ConcTrace fps initConcState tr stEnd →
            allDone fps.size stEnd →
            runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx] ∧
            runProgramConcurrentDonated cm.hwx cm.info aneProg.donations.toList inSurfs tr = .ok #[yHwx]) ∧
          ∃ (hLen : ysCore.length = (multiCoreDagOuts g hCore).size),
            ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
              let outSpec := (multiCoreDagOuts g hCore)[oi]
              let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
              let byteOff := packedOutOffset (multiCoreDagOuts g hCore) oi.val
              ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                  elemAt outSpec.dims byteOff yHwx ch r col =
                    some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                      flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) := by
  have hCore := lowerCoreToAne_strict_multiCoreDag g opts aneProg hLower
  obtain ⟨summary, fps, hFp, hSz, hDon, hScratchFresh, hDonEq, hBranch⟩ := compileAneProgram_strict_bundle hComp
  refine ⟨hCore, summary, fps, hFp, hSz, hScratchFresh, hDonEq, fun env ysCore hNonNaN hNeNorm hEval => ?_⟩
  obtain ⟨hDag, hOutSz, hDims, hNormImpl, hLow⟩ := lowerCoreToAne_multi_sound g opts aneProg hCore hLower
  obtain ⟨xs, hLen, hSurfs, hNonNaNxs, hNeNormXs, hOutAll⟩ := hLow env ysCore hNeNorm hEval
  have hExtA : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hDag) := (Option.some_get hDag).symm
  obtain ⟨yHwx, hRun, hHwxEq⟩ :=
    e2e_strict_run_dispatch hExtA hBranch (fun h3 => hNonNaNxs (hNonNaN h3))
      (fun hA => hNeNormXs (hNeNorm (hNormImpl hA)))
  exact ⟨(multiDagAneDesc aneProg hDag).inputSurfaces xs, yHwx, hSurfs,
    fun _ _ hTr hDone => runProgramConcurrentDonated_eq_runProgram hDon hFp hRun
      (strict_donated_cellNone hExtA hDon hFp hHwxEq) hTr hDone,
    hLen, e2e_strict_map_outputs hExtA hOutSz hDims hLen hHwxEq hOutAll⟩

private theorem e2e_core_to_hwx_strip_donated_aux
    (g2 : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram)
    (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint)
    (hCore : CoreDagGraph g2)
    (hLower : lowerCoreToAne g2 opts = .ok aneProg)
    (hComp : compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm))
    (hAxis : aneOut.stripAxis = 2)
    (hFp : verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps))
    (env : Env UInt16) (yCore : TensorVal UInt16)
    (hev2 : evalCoreFp16Outputs g2 env = some [yCore]) :
    ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
      coreInputSurfaces g2 hCore env = some inSurfs ∧
      (∀ (tr : List MicroOp) (stEnd : ConcState),
        ConcTrace fps initConcState tr stEnd →
        allDone fps.size stEnd →
        runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx]) ∧
      ∃ (hsh : yCore.shape = [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w]),
        ∀ (ch : Fin (coreDagOutDims g2 hCore).c)
          (r : Fin (coreDagOutDims g2 hCore).h)
          (col : Fin (coreDagOutDims g2 hCore).w),
          elem (coreDagOutDims g2 hCore) yHwx ch r col =
            some (yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
              hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩) := by
  have hExtCore : extractCoreDag? g2 = some (coreDagDesc g2 hCore) := (Option.some_get hCore).symm
  obtain ⟨hExtMultiCore, hNoNormCore⟩ := extractCoreDag_to_multi hExtCore
  obtain ⟨hMultiCore, summary', fps', hFp', _, _, _, hRun⟩ :=
    e2e_strict_core_direct_aux g2 opts stripMode allowW aneProg aneOut cm hLower hComp
  have hPairEq : (summary', fps') = (summary, fps) := Except.ok.inj (hFp'.symm.trans hFp)
  have hFpsEq : fps' = fps := congrArg Prod.snd hPairEq; subst hFpsEq
  have hMultiCoreDesc : multiCoreDagDesc g2 hMultiCore = {
      inputs := (coreDagDesc g2 hCore).inputs
      inputShapes := (coreDagDesc g2 hCore).inputs.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]
      nodes := (coreDagDesc g2 hCore).nodes
      outputs := #[{ id := (coreDagDesc g2 hCore).outId, dims := (coreDagDesc g2 hCore).outDims }]
    } := by unfold multiCoreDagDesc; simp [hExtMultiCore]
  have hNoNormMC : (multiCoreDagDesc g2 hMultiCore).needsInputNeNorm = false := by
    rw [hMultiCoreDesc]; exact hNoNormCore
  obtain ⟨inSurfs, yHwx, hSurfs, hConc, _, hAll⟩ :=
    hRun env [yCore] (fun h3 => by omega) (fun hT => absurd (hNoNormMC.symm.trans hT) (by decide)) hev2
  have hMC : multiCoreInputSurfaces g2 hMultiCore env = coreInputSurfaces g2 hCore env := by
    unfold multiCoreInputSurfaces coreInputSurfaces; rw [hMultiCoreDesc]; dsimp only
    rw [Array.toList_map, coreInputSurfacesLogicalList_4d _ env (extractCoreDag_inputs_pos hExtCore)]
  have h0Lt : 0 < (multiCoreDagOuts g2 hMultiCore).size := by simp [multiCoreDagOuts, hMultiCoreDesc]
  have hOutSpec0 : (multiCoreDagOuts g2 hMultiCore)[0]'h0Lt =
      { id := (coreDagDesc g2 hCore).outId, dims := (coreDagDesc g2 hCore).outDims } := by
    simp [multiCoreDagOuts, hMultiCoreDesc]
  obtain ⟨_, hElem0⟩ := hAll ⟨0, h0Lt⟩
  have hsh := extractCoreDag_out_shape_4d hExtCore hev2
  refine ⟨inSurfs, yHwx, hMC ▸ hSurfs, fun tr stEnd hTr hDone => (hConc tr stEnd hTr hDone).1, hsh, fun ch r col => ?_⟩
  have hE := hElem0 ⟨ch.val, by simpa [hOutSpec0, coreDagOutDims] using ch.isLt⟩
    ⟨r.val, by simpa [hOutSpec0, coreDagOutDims] using r.isLt⟩
    ⟨col.val, by simpa [hOutSpec0, coreDagOutDims] using col.isLt⟩
  rw [packedOutOffset_zero, elemAt_zero_eq_elem] at hE
  unfold elem at hE ⊢; simpa [hOutSpec0, coreDagOutDims] using hE

/-- Unbroken end-to-end CoreIR → CoreFuse → LayoutSelect → compileAneProgram (with Spatial H-Strip
    Splitting) → concrete 4-micro-op concurrent HWX execution soundness. -/
theorem e2e_core_to_hwx_strip_concurrent_sound : Vane.Spec.S_e2e_core_to_hwx_strip_concurrent := by
  intro g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 g2 hCore hLower hComp hAxis hGe1 hTot
  obtain ⟨summary, fps, hFp, hSz, _, _, _⟩ :=
    compileAneProgram_verifyFootprints aneProg stripMode allowW aneOut cm hComp
  refine ⟨summary, fps, hFp, hSz, fun env yCore hEval0 => ?_⟩
  have hev2 : evalCoreFp16Outputs g2 env = some [yCore] := e2e_strict_core_pipeline hwf0 hEval0
  cases hDon : aneProg.donations.isEmpty with
  | true =>
    obtain ⟨hDag, hDim, hLow⟩ := lowerCoreToAne_sound g2 opts aneProg hCore hLower hDon
    obtain ⟨xs, hsh, hSurfs, hDagEq⟩ := hLow env yCore hev2
    obtain ⟨yHwx, hRun, hHwxEq⟩ :=
      backend_strip_dag_sound aneProg stripMode allowW aneOut cm hComp hAxis hGe1 hTot hDag xs
    refine ⟨dagAneInputSurfaces aneProg hDag xs, yHwx, hSurfs,
      fun tr stEnd hTr hDone => runProgramConcurrent_eq_runProgram cm.hwx cm.info summary fps _ #[yHwx] hFp hRun tr stEnd hTr hDone,
      hsh, fun ch r col => ?_⟩
    have h1 := hHwxEq ⟨ch.val, hDim.symm ▸ ch.isLt⟩ ⟨r.val, hDim.symm ▸ r.isLt⟩ ⟨col.val, hDim.symm ▸ col.isLt⟩
    rw [hDagEq ⟨ch.val, hDim.symm ▸ ch.isLt⟩ ⟨r.val, hDim.symm ▸ r.isLt⟩ ⟨col.val, hDim.symm ▸ col.isLt⟩] at h1
    have hElemEq : elem (coreDagOutDims g2 hCore) yHwx ch r col =
        elem (dagAneOutDims aneProg hDag) yHwx ⟨ch.val, hDim.symm ▸ ch.isLt⟩
          ⟨r.val, hDim.symm ▸ r.isLt⟩ ⟨col.val, hDim.symm ▸ col.isLt⟩ := by
      unfold elem; dsimp only; rw [hDim]
    rw [hElemEq, h1]
  | false =>
    exact e2e_core_to_hwx_strip_donated_aux g2 opts stripMode allowW aneProg aneOut cm
      summary fps hCore hLower hComp hAxis hFp env yCore hev2

/-- Unfolded monomorphic form of `e2e_core_to_hwx_strip_concurrent_sound`
    (registered in `Test/Audit.lean`). -/
theorem s_e2e_core_to_hwx_strip_concurrent_unfolded :
    ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g0 →
      let g2 := viewSimplify (dce g0) fuel
      (hCore : CoreDagGraph g2) →
      lowerCoreToAne g2 opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
      aneOut.stripAxis = 2 →
      aneOut.stripCount ≥ 1 →
      cm.verifySummary.total = aneOut.stripCount * aneProg.graph.nodes.size →
      ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
          evalCoreFp16Outputs g0 env = some [yCore] →
          ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
            coreInputSurfaces g2 hCore env = some inSurfs ∧
            (∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd →
              allDone fps.size stEnd →
              runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx]) ∧
            ∃ (hsh : yCore.shape = [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w]),
              ∀ (ch : Fin (coreDagOutDims g2 hCore).c)
                (r : Fin (coreDagOutDims g2 hCore).h)
                (col : Fin (coreDagOutDims g2 hCore).w),
                elem (coreDagOutDims g2 hCore) yHwx ch r col =
                  some (yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
                    hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩) :=
  e2e_core_to_hwx_strip_concurrent_sound

/-- Fail-closed end-to-end soundness:
    covers multi-output packed surfaces (`outputs.size ≥ 1`), native 2D `[1, C]`, 3D `[H, M, K]`,
    and 4D `[1, C, H, W]` logical shapes, SOK channel-split (`Cout > 512`),
    unstripped (`stripCount = 1`), spatial H-strips (`stripAxis = 2`), sequence W-strips
    (`stripAxis = 3` under `EnvNonNaN`), raw-input views/slices/concats (under `EnvNeNorm`),
    and aliased-BO buffer donations (`runProgramConcurrentDonated`), requiring NO `MultiCoreDagGraph`,
    NO `MultiDagAneProgram`, NO `stripAxis` hypothesis, and NO task-count hypothesis. -/
theorem e2e_strict_verified_concurrent_sound : Vane.Spec.S_e2e_strict_verified_concurrent := by
  intro g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 g2 hLower hComp
  obtain ⟨hCore, summary, fps, hFp, hSz, hScratchFresh, hDonEq, hRun⟩ :=
    e2e_strict_core_direct_aux g2 opts stripMode allowW aneProg aneOut cm hLower hComp
  exact ⟨hCore, summary, fps, hFp, hSz, hScratchFresh, hDonEq, fun env ysCore hN hE hEv0 =>
    hRun env ysCore hN hE (e2e_strict_core_pipeline hwf0 hEv0)⟩

/-- Unfolded monomorphic form of `e2e_strict_verified_concurrent_sound`
    (registered in `Test/Audit.lean`). -/
theorem s_e2e_strict_verified_concurrent_unfolded :
    ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g0 →
      let g2 := viewSimplify (dce g0) fuel
      lowerCoreToAne g2 opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
      ∃ (hCore : MultiCoreDagGraph g2) (summary : TaskVerifySummary)
        (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        ScratchDepDistFresh fps ∧
        cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneProg.donations ∧
        ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
          (aneOut.stripAxis = 3 → EnvNonNaN env) →
          ((multiCoreDagDesc g2 hCore).needsInputNeNorm = true → EnvNeNorm env) →
          evalCoreFp16Outputs g0 env = some ysCore →
          ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
            multiCoreInputSurfaces g2 hCore env = some inSurfs ∧
            (∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd →
              allDone fps.size stEnd →
              runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx] ∧
              runProgramConcurrentDonated cm.hwx cm.info aneProg.donations.toList inSurfs tr = .ok #[yHwx]) ∧
            ∃ (hLen : ysCore.length = (multiCoreDagOuts g2 hCore).size),
              ∀ (oi : Fin (multiCoreDagOuts g2 hCore).size),
                let outSpec := (multiCoreDagOuts g2 hCore)[oi]
                let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
                let byteOff := packedOutOffset (multiCoreDagOuts g2 hCore) oi.val
                ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                  ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                    elemAt outSpec.dims byteOff yHwx ch r col =
                      some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                        flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) :=
  e2e_strict_verified_concurrent_sound

/-- Fail-closed end-to-end AneIR → `compileAneProgram` → concrete 4-micro-op concurrent HWX
    execution soundness, covering `compile-graph` and all single-op CLI commands directly from
    `AneProgram`. -/
theorem e2e_strict_verified_ane_concurrent_sound : Vane.Spec.S_e2e_strict_verified_ane_concurrent := by
  intro aneIn stripMode allowW aneOut cm hComp
  obtain ⟨summary, fps, hFp, hSz, hDon, hScratchFresh, hDonEq, hBranch⟩ := compileAneProgram_strict_bundle hComp
  have hAne : MultiDagAneProgram aneIn := by
    rcases hBranch with ⟨_, hV⟩ | ⟨_, _, hV⟩ | ⟨_, _, hV⟩
    · exact validateMultiDagHwx_strict_extract hV
    · exact validateMultiStripDagHwx_strict_extract hV
    · exact validateWStripDagHwx_strict_extract hV
  have hExtA : extractMultiDagAne? aneIn = some (multiDagAneDesc aneIn hAne) := (Option.some_get hAne).symm
  refine ⟨hAne, summary, fps, hFp, hSz, hScratchFresh, hDonEq, fun xs hNonNaN hInputsNorm => ?_⟩
  obtain ⟨yHwx, hRun, hHwxEq⟩ := e2e_strict_run_dispatch hExtA hBranch hNonNaN hInputsNorm
  exact ⟨yHwx, fun _ _ hTr hDone => runProgramConcurrentDonated_eq_runProgram hDon hFp hRun
    (strict_donated_cellNone hExtA hDon hFp hHwxEq) hTr hDone, hHwxEq⟩

/-- Unfolded monomorphic form of `e2e_strict_verified_ane_concurrent_sound`
    (registered in `Test/Audit.lean`). -/
theorem s_e2e_strict_verified_ane_concurrent_unfolded :
    ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
      (aneOut : AneProgram) (cm : CompiledMachineProgram),
      compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm) →
      ∃ (hAne : MultiDagAneProgram aneIn) (summary : TaskVerifySummary)
        (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        ScratchDepDistFresh fps ∧
        cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneIn.donations ∧
        ∀ (xs : MultiDagAneInputs aneIn hAne),
          (aneOut.stripAxis = 3 → MultiDagInputsNonNaN aneIn hAne xs) →
          ((multiDagAneDesc aneIn hAne).needsInputNeNorm = true → MultiDagInputsNeNorm aneIn hAne xs) →
          ∃ (yHwx : Machine.Surface UInt16),
            (∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd →
              allDone fps.size stEnd →
              runProgramConcurrent cm.hwx cm.info (multiDagAneInputSurfaces aneIn hAne xs) tr = .ok #[yHwx] ∧
              runProgramConcurrentDonated cm.hwx cm.info aneIn.donations.toList
                (multiDagAneInputSurfaces aneIn hAne xs) tr = .ok #[yHwx]) ∧
            ∀ (oi : Fin (multiDagAneOuts aneIn hAne).size)
              (ch : Fin (multiDagAneOuts aneIn hAne)[oi].dims.c)
              (r : Fin (multiDagAneOuts aneIn hAne)[oi].dims.h)
              (col : Fin (multiDagAneOuts aneIn hAne)[oi].dims.w),
              elemAt (multiDagAneOuts aneIn hAne)[oi].dims
                (packedOutOffset (multiDagAneOuts aneIn hAne) oi.val) yHwx ch r col =
                some (multiDagAneSem aneIn hAne xs oi ch r col) :=
  e2e_strict_verified_ane_concurrent_sound

/-- Fail-closed end-to-end CoreIR → LayoutSelect → `compileAneProgram` → concrete 4-micro-op
    concurrent HWX execution soundness for ANY `WellFormed g` passed directly to
    `lowerCoreToAne g opts` (covering `coreGraph` from `runStandardPipeline` in `compile-onnx`). -/
theorem e2e_strict_verified_core_direct_concurrent_sound :
    Vane.Spec.S_e2e_strict_verified_core_direct_concurrent :=
  fun g opts stripMode allowW aneProg aneOut cm _ hLower hComp =>
    e2e_strict_core_direct_aux g opts stripMode allowW aneProg aneOut cm hLower hComp

/-- Unfolded monomorphic form of `e2e_strict_verified_core_direct_concurrent_sound`
    (registered in `Test/Audit.lean`). -/
theorem s_e2e_strict_verified_core_direct_concurrent_unfolded :
    ∀ (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g →
      lowerCoreToAne g opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
      ∃ (hCore : MultiCoreDagGraph g) (summary : TaskVerifySummary)
        (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        ScratchDepDistFresh fps ∧
        cm.machine.donations.map (fun d => (d.inputSurfIdx, d.outputSurfIdx)) = aneProg.donations ∧
        ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
          (aneOut.stripAxis = 3 → EnvNonNaN env) →
          ((multiCoreDagDesc g hCore).needsInputNeNorm = true → EnvNeNorm env) →
          evalCoreFp16Outputs g env = some ysCore →
          ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
            multiCoreInputSurfaces g hCore env = some inSurfs ∧
            (∀ (tr : List MicroOp) (stEnd : ConcState),
              ConcTrace fps initConcState tr stEnd →
              allDone fps.size stEnd →
              runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx] ∧
              runProgramConcurrentDonated cm.hwx cm.info aneProg.donations.toList inSurfs tr = .ok #[yHwx]) ∧
            ∃ (hLen : ysCore.length = (multiCoreDagOuts g hCore).size),
              ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
                let outSpec := (multiCoreDagOuts g hCore)[oi]
                let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
                let byteOff := packedOutOffset (multiCoreDagOuts g hCore) oi.val
                ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                  ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                    elemAt outSpec.dims byteOff yHwx ch r col =
                      some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                        flatIdx4D_lt_of_logicalToDims hsh ch r col⟩) :=
  e2e_strict_verified_core_direct_concurrent_sound

end Vane.Proofs
