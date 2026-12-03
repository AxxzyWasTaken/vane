import Vane.Spec.FrozenStripE2E
import Vane.Backend.ValidateStripDag
import Vane.Backend.SyncAndEmit
import Vane.Proofs.V2.BackendPe
import Vane.Proofs.V2.BackendNeAct
import Vane.Proofs.V2.BackendDag
import Vane.Proofs.V2.CoreToHwx
import Vane.Proofs.V2.ConcurrentSync
import Vane.Proofs.V2.MachineFootprint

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

namespace Vane.Proofs.V2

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
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

-- ============================================================================
-- 1. Row-Band Geometry, Strip Coverage & Multi-Channel Frame Preservation
-- ============================================================================

private theorem ex_bind_sd {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

private theorem guardOk_sd {c : Bool} {msg : String} (h : guardOk c msg = .ok ()) : c = true := by
  unfold guardOk at h; cases c <;> first | rfl | cases h

private theorem requireSome_sd {α : Type} {o : Option α} {msg : String} {a : α}
    (h : requireSome o msg = .ok a) : o = some a := by
  unfold requireSome at h; cases o with | none => cases h | some _ => cases h; rfl

private theorem requireNone_sd {α : Type} {o : Option α} {msg : α → String}
    (h : requireNone o msg = .ok ()) : o = none := by
  unfold requireNone at h; cases o with | some _ => cases h | none => rfl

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
  have hrowGe : 2 * d.w ≤ surfRow d := alignUp64_ge _
  have hcolLt : 2 * col < surfRow d := by omega
  by_cases hltBase : b < p.base
  · have hltBase' : b < y0 * surfRow d := hltBase
    constructor
    · unfold MemPort.coordOf; simp [hltBase]
    · unfold MemPort.inWrittenRow
      simp [p, outputStripSurfRegion, hltBase']
  · have hgeBase : p.base ≤ b := by omega
    have hSub :
        ((b - p.base) % p.chanStride) / p.rowStride ≥ y1 - y0 := by
      have hBaseEq : p.base = y0 * surfRow d := rfl
      have hChanEq : p.chanStride = d.h * surfRow d := rfl
      have hRowEq : p.rowStride = surfRow d := rfl
      have hbEq : b = ch * (d.h * surfRow d) + r * surfRow d + 2 * col := rfl
      rw [hBaseEq, hChanEq, hRowEq]
      rcases hOther with hrLt | hrGe
      · have hchPos : 0 < ch := Nat.pos_of_ne_zero fun hc0 => by
          rw [hbEq, hc0, Nat.zero_mul, Nat.zero_add] at hgeBase
          have hlt1 : r * surfRow d + 2 * col < (r + 1) * surfRow d := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hle2 : (r + 1) * surfRow d ≤ y0 * surfRow d := Nat.mul_le_mul_right _ hrLt
          omega
        have hchMul : ch * (d.h * surfRow d) = (ch - 1) * (d.h * surfRow d) + d.h * surfRow d := by
          have h1 : (ch - 1 + 1) * (d.h * surfRow d) = (ch - 1) * (d.h * surfRow d) + d.h * surfRow d := by
            rw [Nat.add_mul, Nat.one_mul]
          rwa [Nat.sub_add_cancel hchPos] at h1
        have hRowMul : d.h * surfRow d + r * surfRow d - y0 * surfRow d =
            (d.h + r - y0) * surfRow d := by
          have h1 : d.h * surfRow d + r * surfRow d = (d.h + r) * surfRow d := by
            rw [Nat.add_mul]
          rw [h1, ← Nat.sub_mul]
        have hy0Le : y0 * surfRow d ≤ d.h * surfRow d := Nat.mul_le_mul_right _ (by omega)
        have hDiff : b - y0 * surfRow d =
            (ch - 1) * (d.h * surfRow d) + ((d.h + r - y0) * surfRow d + 2 * col) := by
          rw [hbEq, hchMul]
          have hAdd : (ch - 1) * (d.h * surfRow d) + d.h * surfRow d + r * surfRow d + 2 * col - y0 * surfRow d =
              (ch - 1) * (d.h * surfRow d) + (d.h * surfRow d + r * surfRow d - y0 * surfRow d) + 2 * col := by
            omega
          rw [hAdd, hRowMul]; omega
        have hRemLt : (d.h + r - y0) * surfRow d + 2 * col < d.h * surfRow d := by
          have h1 : (d.h + r - y0) * surfRow d + 2 * col < (d.h + r - y0 + 1) * surfRow d := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : (d.h + r - y0 + 1) * surfRow d ≤ d.h * surfRow d :=
            Nat.mul_le_mul_right _ (by omega)
          exact Nat.lt_of_lt_of_le h1 h2
        have ⟨_, hmC⟩ := div_mod_linear (a := ch - 1) hRemLt
        have ⟨hdR, _⟩ := div_mod_linear (a := d.h + r - y0) hcolLt
        rw [hDiff, hmC, hdR]; omega
      · have hRowSub : r * surfRow d - y0 * surfRow d = (r - y0) * surfRow d := by
          rw [← Nat.sub_mul]
        have hy0Le : y0 * surfRow d ≤ r * surfRow d := Nat.mul_le_mul_right _ (by omega)
        have hDiff : b - y0 * surfRow d =
            ch * (d.h * surfRow d) + ((r - y0) * surfRow d + 2 * col) := by
          rw [hbEq]
          have hAdd : ch * (d.h * surfRow d) + r * surfRow d + 2 * col - y0 * surfRow d =
              ch * (d.h * surfRow d) + (r * surfRow d - y0 * surfRow d) + 2 * col := by
            omega
          rw [hAdd, hRowSub]; omega
        have hRemLt : (r - y0) * surfRow d + 2 * col < d.h * surfRow d := by
          have h1 : (r - y0) * surfRow d + 2 * col < (r - y0 + 1) * surfRow d := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have h2 : (r - y0 + 1) * surfRow d ≤ d.h * surfRow d :=
            Nat.mul_le_mul_right _ (by omega)
          exact Nat.lt_of_lt_of_le h1 h2
        have ⟨_, hmC⟩ := div_mod_linear (a := ch) hRemLt
        have ⟨hdR, _⟩ := div_mod_linear (a := r - y0) hcolLt
        rw [hDiff, hmC, hdR]; omega
    constructor
    · unfold MemPort.coordOf
      have hNotLtB : ¬(b < y0 * surfRow d) := hltBase
      have hNotLt : ¬((b - y0 * surfRow d) % surfPlane d / surfRow d < y1 - y0) := by
        simpa [p, outputStripSurfRegion] using (show ¬((b - p.base) % p.chanStride / p.rowStride < y1 - y0) by omega)
      simp only [p, outputStripSurfRegion, hNotLtB, ↓reduceIte, hNotLt, false_and, and_false]
    · dsimp only [MemPort.inWrittenRow, p, outputStripSurfRegion]
      split
      · rfl
      · have hNotLt : decide ((b - y0 * surfRow d) % surfPlane d / surfRow d < y1 - y0) = false := by
          simp only [decide_eq_false_iff_not]
          simpa [p, outputStripSurfRegion] using (show ¬((b - p.base) % p.chanStride / p.rowStride < y1 - y0) by omega)
        rw [hNotLt]; simp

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

private theorem list_foldl_congr_sd {α β : Type} {f g : β → α → β} :
    ∀ {xs : List α} {init : β},
      (∀ acc, ∀ x ∈ xs, f acc x = g acc x) →
      xs.foldl f init = xs.foldl g init
  | [], _, _ => rfl
  | x :: rest, init, h => by
    simp only [List.foldl_cons, h init x (List.mem_cons_self ..)]
    exact list_foldl_congr_sd fun acc y hy => h acc y (List.mem_cons_of_mem _ hy)

private theorem array_foldl_congr_sd {α β : Type} {f g : β → α → β}
    {arr : Array α} {init : β}
    (h : ∀ acc, ∀ x ∈ arr.toList, f acc x = g acc x) :
    arr.foldl f init = arr.foldl g init := by
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  exact list_foldl_congr_sd h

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
  unfold evalNeConvPixel
  dsimp only
  congr 1
  apply list_foldl_congr_sd
  intro accCi ci _
  apply array_foldl_congr_sd
  intro accTp tpOpt htpMem
  cases tpOpt with
  | none => rfl
  | some tp =>
    have ⟨hky, hkx, _⟩ := convPhaseTapSlots_mem_lt htpMem
    dsimp only
    have hRowBridge :
        ((0 ≤ ((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int) ∧
          ((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int) < ((inHi - inLo : Nat) : Int)) ↔
         (0 ≤ (((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int) ∧
          (((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int) < (inDims.h : Int))) ∧
        (0 ≤ ((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int) →
          ((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int) < ((inHi - inLo : Nat) : Int) →
          inLo + (((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int)).toNat =
          ((((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int)).toNat) := by
      rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
      · simp only [show ((1 : Nat) == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte,
          haloInBand, Nat.sub_zero, Nat.add_zero, Prod.mk.injEq] at hHalo
        have hMinEq : min hFull outHi = outHi := Nat.min_eq_right hOutBounds.2
        rcases hHalo with ⟨rfl, hInHiEq⟩
        rw [hMinEq] at hInHiEq; subst hInHiEq
        have hstrip0 : stripPt = 0 := rfl
        rw [hstrip0]
        constructor <;> omega
      · simp only [show ((3 : Nat) == 3) = true from rfl, ↓reduceIte, haloInBand, Prod.mk.injEq] at hHalo
        rcases hHalo with ⟨hInLoEq, hInHiEq⟩
        have hstrip : stripPt = stripPadTop outLo := rfl
        rw [hstrip]
        unfold stripPadTop
        by_cases h0 : outLo = 0
        · subst h0
          simp only [beq_self_eq_true, ↓reduceIte, show ¬(0 ≥ 1) by omega] at hInLoEq ⊢
          subst hInLoEq; subst hInHiEq
          constructor <;> omega
        · have hne : (outLo == 0) = false := beq_eq_false_iff_ne.mpr h0
          have hge1 : outLo ≥ 1 := by omega
          simp only [hne, Bool.false_eq_true, ↓reduceIte, hge1] at hInLoEq ⊢
          subst hInLoEq; subst hInHiEq
          constructor <;> omega
    have hEqX :
        (if 0 ≤ ((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int) ∧
            ((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int) < ((inHi - inLo : Nat) : Int) ∧
            0 ≤ ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) < (inDims.w : Int)
          then readLocal (if isDw then oc else ci)
            ((((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int)).toNat)
            ((((ox * 1 + tp % kw : Nat) : Int) - (pl : Int)).toNat)
          else 0x0000) =
        (if 0 ≤ (((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int) ∧
            (((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int) < (inDims.h : Int) ∧
            0 ≤ ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) < (inDims.w : Int)
          then readGlobal (if isDw then oc else ci)
            (((((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int)).toNat)
            ((((ox * 1 + tp % kw : Nat) : Int) - (pl : Int)).toNat)
          else 0x0000) := by
      by_cases h1 : 0 ≤ ((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int) ∧
          ((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int) < ((inHi - inLo : Nat) : Int) ∧
          0 ≤ ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) ∧
          ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) < (inDims.w : Int)
      · have h2y := hRowBridge.1.mp ⟨h1.1, h1.2.1⟩
        have h2 : 0 ≤ (((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int) ∧
            (((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int) < (inDims.h : Int) ∧
            0 ≤ ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) < (inDims.w : Int) :=
          ⟨h2y.1, h2y.2, h1.2.2.1, h1.2.2.2⟩
        simp only [h1, h2]
        have hIdxEq := hRowBridge.2 h1.1 h1.2.1
        have hyL : (((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int)).toNat < inHi - inLo := by omega
        have hyG : ((((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int)).toNat < inDims.h := by omega
        have hxG : (((ox * 1 + tp % kw : Nat) : Int) - (pl : Int)).toNat < inDims.w := by omega
        dsimp only [readLocal, readGlobal, tSlice, sliceTensor]
        by_cases hch : (if isDw then oc else ci) < inDims.c
        · simp only [hch, hyL, hyG, hxG, and_self, ↓reduceDIte]
          have hFin : (⟨inLo + (((oy * 1 + tp / kw : Nat) : Int) - (stripPt : Int)).toNat, by omega⟩ : Fin inDims.h) =
              ⟨((((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int)).toNat, hyG⟩ :=
            Fin.ext hIdxEq
          rw [hFin]
        · simp only [hch, false_and, ↓reduceDIte]
      · have h2 : ¬(0 ≤ (((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int) ∧
            (((outLo + oy) * 1 + tp / kw : Nat) : Int) - (pt : Int) < (inDims.h : Int) ∧
            0 ≤ ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) ∧
            ((ox * 1 + tp % kw : Nat) : Int) - (pl : Int) < (inDims.w : Int)) := by
          intro h2'
          have h1y := hRowBridge.1.mpr ⟨h2'.1, h2'.2.1⟩
          exact h1 ⟨h1y.1, h1y.2, h2'.2.2.1, h2'.2.2.2⟩
        simp only [h1, h2, ↓reduceIte]
    rw [hEqX]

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
    by_cases hEq : k == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      have hk : k = v := beq_iff_eq.mp hEq
      rcases h with ⟨rfl, rfl⟩; subst hk; exact List.mem_cons_self ..
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem lookupStripLoc_mem {loc : StripLiveLocMap} {v : ValueId}
    {reg : MemRegion} {d : TensorDims} {lo hi : Nat}
    (h : lookupStripLoc loc v = some (reg, d, lo, hi)) : (v, reg, d, lo, hi) ∈ loc := by
  induction loc with
  | nil => cases h
  | cons hd rest ih =>
    rcases hd with ⟨k, rk, dk, lok, hik⟩; unfold lookupStripLoc at h
    by_cases hEq : k == v
    · simp only [hEq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      have hk : k = v := beq_iff_eq.mp hEq
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; subst hk; exact List.mem_cons_self ..
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (ih h)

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
    rcases pair with ⟨surf, inFullD⟩
    simp only [hIn] at hRes
    obtain ⟨_, hDimsEq, hPure⟩ := ex_bind_sd hRes
    have hDimsEq : { inFullD with h := inHi - inLo } = { fullD with h := inHi - inLo } :=
      of_decide_eq_true (guardOk_sd hDimsEq)
    cases hPure
    have ⟨_, hInFullH, _, t, htLookup, hRead⟩ := hInv.2.1 v surf inFullD (lookupStripInput_mem hIn)
    have hFullEq : inFullD = fullD := by
      cases inFullD; cases fullD
      dsimp only at hInFullH hInH
      simp only [TensorDims.mk.injEq] at hDimsEq ⊢
      exact ⟨hDimsEq.1, by omega, hDimsEq.2.2⟩
    rcases hFullEq with rfl
    refine ⟨t, htLookup, surfaceOf inFullD t, hRead, fun ch oy col =>
      surfaceOf_getD_stripInputPort surf inFullD t hHi ch oy col⟩
  | none =>
    simp only [hIn] at hRes
    obtain ⟨⟨locReg, d, vLo, vHi⟩, hLoc, hRest⟩ := ex_bind_sd hRes
    have hLoc := requireSome_sd hLoc; dsimp only at hRest
    obtain ⟨_, hCond, hPure⟩ := ex_bind_sd hRest
    cases hPure
    have hCond := guardOk_sd hCond
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
    rcases hCond with ⟨⟨hLoEq, hHiEq⟩, hDEq⟩
    rcases hLoEq with rfl; rcases hHiEq with rfl; rcases hDEq with rfl
    have ⟨_, _, _, fullD', hHi', t, hFull'H, hDEq2, htLookup, hRegM⟩ :=
      hInv.2.2 v srcReg { fullD with h := vHi - vLo } vLo vHi (lookupStripLoc_mem hLoc)
    have hFullEq : fullD' = fullD := by
      cases fullD'; cases fullD
      dsimp only at hFull'H hInH
      simp only [TensorDims.mk.injEq] at hDEq2 ⊢
      exact ⟨hDEq2.1.symm, by omega, hDEq2.2.2.symm⟩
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
  unfold Tensor.bget sliceTensor
  congr 1
  apply Fin.ext
  dsimp only
  unfold Machine.bcastIdx
  have hne : (d.h == 1) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h1
    have h1' : hi - lo = 1 := beq_iff_eq.mp h1
    have hoy0 : oy.val = 0 := by omega
    omega
  · rfl

private theorem lookupDagVal_none_of_shape_none_sd {sEnv : List (ValueId × TensorDims)}
    {vEnv : DagEnv} {v : ValueId}
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hNone : lookupShape sEnv v = none) : lookupDagVal vEnv v = none := by
  have h := hDom v; rw [hNone] at h
  cases hl : lookupDagVal vEnv v with | none => rfl | some _ => simp [hl] at h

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
  obtain ⟨_, hNodupB, hVal⟩ := ex_bind_sd hVal; have hNodupB := guardOk_sd hNodupB
  obtain ⟨⟨dst, stages⟩, hBody, hTail⟩ := ex_bind_sd hVal; dsimp only at hTail
  have hOutGateAndTail :
      (if nd.outId == descOutId then
        outLo = y0 ∧ outHi = y1 ∧
        { nd.outDims with h := outHi - outLo } = { fullOutDims with h := y1 - y0 } ∧
        dst = outputStripSurfRegion out0 fullOutDims y0
      else ∀ a sp, dst.target ≠ .outputSurf a sp) ∧
      checkDisjointAll dst { nd.outDims with h := outHi - outLo } taskId (stripLocToLiveLoc stripLoc) = .ok () ∧
      checkStageDisjointAll stages taskId (stripLocToLiveLoc stripLoc) = .ok () ∧
      stripLoc' = (nd.outId, dst, { nd.outDims with h := outHi - outLo }, outLo, outHi) ::
        (stripLoc.filter fun e => lastUse e.1 > localIdx) := by
    by_cases hIsOut : (nd.outId == descOutId) = true
    · simp only [hIsOut, ↓reduceIte] at hTail ⊢
      obtain ⟨_, hBand, hTail⟩ := ex_bind_sd hTail
      have hBand := guardOk_sd hBand; simp only [Bool.and_eq_true, beq_iff_eq] at hBand
      obtain ⟨_, hDims, hTail⟩ := ex_bind_sd hTail
      have hDims : { nd.outDims with h := outHi - outLo } = { fullOutDims with h := y1 - y0 } :=
        of_decide_eq_true (guardOk_sd hDims)
      obtain ⟨_, hReg, hTail⟩ := ex_bind_sd hTail
      have hReg : dst = outputStripSurfRegion out0 fullOutDims y0 :=
        of_decide_eq_true (guardOk_sd hReg)
      obtain ⟨_, hDisj, hTail⟩ := ex_bind_sd hTail
      obtain ⟨_, hStage, hPure⟩ := ex_bind_sd hTail
      cases hPure
      exact ⟨⟨hBand.1, hBand.2, hDims, hReg⟩, hDisj, hStage, rfl⟩
    · simp only [hIsOut, Bool.false_eq_true, ↓reduceIte] at hTail ⊢
      obtain ⟨_, hNotOut, hTail⟩ := ex_bind_sd hTail
      have hNotOut := guardOk_sd hNotOut
      have hNotOutProp : ∀ a sp, dst.target ≠ .outputSurf a sp := by
        intro a sp hEq; rw [hEq] at hNotOut; cases hNotOut
      obtain ⟨_, hDisj, hTail⟩ := ex_bind_sd hTail
      obtain ⟨_, hStage, hPure⟩ := ex_bind_sd hTail
      cases hPure
      exact ⟨hNotOutProp, hDisj, hStage, rfl⟩
  rcases hOutGateAndTail with ⟨hOutGate, hDisjAll, hStageAll, rfl⟩
  have hDomExt : ∀ (outId : ValueId) (outDims : TensorDims) (outT : Tensor UInt16 outDims) k,
      (lookupDagVal ((outId, ⟨outDims, outT⟩) :: vEnv) k).isSome =
      (lookupShape ((outId, outDims) :: sEnv) k).isSome := fun outId outDims outT k => by
    unfold lookupDagVal lookupShape; by_cases hk : outId == k <;> simp [hk, hDom k]
  unfold validateStripNodeTask at hBody
  obtain ⟨_, hOutIv, hBody⟩ := ex_bind_sd hBody
  have hOutIv := guardOk_sd hOutIv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hOutIv
  rcases hOutIv with ⟨hOutLoHi, hOutHiLe⟩
  obtain ⟨_, hInIv, hBody⟩ := ex_bind_sd hBody
  have hInIv := guardOk_sd hInIv; simp only [Bool.and_eq_true, decide_eq_true_eq] at hInIv
  rcases hInIv with ⟨hInLoHi, hInHiLe⟩
  cases nd with
  | unary inId outId dims op =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hOpV⟩
    have hFreshV := lookupDagVal_none_of_shape_none_sd hDom hFreshS
    obtain ⟨_, hSpat, hBody1⟩ := ex_bind_sd hBody
    have hSpat := guardOk_sd hSpat; simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨hDimH, hDimW⟩, hInLoEq⟩, hInHiEq⟩
    subst inLo; subst inHi
    obtain ⟨srcReg, hResIn, hBody⟩ := ex_bind_sd hBody1
    have hHiDim : outHi ≤ dims.h := by omega
    obtain ⟨t, htLookup, hSrcM⟩ := resolveStripInput_sound hInv hDimH hHiDim hResIn
    let outT : Tensor UInt16 dims := fun ch r col => evalDagUnaryOp op (t ch r col)
    have hEval : evalDagNode vEnv (.unary inId outId dims op) =
        some ((outId, ⟨dims, outT⟩) :: vEnv) := by
      simp [evalDagNode, htLookup, outT]
    have hStripPos : 0 < dims.c ∧ 0 < outHi - outLo ∧ 0 < dims.w := ⟨hc0, by omega, hw0⟩
    cases op with
    | peAbs =>
      obtain ⟨_, hCls, hBody⟩ := ex_bind_sd hBody; have hCls := taskKind_eq_of_beq (guardOk_sd hCls)
      obtain ⟨_, hPeComReg, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hModeDec, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hModeEq, hBody⟩ := ex_bind_sd hBody; have hModeEq := beq_iff_eq.mp (guardOk_sd hModeEq)
      obtain ⟨_, hOpFind, hBody⟩ := ex_bind_sd hBody; have hOpFind := requireSome_sd hOpFind
      obtain ⟨_, hOpVal, hOne⟩ := ex_bind_sd hBody; have hOpVal := beq_iff_eq.mp (guardOk_sd hOpVal)
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagOneSrc_sound hStripPos hInv.1 hSrcM hOne (peF16Unary .abs)
      refine ⟨_, st', hEval, ?_, hDomExt outId dims _,
        stripLiveStateMatch_after_step hInv hFreshV hDimH hOutLoHi hOutHiLe hOuts' hOutPres.1
          hDstV hDstM hFrame hDisjAll hStageAll,
        outputRowsMatch_after_step hOutPrev hOuts' hOutPres hY01 hY1Le hOutGate⟩
      unfold Machine.stepTask
      simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq, hOpFind, hOpVal,
        Bool.not_true, Bool.false_eq_true, bne_self_eq_false, beq_self_eq_true,
        show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
        ↓reduceIte, bind, Except.bind]; exact hStep
    | peSquare =>
      obtain ⟨_, hCls, hBody⟩ := ex_bind_sd hBody; have hCls := taskKind_eq_of_beq (guardOk_sd hCls)
      obtain ⟨_, hPeComReg, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hModeDec, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hModeEq, hBody⟩ := ex_bind_sd hBody; have hModeEq := beq_iff_eq.mp (guardOk_sd hModeEq)
      obtain ⟨_, hOpFind, hBody⟩ := ex_bind_sd hBody; have hOpFind := requireSome_sd hOpFind
      obtain ⟨_, hOpVal, hOne⟩ := ex_bind_sd hBody; have hOpVal := beq_iff_eq.mp (guardOk_sd hOpVal)
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagOneSrc_sound hStripPos hInv.1 hSrcM hOne (peF16Unary .square)
      refine ⟨_, st', hEval, ?_, hDomExt outId dims _,
        stripLiveStateMatch_after_step hInv hFreshV hDimH hOutLoHi hOutHiLe hOuts' hOutPres.1
          hDstV hDstM hFrame hDisjAll hStageAll,
        outputRowsMatch_after_step hOutPrev hOuts' hOutPres hY01 hY1Le hOutGate⟩
      unfold Machine.stepTask
      simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq, hOpFind, hOpVal,
        Bool.not_true, Bool.false_eq_true, bne_self_eq_false, beq_self_eq_true,
        show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
        show (peOpSquareValue == peOpAbsValue) = false from rfl,
        ↓reduceIte, bind, Except.bind]; exact hStep
    | peChain inScale bias scale =>
      obtain ⟨_, hCls, hBody⟩ := ex_bind_sd hBody; have hCls := taskKind_eq_of_beq (guardOk_sd hCls)
      obtain ⟨_, hPeComReg, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hModeDec, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hModeEq, hBody⟩ := ex_bind_sd hBody; have hModeEq := beq_iff_eq.mp (guardOk_sd hModeEq)
      obtain ⟨_, hNoOp, hBody⟩ := ex_bind_sd hBody; have hNoOp := requireNone_sd hNoOp
      obtain ⟨_, hAnyC, hBody⟩ := ex_bind_sd hBody; have hAnyC := guardOk_sd hAnyC
      obtain ⟨_, hInS, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hBias, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hScale, hOne⟩ := ex_bind_sd hBody
      have hcInS := checkChainReg_sound_dag hInS
      have hcBias := checkChainReg_sound_dag hBias
      have hcScale := checkChainReg_sound_dag hScale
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
      refine ⟨_, st', hEval, ?_, hDomExt outId dims _,
        stripLiveStateMatch_after_step hInv hFreshV hDimH hOutLoHi hOutHiLe hOuts' hOutPres.1
          hDstV hDstM hFrame hDisjAll hStageAll,
        outputRowsMatch_after_step hOutPrev hOuts' hOutPres hY01 hY1Le hOutGate⟩
      unfold Machine.stepTask
      simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq, hNoOp, hcInS, hcBias, hcScale,
        hNotAllNone, Bool.not_true, Bool.false_eq_true, bne_self_eq_false,
        show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
        ↓reduceIte, bind, Except.bind]; exact hStep
    | neAct actOp =>
      obtain ⟨_, hClsRaw, hBody⟩ := ex_bind_sd hBody
      have hClsRaw := guardOk_sd hClsRaw
      obtain ⟨_, hDwReg, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hDwDec, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hPgi, hBody⟩ := ex_bind_sd hBody; have hPgi := beq_iff_eq.mp (guardOk_sd hPgi)
      obtain ⟨_, hNcReg, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hKindDec, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hWideDec, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hNcOk, hBody⟩ := ex_bind_sd hBody
      have hNcOk := guardOk_sd hNcOk; simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
      obtain ⟨_, hNtReg, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hOcgDec, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hOcg, hBody⟩ := ex_bind_sd hBody; have hOcg := beq_iff_eq.mp (guardOk_sd hOcg)
      obtain ⟨_, hOpReg, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hNoShDec, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hReluDec, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hLutDec, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hNoSh, hBody⟩ := ex_bind_sd hBody; have hNoSh := beq_iff_eq.mp (guardOk_sd hNoSh)
      obtain ⟨_, hScReg, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hScDec, hBody⟩ := ex_bind_sd hBody
      obtain ⟨_, hSc, hBody⟩ := ex_bind_sd hBody; have hSc := beq_iff_eq.mp (guardOk_sd hSc)
      have hClsNeOrView : classifyTask task = .neAct ∨ classifyTask task = .neView := by
        cases actOp <;> simp only [Bool.or_eq_true] at hClsRaw
        · rcases hClsRaw with h1 | h2
          · exact Or.inl (taskKind_eq_of_beq h1)
          · exact Or.inr (taskKind_eq_of_beq h2)
        all_goals exact Or.inl (taskKind_eq_of_beq hClsRaw)
      cases hExp : expectedPwlLut? actOp with
      | none =>
        simp only [hExp] at hBody
        obtain ⟨_, hBits, hOne⟩ := ex_bind_sd hBody
        have hBits := guardOk_sd hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
        rcases hBits with ⟨hLut0, hReluEq⟩
        cases hop : actOp with
        | copy =>
          simp only [hop] at hReluEq
          obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
            validateDagOneSrc_sound hStripPos hInv.1 hSrcM hOne neNorm
          have hDstM' : RegionMatches st' dst { dims with h := outHi - outLo }
              (sliceTensor dims (fun ch r col => neNorm (t ch r col)) outLo outHi hHiDim) := hDstM
          refine ⟨_, st', by simpa [hop, outT, evalDagUnaryOp, NeActOpDesc.eval] using hEval, ?_,
            hDomExt outId dims _,
            stripLiveStateMatch_after_step hInv hFreshV hDimH hOutLoHi hOutHiLe hOuts' hOutPres.1
              hDstV hDstM' hFrame hDisjAll hStageAll,
            outputRowsMatch_after_step hOutPrev hOuts' hOutPres hY01 hY1Le hOutGate⟩
          unfold Machine.stepTask
          rcases hClsNeOrView with hCls | hCls <;>
          · simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut0, hReluEq, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
              Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((0 : UInt32) == 1) = false from rfl, ↓reduceIte, bind, Except.bind]; exact hStep
        | relu =>
          simp only [hop] at hReluEq
          obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
            validateDagOneSrc_sound hStripPos hInv.1 hSrcM hOne neRelu
          have hDstM' : RegionMatches st' dst { dims with h := outHi - outLo }
              (sliceTensor dims (fun ch r col => neRelu (t ch r col)) outLo outHi hHiDim) := hDstM
          refine ⟨_, st', by simpa [hop, outT, evalDagUnaryOp, NeActOpDesc.eval] using hEval, ?_,
            hDomExt outId dims _,
            stripLiveStateMatch_after_step hInv hFreshV hDimH hOutLoHi hOutHiLe hOuts' hOutPres.1
              hDstV hDstM' hFrame hDisjAll hStageAll,
            outputRowsMatch_after_step hOutPrev hOuts' hOutPres hY01 hY1Le hOutGate⟩
          unfold Machine.stepTask
          rcases hClsNeOrView with hCls | hCls <;>
          · simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
              hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
              hLutDec, hLut0, hReluEq, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
              Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
              show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
              Bool.and_false, ↓reduceIte, bind, Except.bind]; exact hStep
        | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _ =>
          simp [hop, expectedPwlLut?] at hExp
      | some expPwl =>
        simp only [hExp] at hBody
        obtain ⟨_, hBits, hBody⟩ := ex_bind_sd hBody
        have hBits := guardOk_sd hBits; simp only [Bool.and_eq_true, beq_iff_eq] at hBits
        rcases hBits with ⟨hLut1, hRelu0⟩
        obtain ⟨pwl, hLutTbl, hBody⟩ := ex_bind_sd hBody
        obtain ⟨_, hPwlEq, hOne⟩ := ex_bind_sd hBody
        have hPwlEq := beq_iff_eq.mp (guardOk_sd hPwlEq); subst hPwlEq
        obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
          validateDagOneSrc_sound hStripPos hInv.1 hSrcM hOne pwl.eval
        have hFunEq : (fun ch oy col => pwl.eval (sliceTensor dims t outLo outHi hHiDim ch oy col)) =
            sliceTensor dims outT outLo outHi hHiDim :=
          funext fun ch => funext fun oy => funext fun col =>
            pwlLut_eval_eq_op hOpV hExp (t ch ⟨outLo + oy.val, by have := oy.isLt; dsimp only at this; omega⟩ col)
        rw [hFunEq] at hDstM
        refine ⟨_, st', hEval, ?_, hDomExt outId dims _,
          stripLiveStateMatch_after_step hInv hFreshV hDimH hOutLoHi hOutHiLe hOuts' hOutPres.1
            hDstV hDstM hFrame hDisjAll hStageAll,
          outputRowsMatch_after_step hOutPrev hOuts' hOutPres hY01 hY1Le hOutGate⟩
        unfold Machine.stepTask
        rcases hClsNeOrView with hCls | hCls <;>
        · simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
            hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
            hLutDec, hLut1, hRelu0, hScReg, hScDec, hSc, hLutTbl, bne_self_eq_false, beq_self_eq_true,
            Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
            show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
            Bool.false_and, ↓reduceIte, bind, Except.bind]; exact hStep
  | binary xId zId outId xDims zDims outDims binOp rev =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, houtEq, hbx, hbz⟩
    have hFreshV := lookupDagVal_none_of_shape_none_sd hDom hFreshS
    obtain ⟨_, hSpat, hBody1⟩ := ex_bind_sd hBody
    have hSpat := guardOk_sd hSpat; simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨⟨⟨⟨⟨hxH, hxW⟩, hzH⟩, hzW⟩, hoH⟩, hoW⟩, hInLoEq⟩, hInHiEq⟩
    subst inLo; subst inHi
    obtain ⟨xReg, hResX, hBody2⟩ := ex_bind_sd hBody1
    obtain ⟨zReg, hResZ, hBody3⟩ := ex_bind_sd hBody2
    obtain ⟨_, hCls, hBody4⟩ := ex_bind_sd hBody3; have hCls := taskKind_eq_of_beq (guardOk_sd hCls)
    obtain ⟨_, hPeComReg, hBody5⟩ := ex_bind_sd hBody4
    obtain ⟨_, hModeDec, hBody6⟩ := ex_bind_sd hBody5
    obtain ⟨_, hModeEq, hTwo⟩ := ex_bind_sd hBody6; have hModeEq := beq_iff_eq.mp (guardOk_sd hModeEq)
    have hxHi : outHi ≤ xDims.h := by omega
    have hzHi : outHi ≤ zDims.h := by omega
    have hoHi : outHi ≤ outDims.h := by omega
    obtain ⟨tx, htxLookup, hxM⟩ := resolveStripInput_sound hInv hxH hxHi hResX
    obtain ⟨tz, htzLookup, hzM⟩ := resolveStripInput_sound hInv hzH hzHi hResZ
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let a := tx.bget hbx ch r col
      let b := tz.bget hbz ch r col
      if rev then peF16Binary (peBinOpToMachine binOp) b a
      else peF16Binary (peBinOpToMachine binOp) a b
    have hEval : evalDagNode vEnv (.binary xId zId outId xDims zDims outDims binOp rev) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      have hcond : xDims = xDims ∧ zDims = zDims ∧ outDims = bcastDims xDims zDims := ⟨rfl, rfl, houtEq⟩
      have hb : BcastValid xDims outDims ∧ BcastValid zDims outDims := ⟨hbx, hbz⟩
      dsimp only [evalDagNode]; rw [htxLookup, htzLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond), dite_eq_left_of_eq_true (eq_true hb)]
    have hStripHPos : 0 < outHi - outLo := by omega
    have hbxS := strip_bcastValid hStripHPos hbx
    have hbzS := strip_bcastValid hStripHPos hbz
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
      funext ch oy col
      dsimp only [sliceTensor, outT]
      rw [sliceTensor_bget (by omega) (by omega) hOutLoHi hoHi hbx hbxS tx ch oy col,
          sliceTensor_bget (by omega) (by omega) hOutLoHi hoHi hbz hbzS tz ch oy col]
    dsimp only at hDstM
    rw [hOutTEq] at hDstM
    refine ⟨_, st', hEval, ?_, hDomExt outId outDims outT,
      stripLiveStateMatch_after_step hInv hFreshV hoH hOutLoHi hOutHiLe hOuts' hOutPres.1
        hDstV hDstM hFrame hDisjAll hStageAll,
      outputRowsMatch_after_step hOutPrev hOuts' hOutPres hY01 hY1Le hOutGate⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq,
      Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, bind, Except.bind]; exact hStep
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, _, _, _, _, _, hDwC, _, _, _, _, hActV⟩
    have hFreshV := lookupDagVal_none_of_shape_none_sd hDom hFreshS
    obtain ⟨_, hSpat, hBody1⟩ := ex_bind_sd hBody
    have hSpat := guardOk_sd hSpat; simp only [Bool.and_eq_true, beq_iff_eq] at hSpat
    rcases hSpat with ⟨⟨⟨⟨⟨hInH, hInW⟩, hOutH⟩, hOutW⟩, rfl⟩, rfl⟩
    obtain ⟨_, hKOk, hBody2⟩ := ex_bind_sd hBody1
    have hKOk := guardOk_sd hKOk
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hKOk
    have hKernel : (kh = 1 ∧ kw = 1 ∧ pt = 0 ∧ pl = 0) ∨ (kh = 3 ∧ kw = 3 ∧ pt = 1 ∧ pl = 1) := by
      rcases hKOk with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      · exact Or.inl ⟨h1, h2, h3, h4⟩
      · exact Or.inr ⟨h1, h2, h3, h4⟩
    have hIs3x3Eq : (kh == 3 && kw == 3 && pt == 1 && pl == 1) = (kh == 3) := by
      rcases hKernel with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> rfl
    obtain ⟨_, hHaloB, hBody3⟩ := ex_bind_sd hBody2
    have hHalo : (inLo, inHi) = haloInBand hFull (if kh == 3 then 1 else 0) outLo outHi := by
      have h := of_decide_eq_true (guardOk_sd hHaloB)
      simpa [hIs3x3Eq] using h
    obtain ⟨srcReg, hResIn, hBody4⟩ := ex_bind_sd hBody3
    obtain ⟨_, hCls, hConv⟩ := ex_bind_sd hBody4
    have hCls := taskKind_eq_of_beq (guardOk_sd hCls)
    have hInHiDim : inHi ≤ inDims.h := by omega
    have hOutHiDim : outHi ≤ outDims.h := by omega
    obtain ⟨t, htLookup, hSrcM⟩ := resolveStripInput_sound hInv hInH hInHiDim hResIn
    have hConv' : validateDagNeConv hwx info out0 totalTasks taskId task.writes
        { inDims with h := inHi - inLo } { outDims with h := outHi - outLo }
        kh kw 1 1 (if kh == 3 then stripPadTop outLo else 0) pl isDw weights bias? act srcReg =
        .ok (dst, stages) := by
      simpa [hIs3x3Eq] using hConv
    have hOutStripPos : 0 < ({ outDims with h := outHi - outLo } : TensorDims).c ∧
        0 < ({ outDims with h := outHi - outLo } : TensorDims).h ∧
        0 < ({ outDims with h := outHi - outLo } : TensorDims).w := ⟨hc0, by dsimp only; omega, hw0⟩
    have hDwCS : isDw = true →
        ({ inDims with h := inHi - inLo } : TensorDims).c = ({ outDims with h := outHi - outLo } : TensorDims).c ∧
        1 < ({ inDims with h := inHi - inLo } : TensorDims).c ∧
        ¬(kh = 1 ∧ kw = 1 ∧ 1 = 1 ∧ 1 = 1) := hDwC
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeConv_sound (inDims := { inDims with h := inHi - inLo })
        (outDims := { outDims with h := outHi - outLo })
        hOutStripPos (Or.inl rfl) (Or.inl rfl) hDwCS hActV hInv.1 hSrcM hConv'
    let cinW := if isDw then 1 else inDims.c
    let taps := kh * kw
    let readGlobal (c y x : Nat) : UInt16 :=
      if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let weightAt (oc ci tp : Nat) : UInt16 :=
      weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
    let biasAt (oc : Nat) : UInt16 :=
      match (generalizing := false) bias? with
      | none => 0x0000
      | some b => b.getD oc 0x0000
    let outT : Tensor UInt16 outDims := fun ch r col =>
      act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw 1 1 pt pl isDw
        readGlobal weightAt biasAt ch.val r.val col.val)
    have hEval : evalDagNode vEnv (.neConv inId outId inDims outDims kh kw 1 1 pt pl isDw weights bias? act) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      simp only [evalDagNode, htLookup, ↓reduceDIte]; rfl
    rcases hDstM with ⟨dstBuf, hReadDst, hDstElem⟩
    have hDstM' : RegionMatches st' dst { outDims with h := outHi - outLo }
        (sliceTensor outDims outT outLo outHi hOutHiDim) :=
      ⟨dstBuf, hReadDst, fun ch oy col => by
        rw [hDstElem ch oy col]
        dsimp only [sliceTensor, outT]
        congr 2
        exact strip_neConv_eval_eq t hInH ⟨hOutLoHi, hOutHiLe⟩ hInHiDim hKernel hHalo
          ch.val oy.val col.val oy.isLt⟩
    refine ⟨_, st', hEval, ?_, hDomExt outId outDims outT,
      stripLiveStateMatch_after_step hInv hFreshV hOutH hOutLoHi hOutHiLe hOuts' hOutPres.1
        hDstV hDstM' hFrame hDisjAll hStageAll,
      outputRowsMatch_after_step hOutPrev hOuts' hOutPres hY01 hY1Le hOutGate⟩
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStep
  | pePool _ _ _ _ _ _ _ _ _ _ _ => cases hBody
  | nePool _ _ _ _ _ _ _ _ _ _ _ => cases hBody
  | cSlice _ _ _ _ _ => cases hBody
  | cConcat _ _ _ _ => cases hBody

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
    obtain ⟨loc', hStepVal, hRestVal⟩ := ex_bind_sd hVal
    obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hOutPrev'⟩ :=
      validateStripStep_sound hFullGt1 hY01 hY1Le hndV hDom hInv hOutPrev hStepVal
    obtain ⟨vEnvF, stF, hEvRest, hRunRest, hInvF, hOutPrevF⟩ :=
      validateStripSteps_sound hFullGt1 hY01 hY1Le hrestV hDom' hInv' hOutPrev' hRestVal
    exact ⟨vEnvF, stF, by simp [evalDagNodes, hEv1, hEvRest],
      by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind], hInvF, hOutPrevF⟩
  | _, _, _, _, _, [], _ :: _, _, _, _, _, _, _, _, _, hVal => by cases hVal
  | _, _, _, _, _, [], [], _ :: _, _, _, _, _, _, _, _, hVal => by cases hVal
  | _, _, _, _, _, _ :: _, [], _, _, _, _, _, _, _, _, hVal => by cases hVal
  | _, _, _, _, _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, hVal => by cases hVal

-- ============================================================================
-- 4. Outer Strip Induction, `validateStripDagHwx_sound`, and `S_c2_strip_dag`
-- ============================================================================

private theorem runTasksFrom_append (hwx : ByteArray) (info : HwxInfo) (totalTasks : Nat) :
    ∀ (start : Nat) (ts1 ts2 : List DecodedTask) (st : ProgState),
      Machine.runTasksFrom hwx info totalTasks start (ts1 ++ ts2) st =
      (Machine.runTasksFrom hwx info totalTasks start ts1 st >>=
        Machine.runTasksFrom hwx info totalTasks (start + ts1.length) ts2)
  | start, [], ts2, st => by
    simp [Machine.runTasksFrom, bind, Except.bind]
  | start, t :: ts1, ts2, st => by
    simp only [List.cons_append, Machine.runTasksFrom, bind, Except.bind]
    cases hStep : Machine.stepTask hwx info totalTasks start t st with
    | error e => rfl
    | ok st' =>
      have ih := runTasksFrom_append hwx info totalTasks (start + 1) ts1 ts2 st'
      have hIdx : start + (t :: ts1).length = start + 1 + ts1.length := by simp; omega
      rw [hIdx]; exact ih

private theorem initStripInputMap_props (hFull wFull : Nat) :
    ∀ {ss : List ValidatedSurface} {inps : List DagAneInput} {inMap : StripInputMap},
      initStripInputMap hFull wFull ss inps = .ok inMap →
      (∀ (s : ValidatedSurface) (inp : DagAneInput), (s, inp) ∈ ss.zip inps → s.span.toNat = surfSpan inp.dims) ∧
      (∀ v s d, (v, s, d) ∈ inMap →
        (s, { id := v, dims := d : DagAneInput }) ∈ ss.zip inps ∧ d.h = hFull ∧ d.w = wFull)
  | [], [], _, h => by
    cases h
    exact ⟨fun _ _ hm => by simp at hm, fun _ _ _ hm => by simp at hm⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | s :: ss, inp :: inps, _, h => by
    unfold initStripInputMap at h
    obtain ⟨_, hSpan, h⟩ := ex_bind_sd h; have hSpan := beq_iff_eq.mp (guardOk_sd hSpan)
    obtain ⟨_, hDims, h⟩ := ex_bind_sd h
    have hDims := guardOk_sd hDims; simp only [Bool.and_eq_true, beq_iff_eq] at hDims
    obtain ⟨rest, hRest, hPure⟩ := ex_bind_sd h; cases hPure
    have ⟨hSpRest, hMapRest⟩ := initStripInputMap_props hFull wFull hRest
    refine ⟨fun s' inp' hm => ?_, fun v s' d hm => ?_⟩
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact hSpan
      · exact hSpRest s' inp' hm'
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact ⟨List.mem_cons_self .., hDims.1, hDims.2⟩
      · obtain ⟨hm', hh', hw'⟩ := hMapRest v s' d hm'
        exact ⟨List.mem_cons_of_mem _ hm', hh', hw'⟩

private theorem initDagEnv_dom_sd (desc : DagAneDesc) (xs : desc.Inputs) (k : ValueId) :
    (lookupDagVal (initDagEnv desc xs) k).isSome =
    (lookupShape (dagInputShapeEnv desc.inputs.toList) k).isSome := by
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims),
      (lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) k).isSome =
      (lookupShape (dagInputShapeEnv (List.ofFn f)) k).isSome := by
    intro n; induction n with
    | zero => intro _ _; simp [List.ofFn, lookupDagVal, dagInputShapeEnv, lookupShape]
    | succ _ ih =>
      intro f g; rw [List.ofFn_succ, List.ofFn_succ, dagInputShapeEnv, lookupDagVal, lookupShape]
      by_cases hEq : (f 0).id == k
      · simp [hEq]
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih (fun i => f i.succ) (fun i => g i.succ)
  have hToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  rw [hToList]; exact hAux (fun i => desc.inputs[i]) xs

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
    unfold validateStripLoop at hLoop
    simp only [hsGe, ↓reduceIte] at hLoop
    have hEmpty := guardOk_sd hLoop
    have hNil : tasks = [] := by cases tasks with | nil => rfl | cons _ _ => simp at hEmpty
    subst hNil
    have hMinEq : min hFull (s * hOut) = min hFull (sCount * hOut) := by
      have h1 : hFull ≤ sCount * hOut := hSCountEq ▸ ceilDiv_mul_ge hOutGe1
      have h2 : sCount * hOut ≤ s * hOut := Nat.mul_le_mul_right hOut hsGe
      omega
    rw [hMinEq] at hOutM
    exact ⟨st, rfl, hOutM⟩
  | rem + 1, s, tasks, st, hRem, hInM, hOutM, hLoop => by
    have hsLt : s < sCount := by omega
    have hNotGe : ¬(s ≥ sCount) := by omega
    unfold validateStripLoop at hLoop
    simp only [hNotGe, ↓reduceIte] at hLoop
    obtain ⟨_, hTakeLen, hLoop⟩ := ex_bind_sd hLoop
    have hTakeLen : (tasks.take desc.nodes.size).length = desc.nodes.size := beq_iff_eq.mp (guardOk_sd hTakeLen)
    obtain ⟨_, hBandOk, hLoop⟩ := ex_bind_sd hLoop
    have hBandOk := guardOk_sd hBandOk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hBandOk
    obtain ⟨⟨outIvs, inIvs⟩, _, hLoop⟩ := ex_bind_sd hLoop; dsimp only at hLoop
    obtain ⟨_, _, hLoop⟩ := ex_bind_sd hLoop
    obtain ⟨stripLocFinal, hStripSteps, hLoop⟩ := ex_bind_sd hLoop
    obtain ⟨⟨outReg, outDims, outLo, outHi⟩, hOutLoc, hLoop⟩ := ex_bind_sd hLoop
    have hOutLoc := requireSome_sd hOutLoc; dsimp only at hLoop
    obtain ⟨_, hOutBandG, hLoop6⟩ := ex_bind_sd hLoop
    have hOutBandEq := guardOk_sd hOutBandG; simp only [Bool.and_eq_true, beq_iff_eq] at hOutBandEq
    obtain ⟨_, hOutDimsG, hLoop7⟩ := ex_bind_sd hLoop6
    have hOutDimsEq : outDims = { desc.outDims with h := (stripOutBand hFull hOut s).2 - (stripOutBand hFull hOut s).1 } :=
      of_decide_eq_true (guardOk_sd hOutDimsG)
    obtain ⟨_, hOutRegG, hRestLoop⟩ := ex_bind_sd hLoop7
    have hOutRegEq : outReg = outputStripSurfRegion out0 desc.outDims (stripOutBand hFull hOut s).1 :=
      of_decide_eq_true (guardOk_sd hOutRegG)
    have hy0Eq : (stripOutBand hFull hOut s).1 = s * hOut := rfl
    have hy1Eq : (stripOutBand hFull hOut s).2 = min hFull (s * hOut + hOut) := rfl
    have hy0Lt : s * hOut < hFull := stripOutBand_lt_full hOutGe1 (hSCountEq ▸ hsLt)
    have hMinPrev : min hFull (s * hOut) = s * hOut := Nat.min_eq_right (by omega)
    rw [hMinPrev] at hOutM
    have hInv0 : StripLiveStateMatch out0 hFull wFull (initDagEnv desc xs) inMap [] st :=
      ⟨⟨hOutM.choose, hOutM.choose_spec.1⟩, hInM, fun _ _ _ _ _ hm => by cases hm⟩
    obtain ⟨vEnvS, stAfter, hEvS, hRunStrip, hInvAfter, hOutAfter⟩ :=
      validateStripSteps_sound hFullGt1 hBandOk.1 (by omega)
        hNodesV (initDagEnv_dom_sd desc xs) hInv0 (by simpa [hy0Eq] using hOutM) hStripSteps
    have hvEq : vEnvS = vEnvOut := Option.some.inj (hEvS.symm.trans hEvOut)
    subst hvEq
    rcases hOutBandEq with ⟨rfl, rfl⟩
    rcases hOutDimsEq with rfl
    rcases hOutRegEq with rfl
    have ⟨_, _, _, fullD', hHi', t', hFull'H, _, ht'Lookup, hRegOutM⟩ :=
      hInvAfter.2.2 desc.outId
        (outputStripSurfRegion out0 desc.outDims (stripOutBand hFull hOut s).1)
        { desc.outDims with h := (stripOutBand hFull hOut s).2 - (stripOutBand hFull hOut s).1 }
        (stripOutBand hFull hOut s).1 (stripOutBand hFull hOut s).2 (lookupStripLoc_mem hOutLoc)
    have hSigEq : (⟨fullD', t'⟩ : DagVal) = ⟨desc.outDims, tOut⟩ :=
      Option.some.inj (ht'Lookup.symm.trans hLookupOut)
    have hFullDEq : fullD' = desc.outDims := congrArg Sigma.fst hSigEq
    subst hFullDEq
    have ht'Eq : t' = tOut := eq_of_heq (Sigma.mk.inj hSigEq).2
    subst t'
    rcases hOutAfter with ⟨yAfter, hyAfter, hRowsPrev⟩
    rcases hRegOutM with ⟨bufOut, hReadOut, hStripElems⟩
    simp only [outputStripSurfRegion, ProgState.readBuf, hyAfter, beq_self_eq_true,
      Array.find?_singleton, ↓reduceIte, Except.ok.injEq] at hReadOut
    subst hReadOut
    have hOutNext : OutputRowsMatch out0 desc.outDims tOut (min hFull ((s + 1) * hOut)) stAfter := by
      refine ⟨yAfter, hyAfter, fun ch r col hrLt => ?_⟩
      by_cases hlt0 : r.val < s * hOut
      · exact hRowsPrev ch r col (by simpa [hy0Eq] using hlt0)
      · have hNextEq : (s + 1) * hOut = s * hOut + hOut := by rw [Nat.add_mul, Nat.one_mul]
        have hoyLt : r.val - s * hOut < (stripOutBand hFull hOut s).2 - (stripOutBand hFull hOut s).1 := by
          rw [hy0Eq, hy1Eq]; omega
        have hElemS := hStripElems ch ⟨r.val - s * hOut, hoyLt⟩ col
        have hOffEq : (outputStripSurfRegion out0 desc.outDims (stripOutBand hFull hOut s).1).port.offset
            ch.val (r.val - s * hOut) col.val = surfOffset desc.outDims ch.val r.val col.val := by
          simp only [outputStripSurfRegion, MemPort.offset, surfOffset, hy0Eq]
          have h1 : s * hOut * surfRow desc.outDims + (r.val - s * hOut) * surfRow desc.outDims =
              r.val * surfRow desc.outDims := by
            rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
          omega
        unfold elem
        rw [← hOffEq, hElemS]
        dsimp only [sliceTensor]
        congr 2; apply Fin.ext; dsimp only; rw [hy0Eq]; omega
    have hInNext : StripInputMatch hFull wFull (initDagEnv desc xs) inMap stAfter := by
      -- `stAfter.inputs = st.inputs` since `stAfter` came from `hInvAfter.2.1` and `initDagEnv` lookup
      intro v surf inD hm
      have ⟨hc, hh, hw, t, htLookup, _⟩ := hInM v surf inD hm
      have ⟨_, _, _, t2, ht2Lookup, hRead2⟩ := hInvAfter.2.1 v surf inD hm
      -- `t` and `t2` agree because `lookupDagVal` on `initDagEnv` is preserved under `evalDagNodes`
      have hSameIn : ∀ {sE sEO : List (ValueId × TensorDims)} {vE vEO : DagEnv} {nds : List DagAneNode},
          DagNodesValid sE nds sEO →
          (∀ k, (lookupDagVal vE k).isSome = (lookupShape sE k).isSome) →
          evalDagNodes vE nds = some vEO →
          ∀ k val, lookupDagVal vE k = some val → lookupDagVal vEO k = some val := by
        intro sE sEO vE vEO nds hNV hD hEv
        induction nds generalizing sE vE with
        | nil => cases hEv; intro _ _ h; exact h
        | cons nd rest ih =>
          rcases hNV with ⟨hnd, hrest⟩
          unfold evalDagNodes at hEv
          cases h1 : evalDagNode vE nd with
          | none => simp [h1] at hEv
          | some vE' =>
            simp only [h1] at hEv
            have hFreshNd : lookupShape sE nd.outId = none := by
              cases nd with
              | unary _ _ _ _ => exact hnd.2.2.2.1
              | binary _ _ _ _ _ _ _ _ => exact hnd.2.2.2.1
              | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hnd.2.2.2.1
              | pePool _ _ _ _ _ _ _ _ _ _ _ => exact hnd.2.2.2.1
              | nePool _ _ _ _ _ _ _ _ _ _ _ => exact hnd.2.2.2.1
              | cSlice _ _ _ _ _ => exact hnd.2.2.2.1
              | cConcat _ _ _ _ => exact hnd.2.2.2.1
            have hFreshV := lookupDagVal_none_of_shape_none_sd hD hFreshNd
            have hvE'Cons : ∃ val', vE' = (nd.outId, val') :: vE := by
              cases nd with
              | unary inId outId dims op =>
                unfold evalDagNode at h1
                cases hl : lookupDagVal vE inId with
                | none => simp [hl] at h1
                | some dv =>
                  rcases dv with ⟨d, tv⟩; simp only [hl] at h1
                  split at h1
                  · cases h1; exact ⟨_, rfl⟩
                  · cases h1
              | binary xId zId outId xD zD oD op rev =>
                unfold evalDagNode at h1
                cases hl1 : lookupDagVal vE xId with
                | none => simp [hl1] at h1
                | some dv1 =>
                  cases hl2 : lookupDagVal vE zId with
                  | none => simp [hl1, hl2] at h1
                  | some dv2 =>
                    rcases dv1 with ⟨dx, tx⟩; rcases dv2 with ⟨dz, tz⟩
                    simp only [hl1, hl2] at h1
                    split at h1
                    · split at h1
                      · cases h1; exact ⟨_, rfl⟩
                      · cases h1
                    · cases h1
              | neConv inId outId inD oD kh kw sy sx pt pl isDw w b act =>
                unfold evalDagNode at h1
                cases hl : lookupDagVal vE inId with
                | none => simp [hl] at h1
                | some dv =>
                  rcases dv with ⟨d, tv⟩; simp only [hl] at h1
                  split at h1
                  · cases h1; exact ⟨_, rfl⟩
                  · cases h1
              | pePool inId outId inD oD kh kw sy sx pt pl kind =>
                unfold evalDagNode at h1
                cases hl : lookupDagVal vE inId with
                | none => simp [hl] at h1
                | some dv =>
                  rcases dv with ⟨d, tv⟩; simp only [hl] at h1
                  split at h1
                  · cases h1; exact ⟨_, rfl⟩
                  · cases h1
              | nePool inId outId inD oD kh kw sy sx pt pl kind =>
                unfold evalDagNode at h1
                cases hl : lookupDagVal vE inId with
                | none => simp [hl] at h1
                | some dv =>
                  rcases dv with ⟨d, tv⟩; simp only [hl] at h1
                  split at h1
                  · cases h1; exact ⟨_, rfl⟩
                  · cases h1
              | cSlice inId outId inD oD cStart =>
                unfold evalDagNode at h1
                cases hl : lookupDagVal vE inId with
                | none => simp [hl] at h1
                | some dv =>
                  rcases dv with ⟨d, tv⟩; simp only [hl] at h1
                  split at h1
                  · cases h1; exact ⟨_, rfl⟩
                  · cases h1
              | cConcat inIds outId inDs oD =>
                unfold evalDagNode at h1
                cases hl : lookupDagConcatInputs vE oD.h oD.w inIds inDs with
                | none => simp [hl] at h1
                | some ts => simp only [hl] at h1; cases h1; exact ⟨_, rfl⟩
            rcases hvE'Cons with ⟨val', rfl⟩
            have hD' : ∀ k, (lookupDagVal ((nd.outId, val') :: vE) k).isSome =
                (lookupShape ((nd.outId, nd.outDims) :: sE) k).isSome := fun k => by
              unfold lookupDagVal lookupShape; by_cases hk : nd.outId == k <;> simp [hk, hD k]
            intro k val hk
            have hne : nd.outId ≠ k := fun hEq => by subst hEq; rw [hFreshV] at hk; cases hk
            exact ih hrest hD' hEv k val (by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hne, hk])
      have htLookupOut := hSameIn hNodesV (initDagEnv_dom_sd desc xs) hEvOut v ⟨inD, t⟩ htLookup
      have hSigIn : (⟨inD, t⟩ : DagVal) = ⟨inD, t2⟩ := Option.some.inj (htLookupOut.symm.trans ht2Lookup)
      have htEq : t = t2 := eq_of_heq (Sigma.mk.inj hSigIn).2
      subst htEq
      exact ⟨hc, hh, hw, t, htLookup, hRead2⟩
    obtain ⟨stFinal, hRunRest, hOutFinal⟩ :=
      validateStripLoop_sound hOutH hFullGt1 hOutGe1 hSCountEq hNodesV hEvOut hLookupOut
        rem (s + 1) (tasks.drop desc.nodes.size) stAfter (by omega) hInNext hOutNext hRestLoop
    refine ⟨stFinal, ?_, hOutFinal⟩
    have hSplit : Machine.runTasksFrom hwx info totalTasks (s * desc.nodes.size) tasks st =
        Machine.runTasksFrom hwx info totalTasks (s * desc.nodes.size)
          (tasks.take desc.nodes.size ++ tasks.drop desc.nodes.size) st := by
      rw [List.take_append_drop]
    rw [hSplit, runTasksFrom_append, hRunStrip]
    simp only [bind, Except.bind, hTakeLen]
    have hIdx : s * desc.nodes.size + desc.nodes.size = (s + 1) * desc.nodes.size := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hIdx]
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
  obtain ⟨_, _, hVal⟩ := ex_bind_sd hVal
  obtain ⟨_, hSCountGt1, hVal⟩ := ex_bind_sd hVal
  obtain ⟨_, hOutGe1B, hVal⟩ := ex_bind_sd hVal
  have hOutGe1 : 1 ≤ aneOut.stripHeight := by simpa using guardOk_sd hOutGe1B
  obtain ⟨_, hFullDimsOk, hVal⟩ := ex_bind_sd hVal
  have hFullDimsOk := guardOk_sd hFullDimsOk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hFullDimsOk
  have hFullGt1 : 1 < desc.outDims.h := hFullDimsOk.1
  obtain ⟨_, hSCountEqB, hVal⟩ := ex_bind_sd hVal
  have hSCountEq : aneOut.stripCount = ceilDiv desc.outDims.h aneOut.stripHeight :=
    beq_iff_eq.mp (guardOk_sd hSCountEqB)
  obtain ⟨text, hSlice, hVal⟩ := ex_bind_sd hVal
  obtain ⟨tasks, hDecode, hVal⟩ := ex_bind_sd hVal
  obtain ⟨_, hTGe, hVal⟩ := ex_bind_sd hVal; have hTGe : 1 ≤ tasks.size := by simpa using guardOk_sd hTGe
  obtain ⟨_, _, hVal⟩ := ex_bind_sd hVal
  obtain ⟨_, hInSz, hVal⟩ := ex_bind_sd hVal; have hInSz := beq_iff_eq.mp (guardOk_sd hInSz)
  obtain ⟨_, hOutSz, hVal⟩ := ex_bind_sd hVal; have hOutSz := beq_iff_eq.mp (guardOk_sd hOutSz)
  obtain ⟨_, hInNdB, hVal⟩ := ex_bind_sd hVal; have hInNdB := guardOk_sd hInNdB
  obtain ⟨_, hOutNdB, hVal⟩ := ex_bind_sd hVal; have hOutNdB := guardOk_sd hOutNdB
  obtain ⟨out0, hOut0, hVal⟩ := ex_bind_sd hVal; have hOut0 := requireSome_sd hOut0
  obtain ⟨_, _, hVal⟩ := ex_bind_sd hVal
  obtain ⟨inMap, hInMap, hVal⟩ := ex_bind_sd hVal
  obtain ⟨radii, _, hLoop⟩ := ex_bind_sd hVal
  have hOutsEq : info.surfaces.filter (·.direction == .output) = #[out0] := by
    cases h : info.surfaces.filter (·.direction == .output) with
    | mk l => cases l with
      | nil => rw [h] at hOutSz; simp at hOutSz
      | cons a t => cases t with
        | nil => rw [h] at hOut0; simp at hOut0; subst hOut0; rfl
        | cons _ _ => rw [h] at hOutSz; simp at hOutSz
  have ⟨hSpans, hInMapMem⟩ := initStripInputMap_props desc.outDims.h desc.outDims.w hInMap
  have hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup := by
    simpa using of_decide_eq_true hInNdB
  have hSurfToList : (desc.inputSurfaces xs).toList =
      List.ofFn (fun i : Fin desc.inputs.size => surfaceOf desc.inputs[i].dims (xs i)) := by
    apply List.ext_getElem <;> simp [DagAneDesc.inputSurfaces]
  have hInpToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  have hAllSurfSize : ((info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true := by
    rw [Array.all_eq_true]; intro idx hidx
    have hidx1 : idx < (info.surfaces.filter (·.direction == .input)).size := by simp at hidx; omega
    have hidx2 : idx < desc.inputs.size := by omega
    have hMem : ((info.surfaces.filter (·.direction == .input))[idx], desc.inputs[idx]) ∈
        (info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList := by
      have hlenZ : idx < ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList).length := by
        rw [List.length_zip, Array.length_toList, Array.length_toList]; omega
      have hGet : ((info.surfaces.filter (·.direction == .input)).toList.zip desc.inputs.toList)[idx]'hlenZ =
          ((info.surfaces.filter (·.direction == .input))[idx], desc.inputs[idx]) := by
        rw [List.getElem_zip]; rfl
      rw [← hGet]; exact List.getElem_mem hlenZ
    have hSp := hSpans _ _ hMem
    simp [DagAneDesc.inputSurfaces, surfaceOf, hSp]
  let st0 : ProgState := {
    inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
    outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[], scratch := #[]
  }
  rcases hValid with ⟨hI1, hI3, hN1, hIdNd, hInPos, envFinal, hNodesV, hOutNone0, hOutShape⟩
  obtain ⟨vEnvOut, hEvOut, hShapesOut⟩ := evalDagNodes_valid (initDagEnv_shapesMatch desc xs) hNodesV
  obtain ⟨tOut, hLookupOut⟩ := hShapesOut desc.outId desc.outDims hOutShape
  have hEvalEq : desc.evalTensor xs = some tOut := by simp [DagAneDesc.evalTensor, hEvOut, hLookupOut]
  have hEvalGet : desc.eval ⟨hI1, hI3, hN1, hIdNd, hInPos, envFinal, hNodesV, hOutNone0, hOutShape⟩ xs = tOut := by
    unfold DagAneDesc.eval; simp [hEvalEq]
  have hInM0 : StripInputMatch desc.outDims.h desc.outDims.w (initDagEnv desc xs) inMap st0 := by
    intro v s d hm
    obtain ⟨hsMem, hdH, hdW⟩ := hInMapMem v s d hm
    rw [hInpToList] at hsMem
    obtain ⟨i, hd, hid, hSurfMem, hEnvMem⟩ :=
      mem_zip_ofFn_find (info.surfaces.filter (·.direction == .input)).toList
        (fun j => desc.inputs[j]) xs (by rw [Array.length_toList]; exact hInSz) hsMem
    have hPosI := hInPos desc.inputs[i] (List.mem_iff_getElem.mpr ⟨i.val, by simp, rfl⟩)
    have hEnvNd : ((initDagEnv desc xs).map Prod.fst).Nodup := by
      have hmap : (initDagEnv desc xs).map Prod.fst = desc.inputs.toList.map (·.id) := by
        apply List.ext_getElem <;> simp [initDagEnv]
      rw [hmap]; exact hIdNd
    have hReadBuf : st0.readBuf (.inputSurf s.sect.addr s.span.toNat) =
        .ok (surfaceOf desc.inputs[i].dims (xs i)) := by
      have hZip : ((info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)).toList =
          (info.surfaces.filter (·.direction == .input)).toList.zip (desc.inputSurfaces xs).toList := by
        apply List.ext_getElem <;> simp
      have hFind : ∀ {α : Type} (a : Array α) (p : α → Bool), a.find? p = a.toList.find? p := fun a p => by
        cases a; simp
      dsimp only [ProgState.readBuf, st0]
      rw [hFind, hZip, hSurfToList, find_zip_nodup (f := fun s : ValidatedSurface => s.sect.addr) hInNdList hSurfMem]
    rw [← hd, ← hid]
    exact ⟨hPosI.1, hd ▸ hdH, hd ▸ hdW, xs i, lookupDagVal_of_mem_nodup hEnvNd hEnvMem, hReadBuf⟩
  have hOutM0 : OutputRowsMatch out0 desc.outDims tOut (min desc.outDims.h (0 * aneOut.stripHeight)) st0 :=
    ⟨Array.replicate (out0.span.toNat / 2) none, by simp [st0, hOutsEq], fun _ _ _ hr => by simp at hr⟩
  obtain ⟨stFinal, hRunAll, hOutFinal⟩ :=
    validateStripLoop_sound rfl hFullGt1 hOutGe1 hSCountEq hNodesV hEvOut hLookupOut
      aneOut.stripCount 0 tasks.toList st0 (by omega) hInM0 hOutM0 hLoop
  rcases hOutFinal with ⟨y, hyEq, hAllRows⟩
  have hCover : min desc.outDims.h (aneOut.stripCount * aneOut.stripHeight) = desc.outDims.h :=
    Nat.min_eq_left (hSCountEq ▸ ceilDiv_mul_ge hOutGe1)
  rw [hCover] at hAllRows
  refine ⟨y, ?_, fun ch r col => by rw [hEvalGet]; exact hAllRows ch r col r.isLt⟩
  unfold Machine.runProgram
  have hInSurfSz : (desc.inputSurfaces xs).size = (info.surfaces.filter (·.direction == .input)).size := by
    simp [DagAneDesc.inputSurfaces, hInSz]
  simp only [hSlice, hDecode, show ¬(tasks.size < 1) by omega, hInNdB, hOutNdB, hInSurfSz,
    hAllSurfSize, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]
  change (Machine.runTasksFrom hwx info tasks.size 0 tasks.toList st0 >>=
    fun stF => pure (stF.outputs.map Prod.snd)) = .ok #[y]
  have hRun0 : Machine.runTasksFrom hwx info tasks.size 0 tasks.toList st0 = .ok stFinal := by
    simpa using hRunAll
  rw [hRun0]; simp [hyEq, bind, Except.bind, pure, Except.pure]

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
-- 5. `compileAneProgram` Strip Gate & End-to-End Theorems
-- ============================================================================

private theorem finalizeAneCompile_strip_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c false = .ok (aneOut, cm))
    (hAxis : aneOut.stripAxis = 2)
    (hGt1 : aneOut.stripCount > 1)
    (hNodesPos : 0 < aneIn.graph.nodes.size)
    (htot : cm.verifySummary.total = aneOut.stripCount * aneIn.graph.nodes.size) :
    validateStripDagHwx aneIn aneOut cm.hwx cm.info false = .ok () := by
  unfold finalizeAneCompile at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  have hAfter1 :
      (do
        if c.verifySummary.total == aneIn.graph.nodes.size then
          validateDagHwx aneIn c.hwx c.info false
        else if a.stripAxis == 2 && a.stripCount > 1 &&
                c.verifySummary.total == a.stripCount * aneIn.graph.nodes.size then
          validateStripDagHwx aneIn a c.hwx c.info false
        pure (a, c)) = .ok (aneOut, cm) := by
    by_cases h1 : (c.verifySummary.total == 1) = true
    · simp only [h1, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := ex_bind_sd h
      obtain ⟨_, _, h⟩ := ex_bind_sd h
      exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      exact h
  have hPairEq : a = aneOut ∧ c = cm := by
    split at hAfter1
    · obtain ⟨_, _, hPure⟩ := ex_bind_sd hAfter1; cases hPure; exact ⟨rfl, rfl⟩
    · split at hAfter1
      · obtain ⟨_, _, hPure⟩ := ex_bind_sd hAfter1; cases hPure; exact ⟨rfl, rfl⟩
      · cases hAfter1; exact ⟨rfl, rfl⟩
  rcases hPairEq with ⟨rfl, rfl⟩
  have hNe : (c.verifySummary.total == aneIn.graph.nodes.size) = false := by
    rw [beq_eq_false_iff_ne]
    have hMulGt : aneIn.graph.nodes.size < a.stripCount * aneIn.graph.nodes.size := by
      have : 2 * aneIn.graph.nodes.size ≤ a.stripCount * aneIn.graph.nodes.size :=
        Nat.mul_le_mul_right _ hGt1
      omega
    omega
  have hCond : (a.stripAxis == 2 && a.stripCount > 1 &&
      c.verifySummary.total == a.stripCount * aneIn.graph.nodes.size) = true := by
    simp [hAxis, hGt1, htot]
  simp only [hNe, Bool.false_eq_true, ↓reduceIte, hCond] at hAfter1
  obtain ⟨_, hVal, hPure⟩ := ex_bind_sd hAfter1
  cases hPure
  exact hVal

private theorem finalizeAneCompile_strict_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c true = .ok (aneOut, cm)) :
    validateDagHwx aneIn cm.hwx cm.info true = .ok () ∨
    validateStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok () := by
  unfold finalizeAneCompile at h
  simp only [↓reduceIte] at h
  have hAfter1 :
      (do
        if !aneIn.donations.isEmpty then
          throw "strict-verified: buffer donations are not supported"
        if a.stripCount == 1 then
          validateDagHwx aneIn c.hwx c.info true
        else if a.stripAxis == 2 && a.stripCount > 1 &&
                c.verifySummary.total == a.stripCount * aneIn.graph.nodes.size then
          validateStripDagHwx aneIn a c.hwx c.info true
        else
          throw s!"strict-verified: unsupported strip/task configuration (stripAxis={a.stripAxis}, stripCount={a.stripCount}, total={c.verifySummary.total}, nodes={aneIn.graph.nodes.size})"
        pure (a, c)) = .ok (aneOut, cm) := by
    by_cases h1 : (c.verifySummary.total == 1) = true
    · simp only [h1, ↓reduceIte] at h
      obtain ⟨_, _, h⟩ := ex_bind_sd h
      obtain ⟨_, _, h⟩ := ex_bind_sd h
      exact h
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      exact h
  by_cases hDon : aneIn.donations.isEmpty = true
  · simp only [hDon, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hAfter1
    by_cases h1 : (a.stripCount == 1) = true
    · simp only [h1, ↓reduceIte] at hAfter1
      obtain ⟨_, hVal, hPure⟩ := ex_bind_sd hAfter1
      cases hPure; exact Or.inl hVal
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hAfter1
      by_cases h2 : (a.stripAxis == 2 && decide (a.stripCount > 1) &&
          c.verifySummary.total == a.stripCount * aneIn.graph.nodes.size) = true
      · simp only [h2, ↓reduceIte] at hAfter1
        obtain ⟨_, hVal, hPure⟩ := ex_bind_sd hAfter1
        cases hPure; exact Or.inr hVal
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hAfter1
        obtain ⟨_, hE, _⟩ := ex_bind_sd hAfter1
        cases hE
  · have hDonF : aneIn.donations.isEmpty = false := by
      cases hb : aneIn.donations.isEmpty with
      | false => rfl
      | true => exact absurd hb hDon
    simp only [hDonF, Bool.not_false, ↓reduceIte] at hAfter1
    obtain ⟨_, hE, _⟩ := ex_bind_sd hAfter1
    cases hE

/-- Fail-closed gate: every `.ok (aneOut, cm)` returned by `compileAneProgram aneIn ... true`
    has passed either `validateDagHwx ... true` or `validateStripDagHwx ... true`. -/
theorem compileAneProgram_strict_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW true = .ok (aneOut, cm)) :
    validateDagHwx aneIn cm.hwx cm.info true = .ok () ∨
    validateStripDagHwx aneIn aneOut cm.hwx cm.info true = .ok () := by
  unfold compileAneProgram at h
  obtain ⟨aneSplit, _, h⟩ := ex_bind_sd h
  cases stripMode with
  | off =>
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    exact finalizeAneCompile_strict_sound h
  | fixed hOut =>
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    exact finalizeAneCompile_strict_sound h
  | auto =>
    dsimp only at h
    repeat
      first
        | exact finalizeAneCompile_strict_sound h
        | (obtain ⟨_, _, h⟩ := ex_bind_sd h)
        | split at h

/-- Every H-stripped `.ok (aneOut, cm)` returned by `compileAneProgram aneIn`
    (`aneOut.stripAxis = 2`, `aneOut.stripCount > 1`, `total = stripCount * nodes.size`,
    `0 < nodes.size`) has passed `validateStripDagHwx`. -/
theorem compileAneProgram_strip_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm))
    (hAxis : aneOut.stripAxis = 2)
    (hGt1 : aneOut.stripCount > 1)
    (hNodesPos : 0 < aneIn.graph.nodes.size)
    (htot : cm.verifySummary.total = aneOut.stripCount * aneIn.graph.nodes.size) :
    validateStripDagHwx aneIn aneOut cm.hwx cm.info = .ok () := by
  unfold compileAneProgram at h
  obtain ⟨aneSplit, _, h⟩ := ex_bind_sd h
  cases stripMode with
  | off =>
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    exact finalizeAneCompile_strip_sound h hAxis hGt1 hNodesPos htot
  | fixed hOut =>
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    obtain ⟨_, _, h⟩ := ex_bind_sd h
    exact finalizeAneCompile_strip_sound h hAxis hGt1 hNodesPos htot
  | auto =>
    dsimp only at h
    repeat
      first
        | exact finalizeAneCompile_strip_sound h hAxis hGt1 hNodesPos htot
        | (obtain ⟨_, _, h⟩ := ex_bind_sd h)
        | split at h

private theorem dagAneProgram_nodes_pos {aneIn : AneProgram} (h : DagAneProgram aneIn) :
    0 < aneIn.graph.nodes.size := by
  have hSome := Option.some_get h
  unfold extractDagAne? at hSome
  split at hSome
  · cases hSome
  · split at hSome
    · cases hSome
    · rename_i hsz
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hsz
      omega

/-- End-to-end soundness of C2's `compileAneProgram` with Spatial H-Strip Splitting
    (`StripMode.off`, `StripMode.fixed`, `StripMode.auto`, `stripAxis = 2`, `stripCount ≥ 1`). -/
theorem backend_strip_dag_sound : Vane.Spec.S_c2_strip_dag := by
  intro aneIn stripMode allowW aneOut cm hComp hAxis hGe1 htot hDag xs
  by_cases h1 : aneOut.stripCount = 1
  · have htot1 : cm.verifySummary.total = aneIn.graph.nodes.size := by
      rw [h1, Nat.one_mul] at htot; exact htot
    exact backend_dag_sound aneIn stripMode allowW aneOut cm hComp htot1 hDag xs
  · have hGt1 : aneOut.stripCount > 1 := by omega
    have hPos : 0 < aneIn.graph.nodes.size := dagAneProgram_nodes_pos hDag
    exact validateStripDagHwx_sound aneIn aneOut cm.hwx cm.info
      (compileAneProgram_strip_validated aneIn stripMode allowW aneOut cm hComp hAxis hGt1 hPos htot)
      hDag xs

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

/-- Unbroken end-to-end CoreIR → CoreFuse → LayoutSelect → compileAneProgram (with Spatial H-Strip
    Splitting) → concrete 4-micro-op concurrent HWX execution soundness. -/
theorem e2e_core_to_hwx_strip_concurrent_sound : Vane.Spec.S_e2e_core_to_hwx_strip_concurrent := by
  intro g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 g2 hCore hLower hComp hAxis hGe1 hTot
  obtain ⟨summary, fps, hFp, hSz, _, _, _⟩ :=
    compileAneProgram_verifyFootprints aneProg stripMode allowW aneOut cm false hComp
  refine ⟨summary, fps, hFp, hSz, ?_⟩
  intro env yCore hEval0
  let g_dce := dce g0
  have hwf_dce : WellFormed g_dce := wellFormed_dce g0 hwf0
  have hev_dce : evalGraphOutputs coreFp16Sem g_dce env = some [yCore] :=
    evalGraph_dce coreFp16Sem g0 hwf0 env [yCore] hEval0
  let g1 := viewSimplify g_dce fuel
  have hvs := evalGraph_viewSimplify coreFp16Sem coreFp16Sem_viewLaw fuel
  have hwf1 : WellFormed g1 := hvs.1 g_dce hwf_dce
  have hev1 : evalGraphOutputs coreFp16Sem g1 env = some [yCore] :=
    hvs.2 g_dce hwf_dce env [yCore] hev_dce
  have hev2 : evalGraphOutputs coreFp16Sem g2 env = some [yCore] :=
    s_fuseSiluCore_unfolded coreFp16Sem coreFp16Sem_siluLaw g1 hwf1 env [yCore] hev1
  obtain ⟨hDag, hDim, hLow⟩ := lowerCoreToAne_sound g2 opts aneProg hCore hLower
  obtain ⟨xs, hsh, hSurfs, hDagEq⟩ := hLow env yCore hev2
  obtain ⟨yHwx, hRun, hHwxEq⟩ :=
    backend_strip_dag_sound aneProg stripMode allowW aneOut cm hComp hAxis hGe1 hTot hDag xs
  refine ⟨dagAneInputSurfaces aneProg hDag xs, yHwx, hSurfs, ?_, hsh, ?_⟩
  · intro tr stEnd hTr hDone
    exact runProgramConcurrent_eq_runProgram cm.hwx cm.info summary fps
      (dagAneInputSurfaces aneProg hDag xs) #[yHwx] hFp hRun tr stEnd hTr hDone
  · intro ch r col
    have h1 := hHwxEq ⟨ch.val, hDim.symm ▸ ch.isLt⟩ ⟨r.val, hDim.symm ▸ r.isLt⟩
      ⟨col.val, hDim.symm ▸ col.isLt⟩
    have h2 := hDagEq ⟨ch.val, hDim.symm ▸ ch.isLt⟩ ⟨r.val, hDim.symm ▸ r.isLt⟩
      ⟨col.val, hDim.symm ▸ col.isLt⟩
    rw [h2] at h1
    have hElemEq : elem (coreDagOutDims g2 hCore) yHwx ch r col =
        elem (dagAneOutDims aneProg hDag) yHwx ⟨ch.val, hDim.symm ▸ ch.isLt⟩
          ⟨r.val, hDim.symm ▸ r.isLt⟩ ⟨col.val, hDim.symm ▸ col.isLt⟩ := by
      unfold elem; dsimp only; rw [hDim]
    rw [hElemEq, h1]

/-- Unfolded monomorphic form of `e2e_core_to_hwx_strip_concurrent_sound`
    (registered in `Test/Audit.lean`). -/
theorem s_e2e_core_to_hwx_strip_concurrent_unfolded :
    ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g0 →
      let g2 := fuseSiluCore (viewSimplify (dce g0) fuel)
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
          evalGraphOutputs coreFp16Sem g0 env = some [yCore] →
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

/-- Fail-closed end-to-end soundness under `strictVerified = true` (`--strict-verified`):
    requires NO `CoreDagGraph`, NO `DagAneProgram`, NO `stripAxis = 2`, and NO task-count hypothesis. -/
theorem e2e_strict_verified_concurrent_sound : Vane.Spec.S_e2e_strict_verified_concurrent := by
  intro g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 hStrict g2 hLower hComp
  have hCore : CoreDagGraph g2 := lowerCoreToAne_strict_coreDag g2 opts aneProg hStrict hLower
  obtain ⟨summary, fps, hFp, hSz, _, _, _⟩ :=
    compileAneProgram_verifyFootprints aneProg stripMode allowW aneOut cm true hComp
  refine ⟨hCore, summary, fps, hFp, hSz, ?_⟩
  intro env yCore hEval0
  let g_dce := dce g0
  have hwf_dce : WellFormed g_dce := wellFormed_dce g0 hwf0
  have hev_dce : evalGraphOutputs coreFp16Sem g_dce env = some [yCore] :=
    evalGraph_dce coreFp16Sem g0 hwf0 env [yCore] hEval0
  let g1 := viewSimplify g_dce fuel
  have hvs := evalGraph_viewSimplify coreFp16Sem coreFp16Sem_viewLaw fuel
  have hwf1 : WellFormed g1 := hvs.1 g_dce hwf_dce
  have hev1 : evalGraphOutputs coreFp16Sem g1 env = some [yCore] :=
    hvs.2 g_dce hwf_dce env [yCore] hev_dce
  have hev2 : evalGraphOutputs coreFp16Sem g2 env = some [yCore] :=
    s_fuseSiluCore_unfolded coreFp16Sem coreFp16Sem_siluLaw g1 hwf1 env [yCore] hev1
  obtain ⟨hDag, hDim, hLow⟩ := lowerCoreToAne_sound g2 opts aneProg hCore hLower
  obtain ⟨xs, hsh, hSurfs, hDagEq⟩ := hLow env yCore hev2
  have hRunEx : ∃ yHwx,
      Machine.runProgram cm.hwx cm.info (dagAneInputSurfaces aneProg hDag xs) = .ok #[yHwx] ∧
      ∀ (ch : Fin (dagAneOutDims aneProg hDag).c) (r : Fin (dagAneOutDims aneProg hDag).h)
        (col : Fin (dagAneOutDims aneProg hDag).w),
        elem (dagAneOutDims aneProg hDag) yHwx ch r col = some (dagAneSem aneProg hDag xs ch r col) := by
    rcases compileAneProgram_strict_validated aneProg stripMode allowW aneOut cm hComp with hDagVal | hStripVal
    · exact validateDagHwx_sound aneProg cm.hwx cm.info true hDagVal hDag xs
    · exact validateStripDagHwx_sound aneProg aneOut cm.hwx cm.info hStripVal hDag xs
  obtain ⟨yHwx, hRun, hHwxEq⟩ := hRunEx
  refine ⟨dagAneInputSurfaces aneProg hDag xs, yHwx, hSurfs, ?_, hsh, ?_⟩
  · intro tr stEnd hTr hDone
    exact runProgramConcurrent_eq_runProgram cm.hwx cm.info summary fps
      (dagAneInputSurfaces aneProg hDag xs) #[yHwx] hFp hRun tr stEnd hTr hDone
  · intro ch r col
    have h1 := hHwxEq ⟨ch.val, hDim.symm ▸ ch.isLt⟩ ⟨r.val, hDim.symm ▸ r.isLt⟩
      ⟨col.val, hDim.symm ▸ col.isLt⟩
    have h2 := hDagEq ⟨ch.val, hDim.symm ▸ ch.isLt⟩ ⟨r.val, hDim.symm ▸ r.isLt⟩
      ⟨col.val, hDim.symm ▸ col.isLt⟩
    rw [h2] at h1
    have hElemEq : elem (coreDagOutDims g2 hCore) yHwx ch r col =
        elem (dagAneOutDims aneProg hDag) yHwx ⟨ch.val, hDim.symm ▸ ch.isLt⟩
          ⟨r.val, hDim.symm ▸ r.isLt⟩ ⟨col.val, hDim.symm ▸ col.isLt⟩ := by
      unfold elem; dsimp only; rw [hDim]
    rw [hElemEq, h1]

/-- Unfolded monomorphic form of `e2e_strict_verified_concurrent_sound`
    (registered in `Test/Audit.lean`). -/
theorem s_e2e_strict_verified_concurrent_unfolded :
    ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g0 →
      opts.strictVerified = true →
      let g2 := fuseSiluCore (viewSimplify (dce g0) fuel)
      lowerCoreToAne g2 opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW true = .ok (aneOut, cm) →
      ∃ (hCore : CoreDagGraph g2) (summary : TaskVerifySummary)
        (fps : Array VerifiedTaskFootprint),
        verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
        fps.size = cm.verifySummary.total ∧
        ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
          evalGraphOutputs coreFp16Sem g0 env = some [yCore] →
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
  e2e_strict_verified_concurrent_sound

end Vane.Proofs.V2
