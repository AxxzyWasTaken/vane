import Vane.Proofs.C5SemDefs
import Vane.Backend.Cascade
import Vane.IR.Passes.DecomposeConv
import Vane.Proofs.C3Backend
import Vane.Proofs.C4Conv

namespace Vane.Proofs.C5SemanticPasses

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Alloc
open Vane.Program
open Vane.Tiling
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Quant
open Vane.Matmul
open Vane.IR
open Vane.Ane
open Vane.Backend.Cascade
open Vane.Proofs.C3Backend
open Vane.Proofs.C4Conv
open ScalarField

-- ============================================================================
-- Section 7: L2 Full `Cascade` Strip-Unrolling Convolution Value Equivalence
-- ============================================================================

/-- Eligible cascade layer (`3x3` stride-1 same-pad conv with halo radius `1`,
    `1x1` conv with radius `0`, or pointwise PE/LUT op with radius `0`). -/
inductive CascadeLayer (α : Type) where
  | conv3x3Same (cin cout : Nat) (w : Nat → Nat → Nat → Nat → α) (bias? : Option (Nat → α)) (act : ConvActivation)
  | conv1x1 (cin cout : Nat) (w : Nat → Nat → Nat → Nat → α) (bias? : Option (Nat → α)) (act : ConvActivation)
  | pointwise (f : α → α)

def CascadeLayer.radius {α : Type} : CascadeLayer α → Nat
  | .conv3x3Same .. => 1
  | .conv1x1 .. => 0
  | .pointwise _ => 0

/-- Single cascade layer evaluated on the full frame `(hFull × W)`. -/
def evalCascadeLayerFull {α : Type} [ScalarField α] (ops : ScalarOps α)
    (hFull W : Nat) (layer : CascadeLayer α) (x : Nat → Nat → Nat → α) : Nat → Nat → Nat → α :=
  match layer with
  | .conv3x3Same cin cout w bias? act =>
    evalConvElem ops hFull W cin cout 3 3 1 1 1 1 x w bias? act
  | .conv1x1 cin cout w bias? act =>
    evalConvElem ops hFull W cin cout 1 1 1 1 0 0 x w bias? act
  | .pointwise f =>
    fun c y ox => f (x c y ox)

/-- Single cascade layer evaluated on an H-strip covering output rows `[outLo, outHi)`
    with input strip rows `[inLo, inHi) = haloInBand hFull layer.radius outLo outHi`,
    using `Cascade.stripPadTop outLo` and `Cascade.stripPadBot outHi hFull`! -/
def evalCascadeLayerStripH {α : Type} [ScalarField α] (ops : ScalarOps α)
    (hFull W outLo outHi : Nat) (layer : CascadeLayer α) (xStrip : Nat → Nat → Nat → α) :
    Nat → Nat → Nat → α :=
  let (inLo, inHi) := haloInBand hFull layer.radius outLo outHi
  let inH := inHi - inLo
  match layer with
  | .conv3x3Same cin cout w bias? act =>
    let pt := stripPadTop outLo
    evalConvElem ops inH W cin cout 3 3 1 1 pt 1 xStrip w bias? act
  | .conv1x1 cin cout w bias? act =>
    evalConvElem ops inH W cin cout 1 1 1 1 0 0 xStrip w bias? act
  | .pointwise f =>
    fun c y' ox => f (xStrip c y' ox)

/-- Exact single-layer 3x3 H-strip convolution equivalence (using `Cascade.haloInBand`,
    `Cascade.stripPadTop`, and `Cascade.stripPadBot`):
    if `xStrip` agrees with full tensor `xFull` on the halo rows `[inLo, inHi)`, then
    the strip 3x3 conv with top pad `stripPadTop outLo` equals unstripped `conv3x3Same`
    at EVERY coordinate `(oc, y', ox)` (`y' < outHi - outLo`, `ox < W`)! -/
theorem cascade_hStrip_conv3x3_single_layer_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (hFull W cin cout outLo outHi : Nat)
    (hBand : outLo < outHi) (hHi : outHi ≤ hFull)
    (xFull xStrip : Nat → Nat → Nat → α)
    (w : Nat → Nat → Nat → Nat → α) (bias? : Option (Nat → α)) (act : ConvActivation)
    (hInAgree : let (inLo, inHi) := haloInBand hFull 1 outLo outHi
      ∀ c y' ox, y' < inHi - inLo → ox < W → xStrip c y' ox = xFull c (inLo + y') ox)
    (oc y' ox : Nat) (hy' : y' < outHi - outLo) (_hox : ox < W) :
    evalCascadeLayerStripH ops hFull W outLo outHi (.conv3x3Same cin cout w bias? act) xStrip oc y' ox =
    evalCascadeLayerFull ops hFull W (.conv3x3Same cin cout w bias? act) xFull oc (outLo + y') ox := by
  unfold evalCascadeLayerStripH evalCascadeLayerFull CascadeLayer.radius
  dsimp only
  unfold evalConvElem
  have hActBias : ∀ a1 a2 : α, a1 = a2 →
      applyConvAct ops act (match bias? with | some b => add a1 (b oc) | none => a1) =
      applyConvAct ops act (match bias? with | some b => add a2 (b oc) | none => a2) := fun _ _ h => by rw [h]
  apply hActBias
  apply sumFin_congr; intro ic' _
  apply sumFin_congr; intro ky hky
  apply sumFin_congr; intro kx hkx
  congr 1
  unfold haloInBand at hInAgree ⊢
  unfold stripPadTop
  dsimp only at hInAgree ⊢
  simp only [Int.ofNat_one]
  by_cases hLo0 : outLo = 0
  · subst hLo0
    simp only [Nat.not_le.mpr (Nat.zero_lt_one), ↓reduceIte, beq_self_eq_true, Nat.sub_zero, Nat.zero_add, Int.ofNat_one] at hInAgree ⊢
    by_cases hIn : 0 ≤ (y' : Int) * (1 : Int) + (ky : Int) - (1 : Int) ∧
                   (y' : Int) * (1 : Int) + (ky : Int) - (1 : Int) < (hFull : Int) ∧
                   0 ≤ (ox : Int) * (1 : Int) + (kx : Int) - (1 : Int) ∧
                   (ox : Int) * (1 : Int) + (kx : Int) - (1 : Int) < (W : Int)
    · have hInStrip : 0 ≤ (y' : Int) * (1 : Int) + (ky : Int) - (1 : Int) ∧
                      (y' : Int) * (1 : Int) + (ky : Int) - (1 : Int) < ((min hFull (outHi + 1) : Nat) : Int) ∧
                      0 ≤ (ox : Int) * (1 : Int) + (kx : Int) - (1 : Int) ∧
                      (ox : Int) * (1 : Int) + (kx : Int) - (1 : Int) < (W : Int) := by omega
      simp only [hIn, hInStrip, and_self, ↓reduceIte]
      congr 1
      exact hInAgree _ ((y' : Int) * (1 : Int) + (ky : Int) - (1 : Int)).toNat
        ((ox : Int) * (1 : Int) + (kx : Int) - (1 : Int)).toNat (by omega) (by omega)
    · have hOutStrip : ¬ (0 ≤ (y' : Int) * (1 : Int) + (ky : Int) - (1 : Int) ∧
                          (y' : Int) * (1 : Int) + (ky : Int) - (1 : Int) < ((min hFull (outHi + 1) : Nat) : Int) ∧
                          0 ≤ (ox : Int) * (1 : Int) + (kx : Int) - (1 : Int) ∧
                          (ox : Int) * (1 : Int) + (kx : Int) - (1 : Int) < (W : Int)) := by omega
      simp only [hIn, hOutStrip, ↓reduceIte]
  · have hLoGe1 : outLo ≥ 1 := by omega
    have hLoBeq : (outLo == 0) = false := by simp [hLo0]
    simp only [hLoGe1, ↓reduceIte, hLoBeq, Bool.false_eq_true, Int.ofNat_zero] at hInAgree ⊢
    by_cases hIn : 0 ≤ ((outLo + y' : Nat) : Int) * (1 : Int) + (ky : Int) - (1 : Int) ∧
                   ((outLo + y' : Nat) : Int) * (1 : Int) + (ky : Int) - (1 : Int) < (hFull : Int) ∧
                   0 ≤ (ox : Int) * (1 : Int) + (kx : Int) - (1 : Int) ∧
                   (ox : Int) * (1 : Int) + (kx : Int) - (1 : Int) < (W : Int)
    · have hInStrip : 0 ≤ (y' : Int) * (1 : Int) + (ky : Int) - (0 : Int) ∧
                      (y' : Int) * (1 : Int) + (ky : Int) - (0 : Int) < ((min hFull (outHi + 1) - (outLo - 1) : Nat) : Int) ∧
                      0 ≤ (ox : Int) * (1 : Int) + (kx : Int) - (1 : Int) ∧
                      (ox : Int) * (1 : Int) + (kx : Int) - (1 : Int) < (W : Int) := by omega
      simp only [hIn, hInStrip, and_self, ↓reduceIte]
      have hAg := hInAgree (oc / cout * cin + ic') ((y' : Int) * (1 : Int) + (ky : Int) - (0 : Int)).toNat
        ((ox : Int) * (1 : Int) + (kx : Int) - (1 : Int)).toNat (by omega) (by omega)
      have hRowEq : outLo - 1 + ((y' : Int) * (1 : Int) + (ky : Int) - (0 : Int)).toNat =
          (((outLo + y' : Nat) : Int) * (1 : Int) + (ky : Int) - (1 : Int)).toNat := by omega
      rw [hAg, hRowEq]
    · have hOutStrip : ¬ (0 ≤ (y' : Int) * (1 : Int) + (ky : Int) - (0 : Int) ∧
                          (y' : Int) * (1 : Int) + (ky : Int) - (0 : Int) < ((min hFull (outHi + 1) - (outLo - 1) : Nat) : Int) ∧
                          0 ≤ (ox : Int) * (1 : Int) + (kx : Int) - (1 : Int) ∧
                          (ox : Int) * (1 : Int) + (kx : Int) - (1 : Int) < (W : Int)) := by omega
      simp only [hIn, hOutStrip, ↓reduceIte]

/-- Exact single-layer H-strip equivalence for ALL `CascadeLayer` variants (`3x3`, `1x1`, `pointwise`). -/
theorem cascade_hStrip_layer_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (hFull W outLo outHi : Nat) (layer : CascadeLayer α)
    (hBand : outLo < outHi) (hHi : outHi ≤ hFull)
    (xFull xStrip : Nat → Nat → Nat → α)
    (hInAgree : let (inLo, inHi) := haloInBand hFull layer.radius outLo outHi
      ∀ c y' ox, y' < inHi - inLo → ox < W → xStrip c y' ox = xFull c (inLo + y') ox)
    (oc y' ox : Nat) (hy' : y' < outHi - outLo) (hox : ox < W) :
    evalCascadeLayerStripH ops hFull W outLo outHi layer xStrip oc y' ox =
    evalCascadeLayerFull ops hFull W layer xFull oc (outLo + y') ox := by
  cases layer with
  | conv3x3Same cin cout w bias? act =>
    exact cascade_hStrip_conv3x3_single_layer_equiv ops hFull W cin cout outLo outHi
      hBand hHi xFull xStrip w bias? act hInAgree oc y' ox hy' hox
  | conv1x1 cin cout w bias? act =>
    unfold evalCascadeLayerStripH evalCascadeLayerFull
    dsimp only
    unfold CascadeLayer.radius haloInBand at hInAgree ⊢
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.add_zero, Nat.min_eq_right hHi] at hInAgree ⊢
    unfold evalConvElem
    have hActBias : ∀ a1 a2 : α, a1 = a2 →
        applyConvAct ops act (match bias? with | some b => add a1 (b oc) | none => a1) =
        applyConvAct ops act (match bias? with | some b => add a2 (b oc) | none => a2) := fun _ _ h => by rw [h]
    apply hActBias
    apply sumFin_congr; intro ic' _
    apply sumFin_congr; intro ky hky
    apply sumFin_congr; intro kx hkx
    have hky0 : ky = 0 := by omega
    have hkx0 : kx = 0 := by omega
    subst hky0; subst hkx0
    simp only [Int.ofNat_zero, Int.ofNat_one]
    have hInS : (0 : Int) ≤ (y' : Int) * (1 : Int) + (0 : Int) - (0 : Int) ∧
                (y' : Int) * (1 : Int) + (0 : Int) - (0 : Int) < ((outHi - outLo : Nat) : Int) ∧
                (0 : Int) ≤ (ox : Int) * (1 : Int) + (0 : Int) - (0 : Int) ∧
                (ox : Int) * (1 : Int) + (0 : Int) - (0 : Int) < (W : Int) := by omega
    have hInF : (0 : Int) ≤ ((outLo + y' : Nat) : Int) * (1 : Int) + (0 : Int) - (0 : Int) ∧
                ((outLo + y' : Nat) : Int) * (1 : Int) + (0 : Int) - (0 : Int) < (hFull : Int) ∧
                (0 : Int) ≤ (ox : Int) * (1 : Int) + (0 : Int) - (0 : Int) ∧
                (ox : Int) * (1 : Int) + (0 : Int) - (0 : Int) < (W : Int) := by omega
    have hy1 : ((y' : Int) * (1 : Int) + (0 : Int) - (0 : Int)).toNat = y' := by omega
    have hy2 : (((outLo + y' : Nat) : Int) * (1 : Int) + (0 : Int) - (0 : Int)).toNat = outLo + y' := by omega
    have hx1 : ((ox : Int) * (1 : Int) + (0 : Int) - (0 : Int)).toNat = ox := by omega
    simp only [hInS, hInF, and_self, ↓reduceIte, hy1, hy2, hx1]
    rw [hInAgree _ y' ox hy' hox]
  | pointwise f =>
    unfold evalCascadeLayerStripH evalCascadeLayerFull
    dsimp only
    unfold CascadeLayer.radius haloInBand at hInAgree
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.add_zero, Nat.min_eq_right hHi] at hInAgree
    rw [hInAgree oc y' ox hy' hox]

/-- Full unstripped K-layer stack execution (tail-recursive in execution order: head layer first). -/
def evalCascadeStackFull {α : Type} [ScalarField α] (ops : ScalarOps α)
    (hFull W : Nat) : List (CascadeLayer α) → (Nat → Nat → Nat → α) → (Nat → Nat → Nat → α)
  | [], x => x
  | l :: rest, x => evalCascadeStackFull ops hFull W rest (evalCascadeLayerFull ops hFull W l x)

/-- Backward-propagated H-strip K-layer cascade execution (matching `Cascade.propagateStripIntervals`
    & `Cascade.unrollHStripCascade`): given the desired output row band `[outLo, outHi)` at the LAST
    layer, recursively computes the required input halo band via `Cascade.haloInBand` and runs each
    layer on its strip with `stripPadTop` / `stripPadBot`! -/
def evalCascadeStackHStrip {α : Type} [ScalarField α] (ops : ScalarOps α)
    (hFull W : Nat) (xFull : Nat → Nat → Nat → α) :
    List (CascadeLayer α) → Nat → Nat → (Nat → Nat → Nat → α)
  | [], outLo, _outHi => fun c y' ox => xFull c (outLo + y') ox
  | l :: rest, outLo, outHi =>
    -- Propagate `[outLo, outHi)` backward through `rest` to get the output interval for `l`
    let (midLo, midHi) := rest.foldr (fun lyr (lo, hi) => haloInBand hFull lyr.radius lo hi) (outLo, outHi)
    let (inLo, inHi) := haloInBand hFull l.radius midLo midHi
    let _ := inHi
    let lOut := evalCascadeLayerStripH ops hFull W midLo midHi l (fun c y' ox => xFull c (inLo + y') ox)
    -- Continue with `rest` on `lOut` (rebased at `midLo`!)
    evalCascadeStackHStrip ops hFull W (fun c y ox => lOut c (y - midLo) ox) rest outLo outHi

private theorem haloInBand_foldr_bounds {α : Type} (hFull : Nat) (layers : List (CascadeLayer α))
    (lo hi : Nat) (hBand : lo < hi) (hHi : hi ≤ hFull) :
    let (lo', hi') := layers.foldr (fun lyr (a, b) => haloInBand hFull lyr.radius a b) (lo, hi)
    lo' ≤ lo ∧ hi ≤ hi' ∧ lo' < hi' ∧ hi' ≤ hFull := by
  induction layers with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _, hBand, hHi⟩
  | cons hd tl ih =>
    simp only [List.foldr_cons]
    have h1 := haloInBand_in_bounds hFull hd.radius _ _ ih.2.2.1 ih.2.2.2
    exact ⟨Nat.le_trans h1.1 ih.1, Nat.le_trans ih.2.1 h1.2.1, h1.2.2.1, h1.2.2.2⟩

/-- INDUCTIVE K-LAYER H-STRIP CASCADE EQUIVALENCE!
    For ANY sequence of `K` cascade layers (arbitrary mix of 3x3 stride-1 same-pad convs, 1x1 convs,
    and pointwise ops), ANY `hFull > 0`, `hOut > 0`, and ANY strip `s < ceilDiv hFull hOut`,
    executing the K-layer H-strip cascade on `stripOutBand hFull hOut s` produces the EXACT SAME
    output value at EVERY coordinate `(c, y', ox)` as the full unstripped K-layer stack! -/
theorem cascade_hStrip_multiLayer_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (hFull W : Nat) (layers : List (CascadeLayer α)) :
    ∀ (xFull xStripSrc : Nat → Nat → Nat → α) (outLo outHi : Nat),
      outLo < outHi → outHi ≤ hFull →
      (let (reqLo, reqHi) := layers.foldr (fun lyr (a, b) => haloInBand hFull lyr.radius a b) (outLo, outHi)
       ∀ c y ox, reqLo ≤ y → y < reqHi → ox < W → xStripSrc c y ox = xFull c y ox) →
      ∀ c y' ox, y' < outHi - outLo → ox < W →
        evalCascadeStackHStrip ops hFull W xStripSrc layers outLo outHi c y' ox =
        evalCascadeStackFull ops hFull W layers xFull c (outLo + y') ox := by
  induction layers with
  | nil =>
    intro xFull xStripSrc outLo outHi _ _ hAg c y' ox hy' hox
    unfold evalCascadeStackHStrip evalCascadeStackFull
    exact hAg c (outLo + y') ox (by omega) (by omega) hox
  | cons l rest ih =>
    intro xFull xStripSrc outLo outHi hBand hHi hAg c y' ox hy' hox
    unfold evalCascadeStackHStrip evalCascadeStackFull
    dsimp only
    let mid := rest.foldr (fun lyr (a, b) => haloInBand hFull lyr.radius a b) (outLo, outHi)
    have hMidB := haloInBand_foldr_bounds hFull rest outLo outHi hBand hHi
    have hMidLoLt : mid.1 < mid.2 := hMidB.2.2.1
    have hMidHiLe : mid.2 ≤ hFull := hMidB.2.2.2
    have hInB := haloInBand_in_bounds hFull l.radius mid.1 mid.2 hMidLoLt hMidHiLe
    let inB := haloInBand hFull l.radius mid.1 mid.2
    apply ih (evalCascadeLayerFull ops hFull W l xFull)
      (fun ch y x => evalCascadeLayerStripH ops hFull W mid.1 mid.2 l (fun ch0 r0 x0 => xStripSrc ch0 (inB.1 + r0) x0) ch (y - mid.1) x)
      outLo outHi hBand hHi
    · intro ch y x hyLo hyHi hxLt
      have hSubLt : y - mid.1 < mid.2 - mid.1 := by dsimp only [mid] at *; omega
      have hLayerEq := cascade_hStrip_layer_equiv ops hFull W mid.1 mid.2 l hMidLoLt hMidHiLe
        xFull (fun ch0 r0 x0 => xStripSrc ch0 (inB.1 + r0) x0)
        (fun ch0 r0 x0 hr0 hx0 => by
          apply hAg ch0 (inB.1 + r0) x0
          · change inB.1 ≤ inB.1 + r0; exact Nat.le_add_right _ _
          · change inB.1 + r0 < inB.2
            have hr0' : r0 < inB.2 - inB.1 := hr0
            omega
          · exact hx0)
        ch (y - mid.1) x hSubLt hxLt
      have hAddSub : mid.1 + (y - mid.1) = y := by dsimp only [mid] at *; omega
      rw [hLayerEq, hAddSub]
    · exact hy'
    · exact hox

/-- Full-frame H-strip reassembly theorem: for ANY `K` layers, ANY `hFull > 0`, `hOut > 0`, and
    EVERY output coordinate `(c, y, ox)` (`y < hFull, ox < W`), taking the unique owning strip
    `s = y / hOut < ceilDiv hFull hOut` of `Cascade.stripOutBand hFull hOut s` reproduces the
    EXACT unstripped K-layer stack output! -/
theorem cascade_hStrip_fullFrame_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (hFull W hOut : Nat) (hFullPos : hFull > 0) (hOutPos : hOut > 0)
    (layers : List (CascadeLayer α)) (xFull : Nat → Nat → Nat → α)
    (c y ox : Nat) (hy : y < hFull) (hox : ox < W) :
    let s := y / hOut
    let (y0, y1) := stripOutBand hFull hOut s
    s < ceilDiv hFull hOut ∧ y0 ≤ y ∧ y < y1 ∧
    evalCascadeStackHStrip ops hFull W xFull layers y0 y1 c (y - y0) ox =
      evalCascadeStackFull ops hFull W layers xFull c y ox := by
  intro s
  have hCov := stripOutBand_unique_coverage hFull hOut y hOutPos hy
  have hVal := stripOutBand_valid hFull hOut s hFullPos hOutPos hCov.1
  have hyLo : (stripOutBand hFull hOut s).1 ≤ y := hCov.2.1
  have hyHi : y < (stripOutBand hFull hOut s).2 := hCov.2.2.1
  refine ⟨hCov.1, hyLo, hyHi, ?_⟩
  have hEq := cascade_hStrip_multiLayer_equiv ops hFull W layers xFull xFull
    (stripOutBand hFull hOut s).1 (stripOutBand hFull hOut s).2
    hVal.1 hVal.2.1 (fun _ _ _ _ _ _ => rfl) c (y - (stripOutBand hFull hOut s).1) ox
    (by omega) hox
  have hAdd : (stripOutBand hFull hOut s).1 + (y - (stripOutBand hFull hOut s).1) = y := by omega
  rwa [hAdd] at hEq

/-- Micro-DMA halo stitching for `Cascade.unrollRollingHaloCascade` (`Cascade.lean` lines 591–642):
    given per-strip disjoint buffers `prevStrips s` (computed ONCE per strip `s`, zero recomputation!),
    stitches `[prev_bottom_row? (if s > 0), curr_strip, next_top_row? (if s + 1 < sCount)]` along H! -/
def stitchRollingHaloH {α : Type} (hFull hOut s : Nat)
    (prevStrips : Nat → Nat → Nat → Nat → α) (c y' ox : Nat) : α :=
  let sCount := ceilDiv hFull hOut
  let (y0, y1) := stripOutBand hFull hOut s
  let stripH := y1 - y0
  if s > 0 then
    if y' == 0 then
      let (p0, p1) := stripOutBand hFull hOut (s - 1)
      prevStrips (s - 1) c (p1 - p0 - 1) ox
    else if y' - 1 < stripH then
      prevStrips s c (y' - 1) ox
    else
      prevStrips (s + 1) c 0 ox
  else
    if y' < stripH then
      prevStrips s c y' ox
    else
      if s + 1 < sCount then prevStrips (s + 1) c 0 ox else prevStrips s c y' ox

/-- Exactness of micro-DMA rolling halo stitching: if `prevStrips s` matches `fullTensor` on
    `stripOutBand hFull hOut s` for every `s < ceilDiv hFull hOut`, then `stitchRollingHaloH`
    equals `fullTensor` on the EXACT halo input band `haloInBand hFull 1 y0 y1`! -/
theorem cascade_rollingHalo_stitch_exact {α : Type} (hFull W hOut s : Nat)
    (hFullPos : hFull > 0) (hOutGe2 : hOut ≥ 2) (hs : s < ceilDiv hFull hOut)
    (fullTensor : Nat → Nat → Nat → α)
    (prevStrips : Nat → Nat → Nat → Nat → α)
    (hPrevAgree : ∀ s' < ceilDiv hFull hOut,
      let (lo, hi) := stripOutBand hFull hOut s'
      ∀ c r ox, r < hi - lo → ox < W → prevStrips s' c r ox = fullTensor c (lo + r) ox) :
    let (y0, y1) := stripOutBand hFull hOut s
    let (inLo, inHi) := haloInBand hFull 1 y0 y1
    ∀ c y' ox, y' < inHi - inLo → ox < W →
      stitchRollingHaloH hFull hOut s prevStrips c y' ox = fullTensor c (inLo + y') ox := by
  have hOutPos : hOut > 0 := by omega
  have hCur := stripOutBand_valid hFull hOut s hFullPos hOutPos hs
  have hStitch := rollingHalo_stitch_bounds hFull hOut s hFullPos hOutGe2 hs
  intro c y' ox hy' hox
  unfold stitchRollingHaloH
  cases s with
  | zero =>
    simp only [Nat.lt_irrefl, ↓reduceIte]
    dsimp only [stripOutBand, haloInBand] at hCur hStitch hy' ⊢
    simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero] at hCur hStitch hy' ⊢
    have h0Lt1 : ¬ ((0 : Nat) ≥ 1) := by omega
    simp only [h0Lt1, ↓reduceIte, Nat.zero_add, Nat.sub_zero] at hStitch hy' ⊢
    by_cases hyMid : y' < min hFull hOut
    · simp only [hyMid, ↓reduceIte]
      have h0 := hPrevAgree 0 hs c y' ox
      simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero] at h0
      exact h0 hyMid hox
    · simp only [hyMid, ↓reduceIte]
      have hsNext : 1 < ceilDiv hFull hOut := by
        apply Classical.byContradiction
        intro hNotNext
        have hSzEq := hStitch.1
        simp only [Nat.lt_irrefl, hNotNext, ↓reduceIte, Nat.add_zero] at hSzEq
        omega
      simp only [hsNext, ↓reduceIte]
      have hNextVal := stripOutBand_valid hFull hOut 1 hFullPos hOutPos hsNext
      simp only [stripOutBand, Nat.one_mul] at hNextVal
      have hY'Eq : y' = hOut := by
        have hSzEq := hStitch.1
        simp only [Nat.lt_irrefl, hsNext, ↓reduceIte] at hSzEq
        omega
      have h1 := hPrevAgree 1 hsNext c 0 ox
      simp only [Nat.one_mul] at h1
      rw [h1 (by omega) hox, hY'Eq, Nat.add_zero]
  | succ s' =>
    have hsPos : s' + 1 > 0 := Nat.succ_pos s'
    simp only [hsPos, ↓reduceIte, Nat.add_sub_cancel]
    have hPrevVal := stripOutBand_valid hFull hOut s' hFullPos hOutPos (by omega)
    dsimp only [stripOutBand, haloInBand] at hCur hPrevVal hStitch hy' ⊢
    have hS1Mul : (s' + 1) * hOut = s' * hOut + hOut := by rw [Nat.add_mul, Nat.one_mul]
    have hLoGe1 : (s' + 1) * hOut ≥ 1 := by rw [hS1Mul]; omega
    simp only [hLoGe1, ↓reduceIte] at hStitch hy' ⊢
    by_cases hy0 : y' = 0
    · subst hy0
      simp only [beq_self_eq_true, ↓reduceIte]
      have hp := hPrevAgree s' (by omega) c (min hFull (s' * hOut + hOut) - s' * hOut - 1) ox
      rw [hp (by omega) hox]
      congr 1; omega
    · have hy0B : (y' == 0) = false := by simp [hy0]
      simp only [hy0B, Bool.false_eq_true, ↓reduceIte]
      by_cases hyMid : y' - 1 < min hFull ((s' + 1) * hOut + hOut) - (s' + 1) * hOut
      · simp only [hyMid, ↓reduceIte]
        have hc := hPrevAgree (s' + 1) hs c (y' - 1) ox
        rw [hc hyMid hox]
        congr 1; omega
      · simp only [hyMid, ↓reduceIte]
        have hsNext : s' + 1 + 1 < ceilDiv hFull hOut := by
          apply Classical.byContradiction
          intro hNotNext
          have hSzEq := hStitch.1
          simp only [hsPos, hNotNext, ↓reduceIte, Nat.add_zero] at hSzEq
          omega
        have hNextVal := stripOutBand_valid hFull hOut (s' + 2) hFullPos hOutPos hsNext
        simp only [stripOutBand] at hNextVal
        have hS2Mul : (s' + 2) * hOut = (s' + 1) * hOut + hOut := by rw [Nat.add_mul, Nat.add_mul]; omega
        have hY'Eq : y' = min hFull ((s' + 1) * hOut + hOut) - (s' + 1) * hOut + 1 := by
          have hSzEq := hStitch.1
          simp only [hsPos, hsNext, ↓reduceIte] at hSzEq
          omega
        have hn := hPrevAgree (s' + 2) hsNext c 0 ox
        rw [hn (by omega) hox]
        congr 1; omega

/-- Zero-recompute Rolling Halo-Stitch K-layer execution (matching `Cascade.unrollRollingHaloCascade`):
    each layer computes each strip `s` ONCE on disjoint `stripOutBand hFull hOut s`; before any `rad = 1`
    layer `l > 0`, stitches `[prev_bottom?, curr, next_top?]` via `stitchRollingHaloH`! -/
def evalCascadeStackRollingHalo {α : Type} [ScalarField α] (ops : ScalarOps α)
    (hFull W hOut : Nat) (xFull : Nat → Nat → Nat → α) :
    List (CascadeLayer α) → (Nat → Nat → Nat → Nat → α)
  | [] => fun s c y' ox =>
    let (y0, _) := stripOutBand hFull hOut s
    xFull c (y0 + y') ox
  | l :: rest =>
    -- Layer 0 reads input surface on `haloInBand hFull l.radius y0 y1`, subsequent layers stitch from prev!
    let layer0Strips : Nat → Nat → Nat → Nat → α := fun s =>
      let (y0, y1) := stripOutBand hFull hOut s
      let (inLo, _) := haloInBand hFull l.radius y0 y1
      evalCascadeLayerStripH ops hFull W y0 y1 l (fun c r ox => xFull c (inLo + r) ox)
    rest.foldl (fun prevStrips lyr =>
      fun s =>
        let (y0, y1) := stripOutBand hFull hOut s
        let inStrip :=
          if lyr.radius == 0 then prevStrips s
          else stitchRollingHaloH hFull hOut s prevStrips
        evalCascadeLayerStripH ops hFull W y0 y1 lyr inStrip) layer0Strips

/-- INDUCTIVE K-LAYER ROLLING HALO-STITCH EQUIVALENCE (ZERO HALO RECOMPUTATION)!
    For ANY sequence of `K` cascade layers, ANY `hFull > 0`, `hOut ≥ 2`, and EVERY strip
    `s < ceilDiv hFull hOut` and coordinate `(c, y', ox)`, `evalCascadeStackRollingHalo` matches
    the full unstripped K-layer stack `evalCascadeStackFull` identically — AND the wavefront schedule
    `Cascade.rollingHaloLayerLags` / `Cascade.rollingHaloWave` satisfies strict def-before-use! -/
theorem cascade_rollingHalo_multiLayer_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (hFull W hOut : Nat) (hFullPos : hFull > 0) (hOutGe2 : hOut ≥ 2)
    (layers : List (CascadeLayer α)) (xFull : Nat → Nat → Nat → α) :
    (∀ s < ceilDiv hFull hOut,
      let (y0, y1) := stripOutBand hFull hOut s
      ∀ c y' ox, y' < y1 - y0 → ox < W →
        evalCascadeStackRollingHalo ops hFull W hOut xFull layers s c y' ox =
        evalCascadeStackFull ops hFull W layers xFull c (y0 + y') ox) ∧
    (let radii := (layers.map CascadeLayer.radius).toArray
     ∀ l s, l > 0 → l < radii.size →
       let lags := rollingHaloLayerLags radii
       (radii[l]! = 0 → rollingHaloWave lags (l - 1) s = rollingHaloWave lags l s ∧ l - 1 < l) ∧
       (radii[l]! > 0 →
         (s > 0 → rollingHaloWave lags (l - 1) (s - 1) < rollingHaloWave lags l s) ∧
         rollingHaloWave lags (l - 1) s < rollingHaloWave lags l s ∧
         rollingHaloWave lags (l - 1) (s + 1) = rollingHaloWave lags l s ∧ l - 1 < l)) := by
  have hOutPos : hOut > 0 := by omega
  refine ⟨?_, fun l s hlPos hlLt => rollingHalo_wavefront_def_before_use _ l s hlPos hlLt⟩
  cases layers with
  | nil =>
    intro s _ c y' ox _ _
    rfl
  | cons l0 rest =>
    -- Prove invariant across `rest.foldl`!
    have hFold : ∀ (lyrs : List (CascadeLayer α))
        (fullPrev : Nat → Nat → Nat → α) (stripPrev : Nat → Nat → Nat → Nat → α),
        (∀ s < ceilDiv hFull hOut,
          let (y0, y1) := stripOutBand hFull hOut s
          ∀ c y' ox, y' < y1 - y0 → ox < W → stripPrev s c y' ox = fullPrev c (y0 + y') ox) →
        ∀ s < ceilDiv hFull hOut,
          let (y0, y1) := stripOutBand hFull hOut s
          ∀ c y' ox, y' < y1 - y0 → ox < W →
            (lyrs.foldl (fun ps lyr => fun s' =>
              let (a, b) := stripOutBand hFull hOut s'
              let inS := if lyr.radius == 0 then ps s' else stitchRollingHaloH hFull hOut s' ps
              evalCascadeLayerStripH ops hFull W a b lyr inS) stripPrev) s c y' ox =
            evalCascadeStackFull ops hFull W lyrs fullPrev c (y0 + y') ox := by
      intro lyrs
      induction lyrs with
      | nil =>
        intro fullPrev stripPrev hAg s hs c y' ox hy' hox
        exact hAg s hs c y' ox hy' hox
      | cons lyr tl ih =>
        intro fullPrev stripPrev hAg s hs c y' ox hy' hox
        simp only [List.foldl_cons, evalCascadeStackFull]
        apply ih (evalCascadeLayerFull ops hFull W lyr fullPrev) _ _ s hs c y' ox hy' hox
        intro s' hs' c' r' ox' hr' hox'
        have hVal := stripOutBand_valid hFull hOut s' hFullPos hOutPos hs'
        apply cascade_hStrip_layer_equiv ops hFull W
          (stripOutBand hFull hOut s').1 (stripOutBand hFull hOut s').2 lyr
          hVal.1 hVal.2.1 fullPrev _ _ c' r' ox' hr' hox'
        cases lyr with
        | conv3x3Same cin cout w bias? act =>
          simp only [CascadeLayer.radius, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte]
          exact cascade_rollingHalo_stitch_exact hFull W hOut s' hFullPos hOutGe2 hs' fullPrev stripPrev hAg
        | conv1x1 cin cout w bias? act =>
          simp only [CascadeLayer.radius, beq_self_eq_true, ↓reduceIte, haloInBand,
            Nat.zero_le, Nat.sub_zero, Nat.add_zero]
          have hVal' : (stripOutBand hFull hOut s').2 ≤ hFull := hVal.2.1
          rw [Nat.min_eq_right hVal']
          exact hAg s' hs'
        | pointwise f =>
          simp only [CascadeLayer.radius, beq_self_eq_true, ↓reduceIte, haloInBand,
            Nat.zero_le, Nat.sub_zero, Nat.add_zero]
          have hVal' : (stripOutBand hFull hOut s').2 ≤ hFull := hVal.2.1
          rw [Nat.min_eq_right hVal']
          exact hAg s' hs'
    unfold evalCascadeStackRollingHalo evalCascadeStackFull
    dsimp only
    apply hFold rest (evalCascadeLayerFull ops hFull W l0 xFull) _
    intro s hs c y' ox hy' hox
    have hVal := stripOutBand_valid hFull hOut s hFullPos hOutPos hs
    exact cascade_hStrip_layer_equiv ops hFull W
      (stripOutBand hFull hOut s).1 (stripOutBand hFull hOut s).2 l0
      hVal.1 hVal.2.1 xFull _ (fun _ _ _ _ _ => rfl) c y' ox hy' hox

/-- Pointwise-in-W layer eligible for `Cascade.unrollWStripCascade` (`H = 1, W = seq_len`). -/
inductive WStripLayer (α : Type) where
  | conv1x1 (cin cout : Nat) (w : Nat → Nat → Nat → Nat → α) (bias? : Option (Nat → α)) (act : ConvActivation)
  | pointwise (f : α → α)

def evalWStripLayer {α : Type} [ScalarField α] (ops : ScalarOps α)
    (wExt : Nat) (layer : WStripLayer α) (x : Nat → Nat → Nat → α) : Nat → Nat → Nat → α :=
  match layer with
  | .conv1x1 cin cout w bias? act => evalConvElem ops 1 wExt cin cout 1 1 1 1 0 0 x w bias? act
  | .pointwise f => fun c y ox => f (x c y ox)

def evalWStripStack {α : Type} [ScalarField α] (ops : ScalarOps α)
    (wExt : Nat) : List (WStripLayer α) → (Nat → Nat → Nat → α) → (Nat → Nat → Nat → α)
  | [], x => x
  | l :: rest, x => evalWStripStack ops wExt rest (evalWStripLayer ops wExt l x)

/-- INDUCTIVE K-LAYER W-STRIP CASCADE EQUIVALENCE (`Cascade.unrollWStripCascade`):
    slicing input along W to `[w0, w1) = stripOutBand wFull stripW s`, executing ANY `K`
    pointwise-in-W layers (`conv1x1` / `pointwise`) on width `w1 - w0`, yields the EXACT same
    value at EVERY `(c, 0, x')` (`x' < w1 - w0`) as the unstripped stack at `(c, 0, w0 + x')`! -/
theorem cascade_wStrip_multiLayer_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (wFull stripW s : Nat) (hFullPos : wFull > 0) (hStep : stripW > 0) (hs : s < ceilDiv wFull stripW)
    (layers : List (WStripLayer α)) :
    let (w0, w1) := stripOutBand wFull stripW s
    ∀ (xFull xStrip : Nat → Nat → Nat → α),
      (∀ c x', x' < w1 - w0 → xStrip c 0 x' = xFull c 0 (w0 + x')) →
      ∀ c x', x' < w1 - w0 →
        evalWStripStack ops (w1 - w0) layers xStrip c 0 x' =
        evalWStripStack ops wFull layers xFull c 0 (w0 + x') := by
  have hVal := stripOutBand_valid wFull stripW s hFullPos hStep hs
  induction layers with
  | nil =>
    intro xFull xStrip hAg c x' hx'
    exact hAg c x' hx'
  | cons l rest ih =>
    intro xFull xStrip hAg c x' hx'
    simp only [evalWStripStack]
    apply ih (evalWStripLayer ops wFull l xFull) (evalWStripLayer ops _ l xStrip) _ c x' hx'
    intro ch ox' hox'
    cases l with
    | pointwise f =>
      simp only [evalWStripLayer]
      rw [hAg ch ox' hox']
    | conv1x1 cin cout w bias? act =>
      unfold evalWStripLayer evalConvElem
      dsimp only [stripOutBand] at hVal hAg hox' ⊢
      have hActBias : ∀ a1 a2 : α, a1 = a2 →
          applyConvAct ops act (match bias? with | some b => add a1 (b ch) | none => a1) =
          applyConvAct ops act (match bias? with | some b => add a2 (b ch) | none => a2) := fun _ _ h => by rw [h]
      apply hActBias
      apply sumFin_congr; intro ic' _
      apply sumFin_congr; intro ky hky
      apply sumFin_congr; intro kx hkx
      have hky0 : ky = 0 := by omega
      have hkx0 : kx = 0 := by omega
      subst hky0; subst hkx0
      simp only [Int.ofNat_zero, Int.ofNat_one]
      have hIn1 : (0 : Int) ≤ (0 : Int) * (1 : Int) + (0 : Int) - (0 : Int) ∧
                  (0 : Int) * (1 : Int) + (0 : Int) - (0 : Int) < (1 : Int) ∧
                  (0 : Int) ≤ (ox' : Int) * (1 : Int) + (0 : Int) - (0 : Int) ∧
                  (ox' : Int) * (1 : Int) + (0 : Int) - (0 : Int) < ((min wFull (s * stripW + stripW) - s * stripW : Nat) : Int) := by omega
      have hIn2 : (0 : Int) ≤ (0 : Int) * (1 : Int) + (0 : Int) - (0 : Int) ∧
                  (0 : Int) * (1 : Int) + (0 : Int) - (0 : Int) < (1 : Int) ∧
                  (0 : Int) ≤ ((s * stripW + ox' : Nat) : Int) * (1 : Int) + (0 : Int) - (0 : Int) ∧
                  ((s * stripW + ox' : Nat) : Int) * (1 : Int) + (0 : Int) - (0 : Int) < (wFull : Int) := by omega
      have hy0 : ((0 : Int) * (1 : Int) + (0 : Int) - (0 : Int)).toNat = 0 := by omega
      have hx1 : ((ox' : Int) * (1 : Int) + (0 : Int) - (0 : Int)).toNat = ox' := by omega
      have hx2 : (((s * stripW + ox' : Nat) : Int) * (1 : Int) + (0 : Int) - (0 : Int)).toNat =
          s * stripW + ox' := by omega
      simp only [hIn1, hIn2, and_self, ↓reduceIte, hy0, hx1, hx2]
      rw [hAg _ ox' hox']

/-- 2-input residual / skip-connection `pe.binary` DAG preservation for BOTH H-strip and W-strip
    cascades (matching `Cascade.lean:525, 783` where `pe.binary` nodes take 2 same-shape strip inputs
    from earlier layers or graph inputs)! -/
theorem cascade_binary_residual_dag_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (bop : PeBinOp) (rev : Bool) (wFull outLo outHi wLo wHi : Nat)
    (aFull bFull aStripH bStripH aStripW bStripW : Nat → Nat → Nat → α)
    (hAgAH : ∀ c y' ox, y' < outHi - outLo → ox < wFull → aStripH c y' ox = aFull c (outLo + y') ox)
    (hAgBH : ∀ c y' ox, y' < outHi - outLo → ox < wFull → bStripH c y' ox = bFull c (outLo + y') ox)
    (hAgAW : ∀ c x', x' < wHi - wLo → aStripW c 0 x' = aFull c 0 (wLo + x'))
    (hAgBW : ∀ c x', x' < wHi - wLo → bStripW c 0 x' = bFull c 0 (wLo + x')) :
    (∀ c y' ox, y' < outHi - outLo → ox < wFull →
      evalPeBinaryScalar ops bop rev (aStripH c y' ox) (bStripH c y' ox) =
      evalPeBinaryScalar ops bop rev (aFull c (outLo + y') ox) (bFull c (outLo + y') ox)) ∧
    (∀ c x', x' < wHi - wLo →
      evalPeBinaryScalar ops bop rev (aStripW c 0 x') (bStripW c 0 x') =
      evalPeBinaryScalar ops bop rev (aFull c 0 (wLo + x')) (bFull c 0 (wLo + x'))) := by
  exact ⟨fun c y' ox hy' hox => by rw [hAgAH c y' ox hy' hox, hAgBH c y' ox hy' hox],
         fun c x' hx' => by rw [hAgAW c x' hx', hAgBW c x' hx']⟩

/-- Direct connection to REAL `Vane.Backend.Cascade.cascadePass`:
    when `cfg.stripMode = .off`, `cascadePass` is the exact identity on `AneProgram`! -/
theorem cascadePass_stripMode_off_id (prog : AneProgram) (cfg : CascadeConfig)
    (hOff : cfg.stripMode = .off) :
    cascadePass prog cfg = .ok prog := by
  unfold cascadePass
  rw [hOff]; rfl

-- ============================================================================
-- Section 8: Full C4 `DecomposeConv` Value Equivalence (Shift-Conv & Grouped Conv)
-- ============================================================================

/-- Exact hardware `basePad ∈ {0, 1}` invariant for `DecomposeConv.lean` lines 228–236:
    for ANY positive spatial extent `h > 0` and hardware stride `sHw ∈ {1, 2}`,
    `basePad = padTotal / 2` lies strictly in `{0, 1}`! -/
theorem decomposeConv_basePad_0_or_1 (h sHw : Nat) (hh : h > 0) (hs : sHw = 1 ∨ sHw = 2) :
    let subH := ceilDiv h sHw
    let padTotal := if (subH - 1) * sHw + 3 > h then (subH - 1) * sHw + 3 - h else 0
    padTotal / 2 = 0 ∨ padTotal / 2 = 1 := by
  rcases hs with rfl | rfl
  · have hSub : ceilDiv h 1 = h := by unfold ceilDiv; simp
    simp only [hSub, Nat.mul_one]
    have hGt : h - 1 + 3 > h := by omega
    simp only [hGt, ↓reduceIte]
    right; omega
  · have hSub : ceilDiv h 2 = (h + 1) / 2 := by unfold ceilDiv; simp
    simp only [hSub]
    have hMod := Nat.div_add_mod' (h + 1) 2
    have hRem := Nat.mod_lt (h + 1) (by omega : 2 > 0)
    by_cases hGt : ((h + 1) / 2 - 1) * 2 + 3 > h
    · simp only [hGt, ↓reduceIte]; omega
    · simp only [hGt, ↓reduceIte]; omega

/-- Exact stride-index bound: for `h > 0, sHw > 0`, every output coordinate `oy < ceilDiv h sHw`
    satisfies `oy * sHw < h` (the exact precondition of `C4Conv.assignConvAxisShiftTap_shift_sound`)! -/
theorem decomposeConv_stride_in_bounds (h sHw oy : Nat) (hs : sHw > 0) (hoy : oy < ceilDiv h sHw) :
    oy * sHw < h := by
  have hCeil : ceilDiv h sHw = (h + sHw - 1) / sHw := by
    unfold ceilDiv; simp [Nat.ne_of_gt hs]
  rw [hCeil] at hoy
  have h1 : (oy + 1) * sHw ≤ (h + sHw - 1) / sHw * sHw :=
    Nat.mul_le_mul_right sHw (Nat.succ_le_of_lt hoy)
  have h2 : (h + sHw - 1) / sHw * sHw ≤ h + sHw - 1 := Nat.div_mul_le_self _ _
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- Pure 2D zero-padded spatial shift `(sy, sx)` (lifting `C4Conv.shift1D` to 2D). -/
def shift2D {α : Type} (H W : Nat) (x : Nat → Nat → α) (zero : α) (sy sx : Int) (y x' : Nat) : α :=
  if 0 ≤ (y : Int) + sy ∧ (y : Int) + sy < (H : Int) ∧
     0 ≤ (x' : Int) + sx ∧ (x' : Int) + sx < (W : Int) then
    x ((y : Int) + sy).toNat ((x' : Int) + sx).toNat
  else
    zero

theorem shift2D_eq_shift1D {α : Type} (H W : Nat) (x : Nat → Nat → α) (zero : α)
    (sy sx : Int) (y x' : Nat) :
    shift2D H W x zero sy sx y x' =
    shift1D H (fun r => shift1D W (fun c => x r c) zero sx x') zero sy y := by
  unfold shift2D shift1D
  by_cases hy : 0 ≤ (y : Int) + sy ∧ (y : Int) + sy < (H : Int)
  · by_cases hx : 0 ≤ (x' : Int) + sx ∧ (x' : Int) + sx < (W : Int)
    · simp [hy, hx]
    · simp [hy, hx]
  · simp only [hy, ↓reduceIte]
    split
    · rename_i hAll; exact absurd ⟨hAll.1, hAll.2.1⟩ hy
    · rfl

/-- Unit-step sign function matching `DecomposeConv.intSign` (line 161). -/
def shiftSign (d : Int) : Int :=
  if d < 0 then -1 else if d > 0 then 1 else 0

/-- Direct equality between `shiftSign` and REAL `Vane.IR.intSign`. -/
theorem shiftSign_eq_intSign (d : Int) : shiftSign d = intSign d := rfl

/-- Direct soundness on REAL `Vane.IR.isNativeConvOp`:
    - 1x1 dense stride-1 unpadded on 4D `[1, cin, h, w]` and 2D `[1, cin]` is native.
    - 3x3 dense stride-1 same-pad (`pads = [1, 1, 1, 1]`) on `h ≥ 1, w ≥ 1` is native.
    - 5x5 / 7x7 / grouped (`1 < groups < cin`) are NON-native and routed to `DecomposeConv`. -/
theorem isNativeConvOp_sound (cin cout h w : Nat) (hh : h > 0) (hw : w > 0) :
    isNativeConvOp #[1, cin, h, w] 1 1 1 1 #[0, 0, 0, 0] 1 cout = true ∧
    isNativeConvOp #[1, cin] 1 1 1 1 #[0, 0, 0, 0] 1 cout = true ∧
    isNativeConvOp #[1, cin, h, w] 3 3 1 1 #[1, 1, 1, 1] 1 cout = true ∧
    isNativeConvOp #[1, cin, h, w] 5 5 1 1 #[2, 2, 2, 2] 1 cout = false ∧
    isNativeConvOp #[1, cin, h, w] 7 7 1 1 #[3, 3, 3, 3] 1 cout = false := by
  have h1 : isNativeConvOp #[1, cin, h, w] 1 1 1 1 #[0, 0, 0, 0] 1 cout = true := by
    unfold isNativeConvOp; simp
  have h2 : isNativeConvOp #[1, cin] 1 1 1 1 #[0, 0, 0, 0] 1 cout = true := by
    unfold isNativeConvOp; simp
  have h3 : isNativeConvOp #[1, cin, h, w] 3 3 1 1 #[1, 1, 1, 1] 1 cout = true := by
    unfold isNativeConvOp isNativeConv3x3Pads ceilDiv
    have hGe3H : ¬ (h + 1 + 1 < 3) := by omega
    have hGe3W : ¬ (w + 1 + 1 < 3) := by omega
    have hIfH : (if h < h - 1 + 3 then h - 1 + 3 - h else 0) = 2 := by split <;> omega
    have hIfW : (if w < w - 1 + 3 then w - 1 + 3 - w else 0) = 2 := by split <;> omega
    simp [hGe3H, hGe3W, hIfH, hIfW]; omega
  have h4 : isNativeConvOp #[1, cin, h, w] 5 5 1 1 #[2, 2, 2, 2] 1 cout = false := by
    unfold isNativeConvOp; simp
  have h5 : isNativeConvOp #[1, cin, h, w] 7 7 1 1 #[3, 3, 3, 3] 1 cout = false := by
    unfold isNativeConvOp; simp
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Exact sign-monotone unit-shift chain matching `DecomposeConv.ensureShift` (lines 290–313):
    steps `(cy, cx)` toward `(sy, sx)` by `stepY = shiftSign (sy - cy)` and `stepX = shiftSign (sx - cx)`
    using unit 3x3 depthwise shifts `shift2D H W · zero stepY stepX`! -/
def shiftChain2DAux {α : Type} (H W : Nat) (zero : α) (sy sx : Int) :
    Nat → Int → Int → (Nat → Nat → α) → (Nat → Nat → α)
  | 0, _, _, cur => cur
  | n + 1, cy, cx, cur =>
    let stepY := shiftSign (sy - cy)
    let stepX := shiftSign (sx - cx)
    let next := shift2D H W cur zero stepY stepX
    shiftChain2DAux H W zero sy sx n (cy + stepY) (cx + stepX) next

def shiftChain2D {α : Type} (H W : Nat) (x : Nat → Nat → α) (zero : α) (sy sx : Int) :
    Nat → Nat → α :=
  shiftChain2DAux H W zero sy sx (max sy.natAbs sx.natAbs) 0 0 x

/-- Exactness of `DecomposeConv.emitUnitShift3x3` (lines 166–198):
    a 3x3 depthwise conv with `pt=1, pl=1, stride=1` and a single weight `1` at tap `(1 + stepY, 1 + stepX)`
    computes the exact 2D unit shift `shift2D H W (x c) zero stepY stepX`! -/
theorem decomposeConv_unitShift3x3_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W _C : Nat) (x : Nat → Nat → Nat → α) (stepY stepX : Int)
    (hSy : -1 ≤ stepY ∧ stepY ≤ 1) (hSx : -1 ≤ stepX ∧ stepX ≤ 1)
    (c oy ox : Nat) :
    let tapY : Nat := (1 + stepY).toNat
    let tapX : Nat := (1 + stepX).toNat
    let unitW : Nat → Nat → Nat → Nat → α :=
      fun _ _ ky kx => if ky = tapY ∧ kx = tapX then one else zero
    evalConvElem ops H W 1 1 3 3 1 1 1 1 x unitW none .none c oy ox =
      shift2D H W (x c) zero stepY stepX oy ox := by
  intro tapY tapX unitW
  have hTapY : tapY < 3 := by omega
  have hTapX : tapX < 3 := by omega
  unfold evalConvElem applyConvAct
  dsimp only
  have hS1 : ∀ f : Nat → α, sumFin 1 f = f 0 := fun f => by simp [sumFin, zero_add]
  rw [hS1]
  simp only [Nat.div_one, Nat.mul_one, Nat.add_zero]
  rw [sumFin_single 3 tapY hTapY]
  · rw [sumFin_single 3 tapX hTapX]
    · simp only [unitW, and_self, ↓reduceIte, one_mul, Int.ofNat_one]
      unfold shift2D
      have hEqY : (oy : Int) * (1 : Int) + (tapY : Int) - (1 : Int) = (oy : Int) + stepY := by omega
      have hEqX : (ox : Int) * (1 : Int) + (tapX : Int) - (1 : Int) = (ox : Int) + stepX := by omega
      rw [hEqY, hEqX]
    · intro kx _ hne
      simp only [unitW, hne, and_false, ↓reduceIte, zero_mul]
  · intro ky _ hne
    rw [sumFin_congr 3 (g := fun _ => zero) (fun kx _ => by simp only [unitW, hne, false_and, ↓reduceIte, zero_mul])]
    exact sumFin_const_zero 3

/-- Sign-monotone 2D shift composition helper: composing `shift2D` with a unit step of matching sign
    preserves exactness on all in-bounds pixels `(y < H, x' < W)`. -/
private theorem shift2D_compose_step {α : Type} (H W : Nat) (x : Nat → Nat → α) (zero : α)
    (cy cx stepY stepX : Int)
    (hSameY : (cy ≥ 0 ∧ stepY ≥ 0) ∨ (cy ≤ 0 ∧ stepY ≤ 0))
    (hSameX : (cx ≥ 0 ∧ stepX ≥ 0) ∨ (cx ≤ 0 ∧ stepX ≤ 0))
    (y x' : Nat) (hy : y < H) (hx : x' < W) :
    shift2D H W (shift2D H W x zero cy cx) zero stepY stepX y x' =
    shift2D H W x zero (cy + stepY) (cx + stepX) y x' := by
  rw [shift2D_eq_shift1D, shift2D_eq_shift1D]
  have hInner : ∀ r, r < H →
      shift1D W (fun col => shift2D H W x zero cy cx r col) zero stepX x' =
      shift1D H (fun r0 => shift1D W (fun col => x r0 col) zero (cx + stepX) x') zero cy r := by
    intro r hr
    have hCong : ∀ col, col < W →
        shift2D H W x zero cy cx r col =
        shift1D H (fun r0 => shift1D W (fun c0 => x r0 c0) zero cx col) zero cy r :=
      fun col _ => shift2D_eq_shift1D H W x zero cy cx r col
    -- Split whether `0 ≤ r + cy < H`
    unfold shift1D shift2D
    by_cases hrc : 0 ≤ (r : Int) + cy ∧ (r : Int) + cy < (H : Int)
    · simp only [hrc]
      have hXComp : shift1D W (fun col => shift1D W (fun c0 => x ((r : Int) + cy).toNat c0) zero cx col) zero stepX x' =
          shift1D W (fun c0 => x ((r : Int) + cy).toNat c0) zero (cx + stepX) x' := by
        rcases hSameX with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact shift1D_compose_nonneg W _ zero cx stepX h1 h2 x'
        · exact shift1D_compose_nonpos W _ zero cx stepX h1 h2 x' hx
      unfold shift1D at hXComp
      rw [← hXComp]
      by_cases hxStep : 0 ≤ (x' : Int) + stepX ∧ (x' : Int) + stepX < (W : Int)
      · simp only [hxStep, ↓reduceIte, true_and]
      · simp [hxStep]
    · simp only [hrc, ↓reduceIte]
      by_cases hxStep : 0 ≤ (x' : Int) + stepX ∧ (x' : Int) + stepX < (W : Int)
      · simp only [hxStep, and_self, ↓reduceIte]
        split
        · rename_i hAll; exact absurd ⟨hAll.1, hAll.2.1⟩ hrc
        · rfl
      · simp [hxStep]
  have hStep1 : shift1D H (fun r => shift1D W (fun col => shift2D H W x zero cy cx r col) zero stepX x') zero stepY y =
      shift1D H (fun r => shift1D H (fun r0 => shift1D W (fun c0 => x r0 c0) zero (cx + stepX) x') zero cy r) zero stepY y := by
    unfold shift1D
    by_cases hys : 0 ≤ (y : Int) + stepY ∧ (y : Int) + stepY < (H : Int)
    · simp only [hys]
      exact hInner ((y : Int) + stepY).toNat (by omega)
    · simp only [hys, ↓reduceIte]
  rw [hStep1]
  rcases hSameY with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact shift1D_compose_nonneg H _ zero cy stepY h1 h2 y
  · exact shift1D_compose_nonpos H _ zero cy stepY h1 h2 y hy

/-- Exactness of `shiftChain2D` (directly proving `DecomposeConv.ensureShift` lines 290–313):
    iterating `max sy.natAbs sx.natAbs` sign-monotone unit 3x3 depthwise shifts produces the EXACT
    2D zero-padded shift `shift2D H W x zero sy sx` at EVERY in-bounds pixel `(y < H, x' < W)`! -/
theorem shiftChain2D_eq_shift2D {α : Type} (H W : Nat) (x : Nat → Nat → α) (zero : α)
    (sy sx : Int) (y x' : Nat) (hy : y < H) (hx : x' < W) :
    shiftChain2D H W x zero sy sx y x' = shift2D H W x zero sy sx y x' := by
  have hAux : ∀ (n : Nat) (cy cx : Int) (cur : Nat → Nat → α),
      n = max (sy - cy).natAbs (sx - cx).natAbs →
      ((0 ≤ cy ∧ cy ≤ sy) ∨ (sy ≤ cy ∧ cy ≤ 0)) →
      ((0 ≤ cx ∧ cx ≤ sx) ∨ (sx ≤ cx ∧ cx ≤ 0)) →
      (∀ r c, r < H → c < W → cur r c = shift2D H W x zero cy cx r c) →
      shiftChain2DAux H W zero sy sx n cy cx cur y x' = shift2D H W x zero sy sx y x' := by
    intro n
    induction n with
    | zero =>
      intro cy cx cur hN _ _ hCur
      have hEqY : cy = sy := by omega
      have hEqX : cx = sx := by omega
      subst hEqY; subst hEqX
      unfold shiftChain2DAux
      exact hCur y x' hy hx
    | succ k ih =>
      intro cy cx cur hN hMonY hMonX hCur
      unfold shiftChain2DAux
      let stepY := shiftSign (sy - cy)
      let stepX := shiftSign (sx - cx)
      have hSameY : (cy ≥ 0 ∧ stepY ≥ 0) ∨ (cy ≤ 0 ∧ stepY ≤ 0) := by
        unfold stepY shiftSign; rcases hMonY with ⟨_, _⟩ | ⟨_, _⟩ <;> (split <;> try split) <;> omega
      have hSameX : (cx ≥ 0 ∧ stepX ≥ 0) ∨ (cx ≤ 0 ∧ stepX ≤ 0) := by
        unfold stepX shiftSign; rcases hMonX with ⟨_, _⟩ | ⟨_, _⟩ <;> (split <;> try split) <;> omega
      have hMonY' : (0 ≤ cy + stepY ∧ cy + stepY ≤ sy) ∨ (sy ≤ cy + stepY ∧ cy + stepY ≤ 0) := by
        unfold stepY shiftSign; rcases hMonY with ⟨_, _⟩ | ⟨_, _⟩ <;> (split <;> try split) <;> omega
      have hMonX' : (0 ≤ cx + stepX ∧ cx + stepX ≤ sx) ∨ (sx ≤ cx + stepX ∧ cx + stepX ≤ 0) := by
        unfold stepX shiftSign; rcases hMonX with ⟨_, _⟩ | ⟨_, _⟩ <;> (split <;> try split) <;> omega
      have hN' : k = max (sy - (cy + stepY)).natAbs (sx - (cx + stepX)).natAbs := by
        unfold stepY stepX shiftSign
        repeat split
        all_goals omega
      apply ih (cy + stepY) (cx + stepX) (shift2D H W cur zero stepY stepX) hN' hMonY' hMonX'
      intro r c hr hc
      have hCong : shift2D H W cur zero stepY stepX r c =
          shift2D H W (shift2D H W x zero cy cx) zero stepY stepX r c := by
        unfold shift2D
        by_cases hIn : 0 ≤ (r : Int) + stepY ∧ (r : Int) + stepY < (H : Int) ∧
                       0 ≤ (c : Int) + stepX ∧ (c : Int) + stepX < (W : Int)
        · simp only [hIn]
          exact hCur _ _ (by omega) (by omega)
        · simp only [hIn, ↓reduceIte]
      rw [hCong]
      exact shift2D_compose_step H W x zero cy cx stepY stepX hSameY hSameX r c hr hc
  unfold shiftChain2D
  apply hAux (max sy.natAbs sx.natAbs) 0 0 x (by simp) (by omega) (by omega)
  intro r c hr hc
  unfold shift2D
  have h0 : 0 ≤ (r : Int) + 0 ∧ (r : Int) + 0 < (H : Int) ∧ 0 ≤ (c : Int) + 0 ∧ (c : Int) + 0 < (W : Int) := by omega
  have hrE : ((r : Int) + 0).toNat = r := by omega
  have hcE : ((c : Int) + 0).toNat = c := by omega
  simp only [h0, and_self, ↓reduceIte, hrE, hcE]

/-- Bucketed 3x3 weight kernel for shift bucket `(sy, sx)` produced by `DecomposeConv.lean`
    lines 245–267 using `Vane.IR.assignConvAxisShiftTap`! -/
def bucketWeight3x3 {α : Type} [ScalarField α]
    (kh kw pt pl basePt basePl : Nat)
    (w : Nat → Nat → Nat → Nat → α)
    (sy sx : Int) (oc ic ty tx : Nat) : α :=
  let minDy : Int := -(pt : Int)
  let maxDy : Int := (kh : Int) - 1 - (pt : Int)
  let minDx : Int := -(pl : Int)
  let maxDx : Int := (kw : Int) - 1 - (pl : Int)
  sumFin kh fun ky =>
    sumFin kw fun kx =>
      let stY := assignConvAxisShiftTap basePt minDy maxDy ((ky : Int) - (pt : Int))
      let stX := assignConvAxisShiftTap basePl minDx maxDx ((kx : Int) - (pl : Int))
      if stY.1 = sy ∧ stX.1 = sx ∧ stY.2 = ty ∧ stX.2 = tx then w oc ic ky kx else zero

private theorem match_option_congr {α β : Type} (o : Option β) (f : β → α → α) {a1 a2 : α} (h : a1 = a2) :
    (match o with | some b => f b a1 | none => a1) =
    (match o with | some b => f b a2 | none => a2) := by rw [h]

/-- FULL C4 `DecomposeConv` 2D SHIFT-CONVOLUTION VALUE EQUIVALENCE OVER EXACT `ScalarField α`!
    For ANY kernel `(kh × kw)`, ANY stride `sHw ∈ {1, 2}`, ANY padding `(pt, pl)` (same, valid,
    or asymmetric), ANY input/output dims `ho ≤ ceilDiv H sHw, wo ≤ ceilDiv W sHw`, ANY weights `w`,
    optional bias `bias?`, and activation `act`:
    summing the shifted 3x3 sub-convolutions constructed via `DecomposeConv.assignConvAxisShiftTap`
    and `shiftChain2D` (adding `bias?` on tile `0` ONLY, applying `act` on the final sum ONLY)
    equals direct naive `(kh × kw)` convolution `evalConvElem` at EVERY output coordinate `(oc, oy, ox)`!
    Covers `Conv1d`, `5x5`, `7x7`, `1xK`, `Kx1`, stride `1` & `2`, and arbitrary asymmetric padding! -/
theorem decomposeConv_shiftConv_sum_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W cin cout kh kw sHw pt pl : Nat)
    (hH : H > 0) (hW : W > 0) (hsHw : sHw = 1 ∨ sHw = 2)
    (x : Nat → Nat → Nat → α) (w : Nat → Nat → Nat → Nat → α)
    (bias? : Option (Nat → α)) (act : ConvActivation)
    (keys : List (Int × Int)) (hNe : keys ≠ []) (hNd : keys.Nodup)
    (oc oy ox : Nat) (hoc : oc < cout)
    (hoy : oy < ceilDiv H sHw) (hox : ox < ceilDiv W sHw)
    (hCov :
      let subH := ceilDiv H sHw
      let subW := ceilDiv W sHw
      let basePt := (if (subH - 1) * sHw + 3 > H then (subH - 1) * sHw + 3 - H else 0) / 2
      let basePl := (if (subW - 1) * sHw + 3 > W then (subW - 1) * sHw + 3 - W else 0) / 2
      let minDy : Int := -(pt : Int); let maxDy : Int := (kh : Int) - 1 - (pt : Int)
      let minDx : Int := -(pl : Int); let maxDx : Int := (kw : Int) - 1 - (pl : Int)
      ∀ ky kx, ky < kh → kx < kw →
        ((assignConvAxisShiftTap basePt minDy maxDy ((ky : Int) - (pt : Int))).1,
         (assignConvAxisShiftTap basePl minDx maxDx ((kx : Int) - (pl : Int))).1) ∈ keys) :
    let subH := ceilDiv H sHw
    let subW := ceilDiv W sHw
    let basePt := (if (subH - 1) * sHw + 3 > H then (subH - 1) * sHw + 3 - H else 0) / 2
    let basePl := (if (subW - 1) * sHw + 3 > W then (subW - 1) * sHw + 3 - W else 0) / 2
    applyConvAct ops act
      (sumList (keys.zipIdx.map fun ((sy, sx), ti) =>
        evalConvElem ops H W cin cout 3 3 sHw sHw basePt basePl
          (fun c y x' => shiftChain2D H W (x c) zero sy sx y x')
          (bucketWeight3x3 kh kw pt pl basePt basePl w sy sx)
          (if ti = 0 then bias? else none) .none oc oy ox)) =
    evalConvElem ops H W cin cout kh kw sHw sHw pt pl x w bias? act oc oy ox := by
  intro subH subW basePt basePl
  have hsPos : sHw > 0 := by rcases hsHw with rfl | rfl <;> omega
  have hBPt : basePt = 0 ∨ basePt = 1 := decomposeConv_basePad_0_or_1 H sHw hH hsHw
  have hBPl : basePl = 0 ∨ basePl = 1 := decomposeConv_basePad_0_or_1 W sHw hW hsHw
  have hOyLt : oy * sHw < H := decomposeConv_stride_in_bounds H sHw oy hsPos hoy
  have hOxLt : ox * sHw < W := decomposeConv_stride_in_bounds W sHw ox hsPos hox
  have hDiv : oc / cout = 0 := Nat.div_eq_of_lt hoc
  -- Pull `applyConvAct` off both sides
  unfold evalConvElem
  dsimp only
  congr 1
  -- Separate the bias term (contributed solely by `ti = 0`, since `keys ≠ []`)
  let tileMac : (Int × Int) → α := fun (sy, sx) =>
    sumFin cin fun ic' =>
      sumFin 3 fun ty =>
        sumFin 3 fun tx =>
          let iy : Int := (oy * sHw : Int) + (ty : Int) - (basePt : Int)
          let ix : Int := (ox * sHw : Int) + (tx : Int) - (basePl : Int)
          let xVal := if 0 ≤ iy ∧ iy < (H : Int) ∧ 0 ≤ ix ∧ ix < (W : Int) then
                        shiftChain2D H W (x (oc / cout * cin + ic')) zero sy sx iy.toNat ix.toNat
                      else zero
          mul (bucketWeight3x3 kh kw pt pl basePt basePl w sy sx oc ic' ty tx) xVal
  have hBiasSplit :
      sumList (keys.zipIdx.map fun ((sy, sx), ti) =>
        applyConvAct ops .none
          (match (if ti = 0 then bias? else none) with
           | some b => add (tileMac (sy, sx)) (b oc)
           | none => tileMac (sy, sx))) =
      match bias? with
      | some b => add (sumList (keys.map tileMac)) (b oc)
      | none => sumList (keys.map tileMac) := by
    cases keys with
    | nil => exact absurd rfl hNe
    | cons k0 kRest =>
      have hZip : (k0 :: kRest).zipIdx = (k0, 0) :: kRest.zipIdx 1 := rfl
      rw [hZip, List.map_cons, sumList, List.map_cons, sumList]
      have hTailNoBias : ∀ (l : List (Int × Int)) (start : Nat), start ≥ 1 →
          (l.zipIdx start).map (fun ((sy, sx), ti) =>
            applyConvAct ops .none
              (match (if ti = 0 then bias? else none) with
               | some b => add (tileMac (sy, sx)) (b oc)
               | none => tileMac (sy, sx))) = l.map tileMac := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons hd tl iht =>
          intro start hSt
          simp only [List.zipIdx_cons, List.map_cons, applyConvAct]
          have hNe0 : start ≠ 0 := by omega
          simp only [hNe0, ↓reduceIte]
          congr 1
          exact iht (start + 1) (by omega)
      rw [hTailNoBias kRest 1 (by omega)]
      simp only [applyConvAct, ↓reduceIte]
      cases bias? with
      | none => rfl
      | some b =>
        rw [add_assoc, add_comm (b oc), ← add_assoc]
  change (sumList (keys.zipIdx.map fun ((sy, sx), ti) =>
        applyConvAct ops .none
          (match (if ti = 0 then bias? else none) with
           | some b => add (tileMac (sy, sx)) (b oc)
           | none => tileMac (sy, sx)))) = _
  rw [hBiasSplit]
  suffices hMac :
      sumList (keys.map tileMac) =
      sumFin cin (fun ic' =>
        sumFin kh fun ky =>
          sumFin kw fun kx =>
            mul (w oc ic' ky kx)
              (if 0 ≤ (oy : Int) * (sHw : Int) + (ky : Int) - (pt : Int) ∧
                  (oy : Int) * (sHw : Int) + (ky : Int) - (pt : Int) < (H : Int) ∧
                  0 ≤ (ox : Int) * (sHw : Int) + (kx : Int) - (pl : Int) ∧
                  (ox : Int) * (sHw : Int) + (kx : Int) - (pl : Int) < (W : Int) then
                x (oc / cout * cin + ic')
                  ((oy : Int) * (sHw : Int) + (ky : Int) - (pt : Int)).toNat
                  ((ox : Int) * (sHw : Int) + (kx : Int) - (pl : Int)).toNat
              else zero)) by
    cases bias? <;> simp only [hMac]
  -- Swap `sumList` inside `sumFin cin`, then simplify each channel `ic'`!
  dsimp only [tileMac]
  rw [← sumFin_sumList_comm]
  apply sumFin_congr; intro ic' _
  let xC := x (oc / cout * cin + ic')
  -- Replace `shiftChain2D` with `shift2D` on every in-bounds `(iy, ix)`
  have hStep1 :
      sumList (keys.map fun (sy, sx) =>
        sumFin 3 fun ty =>
          sumFin 3 fun tx =>
            let iy : Int := (oy : Int) * (sHw : Int) + (ty : Int) - (basePt : Int)
            let ix : Int := (ox : Int) * (sHw : Int) + (tx : Int) - (basePl : Int)
            let xVal := if 0 ≤ iy ∧ iy < (H : Int) ∧ 0 ≤ ix ∧ ix < (W : Int) then
                          shiftChain2D H W xC zero sy sx iy.toNat ix.toNat
                        else zero
            mul (bucketWeight3x3 kh kw pt pl basePt basePl w sy sx oc ic' ty tx) xVal) =
      sumList (keys.map fun (sy, sx) =>
        sumFin 3 fun ty =>
          sumFin 3 fun tx =>
            let shiftedX := shift2D H W (shift2D H W xC zero sy sx) zero
              ((ty : Int) - (basePt : Int)) ((tx : Int) - (basePl : Int)) (oy * sHw) (ox * sHw)
            mul (bucketWeight3x3 kh kw pt pl basePt basePl w sy sx oc ic' ty tx) shiftedX) := by
    apply sumList_congr; intro ⟨sy, sx⟩ _
    apply sumFin_congr; intro ty _
    apply sumFin_congr; intro tx _
    congr 1
    unfold shift2D
    simp only [Int.natCast_mul]
    have hYEq : (oy : Int) * (sHw : Int) + ((ty : Int) - (basePt : Int)) = (oy : Int) * (sHw : Int) + (ty : Int) - (basePt : Int) := by omega
    have hXEq : (ox : Int) * (sHw : Int) + ((tx : Int) - (basePl : Int)) = (ox : Int) * (sHw : Int) + (tx : Int) - (basePl : Int) := by omega
    rw [hYEq, hXEq]
    by_cases hIn : 0 ≤ (oy : Int) * (sHw : Int) + (ty : Int) - (basePt : Int) ∧
                   (oy : Int) * (sHw : Int) + (ty : Int) - (basePt : Int) < (H : Int) ∧
                   0 ≤ (ox : Int) * (sHw : Int) + (tx : Int) - (basePl : Int) ∧
                   (ox : Int) * (sHw : Int) + (tx : Int) - (basePl : Int) < (W : Int)
    · simp only [hIn, and_self, ↓reduceIte]
      congr 1
      exact shiftChain2D_eq_shift2D H W xC zero sy sx
        ((oy : Int) * (sHw : Int) + (ty : Int) - (basePt : Int)).toNat
        ((ox : Int) * (sHw : Int) + (tx : Int) - (basePl : Int)).toNat (by omega) (by omega)
    · simp only [hIn, ↓reduceIte]
  rw [hStep1]
  -- Expand `bucketWeight3x3` and swap sums so `ky, kx` are outermost!
  let minDy : Int := -(pt : Int); let maxDy : Int := (kh : Int) - 1 - (pt : Int)
  let minDx : Int := -(pl : Int); let maxDx : Int := (kw : Int) - 1 - (pl : Int)
  have hSwap1 :
      sumList (keys.map fun (sy, sx) =>
        sumFin 3 fun ty =>
          sumFin 3 fun tx =>
            mul (bucketWeight3x3 kh kw pt pl basePt basePl w sy sx oc ic' ty tx)
              (shift2D H W (shift2D H W xC zero sy sx) zero
                ((ty : Int) - (basePt : Int)) ((tx : Int) - (basePl : Int)) (oy * sHw) (ox * sHw))) =
      sumFin kh (fun ky => sumFin kw fun kx =>
        sumList (keys.map fun (sy, sx) =>
          sumFin 3 fun ty =>
            sumFin 3 fun tx =>
              let stY := assignConvAxisShiftTap basePt minDy maxDy ((ky : Int) - (pt : Int))
              let stX := assignConvAxisShiftTap basePl minDx maxDx ((kx : Int) - (pl : Int))
              mul (if stY.1 = sy ∧ stX.1 = sx ∧ stY.2 = ty ∧ stX.2 = tx then w oc ic' ky kx else zero)
                (shift2D H W (shift2D H W xC zero sy sx) zero
                  ((ty : Int) - (basePt : Int)) ((tx : Int) - (basePl : Int)) (oy * sHw) (ox * sHw)))) := by
    have hStepDist :
        sumList (keys.map fun (sy, sx) =>
          sumFin 3 fun ty =>
            sumFin 3 fun tx =>
              mul (bucketWeight3x3 kh kw pt pl basePt basePl w sy sx oc ic' ty tx)
                (shift2D H W (shift2D H W xC zero sy sx) zero
                  ((ty : Int) - (basePt : Int)) ((tx : Int) - (basePl : Int)) (oy * sHw) (ox * sHw))) =
        sumList (keys.map fun (sy, sx) =>
          sumFin kh fun ky =>
            sumFin kw fun kx =>
              sumFin 3 fun ty =>
                sumFin 3 fun tx =>
                  let stY := assignConvAxisShiftTap basePt minDy maxDy ((ky : Int) - (pt : Int))
                  let stX := assignConvAxisShiftTap basePl minDx maxDx ((kx : Int) - (pl : Int))
                  mul (if stY.1 = sy ∧ stX.1 = sx ∧ stY.2 = ty ∧ stX.2 = tx then w oc ic' ky kx else zero)
                    (shift2D H W (shift2D H W xC zero sy sx) zero
                      ((ty : Int) - (basePt : Int)) ((tx : Int) - (basePl : Int)) (oy * sHw) (ox * sHw))) := by
      apply sumList_congr; intro ⟨sy, sx⟩ _
      dsimp only
      have hInner : ∀ ty tx,
          mul (bucketWeight3x3 kh kw pt pl basePt basePl w sy sx oc ic' ty tx)
            (shift2D H W (shift2D H W xC zero sy sx) zero
              ((ty : Int) - (basePt : Int)) ((tx : Int) - (basePl : Int)) (oy * sHw) (ox * sHw)) =
          sumFin kh fun ky => sumFin kw fun kx =>
            let stY := assignConvAxisShiftTap basePt minDy maxDy ((ky : Int) - (pt : Int))
            let stX := assignConvAxisShiftTap basePl minDx maxDx ((kx : Int) - (pl : Int))
            mul (if stY.1 = sy ∧ stX.1 = sx ∧ stY.2 = ty ∧ stX.2 = tx then w oc ic' ky kx else zero)
              (shift2D H W (shift2D H W xC zero sy sx) zero
                ((ty : Int) - (basePt : Int)) ((tx : Int) - (basePl : Int)) (oy * sHw) (ox * sHw)) := by
        intro ty tx
        unfold bucketWeight3x3
        rw [← sumFin_mul_right]
        apply sumFin_congr; intro ky _
        rw [← sumFin_mul_right]
      have hDist3 :
          sumFin 3 (fun ty => sumFin 3 fun tx =>
            mul (bucketWeight3x3 kh kw pt pl basePt basePl w sy sx oc ic' ty tx)
              (shift2D H W (shift2D H W xC zero sy sx) zero
                ((ty : Int) - (basePt : Int)) ((tx : Int) - (basePl : Int)) (oy * sHw) (ox * sHw))) =
          sumFin 3 (fun ty => sumFin 3 fun tx => sumFin kh fun ky => sumFin kw fun kx =>
            let stY := assignConvAxisShiftTap basePt minDy maxDy ((ky : Int) - (pt : Int))
            let stX := assignConvAxisShiftTap basePl minDx maxDx ((kx : Int) - (pl : Int))
            mul (if stY.1 = sy ∧ stX.1 = sx ∧ stY.2 = ty ∧ stX.2 = tx then w oc ic' ky kx else zero)
              (shift2D H W (shift2D H W xC zero sy sx) zero
                ((ty : Int) - (basePt : Int)) ((tx : Int) - (basePl : Int)) (oy * sHw) (ox * sHw))) :=
        sumFin_congr 3 fun ty _ => sumFin_congr 3 fun tx _ => hInner ty tx
      rw [hDist3]
      calc sumFin 3 (fun ty => sumFin 3 fun tx => sumFin kh fun ky => sumFin kw fun kx =>
              mul (if (assignConvAxisShiftTap basePt minDy maxDy ((ky : Int) - (pt : Int))).1 = sy ∧
                      (assignConvAxisShiftTap basePl minDx maxDx ((kx : Int) - (pl : Int))).1 = sx ∧
                      (assignConvAxisShiftTap basePt minDy maxDy ((ky : Int) - (pt : Int))).2 = ty ∧
                      (assignConvAxisShiftTap basePl minDx maxDx ((kx : Int) - (pl : Int))).2 = tx
                   then w oc ic' ky kx else zero)
                (shift2D H W (shift2D H W xC zero sy sx) zero
                  ((ty : Int) - (basePt : Int)) ((tx : Int) - (basePl : Int)) (oy * sHw) (ox * sHw)))
          = sumFin 3 (fun ty => sumFin kh fun ky => sumFin 3 fun tx => sumFin kw fun kx => _) := by
            apply sumFin_congr; intro ty _; exact sumFin_comm 3 kh _
        _ = sumFin kh (fun ky => sumFin 3 fun ty => sumFin 3 fun tx => sumFin kw fun kx => _) :=
            sumFin_comm 3 kh _
        _ = sumFin kh (fun ky => sumFin 3 fun ty => sumFin kw fun kx => sumFin 3 fun tx => _) := by
            apply sumFin_congr; intro ky _; apply sumFin_congr; intro ty _; exact sumFin_comm 3 kw _
        _ = sumFin kh (fun ky => sumFin kw fun kx => sumFin 3 fun ty => sumFin 3 fun tx => _) := by
            apply sumFin_congr; intro ky _; exact sumFin_comm 3 kw _
    rw [hStepDist, ← sumFin_sumList_comm]
    apply sumFin_congr; intro ky _
    rw [← sumFin_sumList_comm]
  rw [hSwap1]
  -- Collapse the inner Kronecker delta over `(sy, sx) ∈ keys`, `ty < 3`, `tx < 3` and apply C4Conv soundness!
  apply sumFin_congr; intro ky hky
  apply sumFin_congr; intro kx hkx
  let stY := assignConvAxisShiftTap basePt minDy maxDy ((ky : Int) - (pt : Int))
  let stX := assignConvAxisShiftTap basePl minDx maxDx ((kx : Int) - (pl : Int))
  have hKeyMem : (stY.1, stX.1) ∈ keys := hCov ky kx hky hkx
  have hTyLt : stY.2 < 3 := assignConvAxisShiftTap_tap_lt3 basePt minDy maxDy ((ky : Int) - (pt : Int))
  have hTxLt : stX.2 < 3 := assignConvAxisShiftTap_tap_lt3 basePl minDx maxDx ((kx : Int) - (pl : Int))
  rw [sumList_single keys (stY.1, stX.1) hNd hKeyMem]
  · dsimp only
    rw [sumFin_single 3 stY.2 hTyLt]
    · rw [sumFin_single 3 stX.2 hTxLt]
      · simp only [stY, stX, and_self, ↓reduceIte]
        congr 1
        -- Now prove 2D shifted lookup equals direct `(ky - pt, kx - pl)` lookup via `C4Conv.assignConvAxisShiftTap_shift_sound`!
        rw [shift2D_eq_shift1D]
        have hRowSound : ∀ r, r < H →
            shift1D W (fun col => shift2D H W xC zero stY.1 stX.1 r col) zero ((stX.2 : Int) - (basePl : Int)) (ox * sHw) =
            shift1D H (fun r0 => shift1D W (fun c0 => xC r0 c0) zero ((kx : Int) - (pl : Int)) (ox * sHw)) zero stY.1 r := by
          intro r _
          unfold shift1D shift2D
          by_cases hrc : 0 ≤ (r : Int) + stY.1 ∧ (r : Int) + stY.1 < (H : Int)
          · simp only [hrc]
            have hX := assignConvAxisShiftTap_shift_sound W (xC ((r : Int) + stY.1).toNat) zero
              basePl hBPl minDx maxDx ((kx : Int) - (pl : Int)) (ox * sHw) hOxLt
            dsimp only at hX
            unfold shift1D at hX
            rw [← hX]
            by_cases hxt : 0 ≤ ((ox * sHw : Nat) : Int) + ((stX.2 : Int) - (basePl : Int)) ∧
                           ((ox * sHw : Nat) : Int) + ((stX.2 : Int) - (basePl : Int)) < (W : Int)
            · dsimp only [stX] at hxt ⊢
              simp only [hxt, true_and, ↓reduceIte]
            · dsimp only [stX] at hxt ⊢
              simp only [hxt, ↓reduceIte, and_self]
          · simp only [hrc, ↓reduceIte]
            by_cases hxt : 0 ≤ ((ox * sHw : Nat) : Int) + ((stX.2 : Int) - (basePl : Int)) ∧
                           ((ox * sHw : Nat) : Int) + ((stX.2 : Int) - (basePl : Int)) < (W : Int)
            · simp only [hxt, and_self, ↓reduceIte]
              split
              · rename_i hAll; exact absurd ⟨hAll.1, hAll.2.1⟩ hrc
              · rfl
            · simp only [hxt, ↓reduceIte]
        have hYSub :
            shift1D H (fun r => shift1D W (fun col => shift2D H W xC zero stY.1 stX.1 r col) zero ((stX.2 : Int) - (basePl : Int)) (ox * sHw))
              zero ((stY.2 : Int) - (basePt : Int)) (oy * sHw) =
            shift1D H (fun r => shift1D H (fun r0 => shift1D W (fun c0 => xC r0 c0) zero ((kx : Int) - (pl : Int)) (ox * sHw)) zero stY.1 r)
              zero ((stY.2 : Int) - (basePt : Int)) (oy * sHw) := by
          unfold shift1D
          by_cases hyt : 0 ≤ ((oy * sHw : Nat) : Int) + ((stY.2 : Int) - (basePt : Int)) ∧
                         ((oy * sHw : Nat) : Int) + ((stY.2 : Int) - (basePt : Int)) < (H : Int)
          · simp only [hyt]
            exact hRowSound _ (by omega)
          · simp only [hyt, ↓reduceIte]
        rw [hYSub]
        have hYSound := assignConvAxisShiftTap_shift_sound H
          (fun r0 => shift1D W (fun c0 => xC r0 c0) zero ((kx : Int) - (pl : Int)) (ox * sHw)) zero
          basePt hBPt minDy maxDy ((ky : Int) - (pt : Int)) (oy * sHw) hOyLt
        dsimp only at hYSound
        rw [hYSound]
        rw [← shift2D_eq_shift1D]
        unfold shift2D
        simp only [Int.natCast_mul]
        have hYEq : (oy : Int) * (sHw : Int) + ((ky : Int) - (pt : Int)) = (oy : Int) * (sHw : Int) + (ky : Int) - (pt : Int) := by omega
        have hXEq : (ox : Int) * (sHw : Int) + ((kx : Int) - (pl : Int)) = (ox : Int) * (sHw : Int) + (kx : Int) - (pl : Int) := by omega
        rw [hYEq, hXEq]
      · intro tx _ hne
        split
        · rename_i hEq; exact absurd hEq.2.2.2.symm hne
        · exact zero_mul _
    · intro ty _ hne
      rw [sumFin_congr 3 (g := fun _ => zero) (fun tx _ => by
        split
        · rename_i hEq; exact absurd hEq.2.2.1.symm hne
        · exact zero_mul _)]
      exact sumFin_const_zero 3
  · intro ⟨sy, sx⟩ _ hNePair
    dsimp only
    rw [sumFin_congr 3 (g := fun _ => zero) (fun ty _ => by
      rw [sumFin_congr 3 (g := fun _ => zero) (fun tx _ => by
        split
        · rename_i hEq; exact absurd (Prod.ext hEq.1.symm hEq.2.1.symm) hNePair
        · exact zero_mul _)]
      exact sumFin_const_zero 3)]
    exact sumFin_const_zero 3

/-- Helper: C-axis `evalSlice` on a 4D tensor `[1, groups * cinG, H, W]` extracts the exact
    group-`g` channels `g * cinG + ic'` at every `(ic', y, x)`! -/
theorem evalSlice_channel_group_exact {α : Type} [ScalarField α]
    (groups cinG H W g : Nat) (hG : g < groups) (hCinG : cinG > 0) (hH : H > 0) (hW : W > 0)
    (xFn : Nat → Nat → Nat → α) :
    evalSlice #[0, g * cinG, 0, 0] #[1, (g + 1) * cinG, H, W] #[1, 1, 1, 1]
      (mkTensor4D (groups * cinG) H W xFn) =
    some (mkTensor4D cinG H W fun ic' y x => xFn (g * cinG + ic') y x) := by
  have hCinPos : groups * cinG > 0 := Nat.mul_pos (by omega) hCinG
  have hBound : (g + 1) * cinG ≤ groups * cinG := Nat.mul_le_mul_right cinG (Nat.succ_le_of_lt hG)
  have hLt : g * cinG < (g + 1) * cinG := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hSub : (g + 1) * cinG - g * cinG = cinG := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hRange4 : List.range 4 = [0, 1, 2, 3] := rfl
  have hValid : validSliceParams [1, groups * cinG, H, W]
      #[0, g * cinG, 0, 0] #[1, (g + 1) * cinG, H, W] #[1, 1, 1, 1] = true := by
    unfold validSliceParams
    simp only [List.length_cons, List.length_nil, hRange4]
    simp [hBound, hLt, hH, hW]
  have hPos : ([1, groups * cinG, H, W] : List Nat).all (· > 0) = true := by
    simp [hCinPos, hH, hW]
  have hOutSh : sliceShape [1, groups * cinG, H, W]
      #[0, g * cinG, 0, 0] #[1, (g + 1) * cinG, H, W] #[1, 1, 1, 1] = [1, cinG, H, W] := by
    unfold sliceShape sliceAxisDim
    simp only [List.length_cons, List.length_nil, hRange4]
    simp [hSub, Nat.not_le.mpr hH, Nat.not_le.mpr hW, Nat.not_le.mpr hLt]
  have hNIn : 0 < shapeProd [1, groups * cinG, H, W] := by
    simp only [shapeProd, Nat.one_mul, Nat.mul_one]
    exact Nat.mul_pos hCinPos (Nat.mul_pos hH hW)
  unfold evalSlice
  dsimp only [mkTensor4D]
  simp only [hValid, hPos, Bool.and_self, ↓reduceIte, hNIn, ↓reduceDIte]
  congr 1
  apply tensorVal_ext_4d cinG H W _ _ hOutSh rfl
  intro ic' y x hic' hy hx h1 h2
  dsimp only
  have hUnf : unflatten (sliceShape [1, groups * cinG, H, W]
      #[0, g * cinG, 0, 0] #[1, (g + 1) * cinG, H, W] #[1, 1, 1, 1]) (ic' * (H * W) + y * W + x) =
      [0, ic', y, x] := by
    rw [hOutSh]; exact unflatten_4d cinG H W ic' y x hic' hy hx
  rw [hUnf]
  have hInCoords : (List.range 4).map (fun i =>
      (#[0, g * cinG, 0, 0] : Array Nat).getD i 0 +
      [0, ic', y, x].getD i 0 * (#[1, 1, 1, 1] : Array Nat).getD i 0) =
      [0, g * cinG + ic', y, x] := by
    rw [hRange4]; simp
  have hFlat : flatIndex [1, groups * cinG, H, W] [0, g * cinG + ic', y, x] =
      (g * cinG + ic') * (H * W) + y * W + x := by
    simp [flatIndex, shapeProd, Nat.add_assoc]
  have hGcLt : g * cinG + ic' < groups * cinG := by
    have : g * cinG + cinG = (g + 1) * cinG := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hInLt : (g * cinG + ic') * (H * W) + y * W + x < shapeProd [1, groups * cinG, H, W] :=
    flat4D_lt (groups * cinG) H W (g * cinG + ic') y x hGcLt hy hx
  simp only [List.length_cons, List.length_nil]
  rw [hInCoords, hFlat]
  simp only [hInLt, ↓reduceDIte]
  rw [unflatten_4d (groups * cinG) H W (g * cinG + ic') y x hGcLt hy hx,
      unflatten_4d cinG H W ic' y x hic' hy hx]
  rfl

/-- FULL C4 GROUPED CONVOLUTION DECOMPOSITION VALUE EQUIVALENCE (`DecomposeConv.lean` lines 456–575)!
    For ANY `groups > 0`, `cinG > 0`, `coutG > 0`, `H > 0`, `W > 0`, `Ho > 0`, `Wo > 0`, and ANY
    `(kh, kw, sh, sw, pt, pl, bias?, act)`:
    slicing input along axis 1 into `groups` chunks via `evalSlice`, running dense conv (`groups = 1`)
    with group-sliced weights `W[g * coutG + oc']` and bias `b[g * coutG + oc']`, and concatenating
    along axis 1 via `evalConcat 1` succeeds and equals direct naive grouped convolution `evalConvTensor4D`
    as an EXACT `TensorVal α` equality! -/
theorem decomposeConv_grouped_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (groups cinG coutG H W Ho Wo kh kw sh sw pt pl : Nat)
    (hGroups : groups > 0) (hCoutG : coutG > 0)
    (hHo : Ho > 0) (hWo : Wo > 0)
    (xFn : Nat → Nat → Nat → α)
    (w : Nat → Nat → Nat → Nat → α)
    (bias? : Option (Nat → α))
    (act : ConvActivation) :
    let groupOuts : List (TensorVal α) := (List.range groups).map fun gi =>
      let xG := fun ic' y x =>
        read4D (mkTensor4D cinG H W fun c r k => xFn (gi * cinG + c) r k) cinG H W ic' y x
      let wG := fun oc' ic' ky kx => w (gi * coutG + oc') ic' ky kx
      let bG? := bias?.map fun b oc' => b (gi * coutG + oc')
      evalConvTensor4D ops H W cinG coutG coutG Ho Wo kh kw sh sw pt pl xG wG bG? act
    evalConcat 1 groupOuts =
      some (evalConvTensor4D ops H W cinG (groups * coutG) coutG Ho Wo kh kw sh sw pt pl xFn w bias? act) := by
  intro groupOuts
  have hNe : groupOuts ≠ [] := by
    intro hE; have : groupOuts.length = 0 := by rw [hE]; rfl
    simp [groupOuts] at this; omega
  have hShapes : ∀ t ∈ groupOuts, ∃ dc > 0, t.shape = [1, dc, Ho, Wo] := by
    intro t ht
    simp only [groupOuts, List.mem_map] at ht
    obtain ⟨gi, _, rfl⟩ := ht
    exact ⟨coutG, hCoutG, rfl⟩
  have hTakeSum : ∀ k, k ≤ groups →
      (groupOuts.take k).foldl (fun acc t => acc + t.shape.getD 1 0) 0 = k * coutG := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hTk : groupOuts.take (m + 1) = groupOuts.take m ++ [groupOuts[m]'(by simp [groupOuts]; omega)] :=
        List.take_succ_eq_append_getElem (by simp [groupOuts]; omega)
      rw [hTk, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hShM : (groupOuts[m]'(by simp [groupOuts]; omega)).shape.getD 1 0 = coutG := by
        simp [groupOuts, evalConvTensor4D, mkTensor4D]
      rw [hShM, Nat.add_mul, Nat.one_mul]
  have hSumAll : groupOuts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = groups * coutG := by
    have h := hTakeSum groups (Nat.le_refl _)
    have hTk : groupOuts.take groups = groupOuts := List.take_of_length_le (by simp [groupOuts])
    rwa [hTk] at h
  obtain ⟨out, hCat, hOutSh, hElem⟩ :=
    sok_evalConcat_shape_and_elements Ho Wo (groups * coutG) hHo hWo groupOuts hNe hShapes hSumAll
  rw [hCat]
  congr 1
  apply tensorVal_ext_4d (groups * coutG) Ho Wo out _ hOutSh rfl
  intro oc oy ox hoc hoy hox h1 h2
  obtain ⟨gi, hgi, hlo, hhi, hInLt, hEqAt⟩ := hElem oc oy ox hoc hoy hox h1
  rw [hEqAt]
  have hgiLt : gi < groups := by simpa [groupOuts] using hgi
  have hC0 : (groupOuts.take gi).foldl (fun acc t => acc + t.shape.getD 1 0) 0 = gi * coutG :=
    hTakeSum gi (Nat.le_of_lt hgiLt)
  have hShG : groupOuts[gi].shape.getD 1 0 = coutG := by
    simp [groupOuts, evalConvTensor4D, mkTensor4D]
  have hLocLt : oc - gi * coutG < coutG := by rw [← hC0, ← hShG]; omega
  have hDivEq : oc / coutG = gi := by
    have hGe : gi * coutG ≤ oc := by rw [← hC0]; exact hlo
    have hLt : oc < (gi + 1) * coutG := by rw [Nat.add_mul, Nat.one_mul]; omega
    have h1 : gi ≤ oc / coutG := (Nat.le_div_iff_mul_le hCoutG).mpr hGe
    have h2 : oc / coutG < gi + 1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hLt)
    omega
  have hAddOc : gi * coutG + (oc - gi * coutG) = oc := by rw [← hC0]; omega
  have hInLt' : (oc - gi * coutG) * (Ho * Wo) + oy * Wo + ox < shapeProd [1, coutG, Ho, Wo] :=
    flat4D_lt coutG Ho Wo (oc - gi * coutG) oy ox hLocLt hoy hox
  have hGetG : groupOuts[gi] = evalConvTensor4D ops H W cinG coutG coutG Ho Wo kh kw sh sw pt pl
      (fun ic' y x => read4D (mkTensor4D cinG H W fun c r k => xFn (gi * cinG + c) r k) cinG H W ic' y x)
      (fun oc' ic' ky kx => w (gi * coutG + oc') ic' ky kx)
      (bias?.map fun b oc' => b (gi * coutG + oc')) act := by
    simp [groupOuts]
  have hLeft : groupOuts[gi].data ⟨(oc - (groupOuts.take gi).foldl (fun acc t => acc + t.shape.getD 1 0) 0) * (Ho * Wo) + oy * Wo + ox, hInLt⟩ =
      evalConvElem ops H W cinG coutG kh kw sh sw pt pl
        (fun ic' y x => read4D (mkTensor4D cinG H W fun c r k => xFn (gi * cinG + c) r k) cinG H W ic' y x)
        (fun oc' ic' ky kx => w (gi * coutG + oc') ic' ky kx)
        (bias?.map fun b oc' => b (gi * coutG + oc')) act (oc - gi * coutG) oy ox := by
    have hSub : groupOuts[gi].data ⟨(oc - (groupOuts.take gi).foldl (fun acc t => acc + t.shape.getD 1 0) 0) * (Ho * Wo) + oy * Wo + ox, hInLt⟩ =
        (evalConvTensor4D ops H W cinG coutG coutG Ho Wo kh kw sh sw pt pl
          (fun ic' y x => read4D (mkTensor4D cinG H W fun c r k => xFn (gi * cinG + c) r k) cinG H W ic' y x)
          (fun oc' ic' ky kx => w (gi * coutG + oc') ic' ky kx)
          (bias?.map fun b oc' => b (gi * coutG + oc')) act).data
          ⟨(oc - gi * coutG) * (Ho * Wo) + oy * Wo + ox, hInLt'⟩ := by
      generalize hEqT : groupOuts[gi] = tCur at hInLt ⊢
      have htEq : tCur = _ := hEqT ▸ hGetG
      subst htEq
      congr 1; apply Fin.ext; dsimp only; rw [hC0]
    rw [hSub]
    unfold evalConvTensor4D
    exact mkTensor4D_at coutG Ho Wo (oc - gi * coutG) oy ox _ hLocLt hoy hox hInLt'
  rw [hLeft]
  unfold evalConvTensor4D
  rw [mkTensor4D_at (groups * coutG) Ho Wo oc oy ox _ hoc hoy hox h2]
  unfold evalConvElem
  have hLocDiv : (oc - gi * coutG) / coutG = 0 := Nat.div_eq_of_lt hLocLt
  simp only [hLocDiv, hDivEq, Nat.zero_mul, Nat.zero_add, hAddOc]
  have hActBias : ∀ a1 a2 : α, a1 = a2 →
      applyConvAct ops act (match bias?.map fun b oc' => b (gi * coutG + oc') with | some b => add a1 (b (oc - gi * coutG)) | none => a1) =
      applyConvAct ops act (match bias? with | some b => add a2 (b oc) | none => a2) := by
    intro a1 a2 h; subst h; cases bias? <;> simp [hAddOc]
  apply hActBias
  apply sumFin_congr; intro ic' hic'
  apply sumFin_congr; intro ky _
  apply sumFin_congr; intro kx _
  congr 1
  by_cases hIn : 0 ≤ (oy : Int) * (sh : Int) + (ky : Int) - (pt : Int) ∧
                 (oy : Int) * (sh : Int) + (ky : Int) - (pt : Int) < (H : Int) ∧
                 0 ≤ (ox : Int) * (sw : Int) + (kx : Int) - (pl : Int) ∧
                 (ox : Int) * (sw : Int) + (kx : Int) - (pl : Int) < (W : Int)
  · simp only [hIn, and_self, ↓reduceIte]
    exact read4D_mkTensor4D cinG H W ic' _ _ _ hic' (by omega) (by omega)
  · simp only [hIn, ↓reduceIte]

-- ----------------------------------------------------------------------------
-- Named C4 DecomposeConv Corollaries: Conv1d, 5x5, 7x7, 1xK, Kx1, Stride 1 & 2
-- ----------------------------------------------------------------------------

/-- Corollary: `DecomposeConv` exactness for `Conv1d` (`kh = 1`, `H = 1`, arbitrary `kw`, stride `1` or `2`). -/
theorem decomposeConv_conv1d_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (W cin cout kw sHw pl : Nat) (hW : W > 0) (hsHw : sHw = 1 ∨ sHw = 2)
    (x : Nat → Nat → Nat → α) (w : Nat → Nat → Nat → Nat → α)
    (bias? : Option (Nat → α)) (act : ConvActivation)
    (keys : List (Int × Int)) (hNe : keys ≠ []) (hNd : keys.Nodup)
    (oc ox : Nat) (hoc : oc < cout) (hox : ox < ceilDiv W sHw)
    (hCov :
      let subH := ceilDiv 1 sHw
      let subW := ceilDiv W sHw
      let basePt := (if (subH - 1) * sHw + 3 > 1 then (subH - 1) * sHw + 3 - 1 else 0) / 2
      let basePl := (if (subW - 1) * sHw + 3 > W then (subW - 1) * sHw + 3 - W else 0) / 2
      let minDy : Int := -((0 : Nat) : Int); let maxDy : Int := ((1 : Nat) : Int) - 1 - ((0 : Nat) : Int)
      let minDx : Int := -(pl : Int); let maxDx : Int := (kw : Int) - 1 - (pl : Int)
      ∀ (ky kx : Nat), ky < 1 → kx < kw →
        ((assignConvAxisShiftTap basePt minDy maxDy ((ky : Int) - ((0 : Nat) : Int))).1,
         (assignConvAxisShiftTap basePl minDx maxDx ((kx : Int) - (pl : Int))).1) ∈ keys) :
    let subH := ceilDiv 1 sHw
    let subW := ceilDiv W sHw
    let basePt := (if (subH - 1) * sHw + 3 > 1 then (subH - 1) * sHw + 3 - 1 else 0) / 2
    let basePl := (if (subW - 1) * sHw + 3 > W then (subW - 1) * sHw + 3 - W else 0) / 2
    applyConvAct ops act
      (sumList (keys.zipIdx.map fun ((sy, sx), ti) =>
        evalConvElem ops 1 W cin cout 3 3 sHw sHw basePt basePl
          (fun c y x' => shiftChain2D 1 W (x c) zero sy sx y x')
          (bucketWeight3x3 1 kw 0 pl basePt basePl w sy sx)
          (if ti = 0 then bias? else none) .none oc 0 ox)) =
    evalConvElem ops 1 W cin cout 1 kw sHw sHw 0 pl x w bias? act oc 0 ox := by
  have h0Lt : 0 < ceilDiv 1 sHw := by rcases hsHw with rfl | rfl <;> unfold ceilDiv <;> decide
  exact decomposeConv_shiftConv_sum_exact ops 1 W cin cout 1 kw sHw 0 pl
    (by omega) hW hsHw x w bias? act keys hNe hNd oc 0 ox hoc h0Lt hox hCov

/-- Corollary: `DecomposeConv` exactness for asymmetric-stride `Conv1d` (`H = 1, sh = 1, sw = 2`,
    matching `DecomposeConv.lean` line 224 where `sHw = 2` is used on both axes):
    at `oy = 0`, `0 * 1 = 0 * 2 = 0`, so `sHw = 2` evaluates identically to `(sh = 1, sw = 2)`! -/
theorem decomposeConv_conv1d_stride1x2_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (W cin cout kw pl : Nat) (hW : W > 0)
    (x : Nat → Nat → Nat → α) (w : Nat → Nat → Nat → Nat → α)
    (bias? : Option (Nat → α)) (act : ConvActivation)
    (keys : List (Int × Int)) (hNe : keys ≠ []) (hNd : keys.Nodup)
    (oc ox : Nat) (hoc : oc < cout) (hox : ox < ceilDiv W 2)
    (hCov :
      let subH := ceilDiv 1 2
      let subW := ceilDiv W 2
      let basePt := (if (subH - 1) * 2 + 3 > 1 then (subH - 1) * 2 + 3 - 1 else 0) / 2
      let basePl := (if (subW - 1) * 2 + 3 > W then (subW - 1) * 2 + 3 - W else 0) / 2
      let minDy : Int := -((0 : Nat) : Int); let maxDy : Int := ((1 : Nat) : Int) - 1 - ((0 : Nat) : Int)
      let minDx : Int := -(pl : Int); let maxDx : Int := (kw : Int) - 1 - (pl : Int)
      ∀ (ky kx : Nat), ky < 1 → kx < kw →
        ((assignConvAxisShiftTap basePt minDy maxDy ((ky : Int) - ((0 : Nat) : Int))).1,
         (assignConvAxisShiftTap basePl minDx maxDx ((kx : Int) - (pl : Int))).1) ∈ keys) :
    let subH := ceilDiv 1 2
    let subW := ceilDiv W 2
    let basePt := (if (subH - 1) * 2 + 3 > 1 then (subH - 1) * 2 + 3 - 1 else 0) / 2
    let basePl := (if (subW - 1) * 2 + 3 > W then (subW - 1) * 2 + 3 - W else 0) / 2
    applyConvAct ops act
      (sumList (keys.zipIdx.map fun ((sy, sx), ti) =>
        evalConvElem ops 1 W cin cout 3 3 2 2 basePt basePl
          (fun c y x' => shiftChain2D 1 W (x c) zero sy sx y x')
          (bucketWeight3x3 1 kw 0 pl basePt basePl w sy sx)
          (if ti = 0 then bias? else none) .none oc 0 ox)) =
    evalConvElem ops 1 W cin cout 1 kw 1 2 0 pl x w bias? act oc 0 ox := by
  have h1 := decomposeConv_conv1d_exact ops W cin cout kw 2 pl hW (Or.inr rfl) x w bias? act keys hNe hNd oc ox hoc hox hCov
  have hEq : evalConvElem ops 1 W cin cout 1 kw 2 2 0 pl x w bias? act oc 0 ox =
      evalConvElem ops 1 W cin cout 1 kw 1 2 0 pl x w bias? act oc 0 ox := by
    unfold evalConvElem
    simp
  rw [← hEq]
  exact h1

/-- Exactness of `DecomposeConv.lean` lines 270–275 zero-weight bucket pruning:
    dropping any shift bucket `(sy, sx)` whose `3x3` bucket weight tensor is identically `zero`
    (keeping a single `(0, 0)` zero bucket when all buckets are zero) preserves the exact shift-conv sum! -/
theorem decomposeConv_zero_bucket_pruning_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W cin cout kh kw sHw pt pl : Nat)
    (x : Nat → Nat → Nat → α) (w : Nat → Nat → Nat → Nat → α)
    (bias? : Option (Nat → α)) (act : ConvActivation)
    (allKeys activeKeys : List (Int × Int))
    (hAllNe : allKeys ≠ []) (hActNe : activeKeys ≠ [])
    (hAllNd : allKeys.Nodup) (hActNd : activeKeys.Nodup)
    (hSub : ∀ k ∈ activeKeys, k ∈ allKeys)
    (oc oy ox : Nat)
    (hPrunedZero :
      let subH := ceilDiv H sHw; let subW := ceilDiv W sHw
      let basePt := (if (subH - 1) * sHw + 3 > H then (subH - 1) * sHw + 3 - H else 0) / 2
      let basePl := (if (subW - 1) * sHw + 3 > W then (subW - 1) * sHw + 3 - W else 0) / 2
      ∀ k ∈ allKeys, k ∉ activeKeys →
        ∀ ic ty tx, ic < cin → ty < 3 → tx < 3 →
          bucketWeight3x3 kh kw pt pl basePt basePl w k.1 k.2 oc ic ty tx = zero) :
    let subH := ceilDiv H sHw; let subW := ceilDiv W sHw
    let basePt := (if (subH - 1) * sHw + 3 > H then (subH - 1) * sHw + 3 - H else 0) / 2
    let basePl := (if (subW - 1) * sHw + 3 > W then (subW - 1) * sHw + 3 - W else 0) / 2
    applyConvAct ops act
      (sumList (activeKeys.zipIdx.map fun ((sy, sx), ti) =>
        evalConvElem ops H W cin cout 3 3 sHw sHw basePt basePl
          (fun c y x' => shiftChain2D H W (x c) zero sy sx y x')
          (bucketWeight3x3 kh kw pt pl basePt basePl w sy sx)
          (if ti = 0 then bias? else none) .none oc oy ox)) =
    applyConvAct ops act
      (sumList (allKeys.zipIdx.map fun ((sy, sx), ti) =>
        evalConvElem ops H W cin cout 3 3 sHw sHw basePt basePl
          (fun c y x' => shiftChain2D H W (x c) zero sy sx y x')
          (bucketWeight3x3 kh kw pt pl basePt basePl w sy sx)
          (if ti = 0 then bias? else none) .none oc oy ox)) := by
  intro subH subW basePt basePl
  let tileMac : (Int × Int) → α := fun (sy, sx) =>
    evalConvElem ops H W cin cout 3 3 sHw sHw basePt basePl
      (fun c y x' => shiftChain2D H W (x c) zero sy sx y x')
      (bucketWeight3x3 kh kw pt pl basePt basePl w sy sx) none .none oc oy ox
  have hSplit : ∀ (ks : List (Int × Int)), ks ≠ [] →
      sumList (ks.zipIdx.map fun ((sy, sx), ti) =>
        evalConvElem ops H W cin cout 3 3 sHw sHw basePt basePl
          (fun c y x' => shiftChain2D H W (x c) zero sy sx y x')
          (bucketWeight3x3 kh kw pt pl basePt basePl w sy sx)
          (if ti = 0 then bias? else none) .none oc oy ox) =
      match bias? with
      | some b => add (sumList (ks.map tileMac)) (b oc)
      | none => sumList (ks.map tileMac) := by
    intro ks hKsNe
    cases ks with
    | nil => exact absurd rfl hKsNe
    | cons k0 rest =>
      have hRest : ∀ (l : List (Int × Int)) (start : Nat), start > 0 →
          (l.zipIdx start).map (fun ((sy, sx), ti) =>
            evalConvElem ops H W cin cout 3 3 sHw sHw basePt basePl
              (fun c y x' => shiftChain2D H W (x c) zero sy sx y x')
              (bucketWeight3x3 kh kw pt pl basePt basePl w sy sx)
              (if ti = 0 then bias? else none) .none oc oy ox) = l.map tileMac := by
        intro l; induction l with
        | nil => intro _ _; rfl
        | cons x xs ih =>
          intro st hst
          have hStNe : st ≠ 0 := by omega
          simp only [List.zipIdx_cons, List.map_cons, hStNe, ↓reduceIte]
          exact congrArg (tileMac x :: ·) (ih (st + 1) (by omega))
      simp only [List.zipIdx_cons, List.map_cons, ↓reduceIte, hRest rest 1 (by omega), sumList]
      cases bias? with
      | none => rfl
      | some b =>
        have hHead : evalConvElem ops H W cin cout 3 3 sHw sHw basePt basePl
            (fun c y x' => shiftChain2D H W (x c) zero k0.1 k0.2 y x')
            (bucketWeight3x3 kh kw pt pl basePt basePl w k0.1 k0.2) (some b) .none oc oy ox =
            add (tileMac k0) (b oc) := rfl
        rw [hHead, add_assoc, add_comm (b oc), ← add_assoc]
  rw [hSplit activeKeys hActNe, hSplit allKeys hAllNe]
  -- Prove `sumList (activeKeys.map tileMac) = sumList (allKeys.map tileMac)`
  have hZeroTile : ∀ k ∈ allKeys, k ∉ activeKeys → tileMac k = zero := by
    intro k hk hNot
    unfold tileMac evalConvElem applyConvAct
    dsimp only
    rw [sumFin_congr cin (g := fun _ => zero) (fun ic hic => by
      rw [sumFin_congr 3 (g := fun _ => zero) (fun ty hty => by
        rw [sumFin_congr 3 (g := fun _ => zero) (fun tx htx => by
          rw [hPrunedZero k hk hNot ic ty tx hic hty htx, zero_mul])]
        exact sumFin_const_zero 3)]
      exact sumFin_const_zero 3)]
    exact sumFin_const_zero cin
  -- Pure list-sum permutation/filtering lemma for Nodup lists
  have hSumEq : ∀ (xs ys : List (Int × Int)), xs.Nodup → ys.Nodup →
      (∀ k ∈ xs, k ∈ ys) → (∀ k ∈ ys, k ∉ xs → tileMac k = zero) →
      sumList (xs.map tileMac) = sumList (ys.map tileMac) := by
    intro xs
    induction xs with
    | nil =>
      intro ys _ _ _ hZ
      have hEq : ys.map tileMac = ys.map (fun _ => zero) :=
        List.map_congr_left fun k hk => hZ k hk (by simp)
      rw [List.map_nil, hEq, sumList_const_zero]; rfl
    | cons a as ih =>
      intro ys hNdX hNdY hSub' hZ
      have hNdCons := List.nodup_cons.mp hNdX
      have haMem : a ∈ ys := hSub' a List.mem_cons_self
      -- Split `ys = ys1 ++ [a] ++ ys2`
      obtain ⟨ys1, ys2, rfl⟩ := List.append_of_mem haMem
      have hNdRest : (ys1 ++ ys2).Nodup := by
        rw [List.nodup_append] at hNdY ⊢
        have hNd2 := List.nodup_cons.mp hNdY.2.1
        exact ⟨hNdY.1, hNd2.2, fun x hx1 y hy2 => hNdY.2.2 x hx1 y (List.mem_cons_of_mem _ hy2)⟩
      have haNotRest : a ∉ ys1 ++ ys2 := by
        rw [List.nodup_append] at hNdY
        have hNd2 := List.nodup_cons.mp hNdY.2.1
        intro hMem
        rcases List.mem_append.mp hMem with h1 | h2
        · exact hNdY.2.2 a h1 a List.mem_cons_self rfl
        · exact hNd2.1 h2
      have hSubRest : ∀ k ∈ as, k ∈ ys1 ++ ys2 := by
        intro k hk
        have hInY := hSub' k (List.mem_cons_of_mem _ hk)
        have hNe : k ≠ a := fun heq => hNdCons.1 (heq ▸ hk)
        simp only [List.mem_append, List.mem_cons] at hInY ⊢
        rcases hInY with h1 | rfl | h2
        · exact Or.inl h1
        · exact absurd rfl hNe
        · exact Or.inr h2
      have hZRest : ∀ k ∈ ys1 ++ ys2, k ∉ as → tileMac k = zero := by
        intro k hk hNotAs
        have hNeA : k ≠ a := fun heq => haNotRest (heq ▸ hk)
        apply hZ k (by simp only [List.mem_append, List.mem_cons] at hk ⊢; rcases hk with h1 | h2; exact Or.inl h1; exact Or.inr (Or.inr h2))
        intro hMem; rcases List.mem_cons.mp hMem with rfl | hAs
        · exact hNeA rfl
        · exact hNotAs hAs
      have hRec := ih (ys1 ++ ys2) hNdCons.2 hNdRest hSubRest hZRest
      simp only [List.map_cons, List.map_append, sumList, sumList_append] at hRec ⊢
      rw [hRec, ← add_assoc, add_comm (tileMac a) (sumList (ys1.map tileMac)), add_assoc]
  have hS := hSumEq activeKeys allKeys hActNd hAllNd hSub hZeroTile
  rw [hS]

/-- Corollary: `DecomposeConv` exactness for `5x5` convolutions (stride `1` or `2`, any padding `(pt, pl)`). -/
theorem decomposeConv_5x5_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W cin cout sHw pt pl : Nat) (hH : H > 0) (hW : W > 0) (hsHw : sHw = 1 ∨ sHw = 2)
    (x : Nat → Nat → Nat → α) (w : Nat → Nat → Nat → Nat → α)
    (bias? : Option (Nat → α)) (act : ConvActivation)
    (keys : List (Int × Int)) (hNe : keys ≠ []) (hNd : keys.Nodup)
    (oc oy ox : Nat) (hoc : oc < cout) (hoy : oy < ceilDiv H sHw) (hox : ox < ceilDiv W sHw)
    (hCov :
      let subH := ceilDiv H sHw; let subW := ceilDiv W sHw
      let basePt := (if (subH - 1) * sHw + 3 > H then (subH - 1) * sHw + 3 - H else 0) / 2
      let basePl := (if (subW - 1) * sHw + 3 > W then (subW - 1) * sHw + 3 - W else 0) / 2
      let minDy : Int := -(pt : Int); let maxDy : Int := ((5 : Nat) : Int) - 1 - (pt : Int)
      let minDx : Int := -(pl : Int); let maxDx : Int := ((5 : Nat) : Int) - 1 - (pl : Int)
      ∀ (ky kx : Nat), ky < 5 → kx < 5 →
        ((assignConvAxisShiftTap basePt minDy maxDy ((ky : Int) - (pt : Int))).1,
         (assignConvAxisShiftTap basePl minDx maxDx ((kx : Int) - (pl : Int))).1) ∈ keys) :
    let subH := ceilDiv H sHw; let subW := ceilDiv W sHw
    let basePt := (if (subH - 1) * sHw + 3 > H then (subH - 1) * sHw + 3 - H else 0) / 2
    let basePl := (if (subW - 1) * sHw + 3 > W then (subW - 1) * sHw + 3 - W else 0) / 2
    applyConvAct ops act
      (sumList (keys.zipIdx.map fun ((sy, sx), ti) =>
        evalConvElem ops H W cin cout 3 3 sHw sHw basePt basePl
          (fun c y x' => shiftChain2D H W (x c) zero sy sx y x')
          (bucketWeight3x3 5 5 pt pl basePt basePl w sy sx)
          (if ti = 0 then bias? else none) .none oc oy ox)) =
    evalConvElem ops H W cin cout 5 5 sHw sHw pt pl x w bias? act oc oy ox :=
  decomposeConv_shiftConv_sum_exact ops H W cin cout 5 5 sHw pt pl hH hW hsHw x w bias? act keys hNe hNd oc oy ox hoc hoy hox hCov

/-- Corollary: `DecomposeConv` exactness for `7x7` convolutions (stride `1` or `2`, any padding `(pt, pl)`). -/
theorem decomposeConv_7x7_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W cin cout sHw pt pl : Nat) (hH : H > 0) (hW : W > 0) (hsHw : sHw = 1 ∨ sHw = 2)
    (x : Nat → Nat → Nat → α) (w : Nat → Nat → Nat → Nat → α)
    (bias? : Option (Nat → α)) (act : ConvActivation)
    (keys : List (Int × Int)) (hNe : keys ≠ []) (hNd : keys.Nodup)
    (oc oy ox : Nat) (hoc : oc < cout) (hoy : oy < ceilDiv H sHw) (hox : ox < ceilDiv W sHw)
    (hCov :
      let subH := ceilDiv H sHw; let subW := ceilDiv W sHw
      let basePt := (if (subH - 1) * sHw + 3 > H then (subH - 1) * sHw + 3 - H else 0) / 2
      let basePl := (if (subW - 1) * sHw + 3 > W then (subW - 1) * sHw + 3 - W else 0) / 2
      let minDy : Int := -(pt : Int); let maxDy : Int := ((7 : Nat) : Int) - 1 - (pt : Int)
      let minDx : Int := -(pl : Int); let maxDx : Int := ((7 : Nat) : Int) - 1 - (pl : Int)
      ∀ (ky kx : Nat), ky < 7 → kx < 7 →
        ((assignConvAxisShiftTap basePt minDy maxDy ((ky : Int) - (pt : Int))).1,
         (assignConvAxisShiftTap basePl minDx maxDx ((kx : Int) - (pl : Int))).1) ∈ keys) :
    let subH := ceilDiv H sHw; let subW := ceilDiv W sHw
    let basePt := (if (subH - 1) * sHw + 3 > H then (subH - 1) * sHw + 3 - H else 0) / 2
    let basePl := (if (subW - 1) * sHw + 3 > W then (subW - 1) * sHw + 3 - W else 0) / 2
    applyConvAct ops act
      (sumList (keys.zipIdx.map fun ((sy, sx), ti) =>
        evalConvElem ops H W cin cout 3 3 sHw sHw basePt basePl
          (fun c y x' => shiftChain2D H W (x c) zero sy sx y x')
          (bucketWeight3x3 7 7 pt pl basePt basePl w sy sx)
          (if ti = 0 then bias? else none) .none oc oy ox)) =
    evalConvElem ops H W cin cout 7 7 sHw sHw pt pl x w bias? act oc oy ox :=
  decomposeConv_shiftConv_sum_exact ops H W cin cout 7 7 sHw pt pl hH hW hsHw x w bias? act keys hNe hNd oc oy ox hoc hoy hox hCov

/-- Corollary: `DecomposeConv` exactness for asymmetric `1xK` and `Kx1` separable convolutions! -/
theorem decomposeConv_1xK_and_Kx1_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W cin cout K sHw pt pl : Nat) (hH : H > 0) (hW : W > 0) (hsHw : sHw = 1 ∨ sHw = 2)
    (x : Nat → Nat → Nat → α) (w1K wK1 : Nat → Nat → Nat → Nat → α)
    (bias? : Option (Nat → α)) (act : ConvActivation)
    (keys1K keysK1 : List (Int × Int))
    (hNe1K : keys1K ≠ []) (hNd1K : keys1K.Nodup)
    (hNeK1 : keysK1 ≠ []) (hNdK1 : keysK1.Nodup)
    (oc oy ox : Nat) (hoc : oc < cout) (hoy : oy < ceilDiv H sHw) (hox : ox < ceilDiv W sHw)
    (hCov1K :
      let subH := ceilDiv H sHw; let subW := ceilDiv W sHw
      let basePt := (if (subH - 1) * sHw + 3 > H then (subH - 1) * sHw + 3 - H else 0) / 2
      let basePl := (if (subW - 1) * sHw + 3 > W then (subW - 1) * sHw + 3 - W else 0) / 2
      let minDy : Int := -(pt : Int); let maxDy : Int := ((1 : Nat) : Int) - 1 - (pt : Int)
      let minDx : Int := -(pl : Int); let maxDx : Int := (K : Int) - 1 - (pl : Int)
      ∀ (ky kx : Nat), ky < 1 → kx < K →
        ((assignConvAxisShiftTap basePt minDy maxDy ((ky : Int) - (pt : Int))).1,
         (assignConvAxisShiftTap basePl minDx maxDx ((kx : Int) - (pl : Int))).1) ∈ keys1K)
    (hCovK1 :
      let subH := ceilDiv H sHw; let subW := ceilDiv W sHw
      let basePt := (if (subH - 1) * sHw + 3 > H then (subH - 1) * sHw + 3 - H else 0) / 2
      let basePl := (if (subW - 1) * sHw + 3 > W then (subW - 1) * sHw + 3 - W else 0) / 2
      let minDy : Int := -(pt : Int); let maxDy : Int := (K : Int) - 1 - (pt : Int)
      let minDx : Int := -(pl : Int); let maxDx : Int := ((1 : Nat) : Int) - 1 - (pl : Int)
      ∀ (ky kx : Nat), ky < K → kx < 1 →
        ((assignConvAxisShiftTap basePt minDy maxDy ((ky : Int) - (pt : Int))).1,
         (assignConvAxisShiftTap basePl minDx maxDx ((kx : Int) - (pl : Int))).1) ∈ keysK1) :
    let subH := ceilDiv H sHw; let subW := ceilDiv W sHw
    let basePt := (if (subH - 1) * sHw + 3 > H then (subH - 1) * sHw + 3 - H else 0) / 2
    let basePl := (if (subW - 1) * sHw + 3 > W then (subW - 1) * sHw + 3 - W else 0) / 2
    (applyConvAct ops act
      (sumList (keys1K.zipIdx.map fun ((sy, sx), ti) =>
        evalConvElem ops H W cin cout 3 3 sHw sHw basePt basePl
          (fun c y x' => shiftChain2D H W (x c) zero sy sx y x')
          (bucketWeight3x3 1 K pt pl basePt basePl w1K sy sx)
          (if ti = 0 then bias? else none) .none oc oy ox)) =
     evalConvElem ops H W cin cout 1 K sHw sHw pt pl x w1K bias? act oc oy ox) ∧
    (applyConvAct ops act
      (sumList (keysK1.zipIdx.map fun ((sy, sx), ti) =>
        evalConvElem ops H W cin cout 3 3 sHw sHw basePt basePl
          (fun c y x' => shiftChain2D H W (x c) zero sy sx y x')
          (bucketWeight3x3 K 1 pt pl basePt basePl wK1 sy sx)
          (if ti = 0 then bias? else none) .none oc oy ox)) =
     evalConvElem ops H W cin cout K 1 sHw sHw pt pl x wK1 bias? act oc oy ox) :=
  ⟨decomposeConv_shiftConv_sum_exact ops H W cin cout 1 K sHw pt pl hH hW hsHw x w1K bias? act keys1K hNe1K hNd1K oc oy ox hoc hoy hox hCov1K,
   decomposeConv_shiftConv_sum_exact ops H W cin cout K 1 sHw pt pl hH hW hsHw x wK1 bias? act keysK1 hNeK1 hNdK1 oc oy ox hoc hoy hox hCovK1⟩

end Vane.Proofs.C5SemanticPasses
