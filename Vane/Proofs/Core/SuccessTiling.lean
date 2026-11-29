import Vane.Proofs.Core.VerifyHelpers
import Vane.Proofs.Core.VerifyEval
import Vane.Proofs.Core.PeLower

/-!
# `choosePeTiling` succeeds

For a one-source task whose dimensions are in range and for which some strip exponent
`k ∈ 5..9` fits the 2 MiB L2 at tile height 1, `choosePeTiling` returns a tiling, and that
tiling passes `validatePeTiling`.

* `maxPeTileHeightForK_spec`: the tile-height search (full height, else a binary search) returns
  a height in `1..H` that fits whenever height 1 fits. The search needs no monotonicity: its
  invariant is that the best height so far fits, and that while none was found the lower bound
  is still 1.
* `peFit_of_supported`: conjunct (B) of `Vane.Spec.PeCoreSupported` gives such a `k`: `k = 5`,
  or `k = 6` where H16 stages `k = 5`.
* `choosePeTiling_ok`: the candidate loop keeps only validated candidates and finds one at that
  `k`.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Tiling
open Vane.Program
open Vane.Pe
open Vane.Proofs.HwxRoundTrip

open Lean in
/-- `pePriv(c)` is the private constant `Vane.Pe.c` of `Vane/Pe.lean`. -/
macro "pePriv(" x:ident ")" : term =>
  pure (mkIdent ((Name.num `_private.Vane.Pe 0) ++ `Vane.Pe ++ x.getId.eraseMacroScopes))

notation "maxPeTileHeightForK" => pePriv(maxPeTileHeightForK)

theorem maxPeTileHeightForK_def :
    type_of% @pePriv(maxPeTileHeightForK.eq_1) := @pePriv(maxPeTileHeightForK.eq_1)

/-! ## The tile-height search -/

/-- Body of a binary search for a value satisfying `fit`: the state is `(lo, hi, best)`. -/
def bsearchStep (fit : Nat → Prop) [DecidablePred fit] :
    Unit → Nat × Nat × Nat → Id (ForInStep (Nat × Nat × Nat)) := fun _ s =>
  if s.1 ≤ s.2.1 then
    if fit ((s.1 + s.2.1) / 2) then pure (ForInStep.yield ((s.1 + s.2.1) / 2 + 1, s.2.1, (s.1 + s.2.1) / 2))
    else if ((s.1 + s.2.1) / 2 == 0) = true then pure (ForInStep.done (s.1, s.2.1, s.2.2))
    else pure (ForInStep.yield (s.1, (s.1 + s.2.1) / 2 - 1, s.2.2))
  else pure (ForInStep.done (s.1, s.2.1, s.2.2))

/-- If `fit 1` holds, the search over `[lo, hi] ⊆ [1, H]` ends with a `best` in `1..H` that
    fits, provided the best so far fits and, while there is none, `lo = 1 ≤ hi`. -/
theorem bsearch_spec (fit : Nat → Prop) [DecidablePred fit] (H : Nat) (hfit1 : fit 1) :
    ∀ (n lo hi best : Nat), hi + 1 - lo = n → 1 ≤ lo → hi ≤ H → (best = 0 → lo = 1 ∧ 1 ≤ hi) →
      (best ≠ 0 → fit best ∧ best ≤ H) →
      let r := (forIn (m := Id) Lean.Loop.mk (lo, hi, best) (bsearchStep fit)).2.2
      1 ≤ r ∧ r ≤ H ∧ fit r := by
  intro n
  refine Nat.strongRecOn n (fun n ih => ?_)
  intro lo hi best hn hlo hhi h0 h1
  rw [loop_forIn_eq, Lean.Loop.forIn_eq_of_monadTail]
  by_cases hle : lo ≤ hi
  · by_cases hf : fit ((lo + hi) / 2)
    · simp only [bsearchStep, hle, hf, ↓reduceIte, pure, bind]
      exact ih _ (by omega) _ _ _ rfl (by omega) hhi (fun h => by omega) (fun _ => ⟨hf, by omega⟩)
    · have hmid : (lo + hi) / 2 ≠ 1 := fun h => hf (h ▸ hfit1)
      simp only [bsearchStep, hle, hf, ↓reduceIte, show ((lo + hi) / 2 == 0) = false by simp; omega,
        Bool.false_eq_true, pure, bind]
      exact ih _ (by omega) _ _ _ rfl hlo (by omega) (fun h => by have := h0 h; omega) h1
  · simp only [bsearchStep, hle, ↓reduceIte, pure, bind]
    have hb : best ≠ 0 := fun h => by have := h0 h; omega
    exact ⟨by omega, (h1 hb).2, (h1 hb).1⟩

/-- A tile height fits strip exponent `k` when the L2 footprint is within 2 MiB. -/
abbrev peFits (target : Target) (d : TensorDims) (k th : Nat) : Prop :=
  (computePeL2Layout target d d none { k := k, tileHeight := th }).l2UseBytes ≤ l2CapacityBytes

/-- The tile-height search returns a height in `1..H` that fits whenever height 1 fits. -/
theorem maxPeTileHeightForK_spec (target : Target) (d : TensorDims) (k : Nat) (hh : 1 ≤ d.h)
    (hfit1 : peFits target d k 1) :
    1 ≤ maxPeTileHeightForK target d d none k ∧ maxPeTileHeightForK target d d none k ≤ d.h ∧
      peFits target d k (maxPeTileHeightForK target d d none k) := by
  have hEq : maxPeTileHeightForK target d d none k =
      if peFits target d k d.h then d.h else if d.h ≤ 1 then 0
      else (forIn (m := Id) Lean.Loop.mk (1, d.h - 1, 0) (bsearchStep (peFits target d k))).2.2 := by
    rw [maxPeTileHeightForK_def]; rfl
  rw [hEq]
  split
  next hfull => exact ⟨hh, Nat.le_refl _, hfull⟩
  next hfull =>
    split
    next h1 => exact absurd ((show d.h = 1 by omega) ▸ hfit1) hfull
    next =>
      obtain ⟨r1, r2, r3⟩ := bsearch_spec (peFits target d k) (d.h - 1) hfit1 _ 1 (d.h - 1) 0 rfl (Nat.le_refl 1)
        (Nat.le_refl _) (fun _ => ⟨rfl, by omega⟩) (fun h => absurd rfl h)
      exact ⟨r1, by omega, r3⟩

/-! ## A strip exponent that fits -/

/-- The L2 footprint of a one-source task at tile height 1. -/
theorem peL2Use_th1 (target : Target) (d : TensorDims) (k : Nat) :
    (computePeL2Layout target d d none { k := k, tileHeight := 1 }).l2UseBytes =
      alignUp (d.c * (2 * min (alignUp d.w 8) (max (peStripWidth k) 32))) dmaLineBytes +
        (if peIsDirect target d.w k = true then
          peDirectResBytes d.c (2 * min (alignUp d.w 8) (max (peStripWidth k) 32)) 1
        else d.c * (2 * min (alignUp d.w 8) (max (peStripWidth k) 32))) := by
  rw [computePeL2Layout_oneSrc]
  simp only [ite_self, Nat.one_mul]

/-- The direct-mode result reservation is the 2048-byte floor when a channel row is at most 128
    bytes and the tile is one row high. -/
theorem peDirectResBytes_th1 (c row : Nat) (hrow : row ≤ 128) : peDirectResBytes c row 1 = 2048 := by
  unfold peDirectResBytes
  rw [Nat.max_eq_left (by omega)]
  rfl

/-- `k = 6` is always direct. -/
theorem peIsDirect_k6 (target : Target) (w : Nat) : peIsDirect target w 6 = true := by
  unfold peIsDirect peStripWidth
  cases target.profile.peForbidK5LastStrip24 <;> simp

/-- `k = 5` is direct unless the target stages it for a last strip of 24 pixels. -/
theorem peIsDirect_k5 (target : Target) (w : Nat)
    (h : ¬ (target.profile.peForbidK5LastStrip24 = true ∧ alignUp w 8 > 32 ∧ alignUp w 8 % 32 = 24)) :
    peIsDirect target w 5 = true := by
  unfold peIsDirect peStripWidth
  cases hf : target.profile.peForbidK5LastStrip24
  · simp
  · simp only [hf, true_and] at h
    simp
    split <;> omega

/-- Conjunct (B) of `PeCoreSupported` yields a strip exponent in `5..9` whose footprint at tile
    height 1 fits the L2: `k = 5`, or `k = 6` where `k = 5` is staged and too large. -/
theorem peFit_of_supported (target : Target) (d : TensorDims)
    (hB : if target.profile.peForbidK5LastStrip24 = true ∧ alignUp d.w 8 > 32 ∧ alignUp d.w 8 % 32 = 24 then
        128 * d.c ≤ 0x200000 ∨ alignUp (d.c * (2 * min (alignUp d.w 8) 64)) 64 + 2048 ≤ 0x200000
      else alignUp (d.c * (2 * min (alignUp d.w 8) 32)) 64 + 2048 ≤ 0x200000) :
    ∃ k, 5 ≤ k ∧ k ≤ 9 ∧ peFits target d k 1 := by
  have h5 : max (peStripWidth 5) 32 = 32 := rfl
  have h6 : max (peStripWidth 6) 32 = 64 := rfl
  split at hB
  next hStaged =>
    rcases hB with h128 | hk6
    · refine ⟨5, by omega, by omega, ?_⟩
      have hrow : 2 * min (alignUp d.w 8) 32 = 64 := by omega
      have hal : alignUp (d.c * 64) dmaLineBytes = d.c * 64 :=
        alignUp_id_of_dvd _ _ (Nat.mul_mod_left _ _)
      unfold peFits l2CapacityBytes
      rw [peL2Use_th1, h5, hrow, hal]
      split
      · rw [peDirectResBytes_th1 _ _ (by omega)]; omega
      · omega
    · refine ⟨6, by omega, by omega, ?_⟩
      unfold peFits l2CapacityBytes
      rw [peL2Use_th1, h6, peIsDirect_k6]
      simp only [↓reduceIte]
      rw [peDirectResBytes_th1 _ _ (by omega)]
      exact hk6
  next hDirect =>
    refine ⟨5, by omega, by omega, ?_⟩
    unfold peFits l2CapacityBytes
    rw [peL2Use_th1, h5, peIsDirect_k5 target d.w hDirect]
    simp only [↓reduceIte]
    rw [peDirectResBytes_th1 _ _ (by omega)]
    exact hB

/-! ## The candidate loop -/

/-- A bind whose head succeeds with a result satisfying `Q` succeeds when the continuation does
    on every such result. -/
theorem ex_bind_of {α β : Type} {m : Except String α} {K : α → Except String β} {P : β → Prop} (Q : α → Prop)
    (hm : ∃ r, m = .ok r ∧ Q r) (hK : ∀ r, Q r → ∃ t, K r = .ok t ∧ P t) : ∃ t, (m >>= K) = .ok t ∧ P t := by
  obtain ⟨r, rfl, hq⟩ := hm
  exact hK r hq

/-- A property of both branches holds of a Boolean `if`. -/
theorem ite_bool_cases {α : Type} (c : Bool) (a b : α) (P : α → Prop) (ha : P a) (hb : P b) :
    P (if c = true then a else b) := by
  cases c
  · exact hb
  · exact ha

/-- Invariant of the candidate loop: the best candidate so far, if any, is a validated tiling,
    and there is one unless the step of the fitting exponent `k0` is still ahead. -/
def ChooseInv (target : Target) (d : TensorDims) (k0 : Nat) (rest : List Nat)
    (b : Option (PeTiling × Bool × Nat × Nat × Nat)) : Prop :=
  (∀ w, b = some w → validatePeTiling target d d none w.1 = .ok ()) ∧ (b.isSome = true ∨ 9 - k0 ∈ rest)

/-- **`choosePeTiling` succeeds** on a one-source task whose dimensions are in range and for which
    some `k ∈ 5..9` fits the L2 at tile height 1; its result is a legal tiling. -/
theorem choosePeTiling_ok (target : Target) (d : TensorDims)
    (hd : 1 ≤ d.c ∧ d.c ≤ 65535 ∧ 1 ≤ d.h ∧ d.h ≤ 65535 ∧ 1 ≤ d.w ∧ d.w ≤ 65535)
    (hFit : ∃ k, 5 ≤ k ∧ k ≤ 9 ∧ peFits target d k 1) :
    ∃ t, choosePeTiling target d d none = .ok t ∧ validatePeTiling target d d none t = .ok () := by
  obtain ⟨k0, hk5, hk9, hfit⟩ := hFit
  have hDims := fun lbl => (validateTensorDims_ok_iff d lbl).mpr hd
  have hCand : ∀ step, step = 9 - k0 → 1 ≤ maxPeTileHeightForK target d d none (9 - step) ∧
      validatePeTiling target d d none
        { k := 9 - step, tileHeight := maxPeTileHeightForK target d d none (9 - step) } = .ok () := by
    rintro step rfl
    have hk : 9 - (9 - k0) = k0 := by omega
    rw [hk]
    obtain ⟨h1, h2, h3⟩ := maxPeTileHeightForK_spec target d k0 hd.2.2.1 hfit
    exact ⟨h1, (validatePeTiling_oneSrc_ok_iff target d _).mpr ⟨hd, by show 4 ≤ k0; omega, hk9, h1, h2, h3⟩⟩
  unfold choosePeTiling
  simp (decide := true) only [↓exceptBindHead, ↓reduceIte, hDims, tensorDims_bne_self, Bool.false_eq_true,
    Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, peMaxK]
  refine ex_bind_of
    (fun b => (∀ w, b = some w → validatePeTiling target d d none w.1 = .ok ()) ∧ b.isSome = true)
    ?_ ?_
  · refine Exists.imp (fun r hr => ⟨hr.1, hr.2.1, hr.2.2.resolve_right (by simp)⟩)
      (except_forIn_list_ok _ (ChooseInv target d k0) ?_ _ none ⟨fun _ h => (by cases h), Or.inr (by simp; omega)⟩)
    intro step rest b ⟨hval, hsome⟩
    have hRest : step ≠ 9 - k0 → (b.isSome = true ∨ 9 - k0 ∈ rest) := fun hne =>
      hsome.imp_right fun hm => (List.mem_cons.1 hm).resolve_left (Ne.symm hne)
    by_cases hth : maxPeTileHeightForK target d d none (9 - step) ≥ 1
    · simp only [hth, ↓reduceIte]
      cases hv : validatePeTiling target d d none
        { k := 9 - step, tileHeight := maxPeTileHeightForK target d d none (9 - step) } with
      | error e =>
        exact ⟨b, rfl, hval, hRest fun he => by rw [(hCand step he).2] at hv; cases hv⟩
      | ok u =>
        dsimp only
        cases b with
        | none => exact ⟨_, rfl, fun w hw => (by cases hw; exact hv), Or.inl rfl⟩
        | some w0 =>
          exact ite_bool_cases _ _ _ (fun x => ∃ b', x = Except.ok (ForInStep.yield b') ∧ ChooseInv target d k0 rest b')
            ⟨_, rfl, fun w hw => (by cases hw; exact hv), Or.inl rfl⟩ ⟨_, rfl, hval, Or.inl rfl⟩
    · simp only [hth, ↓reduceIte]
      exact ⟨b, rfl, hval, hRest fun he => absurd (hCand step he).1 hth⟩
  · rintro r ⟨hv, hs⟩
    obtain ⟨⟨w, x⟩, rfl⟩ := Option.isSome_iff_exists.1 hs
    have hw := hv _ rfl
    exact ⟨w, by simp only [hw, hwx_ok_bind]; rfl, hw⟩
end Vane.Proofs.Core
