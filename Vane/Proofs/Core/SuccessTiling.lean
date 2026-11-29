import Vane.Proofs.Core.VerifyHelpers
import Vane.Proofs.Core.VerifyEval
import Vane.Proofs.Core.PeLower

/-!
# `choosePeTiling` succeeds

For a task whose shapes are in range and fit each other (one source, or two broadcast sources)
and for which some strip exponent `k ∈ 5..peMaxK` has a tile height that fits the 2 MiB L2,
`choosePeTiling` returns a tiling, and that tiling passes `validatePeTiling`.

* `maxPeTileHeightForK_spec`: the tile-height search (full height, else a binary search) returns
  a height in `1..H` that fits whenever the full height fits, or the output has more than one
  row and height 1 fits (`PeKFits`). The search needs no monotonicity: its invariant is that the
  best height so far fits, and that while none was found the lower bound is still 1.
* `peFit_of_oneSrc`: conjunct (B) of `Vane.Spec.PeOneSrcSupported` gives such a `k`: `k = 5`, or
  `k = 6` where H16 stages `k = 5`.
* `peFit_of_twoSrc`: conjunct (B) of `Vane.Spec.PeTwoSrcSupported` is `PeKFits` at some
  `k ∈ 5..8` (`peL2Use_twoSrc`: the footprint is `Vane.Spec.peTwoSrcL2`).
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
abbrev peFits (target : Target) (o s1 : TensorDims) (s2? : Option TensorDims) (k th : Nat) : Prop :=
  (computePeL2Layout target o s1 s2? { k := k, tileHeight := th }).l2UseBytes ≤ l2CapacityBytes

/-- Strip exponent `k` has a tile height the search finds: the full height fits, or the output
    has more than one row and height 1 fits. (At full height no source is staged whole, so the
    two footprints are not comparable; `Vane.Spec.peTwoSrcFits` is this condition.) -/
def PeKFits (target : Target) (o s1 : TensorDims) (s2? : Option TensorDims) (k : Nat) : Prop :=
  peFits target o s1 s2? k o.h ∨ (1 < o.h ∧ peFits target o s1 s2? k 1)

/-- The tile-height search returns a height in `1..H` that fits whenever `PeKFits` holds. -/
theorem maxPeTileHeightForK_spec (target : Target) (o s1 : TensorDims) (s2? : Option TensorDims) (k : Nat)
    (hh : 1 ≤ o.h) (hfit : PeKFits target o s1 s2? k) :
    1 ≤ maxPeTileHeightForK target o s1 s2? k ∧ maxPeTileHeightForK target o s1 s2? k ≤ o.h ∧
      peFits target o s1 s2? k (maxPeTileHeightForK target o s1 s2? k) := by
  have hEq : maxPeTileHeightForK target o s1 s2? k =
      if peFits target o s1 s2? k o.h then o.h else if o.h ≤ 1 then 0
      else (forIn (m := Id) Lean.Loop.mk (1, o.h - 1, 0) (bsearchStep (peFits target o s1 s2? k))).2.2 := by
    rw [maxPeTileHeightForK_def]; rfl
  rw [hEq]
  split
  next hfull => exact ⟨hh, Nat.le_refl _, hfull⟩
  next hfull =>
    obtain ⟨h1, hfit1⟩ := hfit.resolve_left hfull
    simp only [show ¬ o.h ≤ 1 by omega, ↓reduceIte]
    obtain ⟨r1, r2, r3⟩ := bsearch_spec (peFits target o s1 s2? k) (o.h - 1) hfit1 _ 1 (o.h - 1) 0 rfl (Nat.le_refl 1)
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

/-- Height 1 fitting is enough when the output has at least one row. -/
theorem peKFits_of_th1 {target : Target} {o s1 : TensorDims} {s2? : Option TensorDims} {k : Nat} (hh : 1 ≤ o.h)
    (h : peFits target o s1 s2? k 1) : PeKFits target o s1 s2? k := by
  rcases Nat.eq_or_lt_of_le hh with h1 | h1
  · exact Or.inl (h1 ▸ h)
  · exact Or.inr ⟨h1, h⟩

/-- Conjunct (B) of `PeOneSrcSupported` yields a strip exponent in `5..9` that fits: `k = 5`, or
    `k = 6` where `k = 5` is staged and too large. -/
theorem peFit_of_oneSrc (target : Target) (d : TensorDims) (hh : 1 ≤ d.h)
    (hB : if target.profile.peForbidK5LastStrip24 = true ∧ alignUp d.w 8 > 32 ∧ alignUp d.w 8 % 32 = 24 then
        128 * d.c ≤ 0x200000 ∨ alignUp (d.c * (2 * min (alignUp d.w 8) 64)) 64 + 2048 ≤ 0x200000
      else alignUp (d.c * (2 * min (alignUp d.w 8) 32)) 64 + 2048 ≤ 0x200000) :
    ∃ k, 5 ≤ k ∧ k ≤ peMaxK false ∧ PeKFits target d d none k := by
  have h5 : max (peStripWidth 5) 32 = 32 := rfl
  have h6 : max (peStripWidth 6) 32 = 64 := rfl
  split at hB
  next hStaged =>
    rcases hB with h128 | hk6
    · refine ⟨5, by omega, by decide, peKFits_of_th1 hh ?_⟩
      have hrow : 2 * min (alignUp d.w 8) 32 = 64 := by omega
      have hal : alignUp (d.c * 64) dmaLineBytes = d.c * 64 :=
        alignUp_id_of_dvd _ _ (Nat.mul_mod_left _ _)
      unfold peFits l2CapacityBytes
      rw [peL2Use_th1, h5, hrow, hal]
      split
      · rw [peDirectResBytes_th1 _ _ (by omega)]; omega
      · omega
    · refine ⟨6, by omega, by decide, peKFits_of_th1 hh ?_⟩
      unfold peFits l2CapacityBytes
      rw [peL2Use_th1, h6, peIsDirect_k6]
      simp only [↓reduceIte]
      rw [peDirectResBytes_th1 _ _ (by omega)]
      exact hk6
  next hDirect =>
    refine ⟨5, by omega, by decide, peKFits_of_th1 hh ?_⟩
    unfold peFits l2CapacityBytes
    rw [peL2Use_th1, h5, peIsDirect_k5 target d.w hDirect]
    simp only [↓reduceIte]
    rw [peDirectResBytes_th1 _ _ (by omega)]
    exact hB

/-- The L2 bytes of a two-source hardware source are `Vane.Spec.peSrcL2`. -/
theorem peL2Size_eq_peSrcL2 (o s : TensorDims) (k th : Nat) (hk : max (peStripWidth k) 32 = 2 ^ k) :
    peL2Size s th (peL2Row k s (peL2Whole o s th)) = Vane.Spec.peSrcL2 o s k th := by
  simp [peL2Size, peL2Row, peL2Whole, Vane.Spec.peSrcL2, hk, and_assoc]

/-- For `k ∈ 5..8` the L2 footprint of a two-source task is `Vane.Spec.peTwoSrcL2`. -/
theorem peL2Use_twoSrc (target : Target) (o s1 s2 : TensorDims) (k th : Nat) (hk5 : 5 ≤ k) (hk8 : k ≤ 8) :
    (computePeL2Layout target o s1 (some s2) { k := k, tileHeight := th }).l2UseBytes =
      Vane.Spec.peTwoSrcL2 target o s1 s2 k th := by
  have hk : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  have hmax : max (peStripWidth k) 32 = 2 ^ k := by rcases hk with rfl | rfl | rfl | rfl <;> rfl
  have hDir : peIsDirect target o.w k = !decide (k = 5 ∧ target.profile.peForbidK5LastStrip24 = true ∧
      alignUp o.w 8 > 32 ∧ alignUp o.w 8 % 32 = 24) := by
    unfold peIsDirect peStripWidth
    rcases hk with rfl | rfl | rfl | rfl <;> cases target.profile.peForbidK5LastStrip24 <;> simp
    generalize alignUp o.w 8 = r
    by_cases h32 : 32 < r
    · have hLast : (if r = 0 then 0 else r - 32 * ((r - 1) / 32)) = 24 ↔ r % 32 = 24 := by
        simp only [show r ≠ 0 by omega, ↓reduceIte]
        omega
      simpa [h32] using Bool.eq_iff_iff.mpr (by simpa using hLast)
    · simp [h32]
  rw [computePeL2Layout_twoSrc]
  simp only [peL2Size_eq_peSrcL2 _ _ _ _ hmax, hDir, Vane.Spec.peTwoSrcL2, peDirectResBytes, dmaLineBytes]
  simp only [peL2Row, hmax, Bool.false_eq_true, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not, ite_not]

/-- Conjunct (B) of `PeTwoSrcSupported`: `Vane.Spec.peTwoSrcFits` at some `k ∈ 5..8` is
    `PeKFits` at that `k`. -/
theorem peFit_of_twoSrc (target : Target) (o s1 s2 : TensorDims)
    (hB : Vane.Spec.peTwoSrcFits target o s1 s2 5 ∨ Vane.Spec.peTwoSrcFits target o s1 s2 6 ∨
      Vane.Spec.peTwoSrcFits target o s1 s2 7 ∨ Vane.Spec.peTwoSrcFits target o s1 s2 8) :
    ∃ k, 5 ≤ k ∧ k ≤ peMaxK true ∧ PeKFits target o s1 (some s2) k := by
  have key : ∀ k, 5 ≤ k → k ≤ 8 → Vane.Spec.peTwoSrcFits target o s1 s2 k → PeKFits target o s1 (some s2) k := by
    intro k h5 h8 h
    unfold PeKFits peFits
    rw [peL2Use_twoSrc _ _ _ _ _ _ h5 h8, peL2Use_twoSrc _ _ _ _ _ _ h5 h8]
    exact h
  rcases hB with h | h | h | h
  · exact ⟨5, by omega, by decide, key 5 (by omega) (by omega) h⟩
  · exact ⟨6, by omega, by decide, key 6 (by omega) (by omega) h⟩
  · exact ⟨7, by omega, by decide, key 7 (by omega) (by omega) h⟩
  · exact ⟨8, by omega, by decide, key 8 (by omega) (by omega) h⟩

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

/-- Invariant of the candidate loop, for a validator `V`: the best candidate so far, if any,
    passes `V`, and there is one unless the step `s0` of the fitting exponent is still ahead. -/
def ChooseInv (V : PeTiling → Except String Unit) (s0 : Nat) (rest : List Nat)
    (b : Option (PeTiling × Bool × Nat × Nat × Nat)) : Prop :=
  (∀ w, b = some w → V w.1 = .ok ()) ∧ (b.isSome = true ∨ s0 ∈ rest)

/-- **`choosePeTiling` succeeds** on a task whose shapes are in range and fit each other and for
    which some `k ∈ 5..peMaxK` has a tile height that fits the L2; its result is a legal tiling.
    One-source and two-source tasks differ only in `peMaxK` and in the shape check: the candidate
    loop is walked once, for the validator `V` and the tile-height search `H` of the task. -/
theorem choosePeTiling_ok (target : Target) (o s1 : TensorDims) (s2? : Option TensorDims)
    (ho : Vane.Spec.DimsInRange o) (hs1 : Vane.Spec.DimsInRange s1) (hsh : PeShapesOk o s1 s2?)
    (hFit : ∃ k, 5 ≤ k ∧ k ≤ peMaxK s2?.isSome ∧ PeKFits target o s1 s2? k) :
    ∃ t, choosePeTiling target o s1 s2? = .ok t ∧ validatePeTiling target o s1 s2? t = .ok () := by
  obtain ⟨k0, hk5, hkM, hfit⟩ := hFit
  have hDo := fun lbl => (validateTensorDims_ok_iff o lbl).mpr ho
  have hDs := fun lbl => (validateTensorDims_ok_iff s1 lbl).mpr hs1
  obtain ⟨M, hM⟩ : ∃ M, M = peMaxK s2?.isSome := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V, V = validatePeTiling target o s1 s2? := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = maxPeTileHeightForK target o s1 s2? := ⟨_, rfl⟩
  have hCand : ∀ step, step = M - k0 → 1 ≤ H (M - step) ∧ V { k := M - step, tileHeight := H (M - step) } = .ok () := by
    rintro step rfl
    have hk : peMaxK s2?.isSome - (peMaxK s2?.isSome - k0) = k0 := by omega
    rw [hM, hV, hH, hk]
    obtain ⟨h1, h2, h3⟩ := maxPeTileHeightForK_spec target o s1 s2? k0 ho.2.2.1 hfit
    exact ⟨h1, (validatePeTiling_ok_iff target o s1 s2? _).mpr ⟨ho, hs1, hsh, by show 4 ≤ k0; omega, hkM, h1, h2, h3⟩⟩
  have hNone : s2? = none → (s1 != o) = false := by
    rintro rfl
    obtain rfl : s1 = o := hsh
    exact tensorDims_bne_self _
  have hSome : ∀ s2, s2? = some s2 → broadcastDims s1 s2 = .ok o := by
    rintro s2 rfl
    exact (broadcastDims_ok_iff s1 s2 o).mpr ⟨hs1, hsh.1, hsh.2.1, hsh.2.2⟩
  rw [← hM] at hkM
  rw [← hV]
  clear hfit hsh
  unfold choosePeTiling
  rcases s2? with _ | s2 <;>
    simp only [Option.isSome_none, Option.isSome_some] at hM <;>
    simp only [↓exceptBindHead, ↓reduceIte, hDo, hDs, hNone, hSome, tensorDims_bne_self, Bool.false_eq_true,
      Option.isSome_none, Option.isSome_some, ← hM, ← hV, ← hH, Std.Legacy.Range.forIn_eq_forIn_range',
      Std.Legacy.Range.size]
  all_goals
    refine ex_bind_of (fun b => (∀ w, b = some w → V w.1 = .ok ()) ∧ b.isSome = true) ?_ ?_
    · refine Exists.imp (fun r hr => ⟨hr.1, hr.2.1, hr.2.2.resolve_right (by simp)⟩)
        (except_forIn_list_ok _ (ChooseInv V (M - k0)) ?_ _ none ⟨fun _ h => (by cases h), Or.inr (by simp; omega)⟩)
      intro step rest b ⟨hval, hsome⟩
      have hRest : step ≠ M - k0 → (b.isSome = true ∨ M - k0 ∈ rest) := fun hne =>
        hsome.imp_right fun hm => (List.mem_cons.1 hm).resolve_left (Ne.symm hne)
      by_cases hth : H (M - step) ≥ 1
      · simp only [hth, ↓reduceIte]
        cases hv : V { k := M - step, tileHeight := H (M - step) } with
        | error e =>
          exact ⟨b, rfl, hval, hRest fun he => by rw [(hCand step he).2] at hv; cases hv⟩
        | ok u =>
          dsimp only
          cases b with
          | none => exact ⟨_, rfl, fun w hw => (by cases hw; exact hv), Or.inl rfl⟩
          | some w0 =>
            exact ite_bool_cases _ _ _
              (fun x => ∃ b', x = Except.ok (ForInStep.yield b') ∧ ChooseInv V (M - k0) rest b')
              ⟨_, rfl, fun w hw => (by cases hw; exact hv), Or.inl rfl⟩ ⟨_, rfl, hval, Or.inl rfl⟩
      · simp only [hth, ↓reduceIte]
        exact ⟨b, rfl, hval, hRest fun he => absurd (hCand step he).1 hth⟩
    · rintro r ⟨hv, hs⟩
      obtain ⟨⟨w, x⟩, rfl⟩ := Option.isSome_iff_exists.1 hs
      have hw := hv _ rfl
      exact ⟨w, by simp only [hV ▸ hw, hwx_ok_bind]; rfl, hw⟩

end Vane.Proofs.Core
