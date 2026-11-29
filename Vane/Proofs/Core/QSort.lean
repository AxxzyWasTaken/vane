/-!
# Correctness of `Array.qsort`

This file proves two facts about the standard library's `Array.qsort`:

* `qsort_perm`: the result is a permutation of the input, for any comparison function;
* `qsort_sorted_key`: when the comparison is `<` on a `Nat` key, the keys of the result are
  non-decreasing.

The proofs follow the structure of the implementation: the partition loop, `Array.qpartition`
(median-of-three pivot selection followed by the loop), and the recursive `sort`.  Each stage is
shown to act locally on the index range `[lo, hi]` (`RangeLocal`), and, for a key comparison, to
establish the expected ordering facts.
-/

namespace Vane.Proofs.Core.QSort

open Lean in
/-- `qsPriv(c) args` applies the private constant `c` of the module defining `Array.qsort`.  The
recursive helpers `Array.qpartition.loop` and `Array.qsort.sort` (and their unfolding equations)
are private there, so their names cannot be written directly. -/
macro "qsPriv(" x:ident ")" args:(colGt term:max)* : term => do
  let c := mkIdent ((Name.num `_private.Init.Data.Array.QSort.Basic 0) ++ x.getId)
  if args.isEmpty then pure c else `($c $args*)

variable {α : Type} {n : Nat}

/-- Case analysis for a property of an entry of a swapped vector. -/
theorem swap_elim (P : α → Prop) (as : Vector α n) {i j x : Nat} (hi : i < n) (hj : j < n)
    (hx : x < n) (h₁ : x = i → P as[j]) (h₂ : x ≠ i → x = j → P as[i])
    (h₃ : x ≠ i → x ≠ j → P as[x]) : P (as.swap i j hi hj)[x] := by
  rw [Vector.getElem_swap]
  split
  next h => exact h₁ h
  next h =>
    split
    next h' => exact h₂ h h'
    next h' => exact h₃ h h'

/-! ## Changes confined to an index range -/

/-- `as'` is obtained from `as` by rearranging the entries at indices in `[lo, hi]` only. -/
structure RangeLocal (lo hi : Nat) (as as' : Vector α n) : Prop where
  /-- The two vectors have the same elements. -/
  perm : as'.toList.Perm as.toList
  /-- Entries outside the range are unchanged. -/
  outside : ∀ (j : Nat) (h : j < n), j < lo ∨ hi < j → as'[j] = as[j]
  /-- Any property of all entries inside the range is preserved. -/
  transfer : ∀ (P : α → Prop), (∀ (j : Nat) (h : j < n), lo ≤ j → j ≤ hi → P as[j]) →
    ∀ (j : Nat) (h : j < n), lo ≤ j → j ≤ hi → P as'[j]

namespace RangeLocal

theorem refl (lo hi : Nat) (as : Vector α n) : RangeLocal lo hi as as :=
  ⟨List.Perm.refl _, fun _ _ _ => rfl, fun _ hP => hP⟩

theorem trans {lo hi : Nat} {as₁ as₂ as₃ : Vector α n} (h₁ : RangeLocal lo hi as₁ as₂)
    (h₂ : RangeLocal lo hi as₂ as₃) : RangeLocal lo hi as₁ as₃ where
  perm := h₂.perm.trans h₁.perm
  outside j h hj := (h₂.outside j h hj).trans (h₁.outside j h hj)
  transfer P hP := h₂.transfer P (h₁.transfer P hP)

/-- A change local to a range is local to any larger range. -/
theorem mono {lo hi lo' hi' : Nat} {as as' : Vector α n} (h : RangeLocal lo hi as as')
    (hlo : lo' ≤ lo) (hhi : hi ≤ hi') : RangeLocal lo' hi' as as' where
  perm := h.perm
  outside j hj hout := h.outside j hj (by omega)
  transfer P hP j hj h₁ h₂ := by
    by_cases hin : lo ≤ j ∧ j ≤ hi
    · exact h.transfer P (fun x hx hx₁ hx₂ => hP x hx (by omega) (by omega)) j hj hin.1 hin.2
    · rw [h.outside j hj (by omega)]
      exact hP j hj h₁ h₂

/-- Swapping two entries inside the range is a local change. -/
theorem swap {lo hi : Nat} (as : Vector α n) {i j : Nat} (hi' : i < n) (hj : j < n)
    (hilo : lo ≤ i) (hihi : i ≤ hi) (hjlo : lo ≤ j) (hjhi : j ≤ hi) :
    RangeLocal lo hi as (as.swap i j hi' hj) where
  perm := (Array.perm_iff_toList_perm.mp (Array.swap_perm (xs := as.toArray) (by simpa using hi')
    (by simpa using hj)))
  outside x hx hout :=
    swap_elim (fun a => a = as[x]) as hi' hj hx (fun _ => by omega) (fun _ _ => by omega)
      (fun _ _ => rfl)
  transfer P hP x hx h₁ h₂ :=
    swap_elim P as hi' hj hx (fun _ => hP j hj hjlo hjhi) (fun _ _ => hP i hi' hilo hihi)
      (fun _ _ => hP x hx h₁ h₂)

/-- A conditional swap inside the range is a local change. -/
theorem iteSwap {lo hi : Nat} (as : Vector α n) (c : Prop) [Decidable c] {i j : Nat}
    (hi' : i < n) (hj : j < n) (hilo : lo ≤ i) (hihi : i ≤ hi) (hjlo : lo ≤ j) (hjhi : j ≤ hi) :
    RangeLocal lo hi as (if c then as.swap i j hi' hj else as) := by
  split
  · exact swap as hi' hj hilo hihi hjlo hjhi
  · exact refl lo hi as

end RangeLocal

/-! ## Locality of the partition loop, `qpartition` and `sort` -/

/-- The partition loop only rearranges entries in `[lo, hi]`. -/
theorem loop_local (lt : α → α → Bool) (lo hi : Nat) (hhi : hi < n) (pivot : α) :
    ∀ (d : Nat) (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi),
      hi - k = d →
      RangeLocal lo hi as
        (qsPriv(Array.qpartition.loop) lt lo hi hhi pivot as i k ilo ik w).2 := by
  intro d
  induction d with
  | zero =>
    intro as i k ilo ik w hd
    rw [qsPriv(Array.qpartition.loop.eq_def), dite_eq_right (by omega)]
    exact RangeLocal.swap as (by omega) (by omega) ilo (by omega) (by omega) (Nat.le_refl _)
  | succ d ih =>
    intro as i k ilo ik w hd
    rw [qsPriv(Array.qpartition.loop.eq_def), dite_eq_left (by omega)]
    split
    · exact (RangeLocal.swap as (by omega) (by omega) ilo (by omega) (by omega) w).trans
        (ih _ _ _ _ _ _ (by omega))
    · exact ih _ _ _ _ _ _ (by omega)

/-- `Array.qpartition` only rearranges entries in `[lo, hi]`. -/
theorem qpartition_local (lt : α → α → Bool) (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) :
    RangeLocal lo hi as (Array.qpartition as lt lo hi w hlo hhi).2 := by
  unfold Array.qpartition
  exact (((RangeLocal.iteSwap as _ _ _ (Nat.le_refl _) w (by omega) (by omega)).trans
    (RangeLocal.iteSwap _ _ _ _ (Nat.le_refl _) w w (Nat.le_refl _))).trans
    (RangeLocal.iteSwap _ _ _ _ (by omega) (by omega) w (Nat.le_refl _))).trans
    (loop_local lt lo hi hhi _ _ _ _ _ _ _ _ rfl)

/-- The recursive `sort` only rearranges entries in `[lo, hi]`. -/
theorem sort_local (lt : α → α → Bool) :
    ∀ (d : Nat) (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n),
      hi - lo < d →
      RangeLocal lo hi as (qsPriv(Array.qsort.sort) lt as lo hi w hlo hhi) := by
  intro d
  induction d with
  | zero => intro as lo hi w hlo hhi hd; omega
  | succ d ih =>
    intro as lo hi w hlo hhi hd
    rw [qsPriv(Array.qsort.sort.eq_def)]
    split
    · have hp := qpartition_local lt as lo hi w hlo hhi
      split
      next mid hmid as' heq =>
        rw [heq] at hp
        split
        · exact hp
        · exact hp.trans (((ih _ _ _ _ _ _ (by omega)).mono (Nat.le_refl _) (by omega)).trans
            ((ih _ _ _ _ _ _ (by omega)).mono (by omega) (Nat.le_refl _)))
    · exact RangeLocal.refl lo hi as

/-- `Array.qsort` returns a permutation of its input. -/
theorem qsort_perm {α : Type} (as : Array α) (lt : α → α → Bool) :
    (as.qsort lt).toList.Perm as.toList := by
  unfold Array.qsort
  split
  · exact List.Perm.refl _
  · exact (sort_local lt _ _ _ _ _ _ _ (Nat.lt_succ_self _)).perm

/-! ## Sorting by a `Nat` key -/

/-- The comparison "strictly smaller key". -/
abbrev keyLt (key : α → Nat) : α → α → Bool := fun a b => decide (key a < key b)

/-- Ordering facts for a partition result `r` with pivot key `p`: entries up to the split point
have keys at most `p`, entries from the split point on have keys at least `p`. -/
structure PartKeys (key : α → Nat) (lo hi p : Nat)
    (r : { m // lo ≤ m ∧ m ≤ hi } × Vector α n) : Prop where
  low : ∀ (j : Nat) (h : j < n), lo ≤ j → j ≤ r.1.1 → key r.2[j] ≤ p
  high : ∀ (j : Nat) (h : j < n), r.1.1 ≤ j → j ≤ hi → p ≤ key r.2[j]

/-- The partition loop, started with small keys in `[lo, i)`, large keys in `[i, k)` and the pivot
at `hi`, establishes `PartKeys`.  Moreover the split point can only be `hi` when every entry in
`[i, hi)` has a key below the pivot key. -/
theorem loop_keys (key : α → Nat) (lo hi : Nat) (hhi : hi < n) (pivot : α) :
    ∀ (d : Nat) (as : Vector α n) (i k : Nat) (ilo : lo ≤ i) (ik : i ≤ k) (w : k ≤ hi),
      hi - k = d →
      (∀ (j : Nat) (h : j < n), lo ≤ j → j < i → key as[j] ≤ key pivot) →
      (∀ (j : Nat) (h : j < n), i ≤ j → j < k → key pivot ≤ key as[j]) →
      key as[hi] = key pivot →
      PartKeys key lo hi (key pivot)
          (qsPriv(Array.qpartition.loop) (keyLt key) lo hi hhi pivot as i k ilo ik w) ∧
        ((qsPriv(Array.qpartition.loop) (keyLt key) lo hi hhi pivot as i k ilo ik w).1.1 = hi →
          ∀ (j : Nat) (h : j < n), i ≤ j → j < hi → key as[j] < key pivot) := by
  intro d
  induction d with
  | zero =>
    intro as i k ilo ik w hd hlow hhigh hpiv
    rw [qsPriv(Array.qpartition.loop.eq_def), dite_eq_right (by omega)]
    refine ⟨⟨fun j h h₁ h₂ => ?_, fun j h h₁ h₂ => ?_⟩, fun heq j h h₁ h₂ => ?_⟩
    · grind
    · grind
    · grind
  | succ d ih =>
    intro as i k ilo ik w hd hlow hhigh hpiv
    rw [qsPriv(Array.qpartition.loop.eq_def), dite_eq_left (by omega)]
    split
    next hlt =>
      have hlt' : key as[k] < key pivot := by simpa using hlt
      have h := ih (as.swap i k (by omega) (by omega)) (i + 1) (k + 1) (by omega) (by omega)
        (by omega) (by omega)
        (fun j hj h₁ h₂ => swap_elim (fun a => key a ≤ key pivot) as _ _ hj
          (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => hlow j hj h₁ (by omega)))
        (fun j hj h₁ h₂ => swap_elim (fun a => key pivot ≤ key a) as _ _ hj
          (fun _ => by omega) (fun _ _ => hhigh i (by omega) (Nat.le_refl _) (by omega))
          (fun _ _ => hhigh j hj (by omega) (by omega)))
        (swap_elim (fun a => key a = key pivot) as _ _ hhi
          (fun _ => by omega) (fun _ _ => by omega) (fun _ _ => hpiv))
      refine ⟨h.1, fun heq j hj h₁ h₂ => ?_⟩
      have h' := h.2 heq
      by_cases hjk : j = k
      · subst hjk
        exact hlt'
      · by_cases hji : j = i
        · subst hji
          simpa [Vector.getElem_swap, show k ≠ j by omega] using
            h' k (by omega) (by omega) (by omega)
        · simpa [Vector.getElem_swap, hjk, hji] using h' j hj (by omega) h₂
    next hlt =>
      have hlt' : key pivot ≤ key as[k] := by simpa using hlt
      exact ih as i (k + 1) ilo (by omega) (by omega) (by omega) hlow (by grind) hpiv

/-- After the last conditional swap of the median-of-three step, the entry at `hi` (the pivot)
has a key no larger than the entry at `mid`. -/
theorem median_swap_key (key : α → Nat) (as : Vector α n) (mid hi : Nat) (hmid : mid < n)
    (hhi : hi < n) (c : Prop) [Decidable c] (hc : c ↔ key as[mid] < key as[hi]) :
    key (if c then as.swap mid hi hmid hhi else as)[hi] ≤
      key (if c then as.swap mid hi hmid hhi else as)[mid] := by
  grind

/-- Key facts for the loop started at `i = k = lo` with the entry at `hi` as pivot, given an
index below `hi` whose key is at least the pivot key: `PartKeys` holds and the split point is
strictly below `hi`. -/
theorem loop_start_keys (key : α → Nat) (lo hi : Nat) (w : lo ≤ hi) (hhi : hi < n)
    (as : Vector α n) (mid : Nat) (hmid : lo ≤ mid)
    (hmed : lo < hi → ∃ h : mid < hi, key as[hi] ≤ key as[mid]) :
    ∃ p, PartKeys key lo hi p (qsPriv(Array.qpartition.loop) (keyLt key) lo hi hhi as[hi] as
        lo lo (Nat.le_refl _) (Nat.le_refl _) w) ∧
      (lo < hi → (qsPriv(Array.qpartition.loop) (keyLt key) lo hi hhi as[hi] as
        lo lo (Nat.le_refl _) (Nat.le_refl _) w).1.1 < hi) := by
  have h := loop_keys key lo hi hhi as[hi] _ as lo lo (Nat.le_refl _) (Nat.le_refl _) w rfl
    (fun j _ h₁ h₂ => by omega) (fun j _ h₁ h₂ => by omega) rfl
  refine ⟨_, h.1, fun hlt => ?_⟩
  obtain ⟨hm, hle⟩ := hmed hlt
  have h₂ := h.2
  grind

/-- Key facts for `Array.qpartition` with a key comparison. -/
theorem qpartition_keys (key : α → Nat) (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi)
    (hlo : lo < n) (hhi : hi < n) :
    ∃ p, PartKeys key lo hi p (Array.qpartition as (keyLt key) lo hi w hlo hhi) ∧
      (lo < hi → (Array.qpartition as (keyLt key) lo hi w hlo hhi).1.1 < hi) := by
  unfold Array.qpartition
  exact loop_start_keys key lo hi w hhi _ ((lo + hi) / 2) (by omega)
    (fun hlt => ⟨by omega, median_swap_key key _ _ _ _ _ _ (by simp)⟩)

/-- The keys of `as` are non-decreasing on the index range `[lo, hi]`. -/
def SortedOn (key : α → Nat) (lo hi : Nat) (as : Vector α n) : Prop :=
  ∀ (i j : Nat) (hi' : i < n) (hj : j < n), lo ≤ i → i ≤ j → j ≤ hi → key as[i] ≤ key as[j]

/-- Sorting the two sides of a partitioned range separately sorts the whole range. -/
theorem sortedOn_glue (key : α → Nat) {lo m hi p : Nat} {as₁ as₂ as₃ : Vector α n}
    (hlow : ∀ (j : Nat) (h : j < n), lo ≤ j → j ≤ m → key as₁[j] ≤ p)
    (hhigh : ∀ (j : Nat) (h : j < n), m ≤ j → j ≤ hi → p ≤ key as₁[j])
    (h₁₂ : RangeLocal lo m as₁ as₂) (hs₂ : SortedOn key lo m as₂)
    (h₂₃ : RangeLocal (m + 1) hi as₂ as₃) (hs₃ : SortedOn key (m + 1) hi as₃) :
    SortedOn key lo hi as₃ := by
  intro i j hi' hj h₁ h₂ h₃
  by_cases hjm : j ≤ m
  · rw [h₂₃.outside i hi' (by omega), h₂₃.outside j hj (by omega)]
    exact hs₂ i j hi' hj h₁ h₂ hjm
  · by_cases him : m + 1 ≤ i
    · exact hs₃ i j hi' hj him h₂ h₃
    · have hi_le : key as₃[i] ≤ p := by
        rw [h₂₃.outside i hi' (by omega)]
        exact h₁₂.transfer (fun a => key a ≤ p) hlow i hi' h₁ (by omega)
      have hj_ge : p ≤ key as₃[j] := by
        refine h₂₃.transfer (fun a => p ≤ key a) (fun x hx hx₁ hx₂ => ?_) j hj (by omega) h₃
        rw [h₁₂.outside x hx (by omega)]
        exact hhigh x hx (by omega) hx₂
      omega

/-- With a key comparison, the recursive `sort` sorts the range `[lo, hi]`. -/
theorem sort_sorted (key : α → Nat) :
    ∀ (d : Nat) (as : Vector α n) (lo hi : Nat) (w : lo ≤ hi) (hlo : lo < n) (hhi : hi < n),
      hi - lo < d →
      SortedOn key lo hi (qsPriv(Array.qsort.sort) (keyLt key) as lo hi w hlo hhi) := by
  intro d
  induction d with
  | zero => intro as lo hi w hlo hhi hd; omega
  | succ d ih =>
    intro as lo hi w hlo hhi hd
    rw [qsPriv(Array.qsort.sort.eq_def)]
    split
    next hlt =>
      obtain ⟨p, hp, hmlt⟩ := qpartition_keys key as lo hi w hlo hhi
      split
      next mid hmid as' heq =>
        rw [heq] at hp hmlt
        have hmid_lt : mid < hi := hmlt hlt
        rw [dite_eq_right (by omega)]
        exact sortedOn_glue key (m := mid) hp.low hp.high
          (sort_local _ _ _ _ _ _ _ _ (Nat.lt_succ_self _)) (ih _ _ _ _ _ _ (by omega))
          (sort_local _ _ _ _ _ _ _ _ (Nat.lt_succ_self _)) (ih _ _ _ _ _ _ (by omega))
    next hlt =>
      intro i j hi' hj h₁ h₂ h₃
      have hij : i = j := by omega
      subst hij
      exact Nat.le_refl _

/-- Sorting by a `Nat` key yields non-decreasing keys. -/
theorem qsort_sorted_key {α : Type} (key : α → Nat) (as : Array α) :
    ((as.qsort (fun a b => decide (key a < key b))).toList.map key).Pairwise (· ≤ ·) := by
  unfold Array.qsort
  split
  next h => simp [Array.eq_empty_of_size_eq_zero h]
  next h =>
    rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hs := sort_sorted key _ as.toVector (min 0 (as.size - 1))
      (max (min 0 (as.size - 1)) (min (as.size - 1) (as.size - 1))) (by omega) (by omega) (by omega)
      (Nat.lt_succ_self _) i j (by simpa using hi) (by simpa using hj) (by omega) (by omega)
      (by simp at hj; omega)
    simpa using hs

end Vane.Proofs.Core.QSort
