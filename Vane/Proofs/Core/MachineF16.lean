import Vane.Spec.Machine
import Init.Internal.Order.While

/-!
# Chain constants are widened fp16 words

The machine model accepts a chain constant register only if it holds a word in the image of
`Vane.Float16.f16ToF32Bits` (`isWidenedF16`). `isWidenedF16_f16ToF32Bits` shows that every word
the compiler writes there is one: `f32ToF16` maps the widening of `c` back to a word with the
same widening.

`f16ToF32Bits` normalises a subnormal with a `while` loop. `forIn_widenNorm` replaces the loop by
the fuel-bounded `widenNorm` whenever that reaches the hidden bit, using the one-step unfolding
of `Lean.Loop.forIn`. With the loop gone, both functions are arithmetic on bit fields, and
`widen_toNat` and `narrow_toNat` state them on `Nat` (`widenN`, `narrowN`, which mirror the
`UInt` definitions operation by operation, including each truncation). The round trip is then a
closed statement about the 65536 fp16 words, checked by the kernel on the `Nat` functions
(`f16Check_blocks`).
-/

namespace Vane.Proofs.Core

open Vane.Float16
open Vane.Spec.Machine

/-! ## The normalisation loop -/

/-- At most `n` steps of the subnormal normalisation loop of `f16ToF32Bits`: shift the fraction
    left and decrement the exponent until bit 10 is set. -/
def widenNorm : Nat → Nat × Int → Nat × Int
  | 0, s => s
  | n + 1, s => if (s.fst &&& 0x0400) == 0 then widenNorm n ⟨s.fst <<< 1, s.snd - 1⟩ else s

/-- The `while` loop of `f16ToF32Bits` is `widenNorm n` whenever `n` steps reach bit 10. -/
theorem forIn_widenNorm (n : Nat) (s : Nat × Int) (h : (widenNorm n s).fst &&& 1024 ≠ 0) :
    (forIn (m := Id) Lean.Loop.mk s fun _ s =>
      if (s.fst &&& 1024 == 0) = true then pure (ForInStep.yield ⟨s.fst <<< 1, s.snd - 1⟩)
      else pure (ForInStep.done ⟨s.fst, s.snd⟩)) = widenNorm n s := by
  induction n generalizing s with
  | zero =>
    show Lean.Loop.forIn _ _ _ = _
    rw [Lean.Loop.forIn_eq_of_monadTail]
    have : ¬ (s.fst &&& 1024 == 0) = true := by simpa [widenNorm] using h
    simp only [this, widenNorm]
    rfl
  | succ n ih =>
    show Lean.Loop.forIn _ _ _ = _
    rw [Lean.Loop.forIn_eq_of_monadTail]
    by_cases hb : (s.fst &&& 1024 == 0) = true
    · have hw : widenNorm (n + 1) s = widenNorm n ⟨s.fst <<< 1, s.snd - 1⟩ := by simp [widenNorm, hb]
      rw [hw] at h ⊢
      simp only [hb, ↓reduceIte]
      exact ih _ h
    · simp only [hb, widenNorm]
      rfl


/-! ## The `Nat` model -/

/-- On the fp16 word `n`, the normalisation loop is not entered, or reaches bit 10 within 10
    steps. -/
def normOkN (n : Nat) : Bool :=
  (n >>> 10) &&& 0x1f != 0 || n &&& 0x03ff == 0 || (widenNorm 10 ⟨n &&& 0x03ff, -14⟩).fst &&& 1024 != 0

/-- `f16ToF32Bits` on the `Nat` value of its argument. -/
def widenN (n : Nat) : Nat :=
  let sign := ((n >>> 15) &&& 1) <<< 31 % 4294967296
  let exp := (n >>> 10) &&& 0x1f
  let frac := n &&& 0x03ff
  if exp == 0 then
    if frac == 0 then sign
    else
      let s := widenNorm 10 ⟨frac, -14⟩
      sign ||| ((s.snd + 127).toNat % 4294967296) <<< 23 % 4294967296 |||
        (s.fst % 4294967296 &&& 0x03ff) <<< 13 % 4294967296
  else if exp == 0x1f then
    if frac == 0 then sign ||| 0x7f800000
    else sign ||| 0x7fc00000 ||| (frac % 4294967296) <<< 13 % 4294967296
  else sign ||| ((exp + (127 - 15)) % 4294967296) <<< 23 % 4294967296 ||| (frac % 4294967296) <<< 13 % 4294967296

/-- `f32ToF16` on the `Nat` value of its argument. -/
def narrowN (w : Nat) : Nat :=
  let sign := if w >>> 31 == 1 then 0x8000 else 0
  let e := (w >>> 23) &&& 0xff
  let f := w &&& 0x7fffff
  if e == 0xff then sign ||| (0x7c00 + (f >>> 13)) % 65536
  else if e > 142 then sign ||| 0x7c00
  else if e ≥ 113 then sign ||| ((e - 112) * 1024 + (f >>> 13)) % 65536
  else sign ||| ((0x800000 + f) >>> (126 - e)) % 65536

/-- The fp16 word `n` round-trips: narrowing its widening gives `n` back, or a word with the same
    widening (a NaN whose quiet bit the widening sets). -/
def f16Check (n : Nat) : Bool :=
  normOkN n && (narrowN (widenN n) == n ||
    (normOkN (narrowN (widenN n)) && widenN (narrowN (widenN n)) == widenN n))

/-- `p` holds on `0 .. n - 1`, as a function the kernel evaluates in `n` steps. -/
def allBelow (p : Nat → Bool) (n : Nat) : Bool := Nat.rec true (fun i ih => p i && ih) n

theorem allBelow_spec (p : Nat → Bool) (n : Nat) (h : allBelow p n = true) (i : Nat) (hi : i < n) : p i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : (p n && allBelow p n) = true := h
    rw [Bool.and_eq_true] at h'
    by_cases hin : i = n
    · exact hin ▸ h'.1
    · exact ih h'.2 (by omega)

-- 65536 evaluations of `f16Check` on literals, each a few dozen `Nat` operations, in eight runs of
-- the kernel so that no run holds the reductions of the others.
set_option maxRecDepth 100000 in
theorem f16Check_blocks (k : Nat) (hk : k < 8) : allBelow (fun i => f16Check (8192 * k + i)) 8192 = true := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

/-- Every fp16 word round-trips, by evaluation in the kernel. -/
theorem f16Check_all (n : Nat) (hn : n < 65536) : f16Check n = true := by
  have h := allBelow_spec _ 8192 (f16Check_blocks (n / 8192) (by omega)) (n % 8192) (Nat.mod_lt _ (by decide))
  rwa [Nat.div_add_mod] at h

/-! ## The model agrees with the `UInt` functions -/

theorem narrow_toNat (w : UInt32) : (f32ToF16 w).toNat = narrowN w.toNat := by
  have hs : (w >>> 31 == 1) = (w.toNat >>> 31 == 1) := by
    rw [Bool.eq_iff_iff]; simp [← UInt32.toNat_inj]
  unfold f32ToF16 narrowN
  simp only [hs, UInt32.toNat_and, UInt32.toNat_shiftRight, apply_ite UInt16.toNat, UInt16.toNat_or]
  simp

theorem widen_toNat (h : UInt16) (hOk : normOkN h.toNat = true) : (f16ToF32Bits h).toNat = widenN h.toNat := by
  have hexp : ((h >>> 10) &&& 0x1f).toNat = (h.toNat >>> 10) &&& 0x1f := by simp
  have hfrac : (h &&& 0x03ff).toNat = h.toNat &&& 0x3ff := by simp
  have hlt := h.toNat_lt
  have hm1 : (h.toNat &&& 1023) % 4294967296 = h.toNat &&& 1023 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
  have hm2 : h.toNat >>> 10 % 4294967296 = h.toNat >>> 10 :=
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (by omega))
  unfold f16ToF32Bits widenN
  simp only [hexp, hfrac]
  split
  · rename_i h0
    split
    · simp [*]
    · rename_i hf
      have hOk' : (widenNorm 10 ⟨h.toNat &&& 0x3ff, -14⟩).fst &&& 1024 ≠ 0 := by
        simpa [normOkN, show h.toNat >>> 10 &&& 31 = 0 by simpa using h0,
          show ¬ h.toNat &&& 1023 = 0 by simpa using hf] using hOk
      have e := forIn_widenNorm 10 _ hOk'
      rw [e]
      simp [*]
      rfl
  · split
    · split <;> simp [*]
    · simp [*]

/-! ## The round trip -/

/-- Every word `f16ToF32Bits` returns is a widened fp16 word in the model's sense. -/
theorem isWidenedF16_f16ToF32Bits (c : UInt16) : isWidenedF16 (f16ToF32Bits c) = true := by
  have hChk := f16Check_all c.toNat c.toNat_lt
  simp only [f16Check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hChk
  obtain ⟨hOk, hRound⟩ := hChk
  have hN : (f32ToF16 (f16ToF32Bits c)).toNat = narrowN (widenN c.toNat) := by
    rw [narrow_toNat, widen_toNat c hOk]
  unfold isWidenedF16
  rw [beq_iff_eq]
  rcases hRound with hEq | ⟨hOk', hEq⟩
  · rw [UInt16.toNat_inj.mp (hN.trans hEq)]
  · rw [← hN] at hOk' hEq
    exact UInt32.toNat_inj.mp ((widen_toNat _ hOk').trans (hEq.trans (widen_toNat c hOk).symm))

end Vane.Proofs.Core
