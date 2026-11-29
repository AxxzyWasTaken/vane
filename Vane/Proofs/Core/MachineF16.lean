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

For a finite word the round trip is exact, `f32ToF16 (f16ToF32Bits c) = c`
(`f32ToF16_f16ToF32Bits`), so a finite chain constant has the value of its fp16 word
(`ofReg_f16ToF32Bits`). That part is a structural argument on the bit fields (`narrowN_widenN`)
and does not use the enumeration.

This module imports `Init.Internal.Order.While` and `forIn_widenNorm` matches the exact term the
`while` loop of `f16ToF32Bits` desugars to (`forIn Lean.Loop.mk` with that body, unfolded by
`Lean.Loop.forIn_eq_of_monadTail`). Both are internals of the toolchain, so this is the first
place to check on a toolchain update.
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

/-! ## Finite words round-trip exactly

For a finite fp16 word `c` the register word `f16ToF32Bits c` narrows back to `c` itself, so the
value the machine model gives a finite chain constant (`F16Exact.ofReg`) is the value of `c`
(`F16Exact.ofBits`). This is proved from the bit fields, with no enumeration. -/

/-- A word whose low `i` bits are clear joined with a word below `2^i` is their sum. -/
theorem or_eq_add {a b : Nat} (i : Nat) (ha : a % 2 ^ i = 0) (hb : b < 2 ^ i) : a ||| b = a + b := by
  have h : a = 2 ^ i * (a / 2 ^ i) := by have := Nat.div_add_mod a (2 ^ i); omega
  rw [h, Nat.two_pow_add_eq_or_of_lt hb]

/-- Below `2^11`, bit 10 is clear exactly below `2^10`. -/
theorem and_1024 (f : Nat) (h : f < 2048) : (f &&& 1024 = 0) ↔ f < 1024 := by
  have h1 : (f &&& 2 ^ 10) / 2 ^ 10 = f / 2 ^ 10 % 2 := by
    rw [Nat.and_div_two_pow, Nat.div_self (by decide)]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  have h2 : (f &&& 2 ^ 10) % 2 ^ 10 = 0 := by
    rw [Nat.and_mod_two_pow, Nat.mod_self, Nat.and_zero]
  simp only [Nat.reducePow] at h1 h2
  omega

/-- The normalisation loop shifts a non-zero fraction below `2^11` left by some `j ≤ n` places,
    to where bit 10 is its top bit, whenever `n` places are enough. -/
theorem widenNorm_spec (n : Nat) (f : Nat) (e : Int) (hf : 0 < f) (hlt : f < 2048) (hn : 1024 ≤ f * 2 ^ n) :
    ∃ j, j ≤ n ∧ widenNorm n ⟨f, e⟩ = ⟨f * 2 ^ j, e - j⟩ ∧ 1024 ≤ f * 2 ^ j ∧ f * 2 ^ j < 2048 := by
  induction n generalizing f e with
  | zero => exact ⟨0, by simp [widenNorm]; omega⟩
  | succ n ih =>
    by_cases hb : f < 1024
    · have e2 : ∀ j, f * 2 ^ (j + 1) = f * 2 * 2 ^ j := fun j => by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2]
      obtain ⟨j, hj, hw, h1, h2⟩ := ih (f * 2) (e - 1) (by omega) (by omega) (by rw [← e2]; exact hn)
      refine ⟨j + 1, by omega, ?_, by rw [e2]; exact h1, by rw [e2]; exact h2⟩
      have : (f &&& 1024 == 0) = true := by simpa using (and_1024 f hlt).2 hb
      simp only [widenNorm, this, ↓reduceIte, Nat.shiftLeft_eq, Nat.pow_one, hw, e2]
      congr 1; omega
    · refine ⟨0, by omega, ?_, by omega, by omega⟩
      have : ¬ (f &&& 1024 == 0) = true := by simpa using mt (and_1024 f hlt).1 hb
      simp [widenNorm, this]

/-- `narrowN` as arithmetic on the fields of a binary32 word. -/
theorem narrowN_eq (w : Nat) : narrowN w =
    (let sign := if w / 2147483648 = 1 then 32768 else 0
     let e := w / 8388608 % 256
     let f := w % 8388608
     if e = 255 then sign ||| (31744 + f / 8192) % 65536
     else if e > 142 then sign ||| 31744
     else if e ≥ 113 then sign ||| ((e - 112) * 1024 + f / 8192) % 65536
     else sign ||| ((8388608 + f) / 2 ^ (126 - e)) % 65536) := by
  have he : (w >>> 23) &&& 0xff = w / 8388608 % 256 := by
    rw [Nat.shiftRight_eq_div_pow, show (0xff : Nat) = 2 ^ 8 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hf : w &&& 0x7fffff = w % 8388608 := by
    rw [show (0x7fffff : Nat) = 2 ^ 23 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  unfold narrowN
  simp only [he, hf]
  simp only [Nat.shiftRight_eq_div_pow, beq_iff_eq, Nat.reducePow]

/-- On a finite fp16 word, narrowing undoes widening. Field by field: a normal word has its
    exponent rebiased by 112 and back; a subnormal one is shifted left `j` places by the loop and
    right `13 + j` places by the narrowing. -/
theorem narrowN_widenN (n : Nat) (hn : n < 65536) (hfin : (n >>> 10) &&& 0x1f ≠ 0x1f) :
    narrowN (widenN n) = n := by
  have he : (n >>> 10) &&& 0x1f = n / 1024 % 32 := by
    rw [Nat.shiftRight_eq_div_pow, show (0x1f:Nat) = 2^5 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hfr : n &&& 0x03ff = n % 1024 := by
    rw [show (0x3ff:Nat) = 2^10 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hs : (n >>> 15) &&& 1 = n / 32768 := by
    rw [Nat.shiftRight_eq_div_pow, show (1:Nat) = 2^1 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  unfold widenN
  simp only [he, hfr, hs, Nat.shiftLeft_eq, Nat.reducePow, beq_iff_eq] at hfin ⊢
  by_cases h0 : n / 1024 % 32 = 0
  · simp only [h0, ↓reduceIte]
    by_cases hf0 : n % 1024 = 0
    · simp only [hf0, ↓reduceIte]
      rw [narrowN_eq]
      have e1 : n / 32768 * 2147483648 % 4294967296 / 8388608 % 256 = 0 := by omega
      have e2 : n / 32768 * 2147483648 % 4294967296 % 8388608 = 0 := by omega
      have e3 : n / 32768 * 2147483648 % 4294967296 / 2147483648 = n / 32768 := by omega
      simp only [e1, e2, e3]
      simp
      split <;> omega
    · simp only [hf0, ↓reduceIte]
      obtain ⟨j, hj, hw, h1, h2⟩ := widenNorm_spec 10 (n % 1024) (-14) (by omega) (by omega) (by omega)
      rw [hw]
      have hj' : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by
        have : j ≠ 0 := by rintro rfl; omega
        omega
      have hm : n % 1024 * 2 ^ j % 4294967296 &&& 1023 = n % 1024 * 2 ^ j - 1024 := by
        rw [show (1023 : Nat) = 2 ^ 10 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
      have hE : (-14 - (j : Int) + 127).toNat % 4294967296 = 113 - j := by omega
      simp only [hm, hE]
      generalize hg : n % 1024 * 2 ^ j = g at *
      have hw : (n / 32768 * 2147483648 % 4294967296 ||| (113 - j) * 8388608 % 4294967296 |||
          (g - 1024) * 8192 % 4294967296) = n / 32768 * 2147483648 + (113 - j) * 8388608 + (g - 1024) * 8192 := by
        rw [or_eq_add (a := n / 32768 * 2147483648 % 4294967296) 31 (by omega) (by omega),
          or_eq_add 23 (by omega) (by omega)]
        omega
      rw [hw, narrowN_eq]
      have e1 : (n / 32768 * 2147483648 + (113 - j) * 8388608 + (g - 1024) * 8192) / 8388608 % 256 = 113 - j := by omega
      have e2 : (n / 32768 * 2147483648 + (113 - j) * 8388608 + (g - 1024) * 8192) % 8388608 = (g - 1024) * 8192 := by omega
      have e3 : (n / 32768 * 2147483648 + (113 - j) * 8388608 + (g - 1024) * 8192) / 2147483648 = n / 32768 := by omega
      simp only [e1, e2, e3]
      have c1 : ¬ 113 - j = 255 := by omega
      have c2 : ¬ 113 - j > 142 := by omega
      have c3 : ¬ 113 - j ≥ 113 := by omega
      simp only [c1, c2, c3, ↓reduceIte]
      rcases hj' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Nat.reducePow, Nat.reduceSub] at hg ⊢ <;>
        rw [or_eq_add 15 (by split <;> omega) (by omega)] <;> split <;> omega
  · simp only [h0, hfin, ↓reduceIte]
    have hw : (n / 32768 * 2147483648 % 4294967296 ||| (n / 1024 % 32 + (127 - 15)) % 4294967296 * 8388608 % 4294967296 |||
            n % 1024 % 4294967296 * 8192 % 4294967296) = n / 32768 * 2147483648 + (n / 1024 % 32 + 112) * 8388608 + n % 1024 * 8192 := by
      rw [or_eq_add (a := n / 32768 * 2147483648 % 4294967296) 31 (by omega) (by omega),
        or_eq_add 23 (by omega) (by omega)]
      omega
    rw [hw, narrowN_eq]
    have e1 : (n / 32768 * 2147483648 + (n / 1024 % 32 + 112) * 8388608 + n % 1024 * 8192) / 8388608 % 256 = n / 1024 % 32 + 112 := by omega
    have e2 : (n / 32768 * 2147483648 + (n / 1024 % 32 + 112) * 8388608 + n % 1024 * 8192) % 8388608 = n % 1024 * 8192 := by omega
    have e3 : (n / 32768 * 2147483648 + (n / 1024 % 32 + 112) * 8388608 + n % 1024 * 8192) / 2147483648 = n / 32768 := by omega
    simp only [e1, e2, e3]
    have c1 : ¬ n / 1024 % 32 + 112 = 255 := by omega
    have c2 : ¬ n / 1024 % 32 + 112 > 142 := by omega
    have c3 : n / 1024 % 32 + 112 ≥ 113 := by omega
    simp only [c1, c2, c3, ↓reduceIte]
    rw [or_eq_add 15 (by split <;> omega) (by omega)]
    split <;> omega
/-- The normalisation loop of `f16ToF32Bits` reaches bit 10 within 10 steps on every word. -/
theorem normOkN_all (n : Nat) : normOkN n = true := by
  have hfr : n &&& 0x03ff = n % 1024 := by
    rw [show (0x3ff : Nat) = 2 ^ 10 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]
  unfold normOkN
  simp only [hfr, Bool.or_eq_true, bne_iff_ne, beq_iff_eq]
  by_cases hf0 : n % 1024 = 0
  · exact Or.inl (Or.inr hf0)
  · obtain ⟨j, _, hw, h1, h2⟩ := widenNorm_spec 10 (n % 1024) (-14) (by omega) (by omega) (by omega)
    refine Or.inr ?_
    rw [hw]
    exact fun h => absurd ((and_1024 _ h2).1 h) (by omega)

/-- **Narrowing the widening of a finite fp16 word gives the word back.** -/
theorem f32ToF16_f16ToF32Bits (c : UInt16) (hc : (c &&& 0x7c00) ≠ 0x7c00) :
    f32ToF16 (f16ToF32Bits c) = c := by
  have hlt := c.toNat_lt
  have hfin : (c.toNat >>> 10) &&& 0x1f ≠ 0x1f := by
    have hc' : c.toNat &&& 0x7c00 ≠ 0x7c00 := fun h => hc (UInt16.toNat_inj.mp (by simpa using h))
    have h1 : (c.toNat &&& 0x7c00) / 2 ^ 10 = c.toNat >>> 10 &&& 0x1f := by
      rw [Nat.and_div_two_pow, Nat.shiftRight_eq_div_pow]
    have h2 : (c.toNat &&& 0x7c00) % 2 ^ 10 = 0 := by
      rw [Nat.and_mod_two_pow]; exact Nat.and_zero _
    simp only [Nat.reducePow] at h1 h2
    omega
  apply UInt16.toNat_inj.mp
  rw [narrow_toNat, widen_toNat c (normOkN_all _)]
  exact narrowN_widenN _ hlt hfin

/-- **A finite chain constant means its fp16 value**: the model's reading of the register word
    `f16ToF32Bits c` is the reading of `c` as an fp16 word. -/
theorem ofReg_f16ToF32Bits (c : UInt16) (hc : (c &&& 0x7c00) ≠ 0x7c00) :
    F16Exact.ofReg (f16ToF32Bits c) = F16Exact.ofBits c := by
  simp [F16Exact.ofReg, f32ToF16_f16ToF32Bits c hc, hc]

end Vane.Proofs.Core
