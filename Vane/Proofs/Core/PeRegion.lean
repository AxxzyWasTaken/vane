import Vane.Proofs.Core.PeT

/-!
# A readable region of the two-source domain

`PeTwoSrcSupported` (`Vane/Spec/FrozenPe.lean`) is exact, and for that reason long. For two inputs
of the same shape `C × H × W` this module gives a sufficient condition that can be checked by
hand, valid on every target and in either operand order:

    1 ≤ C ≤ 10922,   1 ≤ H ≤ 65535,   1 ≤ W ≤ 65535,   C * H * (W + 31) ≤ 89473024.

Where the two bounds come from:

- `C ≤ 10922`: at strip exponent 5 and tile height 1 a row of either source or of the result is
  at most 64 bytes, so the L2 footprint is at most `192 * C + 126` bytes when the result is staged
  (targets with `peForbidK5LastStrip24`, last strip 24 wide) and `128 * C + 2174` otherwise; the
  first is within the 2 MiB L2 up to `C = 10922`. The bound is attained: `10923 × 1 × 56` is not
  supported on H16.
- `C * H * (W + 31) ≤ 89473024`: a surface row is `alignUp (2 * W) 64 ≤ 2 * (W + 31)` bytes, so
  each of the three surfaces is at most `178946048` bytes (`10922` pages of 16 KiB, about
  170.7 MiB), and three of them plus `__TEXT` are exactly the 512 MiB address space. This also
  keeps the output within the 256 MiB segment limit. It is exact when `W % 32 = 1` and loses at
  most 62 bytes per row otherwise.

So the region is every shape of up to 10922 channels whose padded surface is at most about
170 MiB: for instance `10922 × 128 × 32`, `64 × 1024 × 1024` and `3 × 4096 × 4096`. Outside it the
exact predicate still decides; shapes with more channels are supported when their rows are
short, and broadcast shapes are not covered here at all.
-/

namespace Vane.Proofs.Core

open Vane.Binary Vane.TaskStream Vane.Pe Vane.Spec

/-- `alignUp n a` is the least multiple of `a` at or above `n`, within `a` of it. -/
private theorem alignUp_spec (n a : Nat) (ha : 0 < a) :
    n ≤ alignUp n a ∧ alignUp n a < n + a ∧ alignUp n a % a = 0 := by
  unfold alignUp
  have h0 : (a == 0) = false := by simp; omega
  simp only [h0, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
  have := Nat.mod_lt n ha
  split
  · exact ⟨by omega, by omega, by assumption⟩
  · refine ⟨by omega, by omega, ?_⟩
    have h := Nat.div_add_mod n a
    have e : n + (a - n % a) = a * (n / a + 1) := by rw [Nat.mul_add]; omega
    rw [e]; exact Nat.mul_mod_right _ _

/-- **Equal shapes with at most 10922 channels and a padded surface of at most about 170 MiB are
    supported**, on every target and in either operand order: `1 ≤ C ≤ 10922`, `H, W ∈ 1..65535`
    and `C * H * (W + 31) ≤ 89473024` imply `PeTwoSrcSupported tgt d d rev`. -/
theorem peTwoSrcSupported_same (tgt : Target) (d : TensorDims) (rev : Bool)
    (hc1 : 1 ≤ d.c) (hc : d.c ≤ 10922) (hh1 : 1 ≤ d.h) (hh : d.h ≤ 65535) (hw1 : 1 ≤ d.w) (hw : d.w ≤ 65535)
    (hs : d.c * d.h * (d.w + 31) ≤ 89473024) : PeTwoSrcSupported tgt d d rev := by
  have hb : bcastDims d d = d := by simp [bcastDims]
  have hr : DimsInRange d := ⟨hc1, by omega, hh1, hh, hw1, hw⟩
  have hrow : alignUp (2 * d.w) 64 ≤ 2 * (d.w + 31) := by
    have := alignUp_spec (2 * d.w) 64 (by decide); omega
  have hspan : d.c * d.h * alignUp (2 * d.w) 64 ≤ 178946048 := by
    have h1 := Nat.mul_le_mul_left (d.c * d.h) hrow
    have h2 : d.c * d.h * (2 * (d.w + 31)) = 2 * (d.c * d.h * (d.w + 31)) := Nat.mul_left_comm _ _ _
    omega
  have hal : surfAlloc d ≤ 178946048 := by
    have := alignUp_spec (d.c * d.h * alignUp (2 * d.w) 64) 0x4000 (by decide)
    unfold surfAlloc; omega
  refine ⟨hr, hr, Or.inl rfl, Or.inl rfl, Or.inl rfl, by rw [hb]; omega, by rw [hb]; omega, ?_⟩
  simp only [hb, ite_self]
  refine Or.inl ?_
  -- one row of a source or of the result at `k = 5` is at most 64 bytes
  have hmin : 2 * min (alignUp d.w 8) (2 ^ 5) ≤ 64 := by have := Nat.min_le_right (alignUp d.w 8) (2 ^ 5); omega
  have hsrc : ∀ th, peSrcL2 d d 5 th = (if d.h > 1 then th else 1) * (d.c * (2 * min (alignUp d.w 8) (2 ^ 5))) := by
    intro th
    have : ¬ (d.c = 1 ∧ d.h = 1 ∧ d.w > 1 ∧ d.h > 1 ∧ th < d.h) := by omega
    simp [peSrcL2, this]
  have hcr := Nat.mul_le_mul_left d.c hmin
  have key : peTwoSrcL2 tgt d d d 5 1 ≤ 0x200000 := by
    unfold peTwoSrcL2
    simp only [hsrc, ite_self, Nat.one_mul, Nat.mul_one, true_and]
    generalize d.c * (2 * min (alignUp d.w 8) (2 ^ 5)) = s at *
    have a1 := alignUp_spec s 64 (by decide)
    have a2 := alignUp_spec (alignUp s 64 + s) 64 (by decide)
    split
    · omega
    · have a3 := alignUp_spec (max 2048 (min s (4 * (2 * min (alignUp d.w 8) (2 ^ 5))))) 64 (by decide)
      omega
  by_cases h : 1 < d.h
  · exact Or.inr ⟨h, key⟩
  · have h1 : d.h = 1 := by omega
    exact Or.inl (by rw [h1]; exact key)

/-- **`compilePe` succeeds on every binary op in that region**, through `t_pe`. The primary dims
    `d'` are not used by a binary op. -/
theorem compilePe_binary_same_ok (tgt : Target) (op : PeBinOp) (d d' : TensorDims) (rev : Bool)
    (hc1 : 1 ≤ d.c) (hc : d.c ≤ 10922) (hh1 : 1 ≤ d.h) (hh : d.h ≤ 65535) (hw1 : 1 ≤ d.w) (hw : d.w ≤ 65535)
    (hs : d.c * d.h * (d.w + 31) ≤ 89473024) : ∃ c, compilePe tgt (.binary op d d rev) d' = .ok c :=
  t_pe tgt _ d' (peTwoSrcSupported_same tgt d rev hc1 hc hh1 hh hw1 hw hs)

end Vane.Proofs.Core
