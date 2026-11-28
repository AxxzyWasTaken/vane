import Vane.Proofs.C5SemDefs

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
open ScalarField

-- ----------------------------------------------------------------------------
-- Exact DRAM-Stride `ViewCopy`, Head-Major `matmul_join`, & `w_stitch` Semantics
-- ----------------------------------------------------------------------------

/-- Local alignment non-shrinking helper (`n ≤ alignUp n m`). -/
theorem alignUp_ge_local (n m : Nat) : n ≤ alignUp n m := by
  unfold alignUp
  split
  · omega
  · dsimp only
    split <;> omega

/-- Stride-zeroing identity for singleton axes: if `c < d`, then `c * (if d > 1 then st else 0) = c * st`. -/
theorem mul_if_gt_one {c d st : Nat} (hc : c < d) :
    c * (if d > 1 then st else 0) = c * st := by
  by_cases h : d > 1
  · simp [h]
  · have hc0 : c = 0 := by omega
    subst hc0; simp

/-- Exact ANE DRAM byte offset of 4D fp16 element `(n, c, h, w)` in `sh`. -/
def dramByteOffset4D (sh : Shape4D) (n c h w : Nat) : Nat :=
  n * sh.batchStride + c * sh.planeStride + h * sh.rowStride + 2 * w

/-- Exact inverse of `dramByteOffset4D`, rejecting out-of-bounds, odd byte offsets,
    and offsets inside 64-byte row padding. -/
def decodeDramByteOffset4D (sh : Shape4D) (byteOff : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if sh.n == 0 || sh.c == 0 || sh.h == 0 || sh.w == 0 then none
  else
    let bSt := sh.batchStride
    let pSt := sh.planeStride
    let rSt := sh.rowStride
    if bSt == 0 || pSt == 0 || rSt == 0 then none
    else
      let n := byteOff / bSt
      let rem1 := byteOff % bSt
      let c := rem1 / pSt
      let rem2 := rem1 % pSt
      let h := rem2 / rSt
      let rem3 := rem2 % rSt
      if rem3 % 2 == 0 then
        let w := rem3 / 2
        if n < sh.n && c < sh.c && h < sh.h && w < sh.w then some (n, c, h, w) else none
      else none

/-- Exact round-trip identity for `decodeDramByteOffset4D ∘ dramByteOffset4D` on every valid
    4D coordinate `(n, c, h, w)` inside `sh`. -/
theorem decodeDramByteOffset4D_roundTrip (sh : Shape4D) (n c h w : Nat)
    (hn : n < sh.n) (hc : c < sh.c) (hh : h < sh.h) (hw : w < sh.w) :
    decodeDramByteOffset4D sh (dramByteOffset4D sh n c h w) = some (n, c, h, w) := by
  have hRowGe : 2 * sh.w ≤ sh.rowStride := alignUp_ge_local (2 * sh.w) dmaLineBytes
  have hRowPos : 0 < sh.rowStride := by omega
  have hPlanePos : 0 < sh.planeStride := Nat.mul_pos (by omega) hRowPos
  have hBatchPos : 0 < sh.batchStride := Nat.mul_pos (by omega) hPlanePos
  have hW2Lt : 2 * w < sh.rowStride := by omega
  have hHRwLt : h * sh.rowStride + 2 * w < sh.planeStride := by
    have h1 : (h + 1) * sh.rowStride ≤ sh.h * sh.rowStride :=
      Nat.mul_le_mul_right sh.rowStride (Nat.succ_le_of_lt hh)
    rw [Nat.add_mul, Nat.one_mul] at h1
    change h * sh.rowStride + 2 * w < sh.h * sh.rowStride; omega
  have hCPlLt : c * sh.planeStride + (h * sh.rowStride + 2 * w) < sh.batchStride := by
    have h1 : (c + 1) * sh.planeStride ≤ sh.c * sh.planeStride :=
      Nat.mul_le_mul_right sh.planeStride (Nat.succ_le_of_lt hc)
    rw [Nat.add_mul, Nat.one_mul] at h1
    change c * sh.planeStride + (h * sh.rowStride + 2 * w) < sh.c * sh.planeStride; omega
  have hAssoc : dramByteOffset4D sh n c h w =
      n * sh.batchStride + (c * sh.planeStride + (h * sh.rowStride + 2 * w)) := by
    unfold dramByteOffset4D; omega
  have hDivN : dramByteOffset4D sh n c h w / sh.batchStride = n := by
    rw [hAssoc, Nat.mul_comm n sh.batchStride, Nat.mul_add_div hBatchPos, Nat.div_eq_of_lt hCPlLt, Nat.add_zero]
  have hModN : dramByteOffset4D sh n c h w % sh.batchStride = c * sh.planeStride + (h * sh.rowStride + 2 * w) := by
    rw [hAssoc, Nat.mul_comm n sh.batchStride, Nat.mul_add_mod, Nat.mod_eq_of_lt hCPlLt]
  have hDivC : (c * sh.planeStride + (h * sh.rowStride + 2 * w)) / sh.planeStride = c := by
    rw [Nat.mul_comm c sh.planeStride, Nat.mul_add_div hPlanePos, Nat.div_eq_of_lt hHRwLt, Nat.add_zero]
  have hModC : (c * sh.planeStride + (h * sh.rowStride + 2 * w)) % sh.planeStride = h * sh.rowStride + 2 * w := by
    rw [Nat.mul_comm c sh.planeStride, Nat.mul_add_mod, Nat.mod_eq_of_lt hHRwLt]
  have hDivH : (h * sh.rowStride + 2 * w) / sh.rowStride = h := by
    rw [Nat.mul_comm h sh.rowStride, Nat.mul_add_div hRowPos, Nat.div_eq_of_lt hW2Lt, Nat.add_zero]
  have hModH : (h * sh.rowStride + 2 * w) % sh.rowStride = 2 * w := by
    rw [Nat.mul_comm h sh.rowStride, Nat.mul_add_mod, Nat.mod_eq_of_lt hW2Lt]
  have hNz1 : (sh.n == 0 || sh.c == 0 || sh.h == 0 || sh.w == 0) = false := by
    have h1 : (sh.n == 0) = false := by simp; omega
    have h2 : (sh.c == 0) = false := by simp; omega
    have h3 : (sh.h == 0) = false := by simp; omega
    have h4 : (sh.w == 0) = false := by simp; omega
    simp [h1, h2, h3, h4]
  have hNz2 : (sh.batchStride == 0 || sh.planeStride == 0 || sh.rowStride == 0) = false := by
    have h1 : (sh.batchStride == 0) = false := by simp; omega
    have h2 : (sh.planeStride == 0) = false := by simp; omega
    have h3 : (sh.rowStride == 0) = false := by simp; omega
    simp [h1, h2, h3]
  unfold decodeDramByteOffset4D
  simp only [hNz1, hNz2, Bool.false_eq_true, ↓reduceIte, hDivN, hModN, hDivC, hModC, hDivH, hModH]
  have hEven : (2 * w % 2 == 0) = true := by simp
  have hDiv2 : 2 * w / 2 = w := by omega
  simp only [hEven, ↓reduceIte, hDiv2, hn, hc, hh, hw, decide_true, Bool.and_self]

/-- Hardware `ViewCopy` source DRAM byte address for task-space coordinate `(inN, inC, inH, inW)`. -/
def viewCopySrcByte (cp : ViewCopy) (inN inC inH inW : Nat) : Nat :=
  cp.inOff + inN * cp.inNStride + inC * cp.inPlaneStride + inH * cp.inRowStride + 2 * inW

/-- Hardware `ViewCopy` destination DRAM byte address for task-space coordinate `(inN, inC, inH, inW)`.
    When `cp.transposeCW = true`, T-mode swaps C and W in destination addressing (`inW * outPlaneStride + 2 * inC`). -/
def viewCopyDstByte (cp : ViewCopy) (inN inC inH inW : Nat) : Nat :=
  if cp.transposeCW then
    cp.outOff + inN * cp.outNStride + inW * cp.outPlaneStride + inH * cp.outRowStride + 2 * inC
  else
    cp.outOff + inN * cp.outNStride + inC * cp.outPlaneStride + inH * cp.outRowStride + 2 * inW

/-- Helper: 3-stride descending sort-and-peel network returning `(rem3, cN, cP, cH)`. -/
def peel3Strides (s0 s1 s2 rem0 : Nat) : Nat × Nat × Nat × Nat :=
  let p0 : Nat × Nat := (0, s0)
  let p1 : Nat × Nat := (1, s1)
  let p2 : Nat × Nat := (2, s2)
  let (p0, p1) := if p0.2 < p1.2 then (p1, p0) else (p0, p1)
  let (p1, p2) := if p1.2 < p2.2 then (p2, p1) else (p1, p2)
  let (p0, p1) := if p0.2 < p1.2 then (p1, p0) else (p0, p1)
  let peel := fun (r st : Nat) => if st > 0 then (r / st, r % st) else (0, r)
  let (v0, rem1) := peel rem0 p0.2
  let (v1, rem2) := peel rem1 p1.2
  let (v2, rem3) := peel rem2 p2.2
  let getTag := fun (t : Nat) =>
    if p0.1 == t then v0 else if p1.1 == t then v1 else v2
  (rem3, getTag 0, getTag 1, getTag 2)

/-- Exact inverse of `viewCopyDstByte`: peels the 3 outer axes `(outNStride, outPlaneStride, outRowStride)`
    in descending stride order (supporting ALL 24 4D transpose permutations, slices, reshapes, batched
    `matmul_trA`/`matmul_trB`, and `w_stitch`) and verifies strict forward-address round-trip! -/
def viewCopyInverse (cp : ViewCopy) (dstByte : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if dstByte < cp.outOff then none
  else
    let rem0 := dstByte - cp.outOff
    let (d0, d1, d2) :=
      if cp.transposeCW then (cp.n, cp.w, cp.h)
      else (cp.n, cp.c, cp.h)
    let s0 := if d0 > 1 then cp.outNStride else 0
    let s1 := if d1 > 1 then cp.outPlaneStride else 0
    let s2 := if d2 > 1 then cp.outRowStride else 0
    let (rem3, cN, cP, cH) := peel3Strides s0 s1 s2 rem0
    if rem3 % 2 != 0 then none
    else
      let cInner := rem3 / 2
      let (inN, inC, inH, inW) :=
        if cp.transposeCW then (cN, cInner, cH, cP)
        else (cN, cP, cH, cInner)
      if inN < cp.n && inC < cp.c && inH < cp.h && inW < cp.w &&
         viewCopyDstByte cp inN inC inH inW == dstByte then
        some (inN, inC, inH, inW)
      else
        none

/-- `viewCopyInverse` is a sound right-inverse of `viewCopyDstByte`. -/
theorem viewCopyInverse_right_inv (cp : ViewCopy) (dstByte inN inC inH inW : Nat)
    (h : viewCopyInverse cp dstByte = some (inN, inC, inH, inW)) :
    inN < cp.n ∧ inC < cp.c ∧ inH < cp.h ∧ inW < cp.w ∧
    viewCopyDstByte cp inN inC inH inW = dstByte := by
  unfold viewCopyInverse at h
  dsimp only at h
  by_cases hOff : dstByte < cp.outOff
  · simp [hOff] at h
  · simp only [hOff, ↓reduceIte] at h
    generalize hP : peel3Strides
      (if (if cp.transposeCW then (cp.n, cp.w, cp.h) else (cp.n, cp.c, cp.h)).1 > 1 then cp.outNStride else 0)
      (if (if cp.transposeCW then (cp.n, cp.w, cp.h) else (cp.n, cp.c, cp.h)).2.1 > 1 then cp.outPlaneStride else 0)
      (if (if cp.transposeCW then (cp.n, cp.w, cp.h) else (cp.n, cp.c, cp.h)).2.2 > 1 then cp.outRowStride else 0)
      (dstByte - cp.outOff) = p at h
    rcases p with ⟨rem3, cN, cP, cH⟩
    dsimp only at h
    split at h
    · cases h
    · cases hTr : cp.transposeCW <;> simp only [hTr, Bool.false_eq_true, ↓reduceIte] at h
      · split at h
        · rename_i hCond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
          exact ⟨hCond.1.1.1.1, hCond.1.1.1.2, hCond.1.1.2, hCond.1.2, hCond.2⟩
        · cases h
      · split at h
        · rename_i hCond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hCond
          exact ⟨hCond.1.1.1.1, hCond.1.1.1.2, hCond.1.1.2, hCond.1.2, hCond.2⟩
        · cases h

private theorem peel3_exact (s0 s1 s2 c0 c1 c2 c3 : Nat)
    (h0 : s0 = 0 → c0 = 0) (h1 : s1 = 0 → c1 = 0) (h2 : s2 = 0 → c2 = 0)
    (hDom0 : s0 > 0 → s0 > s1 ∧ s0 > s2 ∧ c1 * s1 + c2 * s2 + 2 * c3 < s0)
    (hDom1 : s1 > 0 → s1 > s2 ∧ c2 * s2 + 2 * c3 < s1)
    (hDom2 : s2 > 0 → 2 * c3 < s2) :
    peel3Strides s0 s1 s2 (c0 * s0 + c1 * s1 + c2 * s2 + 2 * c3) = (2 * c3, c0, c1, c2) := by
  have hDivMod : ∀ (c st r : Nat), st > 0 → r < st → (c * st + r) / st = c ∧ (c * st + r) % st = r :=
    fun c st r hst hr => ⟨by rw [Nat.mul_comm c st, Nat.mul_add_div hst, Nat.div_eq_of_lt hr, Nat.add_zero],
                          by rw [Nat.mul_comm c st, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]⟩
  unfold peel3Strides
  by_cases hs0 : s0 > 0 <;> by_cases hs1 : s1 > 0 <;> by_cases hs2 : s2 > 0
  · obtain ⟨h01, _, hR0⟩ := hDom0 hs0
    obtain ⟨h12, hR1⟩ := hDom1 hs1
    have hR2 := hDom2 hs2
    have hn1 : ¬ (s0 < s1) := by omega
    have hn2 : ¬ (s1 < s2) := by omega
    dsimp only; simp only [hn1, hn2, hs0, hs1, hs2, ↓reduceIte]
    have hA0 : c0 * s0 + c1 * s1 + c2 * s2 + 2 * c3 = c0 * s0 + (c1 * s1 + c2 * s2 + 2 * c3) := by omega
    have hA1 : c1 * s1 + c2 * s2 + 2 * c3 = c1 * s1 + (c2 * s2 + 2 * c3) := by omega
    have ⟨hd0, hm0⟩ := hDivMod c0 s0 _ hs0 hR0
    have ⟨hd1, hm1⟩ := hDivMod c1 s1 _ hs1 hR1
    have ⟨hd2, hm2⟩ := hDivMod c2 s2 _ hs2 hR2
    rw [hA0, hd0, hm0, hA1, hd1, hm1, hd2, hm2]; simp
  · have hs2z : s2 = 0 := by omega
    have hc2z : c2 = 0 := h2 hs2z
    obtain ⟨h01, _, hR0⟩ := hDom0 hs0
    obtain ⟨_, hR1⟩ := hDom1 hs1
    subst hs2z; subst hc2z
    have hn1 : ¬ (s0 < s1) := by omega
    have hn2 : ¬ (s1 < 0) := by omega
    dsimp only; simp only [hn1, hn2, hs0, hs1, Nat.lt_irrefl, ↓reduceIte, Nat.zero_mul, Nat.add_zero] at hR0 hR1 ⊢
    have hA0 : c0 * s0 + c1 * s1 + 2 * c3 = c0 * s0 + (c1 * s1 + 2 * c3) := by omega
    have hR0' : c1 * s1 + 2 * c3 < s0 := by omega
    have hR1' : 2 * c3 < s1 := by omega
    have ⟨hd0, hm0⟩ := hDivMod c0 s0 _ hs0 hR0'
    have ⟨hd1, hm1⟩ := hDivMod c1 s1 _ hs1 hR1'
    rw [hA0, hd0, hm0, hd1, hm1]; simp
  · have hs1z : s1 = 0 := by omega
    have hc1z : c1 = 0 := h1 hs1z
    obtain ⟨_, h02, hR0⟩ := hDom0 hs0
    have hR2 := hDom2 hs2
    subst hs1z; subst hc1z
    have hn1 : ¬ (s0 < 0) := by omega
    have hlt2 : 0 < s2 := hs2
    have hn3 : ¬ (s0 < s2) := by omega
    dsimp only; simp only [hn1, hlt2, hn3, hs0, Nat.lt_irrefl, ↓reduceIte, Nat.zero_mul, Nat.add_zero] at hR0 ⊢
    have hA0 : c0 * s0 + c2 * s2 + 2 * c3 = c0 * s0 + (c2 * s2 + 2 * c3) := by omega
    have hR0' : c2 * s2 + 2 * c3 < s0 := by omega
    have ⟨hd0, hm0⟩ := hDivMod c0 s0 _ hs0 hR0'
    have ⟨hd2, hm2⟩ := hDivMod c2 s2 _ hs2 hR2
    rw [hA0, hd0, hm0, hd2, hm2]; simp
  · have hs1z : s1 = 0 := by omega
    have hs2z : s2 = 0 := by omega
    have hc1z : c1 = 0 := h1 hs1z
    have hc2z : c2 = 0 := h2 hs2z
    obtain ⟨_, _, hR0⟩ := hDom0 hs0
    subst hs1z; subst hs2z; subst hc1z; subst hc2z
    have hn1 : ¬ (s0 < 0) := by omega
    dsimp only; simp only [hn1, hs0, Nat.lt_irrefl, ↓reduceIte, Nat.zero_mul, Nat.add_zero] at hR0 ⊢
    have hR0' : 2 * c3 < s0 := by omega
    have ⟨hd0, hm0⟩ := hDivMod c0 s0 _ hs0 hR0'
    rw [hd0, hm0]; simp
  · have hs0z : s0 = 0 := by omega
    have hc0z : c0 = 0 := h0 hs0z
    obtain ⟨h12, hR1⟩ := hDom1 hs1
    have hR2 := hDom2 hs2
    subst hs0z; subst hc0z
    have hn3 : ¬ (s1 < s2) := by omega
    dsimp only; simp only [hs1, hs2, hn3, Nat.lt_irrefl, ↓reduceIte, Nat.zero_mul, Nat.zero_add] at hR1 ⊢
    have hA1 : c1 * s1 + c2 * s2 + 2 * c3 = c1 * s1 + (c2 * s2 + 2 * c3) := by omega
    have ⟨hd1, hm1⟩ := hDivMod c1 s1 _ hs1 hR1
    have ⟨hd2, hm2⟩ := hDivMod c2 s2 _ hs2 hR2
    rw [hA1, hd1, hm1, hd2, hm2]; simp
  · have hs0z : s0 = 0 := by omega
    have hs2z : s2 = 0 := by omega
    have hc0z : c0 = 0 := h0 hs0z
    have hc2z : c2 = 0 := h2 hs2z
    obtain ⟨_, hR1⟩ := hDom1 hs1
    subst hs0z; subst hs2z; subst hc0z; subst hc2z
    have hn3 : ¬ (s1 < 0) := by omega
    dsimp only; simp only [hs1, hn3, Nat.lt_irrefl, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.add_zero] at hR1 ⊢
    have ⟨hd1, hm1⟩ := hDivMod c1 s1 _ hs1 hR1
    rw [hd1, hm1]; simp
  · have hs0z : s0 = 0 := by omega
    have hs1z : s1 = 0 := by omega
    have hc0z : c0 = 0 := h0 hs0z
    have hc1z : c1 = 0 := h1 hs1z
    have hR2 := hDom2 hs2
    subst hs0z; subst hs1z; subst hc0z; subst hc1z
    dsimp only; simp only [hs2, Nat.lt_irrefl, ↓reduceIte, Nat.zero_mul, Nat.zero_add]
    have ⟨hd2, hm2⟩ := hDivMod c2 s2 _ hs2 hR2
    rw [hd2, hm2]; simp
  · have hs0z : s0 = 0 := by omega
    have hs1z : s1 = 0 := by omega
    have hs2z : s2 = 0 := by omega
    have hc0z : c0 = 0 := h0 hs0z
    have hc1z : c1 = 0 := h1 hs1z
    have hc2z : c2 = 0 := h2 hs2z
    subst hs0z; subst hs1z; subst hs2z; subst hc0z; subst hc1z; subst hc2z
    dsimp only; simp

/-- Left-inverse theorem for `viewCopyInverse` under mixed-radix outer strides:
    proves `viewCopyInverse cp (viewCopyDstByte cp inN inC inH inW) = some (inN, inC, inH, inW)`
    for BOTH `transposeCW = false` and `transposeCW = true`! -/
theorem viewCopyInverse_of_radix (cp : ViewCopy) (inN inC inH inW : Nat)
    (hn : inN < cp.n) (hc : inC < cp.c) (hh : inH < cp.h) (hw : inW < cp.w)
    (hRadix :
      let (d0, d1, d2) := if cp.transposeCW then (cp.n, cp.w, cp.h) else (cp.n, cp.c, cp.h)
      let (_, c1, c2, c3) := if cp.transposeCW then (inN, inW, inH, inC) else (inN, inC, inH, inW)
      let s0 := if d0 > 1 then cp.outNStride else 0
      let s1 := if d1 > 1 then cp.outPlaneStride else 0
      let s2 := if d2 > 1 then cp.outRowStride else 0
      (d0 > 1 → s0 > 0) ∧ (d1 > 1 → s1 > 0) ∧ (d2 > 1 → s2 > 0) ∧
      (s0 > 0 → s0 > s1 ∧ s0 > s2 ∧ c1 * s1 + c2 * s2 + 2 * c3 < s0) ∧
      (s1 > 0 → s1 > s2 ∧ c2 * s2 + 2 * c3 < s1) ∧
      (s2 > 0 → 2 * c3 < s2)) :
    viewCopyInverse cp (viewCopyDstByte cp inN inC inH inW) = some (inN, inC, inH, inW) := by
  cases hTr : cp.transposeCW
  · simp only [hTr, Bool.false_eq_true, ↓reduceIte] at hRadix
    obtain ⟨hp0, hp1, hp2, hd0, hd1, hd2⟩ := hRadix
    let s0 := if cp.n > 1 then cp.outNStride else 0
    let s1 := if cp.c > 1 then cp.outPlaneStride else 0
    let s2 := if cp.h > 1 then cp.outRowStride else 0
    have hz0 : s0 = 0 → inN = 0 := fun h => by
      by_cases hn1 : cp.n > 1; · have := hp0 hn1; omega
      · omega
    have hz1 : s1 = 0 → inC = 0 := fun h => by
      by_cases hc1 : cp.c > 1; · have := hp1 hc1; omega
      · omega
    have hz2 : s2 = 0 → inH = 0 := fun h => by
      by_cases hh1 : cp.h > 1; · have := hp2 hh1; omega
      · omega
    have hDstEq : viewCopyDstByte cp inN inC inH inW = cp.outOff + (inN * s0 + inC * s1 + inH * s2 + 2 * inW) := by
      unfold viewCopyDstByte
      simp only [hTr, Bool.false_eq_true, ↓reduceIte]
      have e0 := (mul_if_gt_one (st := cp.outNStride) hn).symm
      have e1 := (mul_if_gt_one (st := cp.outPlaneStride) hc).symm
      have e2 := (mul_if_gt_one (st := cp.outRowStride) hh).symm
      dsimp only [s0, s1, s2]; omega
    have hP := peel3_exact s0 s1 s2 inN inC inH inW hz0 hz1 hz2 hd0 hd1 hd2
    unfold viewCopyInverse
    have hGe : ¬ (viewCopyDstByte cp inN inC inH inW < cp.outOff) := by rw [hDstEq]; omega
    have hSub : viewCopyDstByte cp inN inC inH inW - cp.outOff = inN * s0 + inC * s1 + inH * s2 + 2 * inW := by
      rw [hDstEq]; omega
    simp only [hGe, ↓reduceIte, hTr, Bool.false_eq_true, hSub]
    change (let (rem3, cN, cP, cH) := peel3Strides s0 s1 s2 (inN * s0 + inC * s1 + inH * s2 + 2 * inW); _) = _
    rw [hP]
    dsimp only
    have hEv : (2 * inW % 2 != 0) = false := by simp
    have hD2 : 2 * inW / 2 = inW := by omega
    simp only [hEv, Bool.false_eq_true, ↓reduceIte, hD2, hn, hc, hh, hw, decide_true, beq_self_eq_true, Bool.and_self]
  · simp only [hTr, ↓reduceIte] at hRadix
    obtain ⟨hp0, hp1, hp2, hd0, hd1, hd2⟩ := hRadix
    let s0 := if cp.n > 1 then cp.outNStride else 0
    let s1 := if cp.w > 1 then cp.outPlaneStride else 0
    let s2 := if cp.h > 1 then cp.outRowStride else 0
    have hz0 : s0 = 0 → inN = 0 := fun h => by
      by_cases hn1 : cp.n > 1; · have := hp0 hn1; omega
      · omega
    have hz1 : s1 = 0 → inW = 0 := fun h => by
      by_cases hw1 : cp.w > 1; · have := hp1 hw1; omega
      · omega
    have hz2 : s2 = 0 → inH = 0 := fun h => by
      by_cases hh1 : cp.h > 1; · have := hp2 hh1; omega
      · omega
    have hDstEq : viewCopyDstByte cp inN inC inH inW = cp.outOff + (inN * s0 + inW * s1 + inH * s2 + 2 * inC) := by
      unfold viewCopyDstByte
      simp only [hTr, ↓reduceIte]
      have e0 := (mul_if_gt_one (st := cp.outNStride) hn).symm
      have e1 := (mul_if_gt_one (st := cp.outPlaneStride) hw).symm
      have e2 := (mul_if_gt_one (st := cp.outRowStride) hh).symm
      dsimp only [s0, s1, s2]; omega
    have hP := peel3_exact s0 s1 s2 inN inW inH inC hz0 hz1 hz2 hd0 hd1 hd2
    unfold viewCopyInverse
    have hGe : ¬ (viewCopyDstByte cp inN inC inH inW < cp.outOff) := by rw [hDstEq]; omega
    have hSub : viewCopyDstByte cp inN inC inH inW - cp.outOff = inN * s0 + inW * s1 + inH * s2 + 2 * inC := by
      rw [hDstEq]; omega
    simp only [hGe, ↓reduceIte, hTr, hSub]
    change (let (rem3, cN, cP, cH) := peel3Strides s0 s1 s2 (inN * s0 + inW * s1 + inH * s2 + 2 * inC); _) = _
    rw [hP]
    dsimp only
    have hEv : (2 * inC % 2 != 0) = false := by simp
    have hD2 : 2 * inC / 2 = inC := by omega
    simp only [hEv, Bool.false_eq_true, ↓reduceIte, hD2, hn, hc, hh, hw, decide_true, beq_self_eq_true, Bool.and_self]

/-- Single-coordinate source lookup through `ViewCopy` DRAM byte addressing:
    maps output coordinate `(on, oc, oh, ow)` of `outSh` via `dramByteOffset4D → viewCopyInverse → viewCopySrcByte → decodeDramByteOffset4D`
    to the exact input coordinate `(sn, sc, sh, sw)` in `inSh`. -/
def viewCopyLookupCoord (inSh outSh : Shape4D) (cp : ViewCopy) (on oc oh ow : Nat) :
    Option (Nat × Nat × Nat × Nat) :=
  let dstByte := dramByteOffset4D outSh on oc oh ow
  match viewCopyInverse cp dstByte with
  | none => none
  | some (inN, inC, inH, inW) =>
    decodeDramByteOffset4D inSh (viewCopySrcByte cp inN inC inH inW)

/-- Faithful DRAM-stride tensor evaluator for single-input `.dmaView` (`planSlice`, `planReshape`,
    W-preserving & T-mode `planTranspose`, `planTransposeScratch`, `planMatmulScratchTranspose`,
    `const_anchor`, `halo_slice`, `w_slice`). -/
def evalViewCopyTensor {α : Type} [ScalarField α]
    (inSh outSh : Shape4D) (cp : ViewCopy) (xT : TensorVal α) : Option (TensorVal α) :=
  if xT.shape == inSh.toArray.toList &&
     inSh.n > 0 && inSh.c > 0 && inSh.h > 0 && inSh.w > 0 &&
     outSh.n > 0 && outSh.c > 0 && outSh.h > 0 && outSh.w > 0 then
    let outList := outSh.toArray.toList
    let totalOut := shapeProd outList
    let allValid := (List.range totalOut).all fun flatIdx =>
      let cs := unflatten outList flatIdx
      (viewCopyLookupCoord inSh outSh cp (cs.getD 0 0) (cs.getD 1 0) (cs.getD 2 0) (cs.getD 3 0)).isSome
    if allValid then
      some {
        shape := outList
        data := fun outIdx =>
          let cs := unflatten outList outIdx.val
          match viewCopyLookupCoord inSh outSh cp (cs.getD 0 0) (cs.getD 1 0) (cs.getD 2 0) (cs.getD 3 0) with
          | some (sn, sc, sh, sw) =>
            let inIdx := flatIndex inSh.toArray.toList [sn, sc, sh, sw]
            if hlt : inIdx < shapeProd xT.shape then xT.data ⟨inIdx, hlt⟩ else zero
          | none => zero
      }
    else none
  else none

/-- Faithful strip-output evaluator for `Cascade.unrollWStripCascade`'s `w_stitch` `.dmaView`:
    validates `cp.outOff = 2 * w0`, `cp.outPlaneStride`, and `viewCopyLookupCoord` at destination column
    `w0 + ow` inside `desc.outShape = [1, C, 1, wFull]`, producing the verified `[1, C, 1, curW]` strip! -/
def evalWStitchStripTensor {α : Type} [ScalarField α]
    (inSh outSh : Shape4D) (cp : ViewCopy) (outTySh : List Nat) (xT : TensorVal α) :
    Option (TensorVal α) :=
  if xT.shape == inSh.toArray.toList &&
     outTySh == [1, cp.c, 1, cp.w] &&
     !cp.transposeCW && cp.n == 1 && cp.h == 1 && cp.c > 0 && cp.w > 0 &&
     inSh.n == 1 && inSh.c == cp.c && inSh.h == 1 && inSh.w == cp.w &&
     outSh.n == 1 && outSh.c == cp.c && outSh.h == 1 &&
     cp.outOff % 2 == 0 && cp.outOff / 2 + cp.w ≤ outSh.w then
    let w0 := cp.outOff / 2
    let stripList := [1, cp.c, 1, cp.w]
    let allValid := (List.range (shapeProd stripList)).all fun flatIdx =>
      let cs := unflatten stripList flatIdx
      (viewCopyLookupCoord inSh outSh cp 0 (cs.getD 1 0) 0 (w0 + cs.getD 3 0)).isSome
    if allValid then
      some {
        shape := stripList
        data := fun outIdx =>
          let cs := unflatten stripList outIdx.val
          match viewCopyLookupCoord inSh outSh cp 0 (cs.getD 1 0) 0 (w0 + cs.getD 3 0) with
          | some (sn, sc, sh, sw) =>
            let inIdx := flatIndex inSh.toArray.toList [sn, sc, sh, sw]
            if hlt : inIdx < shapeProd xT.shape then xT.data ⟨inIdx, hlt⟩ else zero
          | none => zero
      }
    else none
  else none

/-- Full W-axis surface scatter semantics for `Cascade.unrollWStripCascade` (`w_stitch` strips
    written at `dstBaseOff = 2 * w0` into shared output surface `[1, C, 1, wFull]`). -/
def evalWStitchSurface {α : Type} [ScalarField α]
    (origOutSh : Shape4D) (strips : List (ViewCopy × TensorVal α)) : TensorVal α :=
  mkTensor4D origOutSh.c 1 origOutSh.w fun oc _ ox =>
    let dstByte := dramByteOffset4D origOutSh 0 oc 0 ox
    match strips.findSome? fun (cp, st) =>
      match viewCopyInverse cp dstByte with
      | some (_, inC, _, inW) =>
        some (read4D st cp.c 1 cp.w inC 0 inW)
      | none => none with
    | some v => v
    | none => zero

/-- Exact head-major slice lookup for `LayoutSelect`'s `matmul_join` (`heads > 1, m > 16`). -/
def evalMatmulJoinLookup {α : Type} (heads : Nat) :
    List (TensorVal α) → Nat → Option (TensorVal α × Nat × Nat)
  | [], _ => none
  | t :: rest, i =>
    let cTot := t.shape.getD 1 0
    if heads == 0 || cTot % heads != 0 then none
    else
      let mi := cTot / heads
      if i < mi then some (t, mi, i)
      else evalMatmulJoinLookup heads rest (i - mi)

/-- Faithful head-major join evaluator for `LayoutSelect`'s `matmul_join` (`concatAxis? = some 1`,
    `batchN = heads > 1`): interleaves `[1, heads * mi, 1, n]` M-slices into `[1, heads * totalM, 1, n]`
    matching `Matmul.lean:476` (`resDmaNStride = totalM * rowBN`) and `evalCore`! -/
def evalMatmulJoin {α : Type} [ScalarField α] (heads : Nat)
    (ins : List (TensorVal α)) (outSh : Shape4D) : Option (TensorVal α) :=
  if heads == 0 || ins.isEmpty || outSh.n != 1 || outSh.h != 1 || outSh.w == 0 || outSh.c % heads != 0 then
    none
  else
    let totalM := outSh.c / heads
    if totalM == 0 then none
    else
      let allOk := ins.all fun t =>
        match t.shape with
        | [1, ci, 1, wi] => wi == outSh.w && ci > 0 && ci % heads == 0
        | _ => false
      let sumM := ins.foldl (fun acc t => acc + t.shape.getD 1 0 / heads) 0
      if allOk && sumM == totalM then
        some (mkTensor4D outSh.c 1 outSh.w fun hm _ j =>
          let hd := hm / totalM
          let i := hm % totalM
          match evalMatmulJoinLookup heads ins i with
          | some (srcT, mi, localI) =>
            read4D srcT (heads * mi) 1 outSh.w (hd * mi + localI) 0 j
          | none => zero)
      else none

/-- Exact 4D `unflatten` inverse on arbitrary `[N, C, H, W]` (`N ≥ 1`). -/
theorem unflatten_4d_gen (N C H W n c y x : Nat)
    (hn : n < N) (hc : c < C) (hy : y < H) (hx : x < W) :
    unflatten [N, C, H, W] (flatIndex [N, C, H, W] [n, c, y, x]) = [n, c, y, x] := by
  have hW : W > 0 := by omega
  have hHW : H * W > 0 := Nat.mul_pos (by omega) hW
  have hCHW : C * (H * W) > 0 := Nat.mul_pos (by omega) hHW
  have hYW : y * W + x < H * W := by
    have h1 : (y + 1) * W ≤ H * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hy)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hCYW : c * (H * W) + (y * W + x) < C * (H * W) := by
    have h1 : (c + 1) * (H * W) ≤ C * (H * W) := Nat.mul_le_mul_right (H * W) (Nat.succ_le_of_lt hc)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hFl : flatIndex [N, C, H, W] [n, c, y, x] = n * (C * (H * W)) + (c * (H * W) + (y * W + x)) := by
    simp [flatIndex, shapeProd]
  rw [hFl]
  have hDiv0 : (n * (C * (H * W)) + (c * (H * W) + (y * W + x))) / (C * (H * W)) = n := by
    rw [Nat.mul_comm n (C * (H * W)), Nat.mul_add_div hCHW, Nat.div_eq_of_lt hCYW, Nat.add_zero]
  have hMod0 : (n * (C * (H * W)) + (c * (H * W) + (y * W + x))) % (C * (H * W)) = c * (H * W) + (y * W + x) := by
    rw [Nat.mul_comm n (C * (H * W)), Nat.mul_add_mod, Nat.mod_eq_of_lt hCYW]
  have hDiv1 : (c * (H * W) + (y * W + x)) / (H * W) = c := by
    rw [Nat.mul_comm c (H * W), Nat.mul_add_div hHW, Nat.div_eq_of_lt hYW, Nat.add_zero]
  have hMod1 : (c * (H * W) + (y * W + x)) % (H * W) = y * W + x := by
    rw [Nat.mul_comm c (H * W), Nat.mul_add_mod, Nat.mod_eq_of_lt hYW]
  have hDiv2 : (y * W + x) / W = y := by
    rw [Nat.mul_comm y W, Nat.mul_add_div hW, Nat.div_eq_of_lt hx, Nat.add_zero]
  have hMod2 : (y * W + x) % W = x := by
    rw [Nat.mul_comm y W, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  have _ := hn
  simp only [unflatten, shapeProd, Nat.mul_one, hDiv0, hMod0, hDiv1, hMod1, hDiv2, hMod2, Nat.div_one]

/-- Flat index bound for arbitrary 4D `[N, C, H, W]`. -/
theorem flat4D_gen_lt (N C H W n c y x : Nat) (hn : n < N) (hc : c < C) (hy : y < H) (hx : x < W) :
    flatIndex [N, C, H, W] [n, c, y, x] < shapeProd [N, C, H, W] := by
  simp only [flatIndex, shapeProd, Nat.mul_one, Nat.add_zero]
  have hYW : y * W + x < H * W := by
    have h1 : (y + 1) * W ≤ H * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hy)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hCYW : c * (H * W) + (y * W + x) < C * (H * W) := by
    have h1 : (c + 1) * (H * W) ≤ C * (H * W) := Nat.mul_le_mul_right (H * W) (Nat.succ_le_of_lt hc)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hN : (n + 1) * (C * (H * W)) ≤ N * (C * (H * W)) :=
    Nat.mul_le_mul_right (C * (H * W)) (Nat.succ_le_of_lt hn)
  rw [Nat.add_mul, Nat.one_mul] at hN; omega

/-- Reusable characterization of `evalViewCopyTensor`: given a coordinate map `srcOf` matching
    `viewCopyLookupCoord` on every in-bounds `(on, oc, oh, ow)`, `evalViewCopyTensor` succeeds
    and reads the exact `xT` element at `srcOf on oc oh ow`! -/
theorem evalViewCopyTensor_of_lookup {α : Type} [ScalarField α]
    (inSh outSh : Shape4D) (cp : ViewCopy) (xT : TensorVal α)
    (srcOf : Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat)
    (hInSh : xT.shape = inSh.toArray.toList)
    (hInPos : inSh.n > 0 ∧ inSh.c > 0 ∧ inSh.h > 0 ∧ inSh.w > 0)
    (hOutPos : outSh.n > 0 ∧ outSh.c > 0 ∧ outSh.h > 0 ∧ outSh.w > 0)
    (hLookup : ∀ on oc oh ow, on < outSh.n → oc < outSh.c → oh < outSh.h → ow < outSh.w →
      viewCopyLookupCoord inSh outSh cp on oc oh ow = some (srcOf on oc oh ow))
    (hSrcBounds : ∀ on oc oh ow, on < outSh.n → oc < outSh.c → oh < outSh.h → ow < outSh.w →
      let (sn, sc, sh, sw) := srcOf on oc oh ow
      sn < inSh.n ∧ sc < inSh.c ∧ sh < inSh.h ∧ sw < inSh.w) :
    ∃ r, evalViewCopyTensor inSh outSh cp xT = some r ∧
      r.shape = outSh.toArray.toList ∧
      ∀ on oc oh ow, on < outSh.n → oc < outSh.c → oh < outSh.h → ow < outSh.w →
        let outIdx := flatIndex outSh.toArray.toList [on, oc, oh, ow]
        let (sn, sc, sh, sw) := srcOf on oc oh ow
        let inIdx := flatIndex inSh.toArray.toList [sn, sc, sh, sw]
        ∀ (hOutLt : outIdx < shapeProd r.shape) (hInLt : inIdx < shapeProd xT.shape),
          r.data ⟨outIdx, hOutLt⟩ = xT.data ⟨inIdx, hInLt⟩ := by
  have hCond : (xT.shape == inSh.toArray.toList &&
      decide (inSh.n > 0) && decide (inSh.c > 0) && decide (inSh.h > 0) && decide (inSh.w > 0) &&
      decide (outSh.n > 0) && decide (outSh.c > 0) && decide (outSh.h > 0) && decide (outSh.w > 0)) = true := by
    simp [hInSh, hInPos, hOutPos]
  have hOutList : outSh.toArray.toList = [outSh.n, outSh.c, outSh.h, outSh.w] := rfl
  have hValid : ((List.range (shapeProd outSh.toArray.toList)).all fun flatIdx =>
      let cs := unflatten outSh.toArray.toList flatIdx
      (viewCopyLookupCoord inSh outSh cp (cs.getD 0 0) (cs.getD 1 0) (cs.getD 2 0) (cs.getD 3 0)).isSome) = true := by
    rw [List.all_eq_true]
    intro flatIdx hMem
    rw [List.mem_range, hOutList] at hMem
    have hProd : shapeProd [outSh.n, outSh.c, outSh.h, outSh.w] = outSh.n * (outSh.c * (outSh.h * outSh.w)) := by
      simp [shapeProd]
    rw [hProd] at hMem
    have hHW : outSh.h * outSh.w > 0 := Nat.mul_pos hOutPos.2.2.1 hOutPos.2.2.2
    have hCHW : outSh.c * (outSh.h * outSh.w) > 0 := Nat.mul_pos hOutPos.2.1 hHW
    let on := flatIdx / (outSh.c * (outSh.h * outSh.w))
    let rem1 := flatIdx % (outSh.c * (outSh.h * outSh.w))
    let oc := rem1 / (outSh.h * outSh.w)
    let rem2 := rem1 % (outSh.h * outSh.w)
    let oh := rem2 / outSh.w
    let ow := rem2 % outSh.w
    have hon : on < outSh.n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hMem)
    have hr1 : rem1 < outSh.c * (outSh.h * outSh.w) := Nat.mod_lt flatIdx hCHW
    have hoc : oc < outSh.c := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hr1)
    have hr2 : rem2 < outSh.h * outSh.w := Nat.mod_lt rem1 hHW
    have hoh : oh < outSh.h := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hr2)
    have how : ow < outSh.w := Nat.mod_lt rem2 hOutPos.2.2.2
    have hUnf : unflatten outSh.toArray.toList flatIdx = [on, oc, oh, ow] := by
      rw [hOutList]
      simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_one]
      rfl
    rw [hUnf]
    change (viewCopyLookupCoord inSh outSh cp on oc oh ow).isSome = true
    rw [hLookup on oc oh ow hon hoc hoh how]; rfl
  unfold evalViewCopyTensor
  simp only [hCond, ↓reduceIte, hValid]
  refine ⟨_, rfl, rfl, fun on oc oh ow hn hc hh hw hOutLt hInLt => ?_⟩
  dsimp only
  have hUnf : unflatten outSh.toArray.toList (flatIndex outSh.toArray.toList [on, oc, oh, ow]) = [on, oc, oh, ow] := by
    rw [hOutList]; exact unflatten_4d_gen outSh.n outSh.c outSh.h outSh.w on oc oh ow hn hc hh hw
  rw [hUnf]
  change (match viewCopyLookupCoord inSh outSh cp on oc oh ow with
    | some (sn, sc, sh, sw) =>
      let inIdx := flatIndex inSh.toArray.toList [sn, sc, sh, sw]
      if hlt : inIdx < shapeProd xT.shape then xT.data ⟨inIdx, hlt⟩ else zero
    | none => zero) = _
  rw [hLookup on oc oh ow hn hc hh hw]
  dsimp only
  have _ := hSrcBounds on oc oh ow hn hc hh hw
  have hInLt' : flatIndex inSh.toArray.toList [(srcOf on oc oh ow).1, (srcOf on oc oh ow).2.1,
      (srcOf on oc oh ow).2.2.1, (srcOf on oc oh ow).2.2.2] < shapeProd xT.shape := hInLt
  simp only [hInLt', ↓reduceDIte]

/-- Exact 4D value-semantic evaluation of ALL 5 `AneOp` families (`neConv`, `neAct`, `neMatmul`,
    `dmaView`, `pe`), using exact DRAM-stride `ViewCopy` semantics for `.dmaView` (slices, arbitrary
    W-preserving & T-mode transposes, batched `matmul_trA`/`matmul_trB`, head-major `matmul_join`,
    reshapes, and `w_stitch`) and strict output-shape checking on `.pe (.reduce ...)`! -/
def evalAneOpCore {α : Type} [ScalarField α] (ops : ScalarOps α)
    (decodeConvWeight : WeightData → Nat → Nat → Nat → Nat → Option (Nat → Nat → Nat → Nat → α))
    (decodeBias : Option ByteArray → Nat → Option (Option (Nat → α)))
    (op : AneOp) (ins : List (TensorVal α)) (outTys : List TensorType) : Option (List (TensorVal α)) :=
  match op, outTys with
  | .neConv kh kw sh sw pad mode cin cout weight bias act _ _ _, [outTy] =>
    match ins, outTy.shape.toList with
    | [xT], [1, cOut, ho, wo] =>
      match xT.shape with
      | [1, cIn, h, w] =>
        if cIn == cin && cOut == cout then
          let groups := match mode with
            | .dense => 1
            | .depthwise => cin
            | .grouped g => g
          let cinG := cin / groups
          let coutG := cout / groups
          let (pt, pl) := match pad with
            | .valid => (0, 0)
            | .same =>
              let padH := if (ho - 1) * sh + kh > h then (ho - 1) * sh + kh - h else 0
              let padW := if (wo - 1) * sw + kw > w then (wo - 1) * sw + kw - w else 0
              (padH / 2, padW / 2)
            | .strip ptS _pbS =>
              let padW := if (wo - 1) * sw + kw > w then (wo - 1) * sw + kw - w else 0
              (ptS, padW / 2)
          match decodeConvWeight weight cout cinG kh kw, decodeBias bias cout with
          | some wFn, some bFn? =>
            some [evalConvTensor4D ops h w cinG cout coutG ho wo kh kw sh sw pt pl
              (fun c y x => read4D xT cin h w c y x) wFn bFn? act]
          | _, _ => none
        else none
      | _ => none
    | _, _ => none

  | .neAct kind _ _, [outTy] =>
    match kind, ins, outTy.shape.toList with
    | .act spec, [xT], _ =>
      some [mapTensor (applyNeAct ops spec) xT]
    | .channelReduce rop, [xT], [1, 1, ho, wo] =>
      match xT.shape with
      | [1, cIn, h, w] =>
        if h == ho && w == wo then
          some [mkTensor4D 1 ho wo fun _ y x =>
            evalReduce1D ops rop zero cIn fun c => read4D xT cIn h w c y x]
        else none
      | _ => none
    | .nePool pkind kh kw sh sw pad excl, [xT], [1, cOut, ho, wo] =>
      match xT.shape with
      | [1, cIn, h, w] =>
        if cIn == cOut then
          match poolAxisGeom h kh sh pad true, poolAxisGeom w kw sw pad false with
          | .ok gh, .ok gw =>
            some [mkTensor4D cOut ho wo fun c oy ox =>
              evalPool2DElem ops pkind h w kh kw sh sw gh.padBefore gw.padBefore excl
                (fun ch y x => read4D xT cIn h w ch y x) c oy ox]
          | _, _ => none
        else none
      | _ => none
    | _, _, _ => none

  | .neMatmul heads m k n trA trB scaleBits mOffset totalM, [outTy] =>
    match ins, outTy.shape.toList with
    | [aT, bT], [1, cOut, 1, wOut] =>
      if cOut == heads * m && wOut == n then
        let totM := if totalM == 0 then m else totalM
        let getA := fun hd row col =>
          let (r, c) := if trA then (col, row) else (row, col)
          let cDim := if trA then heads * k else heads * totM
          let wDim := if trA then totM else k
          read4D aT cDim 1 wDim (hd * (if trA then k else totM) + r) 0 c
        let getB := fun hd row col =>
          let (r, c) := if trB then (col, row) else (row, col)
          let cDim := if trB then heads * n else heads * k
          let wDim := if trB then k else n
          read4D bT cDim 1 wDim (hd * (if trB then n else k) + r) 0 c
        some [mkTensor4D (heads * m) 1 n fun hm _ j =>
          let hd := hm / m
          let i := hm % m
          evalMatmulElem k false false (ops.f16Val scaleBits) getA getB hd (mOffset + i) j]
      else none
    | _, _ => none

  | .dmaView desc _, [outTy] =>
    match desc.concatAxis? with
    | some ax =>
      if ax == 1 && desc.batchN > 1 then
        (evalMatmulJoin desc.batchN ins desc.outShape).map fun r => [r]
      else
        (evalConcat ax ins).map fun r => [r]
    | none =>
      match ins with
      | [xT] =>
        let cp := desc.toViewCopy
        if desc.outShape.toArray.toList == outTy.shape.toList then
          (evalViewCopyTensor desc.inShape desc.outShape cp xT).map fun r => [r]
        else
          (evalWStitchStripTensor desc.inShape desc.outShape cp outTy.shape.toList xT).map fun r => [r]
      | _ => none

  | .pe peOp _, [outTy] =>
    match peOp, ins, outTy.shape.toList with
    | .unary u, [xT], _ =>
      some [mapTensor (evalPeUnaryScalar ops u) xT]
    | .binary b rev, [aT, bT], outSh =>
      (evalBinaryBroadcast (evalPeBinaryScalar ops b rev) outSh aT bT).map fun r => [r]
    | .pool pkind kh kw sh sw pad excl, [xT], [1, cOut, ho, wo] =>
      match xT.shape with
      | [1, cIn, h, w] =>
        if cIn == cOut then
          match poolAxisGeom h kh sh pad true, poolAxisGeom w kw sw pad false with
          | .ok gh, .ok gw =>
            some [mkTensor4D cOut ho wo fun c oy ox =>
              evalPool2DElem ops pkind h w kh kw sh sw gh.padBefore gw.padBefore excl
                (fun ch y x => read4D xT cIn h w ch y x) c oy ox]
          | _, _ => none
        else none
      | _ => none
    | .reduce rop axes eps, [xT], [1, cOut, hOut, wOut] =>
      match xT.shape with
      | [1, cIn, hIn, wIn] =>
        let expC := if axes.reduceC then 1 else cIn
        let expH := if axes.reduceH then 1 else hIn
        let expW := if axes.reduceW then 1 else wIn
        if cIn > 0 && hIn > 0 && wIn > 0 && cOut == expC && hOut == expH && wOut == expW then
          let cStep := if axes.reduceC then cIn else 1
          let hStep := if axes.reduceH then hIn else 1
          let wStep := if axes.reduceW then wIn else 1
          let nTot := cStep * (hStep * wStep)
          some [mkTensor4D cOut hOut wOut fun oc oy ox =>
            evalReduce1D ops rop (ops.f16Val eps) nTot fun idx =>
              let dc := idx / (hStep * wStep)
              let rem := idx % (hStep * wStep)
              let dh := rem / wStep
              let dw := rem % wStep
              let ic := if axes.reduceC then dc else oc
              let iy := if axes.reduceH then dh else oy
              let ix := if axes.reduceW then dw else ox
              read4D xT cIn hIn wIn ic iy ix]
        else none
      | _ => none
    | _, _, _ => none

  | _, _ => none

/-- `OpSemantics AneOp α` built from `evalAneOpCore`, with proven output-arity preservation. -/
def mkAneSemantics {α : Type} [ScalarField α] (ops : ScalarOps α)
    (decodeConvWeight : WeightData → Nat → Nat → Nat → Nat → Option (Nat → Nat → Nat → Nat → α))
    (decodeBias : Option ByteArray → Nat → Option (Option (Nat → α))) :
    OpSemantics AneOp α where
  evalOp := evalAneOpCore ops decodeConvWeight decodeBias
  evalOp_len op ins outTys outs h := by
    cases op with
    | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      cases outTys with
      | nil => cases h
      | cons _ rest =>
        cases rest with
        | cons _ _ => cases h
        | nil =>
          dsimp only [evalAneOpCore] at h
          repeat (first | cases h | (split at h <;> try cases h))
          simp_all
    | neAct kind _ _ =>
      cases outTys with
      | nil => cases h
      | cons _ rest =>
        cases rest with
        | cons _ _ => cases h
        | nil =>
          dsimp only [evalAneOpCore] at h
          split at h
          · simp only [Option.some.injEq] at h; subst h; rfl
          · split at h
            · have hIteLen : ∀ {P : Prop} [Decidable P] {x : TensorVal α},
                  (if P then some [x] else none) = some outs → outs.length = 1 := by
                intro P _ x hEq; split at hEq <;> cases hEq; rfl
              exact hIteLen h
            · cases h
          · split at h
            · split at h
              · split at h
                · simp only [Option.some.injEq] at h; subst h; rfl
                · cases h
              · cases h
            · cases h
          · cases h
    | neMatmul _ _ _ _ _ _ _ _ _ =>
      cases outTys with
      | nil => cases h
      | cons _ rest =>
        cases rest with
        | cons _ _ => cases h
        | nil =>
          dsimp only [evalAneOpCore] at h
          split at h
          · split at h
            · simp only [Option.some.injEq] at h; subst h; rfl
            · cases h
          · cases h
    | dmaView desc _ =>
      cases outTys with
      | nil => cases h
      | cons outTy rest =>
        cases rest with
        | cons _ _ => cases h
        | nil =>
          dsimp only [evalAneOpCore] at h
          cases hAx : desc.concatAxis? with
          | some ax =>
            rw [hAx] at h
            dsimp only at h
            split at h <;> (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl)
          | none =>
            rw [hAx] at h
            cases ins with
            | nil => cases h
            | cons xT xs =>
              cases xs with
              | cons _ _ => cases h
              | nil =>
                dsimp only at h
                split at h <;> (simp only [Option.map_eq_some_iff] at h; obtain ⟨_, _, rfl⟩ := h; rfl)
    | pe peOp _ =>
      cases outTys with
      | nil => cases h
      | cons _ rest =>
        cases rest with
        | cons _ _ => cases h
        | nil =>
          dsimp only [evalAneOpCore] at h
          split at h
          · simp only [Option.some.injEq] at h; subst h; rfl
          · simp only [Option.map_eq_some_iff] at h
            obtain ⟨_, _, rfl⟩ := h; rfl
          · split at h
            · split at h
              · split at h
                · simp only [Option.some.injEq] at h; subst h; rfl
                · cases h
              · cases h
            · cases h
          · split at h
            · have hIteLen : ∀ {P : Prop} [Decidable P] {x : TensorVal α},
                  (if P then some [x] else none) = some outs → outs.length = 1 := by
                intro P _ x hEq; split at hEq <;> cases hEq; rfl
              exact hIteLen h
            · cases h
          · cases h

/-- Top-level L2 `evalAne` denotational graph evaluator. -/
def evalAne {α : Type} [ScalarField α] (ops : ScalarOps α)
    (decodeConvWeight : WeightData → Nat → Nat → Nat → Nat → Option (Nat → Nat → Nat → Nat → α))
    (decodeBias : Option ByteArray → Nat → Option (Option (Nat → α)))
    (g : SSAGraph AneOp) (env : Env α) : Option (Env α) :=
  evalGraph (mkAneSemantics ops decodeConvWeight decodeBias) g env

end Vane.Proofs.C5SemanticPasses
