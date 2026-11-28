import Vane.IR.Semantics
import Vane.IR.Passes.Decompose
import Vane.Ane.Types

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

-- ============================================================================
-- Section 1: Exact Algebraic Domain (`ScalarField α` + `Rat` Instance + `sumFin`)
-- ============================================================================

/-- Exact algebraic field typeclass for rounding-free denotational tensor semantics
    across L1 (`HighOp`, `CoreOp`) and L2 (`AneOp`). Instantiated concretely by `Rat`. -/
class ScalarField (α : Type) where
  zero : α
  one : α
  add : α → α → α
  neg : α → α
  mul : α → α → α
  inv : α → α
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  one_ne_zero : one ≠ zero

/-- Concrete kernel-clean exact rational (`Rat`) instance of `ScalarField`. -/
instance : ScalarField Rat where
  zero := 0
  one := 1
  add := (· + ·)
  neg := (- ·)
  mul := (· * ·)
  inv := Inv.inv
  add_comm := Rat.add_comm
  add_assoc := Rat.add_assoc
  zero_add := Rat.zero_add
  add_neg := Rat.add_neg_cancel
  mul_comm := Rat.mul_comm
  mul_assoc := Rat.mul_assoc
  one_mul := Rat.one_mul
  left_distrib := Rat.mul_add
  mul_inv_cancel := Rat.mul_inv_cancel
  inv_zero := Rat.inv_zero
  one_ne_zero := by decide

namespace ScalarField

variable {α : Type} [ScalarField α]

def sub (a b : α) : α := add a (neg b)
def div (a b : α) : α := mul a (inv b)

def ofNat : Nat → α
  | 0 => zero
  | n + 1 => add (ofNat n) one

theorem add_zero (a : α) : add a zero = a := by
  rw [add_comm, zero_add]

theorem neg_add (a : α) : add (neg a) a = zero := by
  rw [add_comm, add_neg]

theorem mul_one (a : α) : mul a one = a := by
  rw [mul_comm, one_mul]

theorem right_distrib (a b c : α) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_comm (a b c : α) : add a (add b c) = add b (add a c) := by
  rw [← add_assoc, add_comm a b, add_assoc]

theorem mul_left_comm (a b c : α) : mul a (mul b c) = mul b (mul a c) := by
  rw [← mul_assoc, mul_comm a b, mul_assoc]

theorem add_right_cancel {a b c : α} (h : add a c = add b c) : a = b := by
  have h1 : add (add a c) (neg c) = add (add b c) (neg c) := congrArg (fun x => add x (neg c)) h
  rw [add_assoc, add_assoc, add_neg, add_zero, add_zero] at h1
  exact h1

theorem mul_zero (a : α) : mul a zero = zero := by
  apply add_right_cancel (c := mul a zero)
  rw [← left_distrib, zero_add, zero_add]

theorem zero_mul (a : α) : mul zero a = zero := by
  rw [mul_comm, mul_zero]

theorem neg_unique {a b : α} (h : add a b = zero) : b = neg a := by
  apply add_right_cancel (c := a)
  rw [add_comm b a, h, neg_add]

theorem neg_zero : neg (zero : α) = zero :=
  (neg_unique (zero_add zero)).symm

theorem neg_neg (a : α) : neg (neg a) = a :=
  (neg_unique (neg_add a)).symm

theorem mul_neg (a b : α) : mul a (neg b) = neg (mul a b) := by
  apply neg_unique
  rw [← left_distrib, add_neg, mul_zero]

theorem neg_mul (a b : α) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_one_mul (a : α) : mul (neg one) a = neg a := by
  rw [neg_mul, one_mul]

theorem mul_neg_one (a : α) : mul a (neg one) = neg a := by
  rw [mul_comm, neg_one_mul]

theorem sub_self (a : α) : sub a a = zero := add_neg a

theorem sub_zero (a : α) : sub a zero = a := by
  unfold sub; rw [neg_zero, add_zero]

theorem zero_sub (a : α) : sub zero a = neg a := by
  unfold sub; rw [zero_add]

theorem add_sub_cancel (a b : α) : sub (add a b) b = a := by
  unfold sub; rw [add_assoc, add_neg, add_zero]

theorem sub_add_cancel (a b : α) : add (sub a b) b = a := by
  unfold sub; rw [add_assoc, neg_add, add_zero]

theorem mul_sub (a b c : α) : mul a (sub b c) = sub (mul a b) (mul a c) := by
  unfold sub; rw [left_distrib, mul_neg]

theorem sub_mul (a b c : α) : mul (sub a b) c = sub (mul a c) (mul b c) := by
  unfold sub; rw [right_distrib, neg_mul]

theorem div_one (a : α) : div a one = a := by
  unfold div
  have hInv : inv (one : α) = one := by
    have h := mul_inv_cancel (one : α) one_ne_zero
    rwa [one_mul] at h
  rw [hInv, mul_one]

theorem div_mul_cancel (a b : α) (hb : b ≠ zero) : mul (div a b) b = a := by
  unfold div
  rw [mul_assoc, mul_comm (inv b) b, mul_inv_cancel b hb, mul_one]

theorem mul_div_assoc (a b c : α) : div (mul a b) c = mul a (div b c) := by
  unfold div; rw [mul_assoc]

theorem mul_div_right_comm (a b c : α) : mul (div a c) b = div (mul a b) c := by
  unfold div; rw [mul_assoc, mul_comm (inv c) b, ← mul_assoc]

/-- Finite indexed sum `∑_{i=0}^{n-1} f i` over any `ScalarField α`. -/
def sumFin : Nat → (Nat → α) → α
  | 0, _ => zero
  | n + 1, f => add (sumFin n f) (f n)

theorem sumFin_zero (f : Nat → α) : sumFin 0 f = zero := rfl

theorem sumFin_succ (n : Nat) (f : Nat → α) : sumFin (n + 1) f = add (sumFin n f) (f n) := rfl

theorem sumFin_congr (n : Nat) {f g : Nat → α} (h : ∀ i, i < n → f i = g i) :
    sumFin n f = sumFin n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumFin]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem sumFin_const_zero (n : Nat) : sumFin n (fun _ => (zero : α)) = zero := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumFin, ih, add_zero]

theorem sumFin_add (n : Nat) (f g : Nat → α) :
    sumFin n (fun i => add (f i) (g i)) = add (sumFin n f) (sumFin n g) := by
  induction n with
  | zero => simp only [sumFin, zero_add]
  | succ k ih =>
    simp only [sumFin, ih]
    rw [add_assoc, add_assoc, add_left_comm (sumFin k g) (f k) (g k)]

theorem sumFin_mul_left (n : Nat) (c : α) (f : Nat → α) :
    sumFin n (fun i => mul c (f i)) = mul c (sumFin n f) := by
  induction n with
  | zero => simp only [sumFin, mul_zero]
  | succ k ih => simp only [sumFin, ih, left_distrib]

theorem sumFin_mul_right (n : Nat) (f : Nat → α) (c : α) :
    sumFin n (fun i => mul (f i) c) = mul (sumFin n f) c := by
  induction n with
  | zero => simp only [sumFin, zero_mul]
  | succ k ih => simp only [sumFin, ih, right_distrib]

theorem sumFin_comm (m n : Nat) (f : Nat → Nat → α) :
    sumFin m (fun i => sumFin n (fun j => f i j)) =
    sumFin n (fun j => sumFin m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    symm
    exact sumFin_const_zero n
  | succ k ih =>
    simp only [sumFin, ih, sumFin_add]

theorem sumFin_split (a b : Nat) (f : Nat → α) :
    sumFin (a + b) f = add (sumFin a f) (sumFin b (fun j => f (a + j))) := by
  induction b with
  | zero => simp only [Nat.add_zero, sumFin, add_zero]
  | succ k ih =>
    rw [← Nat.add_assoc, sumFin_succ, ih, sumFin_succ, add_assoc]

/-- Kronecker-delta collapsing lemma: if `f i = 0` for all `i ≠ k` (`k < n`), then `sumFin n f = f k`. -/
theorem sumFin_single (n k : Nat) (hk : k < n) (f : Nat → α)
    (hZero : ∀ i, i < n → i ≠ k → f i = zero) :
    sumFin n f = f k := by
  induction n with
  | zero => omega
  | succ m ih =>
    simp only [sumFin]
    by_cases hkm : k = m
    · subst hkm
      have hPre : sumFin k f = zero := by
        rw [sumFin_congr k (g := fun _ => zero) (fun i hi => hZero i (Nat.lt_succ_of_lt hi) (by omega))]
        exact sumFin_const_zero k
      rw [hPre, zero_add]
    · have hkLt : k < m := by omega
      rw [ih hkLt (fun i hi hne => hZero i (Nat.lt_succ_of_lt hi) hne),
          hZero m (Nat.lt_succ_self m) (Ne.symm hkm), add_zero]

/-- Product-range summation: `∑_{i < a * b} f i = ∑_{q < a} ∑_{r < b} f (q * b + r)`. -/
theorem sumFin_prod (a b : Nat) (f : Nat → α) :
    sumFin (a * b) f = sumFin a (fun q => sumFin b (fun r => f (q * b + r))) := by
  induction a with
  | zero => simp only [Nat.zero_mul, sumFin]
  | succ k ih =>
    rw [Nat.add_mul, Nat.one_mul, sumFin_split, ih, sumFin_succ]

/-- Sum over a list of elements in `ScalarField α`. -/
def sumList : List α → α
  | [] => zero
  | x :: xs => add x (sumList xs)

theorem sumList_append (xs ys : List α) : sumList (xs ++ ys) = add (sumList xs) (sumList ys) := by
  induction xs with
  | nil => simp only [List.nil_append, sumList, zero_add]
  | cons x rest ih => simp only [List.cons_append, sumList, ih, add_assoc]

theorem sumList_const_zero {β : Type} (xs : List β) :
    sumList (xs.map fun _ => (zero : α)) = zero := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => simp only [List.map_cons, sumList, ih, zero_add]

theorem sumList_add {β : Type} (xs : List β) (f g : β → α) :
    sumList (xs.map fun x => add (f x) (g x)) =
    add (sumList (xs.map f)) (sumList (xs.map g)) := by
  induction xs with
  | nil => simp only [List.map_nil, sumList, zero_add]
  | cons x rest ih =>
    simp only [List.map_cons, sumList, ih]
    rw [add_assoc, add_assoc, add_left_comm (g x) (sumList (rest.map f)) (sumList (rest.map g))]

theorem sumList_mul_left {β : Type} (xs : List β) (c : α) (f : β → α) :
    sumList (xs.map fun x => mul c (f x)) = mul c (sumList (xs.map f)) := by
  induction xs with
  | nil => simp only [List.map_nil, sumList, mul_zero]
  | cons x rest ih => simp only [List.map_cons, sumList, ih, left_distrib]

theorem sumList_mul_right {β : Type} (xs : List β) (f : β → α) (c : α) :
    sumList (xs.map fun x => mul (f x) c) = mul (sumList (xs.map f)) c := by
  induction xs with
  | nil => simp only [List.map_nil, sumList, zero_mul]
  | cons x rest ih => simp only [List.map_cons, sumList, ih, right_distrib]

theorem sumList_single {β : Type} [DecidableEq β] (xs : List β) (k : β)
    (hNd : xs.Nodup) (hMem : k ∈ xs) (f : β → α)
    (hZero : ∀ x ∈ xs, x ≠ k → f x = zero) :
    sumList (xs.map f) = f k := by
  induction xs with
  | nil => cases hMem
  | cons hd tl ih =>
    have hNdCons := List.nodup_cons.mp hNd
    simp only [List.map_cons, sumList]
    rcases List.mem_cons.mp hMem with rfl | hTl
    · have hTlZero : sumList (tl.map f) = zero := by
        have hEq : tl.map f = tl.map (fun _ => (zero : α)) :=
          List.map_congr_left fun x hx =>
            hZero x (List.mem_cons_of_mem _ hx) (fun heq => hNdCons.1 (heq ▸ hx))
        rw [hEq]
        exact sumList_const_zero tl
      rw [hTlZero, add_zero]
    · have hHdNe : hd ≠ k := fun heq => hNdCons.1 (heq ▸ hTl)
      rw [hZero hd List.mem_cons_self hHdNe, zero_add]
      exact ih hNdCons.2 hTl (fun x hx hne => hZero x (List.mem_cons_of_mem _ hx) hne)

theorem sumFin_sumList_comm {β : Type} (n : Nat) (xs : List β) (f : Nat → β → α) :
    sumFin n (fun i => sumList (xs.map fun x => f i x)) =
    sumList (xs.map fun x => sumFin n (fun i => f i x)) := by
  induction n with
  | zero =>
    simp only [sumFin]
    symm
    exact sumList_const_zero xs
  | succ k ih =>
    simp only [sumFin, ih, sumList_add]

theorem sumList_congr {β : Type} (xs : List β) {f g : β → α} (h : ∀ x ∈ xs, f x = g x) :
    sumList (xs.map f) = sumList (xs.map g) := by
  rw [List.map_congr_left h]

end ScalarField

open ScalarField

/-- Exact transcendental, order, activation, and scalar-encoding hooks over any `ScalarField α`.
    Instantiated concretely on `Rat` via `ratScalarOps` below, guaranteeing full consistency
    and non-vacuity of all laws. -/
structure ScalarOps (α : Type) [ScalarField α] where
  abs : α → α
  maxOp : α → α → α
  minOp : α → α → α
  exp : α → α
  log2 : α → α
  ln2 : α
  log : α → α
  sqrt : α → α
  rsqrt : α → α
  sigmoid : α → α
  gelu : α → α
  silu : α → α
  softplus : α → α
  relu : α → α
  lutEval : LutSpec → α → α
  f16Val : UInt16 → α
  f64Val : Float → α
  -- Exact algebraic identities satisfied by the mathematical operators.
  -- Note: `f16_ln2` is an exact-model convention for C5a's rounding-free algebraic layer
  -- (treating the fp16 constant `floatToF16CanonicalZero 0.6931471805599453` as `ln2`);
  -- fp16 quantization error bounds for transcendental constants belong to C5d.
  f16_posOne : f16Val f16PosOne = one
  f16_negOne : f16Val f16NegOne = neg one
  f16_neg : ∀ b, f16Val (negF16CanonicalZero b) = neg (f16Val b)
  f16_ln2 : f16Val (floatToF16CanonicalZero 0.6931471805599453) = ln2
  lut_exp : ∀ x, lutEval .exp x = exp x
  lut_log2 : ∀ x, lutEval .log2 x = log2 x
  lut_sqrt : ∀ x, lutEval .sqrt x = sqrt x
  lut_rsqrt_zero : ∀ x, lutEval (.rsqrt 0.0) x = rsqrt x
  lut_inverse : ∀ x, lutEval .inverse x = inv x
  lut_sigmoid : ∀ x, lutEval .sigmoid x = sigmoid x
  lut_gelu : ∀ x, lutEval .gelu x = gelu x
  lut_silu : ∀ x, lutEval .silu x = silu x
  silu_def : ∀ x, silu x = mul x (sigmoid x)
  log_eq_log2_mul_ln2 : ∀ x, log x = mul (log2 x) ln2
  softplus_def : ∀ x, softplus x = log (add one (exp x))
  rsqrt_def : ∀ x, rsqrt x = inv (sqrt x)
  relu_def : ∀ x, relu x = maxOp x zero

/-- Pure bit-level conversion of an IEEE-754 binary16 bit pattern to an exact `Rat`
    (preserving `f16PosOne ↦ 1`, `f16NegOne ↦ -1`, `negF16CanonicalZero b ↦ -(f16ToRat b)`). -/
def f16BitsToRat (bits : UInt16) : Rat :=
  let mag := bits &&& 0x7fff
  if mag == 0 then 0
  else
    let signNeg := (bits &&& 0x8000) != 0
    let exp := ((bits >>> 10) &&& 0x1f).toNat
    let frac := (bits &&& 0x3ff).toNat
    let raw : Rat :=
      if exp == 0 then
        ((frac : Int) : Rat) / ((2 ^ 24 : Nat) : Rat)
      else if exp == 31 then
        0
      else if exp >= 25 then
        (((1024 + frac) * (2 ^ (exp - 25)) : Nat) : Rat)
      else
        (((1024 + frac : Nat) : Rat) / ((2 ^ (25 - exp) : Nat) : Rat))
    if signNeg then -raw else raw

private theorem u16_8000_and_7fff : ∀ j : Fin 16,
    ((0x8000 : UInt16).toBitVec[j.val] && (0x7fff : UInt16).toBitVec[j.val]) = false := by decide

private theorem u16_8000_shr10_and_1f : ∀ j : Fin 16,
    ((if h : 10 + j.val < 16 then (0x8000 : UInt16).toBitVec[10 + j.val] else false) &&
     (0x1f : UInt16).toBitVec[j.val]) = false := by decide

private theorem u16_8000_and_3ff : ∀ j : Fin 16,
    ((0x8000 : UInt16).toBitVec[j.val] && (0x3ff : UInt16).toBitVec[j.val]) = false := by decide

private theorem u16_8000_low_bits : ∀ j : Fin 16,
    j.val ≠ 15 → (0x8000 : UInt16).toBitVec[j.val] = false := by decide

private theorem bv16_getLsbD_ge (v : BitVec 16) (k : Nat) (hk : 16 ≤ k) : v.getLsbD k = false := by
  rw [BitVec.getLsbD]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) hk))

theorem f16BitsToRat_posOne : f16BitsToRat f16PosOne = 1 := by
  unfold f16BitsToRat f16PosOne
  have h1 : ((0x3c00 : UInt16) &&& 0x7fff == 0) = false := by decide
  have h2 : (((0x3c00 : UInt16) &&& 0x8000) != 0) = false := by decide
  have h3 : (((0x3c00 : UInt16) >>> 10) &&& 0x1f).toNat = 15 := by decide
  have h4 : ((0x3c00 : UInt16) &&& 0x3ff).toNat = 0 := by decide
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
  show ((1024 : Rat) / (1024 : Rat)) = 1
  exact Rat.mul_inv_cancel (1024 : Rat) (by decide)

theorem f16BitsToRat_negOne : f16BitsToRat f16NegOne = -1 := by
  unfold f16BitsToRat f16NegOne
  have h1 : ((0xbc00 : UInt16) &&& 0x7fff == 0) = false := by decide
  have h2 : (((0xbc00 : UInt16) &&& 0x8000) != 0) = true := by decide
  have h3 : (((0xbc00 : UInt16) >>> 10) &&& 0x1f).toNat = 15 := by decide
  have h4 : ((0xbc00 : UInt16) &&& 0x3ff).toNat = 0 := by decide
  simp only [h1, h2, h3, h4, Bool.false_eq_true, ↓reduceIte]
  show -((1024 : Rat) * (1024 : Rat)⁻¹) = -1
  rw [Rat.mul_inv_cancel (1024 : Rat) (by decide)]

theorem f16BitsToRat_neg (b : UInt16) :
    f16BitsToRat (negF16CanonicalZero b) = -(f16BitsToRat b) := by
  unfold negF16CanonicalZero f16BitsToRat
  by_cases h0 : (b &&& 0x7fff) == 0
  · simp only [h0, ↓reduceIte]
    have hZero : (f16PosZero &&& 0x7fff == 0) = true := by unfold f16PosZero; decide
    simp [hZero]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hMag : ((b ^^^ 0x8000) &&& 0x7fff) = (b &&& 0x7fff) := by
      apply UInt16.toBitVec_inj.mp
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simp only [UInt16.toBitVec_and, UInt16.toBitVec_xor, BitVec.getElem_and, BitVec.getElem_xor]
      have hBit := u16_8000_and_7fff ⟨i, hi⟩
      cases hb : b.toBitVec[i] <;> cases h8 : (0x8000 : UInt16).toBitVec[i] <;>
        cases h7 : (0x7fff : UInt16).toBitVec[i] <;> simp_all
    have hExp : (((b ^^^ 0x8000) >>> (10 : UInt16)) &&& (0x1f : UInt16)) = ((b >>> (10 : UInt16)) &&& (0x1f : UInt16)) := by
      apply UInt16.toBitVec_inj.mp
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simp only [UInt16.toBitVec_and, UInt16.toBitVec_shiftRight, UInt16.toBitVec_xor, BitVec.getElem_and]
      have hBit := u16_8000_shr10_and_1f ⟨i, hi⟩
      dsimp only at hBit
      have hShr : ∀ x : BitVec 16, (x >>> (UInt16.toBitVec 10 % 16))[i] = x.getLsbD (10 + i) := fun x => by
        simp [Nat.add_comm]
      rw [hShr, hShr, BitVec.getLsbD_xor]
      by_cases h10 : 10 + i < 16
      · simp only [h10, ↓reduceDIte] at hBit
        have hL1 : (0x8000 : UInt16).toBitVec.getLsbD (10 + i) = (0x8000 : UInt16).toBitVec[10 + i] :=
          BitVec.getLsbD_eq_getElem h10
        have hL2 : b.toBitVec.getLsbD (10 + i) = b.toBitVec[10 + i] :=
          BitVec.getLsbD_eq_getElem h10
        simp only [hL1, hL2]
        cases hb : b.toBitVec[10 + i] <;> cases h8 : (0x8000 : UInt16).toBitVec[10 + i] <;>
          cases h5 : (0x1f : UInt16).toBitVec[i] <;> simp_all
      · have hGe : 16 ≤ 10 + i := by omega
        have hF1 : (0x8000 : UInt16).toBitVec.getLsbD (10 + i) = false := bv16_getLsbD_ge _ _ hGe
        have hF2 : b.toBitVec.getLsbD (10 + i) = false := bv16_getLsbD_ge _ _ hGe
        simp only [hF1, hF2, Bool.xor_false]
    have hFrac : ((b ^^^ 0x8000) &&& 0x3ff) = (b &&& 0x3ff) := by
      apply UInt16.toBitVec_inj.mp
      apply BitVec.eq_of_getElem_eq
      intro i hi
      simp only [UInt16.toBitVec_and, UInt16.toBitVec_xor, BitVec.getElem_and, BitVec.getElem_xor]
      have hBit := u16_8000_and_3ff ⟨i, hi⟩
      cases hb : b.toBitVec[i] <;> cases h8 : (0x8000 : UInt16).toBitVec[i] <;>
        cases h3 : (0x3ff : UInt16).toBitVec[i] <;> simp_all
    have hSign : (((b ^^^ 0x8000) &&& 0x8000) != 0) = !((b &&& 0x8000) != 0) := by
      have hEq : (b ^^^ 0x8000) &&& 0x8000 = (if (b &&& 0x8000) == 0 then 0x8000 else 0) := by
        apply UInt16.toBitVec_inj.mp
        by_cases hs : (b &&& 0x8000) == 0
        · simp only [hs, ↓reduceIte]
          have hs0 : b &&& 0x8000 = 0 := beq_iff_eq.mp hs
          apply BitVec.eq_of_getElem_eq; intro i hi
          have h0i := congrArg (fun u : UInt16 => u.toBitVec[i]) hs0
          simp only [UInt16.toBitVec_and, UInt16.toBitVec_xor, BitVec.getElem_and, BitVec.getElem_xor] at h0i ⊢
          cases hb : b.toBitVec[i] <;> cases h8 : (0x8000 : UInt16).toBitVec[i] <;> simp_all
        · simp only [hs, Bool.false_eq_true, ↓reduceIte]
          have hsNe : b &&& 0x8000 ≠ 0 := fun h => hs (beq_iff_eq.mpr h)
          have hb15 : b.toBitVec[15] = true := by
            cases h15 : b.toBitVec[15]
            · exfalso; apply hsNe
              apply UInt16.toBitVec_inj.mp
              apply BitVec.eq_of_getElem_eq; intro i hi
              simp only [UInt16.toBitVec_and, BitVec.getElem_and]
              have hZ : (0 : UInt16).toBitVec[i] = false := by simp
              rw [hZ]
              by_cases hi15 : i = 15
              · subst hi15; simp [h15]
              · have h8f := u16_8000_low_bits ⟨i, hi⟩ hi15
                rw [h8f]; simp
            · rfl
          apply BitVec.eq_of_getElem_eq; intro i hi
          simp only [UInt16.toBitVec_and, UInt16.toBitVec_xor, BitVec.getElem_and, BitVec.getElem_xor]
          have hZ : (0 : UInt16).toBitVec[i] = false := by simp
          rw [hZ]
          by_cases hi15 : i = 15
          · subst hi15; simp [hb15]
          · have h8f := u16_8000_low_bits ⟨i, hi⟩ hi15
            rw [h8f]; simp
      rw [hEq]
      have h80 : ((0x8000 : UInt16) == 0) = false := by decide
      cases hsb : (b &&& 0x8000 == 0) <;> simp [bne, hsb, h80]
    have hMagB : ((b ^^^ 0x8000) &&& 0x7fff == 0) = false := by
      rw [hMag]; exact Bool.eq_false_iff.mpr h0
    rw [hMagB, hExp, hFrac, hSign]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases ((b &&& 0x8000) != 0) <;> simp

/-- Concrete, kernel-clean `ScalarOps Rat` witness proving that all `ScalarOps` axioms
    are 100% consistent and inhabited. -/
def ratScalarOps : ScalarOps Rat where
  abs x := if x < 0 then -x else x
  maxOp a b := if a ≤ b then b else a
  minOp a b := if a ≤ b then a else b
  exp x := x
  log2 x := x
  ln2 := f16BitsToRat (floatToF16CanonicalZero 0.6931471805599453)
  log x := x * f16BitsToRat (floatToF16CanonicalZero 0.6931471805599453)
  sqrt x := x
  rsqrt x := x⁻¹
  sigmoid x := x
  gelu x := x
  silu x := x * x
  softplus x := (1 + x) * f16BitsToRat (floatToF16CanonicalZero 0.6931471805599453)
  relu x := if x ≤ 0 then 0 else x
  lutEval s x := match s with
    | .exp => x
    | .log2 => x
    | .sqrt => x
    | .rsqrt _ => x⁻¹
    | .inverse => x⁻¹
    | .sigmoid => x
    | .gelu => x
    | .silu => x * x
    | _ => x
  f16Val := f16BitsToRat
  f64Val f := f16BitsToRat (floatToF16CanonicalZero f)
  f16_posOne := f16BitsToRat_posOne
  f16_negOne := f16BitsToRat_negOne
  f16_neg := f16BitsToRat_neg
  f16_ln2 := rfl
  lut_exp _ := rfl
  lut_log2 _ := rfl
  lut_sqrt _ := rfl
  lut_rsqrt_zero _ := rfl
  lut_inverse _ := rfl
  lut_sigmoid _ := rfl
  lut_gelu _ := rfl
  lut_silu _ := rfl
  silu_def _ := rfl
  log_eq_log2_mul_ln2 _ := rfl
  softplus_def _ := rfl
  rsqrt_def _ := rfl
  relu_def _ := rfl

-- ============================================================================
-- Section 2: 4D Tensor Utilities & Exact `evalCore` / `evalHigh` Semantics
-- ============================================================================

/-- Exact 4D row-major `unflatten` inverse on `[1, C, H, W]`. -/
theorem unflatten_4d (C H W c y x : Nat) (hc : c < C) (hy : y < H) (hx : x < W) :
    unflatten [1, C, H, W] (c * (H * W) + y * W + x) = [0, c, y, x] := by
  have hW : W > 0 := by omega
  have hHW : H * W > 0 := Nat.mul_pos (by omega) hW
  have hYW : y * W + x < H * W := by
    have h1 : (y + 1) * W ≤ H * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hy)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hAll : c * (H * W) + (y * W + x) < C * (H * W) := by
    have h1 : (c + 1) * (H * W) ≤ C * (H * W) := Nat.mul_le_mul_right (H * W) (Nat.succ_le_of_lt hc)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hAssoc : c * (H * W) + y * W + x = c * (H * W) + (y * W + x) := by omega
  have hDiv0 : (c * (H * W) + (y * W + x)) / (C * (H * W)) = 0 := Nat.div_eq_of_lt hAll
  have hMod0 : (c * (H * W) + (y * W + x)) % (C * (H * W)) = c * (H * W) + (y * W + x) := Nat.mod_eq_of_lt hAll
  have hDiv1 : (c * (H * W) + (y * W + x)) / (H * W) = c := by
    rw [Nat.mul_comm c (H * W), Nat.mul_add_div hHW, Nat.div_eq_of_lt hYW, Nat.add_zero]
  have hMod1 : (c * (H * W) + (y * W + x)) % (H * W) = y * W + x := by
    rw [Nat.mul_comm c (H * W), Nat.mul_add_mod, Nat.mod_eq_of_lt hYW]
  have hDiv2 : (y * W + x) / W = y := by
    rw [Nat.mul_comm y W, Nat.mul_add_div hW, Nat.div_eq_of_lt hx, Nat.add_zero]
  have hMod2 : (y * W + x) % W = x := by
    rw [Nat.mul_comm y W, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]
  simp only [unflatten, shapeProd, Nat.mul_one, hAssoc, hDiv0, hMod0, hDiv1, hMod1, hDiv2, hMod2, Nat.div_one]

/-- Flat index bound for 4D coordinates `(c, y, x)` inside `[1, C, H, W]`. -/
theorem flat4D_lt (C H W c y x : Nat) (hc : c < C) (hy : y < H) (hx : x < W) :
    c * (H * W) + y * W + x < shapeProd [1, C, H, W] := by
  simp only [shapeProd, Nat.one_mul, Nat.mul_one]
  have hYW : y * W + x < H * W := by
    have h1 : (y + 1) * W ≤ H * W := Nat.mul_le_mul_right W (Nat.succ_le_of_lt hy)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hAll : (c + 1) * (H * W) ≤ C * (H * W) := Nat.mul_le_mul_right (H * W) (Nat.succ_le_of_lt hc)
  rw [Nat.add_mul, Nat.one_mul] at hAll
  omega

/-- Construct a 4D `TensorVal α` of shape `[1, C, H, W]` from a coordinate function `f c y x`. -/
def mkTensor4D {α : Type} (C H W : Nat) (f : Nat → Nat → Nat → α) : TensorVal α where
  shape := [1, C, H, W]
  data idx :=
    let coords := unflatten [1, C, H, W] idx.val
    f (coords.getD 1 0) (coords.getD 2 0) (coords.getD 3 0)

/-- Reading a 4D `TensorVal α` constructed by `mkTensor4D` at `(c, y, x)` returns `f c y x`. -/
theorem mkTensor4D_at {α : Type} (C H W c y x : Nat) (f : Nat → Nat → Nat → α)
    (hc : c < C) (hy : y < H) (hx : x < W)
    (hlt : c * (H * W) + y * W + x < shapeProd [1, C, H, W]) :
    (mkTensor4D C H W f).data ⟨c * (H * W) + y * W + x, hlt⟩ = f c y x := by
  unfold mkTensor4D
  dsimp only
  rw [unflatten_4d C H W c y x hc hy hx]
  rfl

/-- Extensionality for `TensorVal α` of identical shape `[1, C, H, W]`. -/
theorem tensorVal_ext_4d {α : Type} (C H W : Nat) (t1 t2 : TensorVal α)
    (h1 : t1.shape = [1, C, H, W]) (h2 : t2.shape = [1, C, H, W])
    (hElem : ∀ (c y x : Nat), c < C → y < H → x < W →
      ∀ (h1lt : c * (H * W) + y * W + x < shapeProd t1.shape)
        (h2lt : c * (H * W) + y * W + x < shapeProd t2.shape),
        t1.data ⟨c * (H * W) + y * W + x, h1lt⟩ = t2.data ⟨c * (H * W) + y * W + x, h2lt⟩) :
    t1 = t2 := by
  cases t1 with | mk s1 d1 =>
  cases t2 with | mk s2 d2 =>
  dsimp only at h1 h2 hElem
  subst h1; subst h2
  congr 1
  funext ⟨idx, hidx⟩
  have hProd : shapeProd [1, C, H, W] = C * (H * W) := by simp [shapeProd]
  have hIdxLt : idx < C * (H * W) := hProd ▸ hidx
  have hWPos : W > 0 := by
    cases W with | zero => simp at hIdxLt | succ _ => omega
  have hHPos : H > 0 := by
    cases H with | zero => simp at hIdxLt | succ _ => omega
  have hHWPos : H * W > 0 := Nat.mul_pos hHPos hWPos
  let c := idx / (H * W)
  let rem := idx % (H * W)
  let y := rem / W
  let x := rem % W
  have hc : c < C := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hIdxLt)
  have hRemLt : rem < H * W := Nat.mod_lt idx hHWPos
  have hy : y < H := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hRemLt)
  have hx : x < W := Nat.mod_lt rem hWPos
  have hEq : c * (H * W) + y * W + x = idx := by
    have h1 := Nat.div_add_mod' idx (H * W)
    have h2 := Nat.div_add_mod' rem W
    calc c * (H * W) + y * W + x = c * (H * W) + (y * W + x) := Nat.add_assoc _ _ _
      _ = c * (H * W) + rem := by rw [h2]
      _ = idx := h1
  have hlt' : c * (H * W) + y * W + x < shapeProd [1, C, H, W] := hEq.symm ▸ hidx
  have h := hElem c y x hc hy hx hlt' hlt'
  have hFin : (⟨c * (H * W) + y * W + x, hlt'⟩ : Fin (shapeProd [1, C, H, W])) = ⟨idx, hidx⟩ :=
    Fin.ext hEq
  rw [hFin] at h
  exact h

/-- Total 4D element lookup on `[1, C, H, W]` returning `zero` out of bounds. -/
def read4D {α : Type} [ScalarField α] (t : TensorVal α) (_C H W c y x : Nat) : α :=
  let idx := c * (H * W) + y * W + x
  if h : idx < shapeProd t.shape then t.data ⟨idx, h⟩ else zero

theorem read4D_mkTensor4D {α : Type} [ScalarField α] (C H W c y x : Nat)
    (f : Nat → Nat → Nat → α) (hc : c < C) (hy : y < H) (hx : x < W) :
    read4D (mkTensor4D C H W f) C H W c y x = f c y x := by
  unfold read4D
  have hlt := flat4D_lt C H W c y x hc hy hx
  simp only [mkTensor4D, hlt, ↓reduceDIte]
  rw [unflatten_4d C H W c y x hc hy hx]
  rfl

-- ============================================================================
-- Exact Algebraic Operators (`Conv`, `MatMul`, `ElemUnary`, `ElemBinary`, `Reduce`, `Pool`)
-- ============================================================================

/-- Exact post-convolution activation application. -/
def applyConvAct {α : Type} [ScalarField α] (ops : ScalarOps α) : ConvActivation → α → α
  | .none, v => v
  | .relu, v => ops.relu v
  | .lut spec, v => ops.lutEval spec v

/-- Exact standalone NE activation application. -/
def applyNeAct {α : Type} [ScalarField α] (ops : ScalarOps α) : NeActSpec → α → α
  | .relu, v => ops.relu v
  | .copy, v => v
  | .lut spec, v => ops.lutEval spec v

/-- Exact 4D convolution kernel (arbitrary `kh kw sh sw pt pl groups`, optional bias, fused activation).
    Covers 1x1, 3x3 dense/depthwise/strip, 5x5, 7x7, Conv1d, asymmetric padding, and grouped conv! -/
def evalConvElem {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W cinG coutG kh kw sh sw pt pl : Nat)
    (x : Nat → Nat → Nat → α)
    (w : Nat → Nat → Nat → Nat → α)
    (bias? : Option (Nat → α))
    (act : ConvActivation)
    (oc oy ox : Nat) : α :=
  let g := oc / coutG
  let acc := sumFin cinG fun ic' =>
    sumFin kh fun ky =>
      sumFin kw fun kx =>
        let iy : Int := (oy * sh : Int) + (ky : Int) - (pt : Int)
        let ix : Int := (ox * sw : Int) + (kx : Int) - (pl : Int)
        let xVal :=
          if 0 ≤ iy ∧ iy < (H : Int) ∧ 0 ≤ ix ∧ ix < (W : Int) then
            x (g * cinG + ic') iy.toNat ix.toNat
          else
            zero
        mul (w oc ic' ky kx) xVal
  let withBias := match bias? with
    | some b => add acc (b oc)
    | none => acc
  applyConvAct ops act withBias

/-- 4D tensor-level exact convolution producing a `TensorVal α` of shape `[1, cout, Ho, Wo]`. -/
def evalConvTensor4D {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W cinG cout coutG Ho Wo kh kw sh sw pt pl : Nat)
    (x : Nat → Nat → Nat → α)
    (w : Nat → Nat → Nat → Nat → α)
    (bias? : Option (Nat → α))
    (act : ConvActivation) : TensorVal α :=
  mkTensor4D cout Ho Wo (evalConvElem ops H W cinG coutG kh kw sh sw pt pl x w bias? act)

/-- Exact batched 3D MatMul element at `(h, i, j)` with transpose flags and scale `s`. -/
def evalMatmulElem {α : Type} [ScalarField α]
    (K : Nat) (trA trB : Bool) (scale : α)
    (A B : Nat → Nat → Nat → α)
    (h i j : Nat) : α :=
  mul scale (sumFin K fun k =>
    let aVal := if trA then A h k i else A h i k
    let bVal := if trB then B h j k else B h k j
    mul aVal bVal)

/-- Exact scalar unary operator semantics across all 11 `ElemUnaryOp` constructors. -/
def evalElemUnaryScalar {α : Type} [ScalarField α] (ops : ScalarOps α)
    (uop : ElemUnaryOp) (x : α) : α :=
  match uop with
  | .abs => ops.abs x
  | .neg => neg x
  | .square => mul x x
  | .log => ops.log x
  | .softplus => ops.softplus x
  | .scalarAdd b => add x (ops.f16Val b)
  | .scalarSub b => sub x (ops.f16Val b)
  | .scalarRSub b => sub (ops.f16Val b) x
  | .scalarMul b => mul x (ops.f16Val b)
  | .scalarDiv b => div x (ops.f16Val b)
  | .linearAct a b => add (mul x (ops.f16Val a)) (ops.f16Val b)

/-- Exact scalar binary operator semantics across all 6 `ElemBinaryOp` constructors. -/
def evalElemBinaryScalar {α : Type} [ScalarField α] (ops : ScalarOps α)
    (bop : ElemBinaryOp) (a b : α) : α :=
  match bop with
  | .add => add a b
  | .sub => sub a b
  | .mul => mul a b
  | .div => div a b
  | .max => ops.maxOp a b
  | .min => ops.minOp a b

/-- Exact per-element BatchNormalization affine evaluation `((x - mean) * invStd) * scale + bias`. -/
def evalBNScalar {α : Type} [ScalarField α] (x scale bnBias mean invStd : α) : α :=
  add (mul (mul (sub x mean) invStd) scale) bnBias

/-- Exact elementwise map on a `TensorVal α` preserving shape. -/
def mapTensor {α : Type} (f : α → α) (t : TensorVal α) : TensorVal α :=
  { shape := t.shape, data := fun idx => f (t.data idx) }

/-- Exact elementwise zip on two same-shape `TensorVal α`s. -/
def zipTensorSameShape {α : Type} (f : α → α → α) (a b : TensorVal α) : Option (TensorVal α) :=
  if h : a.shape = b.shape then
    some { shape := a.shape, data := fun idx => f (a.data idx) (b.data ⟨idx.val, h ▸ idx.isLt⟩) }
  else
    none

/-- Exact right-aligned numpy-style coordinate projection for broadcasting shape `src` into `out`. -/
def bcastCoord (srcShape outShape outCoords : List Nat) : List Nat :=
  let pad := outShape.length - srcShape.length
  (List.range srcShape.length).map fun i =>
    if srcShape.getD i 1 == 1 then 0 else outCoords.getD (pad + i) 0

/-- Exact right-aligned numpy-style broadcast compatibility check for `srcShape` into `outShape`. -/
def broadcastCompatible (srcShape outShape : List Nat) : Bool :=
  srcShape.length ≤ outShape.length &&
  let pad := outShape.length - srcShape.length
  (List.range srcShape.length).all fun i =>
    let sd := srcShape.getD i 0
    let od := outShape.getD (pad + i) 0
    sd > 0 && (sd == od || sd == 1)

/-- Exact elementwise binary op with right-aligned numpy broadcasting over `TensorVal α`,
    rejecting incompatible shapes (unlike a permissive fallback). -/
def evalBinaryBroadcast {α : Type} [ScalarField α]
    (f : α → α → α) (outShape : List Nat) (a b : TensorVal α) : Option (TensorVal α) :=
  let na := shapeProd a.shape
  let nb := shapeProd b.shape
  if outShape.length == max a.shape.length b.shape.length &&
     broadcastCompatible a.shape outShape &&
     broadcastCompatible b.shape outShape &&
     outShape.all (· > 0) then
    if ha : 0 < na then
      if hb : 0 < nb then
        some {
          shape := outShape
          data := fun outIdx =>
            let oc := unflatten outShape outIdx.val
            let ac := bcastCoord a.shape outShape oc
            let bc := bcastCoord b.shape outShape oc
            let ia := flatIndex a.shape ac
            let ib := flatIndex b.shape bc
            let va := if hltA : ia < na then a.data ⟨ia, hltA⟩ else a.data ⟨0, ha⟩
            let vb := if hltB : ib < nb then b.data ⟨ib, hltB⟩ else b.data ⟨0, hb⟩
            f va vb
        }
      else none
    else none
  else none

/-- Non-empty list maximum via `ops.maxOp`. -/
def foldMaxFin {α : Type} [ScalarField α] (ops : ScalarOps α) : (n : Nat) → (Nat → α) → α
  | 0, _ => zero
  | 1, f => f 0
  | n + 2, f => ops.maxOp (foldMaxFin ops (n + 1) f) (f (n + 1))

/-- Non-empty list minimum via `ops.minOp`. -/
def foldMinFin {α : Type} [ScalarField α] (ops : ScalarOps α) : (n : Nat) → (Nat → α) → α
  | 0, _ => zero
  | 1, f => f 0
  | n + 2, f => ops.minOp (foldMinFin ops (n + 1) f) (f (n + 1))

/-- Exact 1D reduction over `n` elements for every `ReduceOp` constructor. -/
def evalReduce1D {α : Type} [ScalarField α] (ops : ScalarOps α)
    (op : ReduceOp) (eps : α) (n : Nat) (f : Nat → α) : α :=
  match op with
  | .sum => sumFin n f
  | .mean => div (sumFin n f) (ofNat n)
  | .max => foldMaxFin ops n f
  | .min => foldMinFin ops n f
  | .l1 => sumFin n fun i => ops.abs (f i)
  | .sumSquare => sumFin n fun i => mul (f i) (f i)
  | .l2 => ops.sqrt (sumFin n fun i => mul (f i) (f i))
  | .invSum => inv (sumFin n f)
  | .rsqrtSumSquare => ops.rsqrt (add (sumFin n fun i => mul (f i) (f i)) eps)
  | .rsqrtMeanSquare => ops.rsqrt (add (div (sumFin n fun i => mul (f i) (f i)) (ofNat n)) eps)

/-- Exact multi-axis tensor reduction over `TensorVal α` using `evalReduce1D`. -/
def evalReduceAxesTensor {α : Type} [ScalarField α] (ops : ScalarOps α)
    (rop : ReduceOp) (eps : α) (redAxes : Array Nat) (x : TensorVal α) : Option (TensorVal α) :=
  if redAxes.isEmpty || !x.shape.all (· > 0) || !redAxes.all (· < x.shape.length) then
    none
  else
    let outShape := (softmaxRedShape x.shape.toArray redAxes).toList
    let redDims := (List.range x.shape.length).map fun i =>
      if redAxes.contains i then x.shape.getD i 1 else 1
    let nRed := shapeProd redDims
    if nRed == 0 then none
    else
      some {
        shape := outShape
        data := fun outIdx =>
          let outCoords := unflatten outShape outIdx.val
          evalReduce1D ops rop eps nRed fun k =>
            let rc := unflatten redDims k
            let inCoords := (List.range x.shape.length).map fun i =>
              if redAxes.contains i then rc.getD i 0 else outCoords.getD i 0
            let fIdx := flatIndex x.shape inCoords
            if hlt : fIdx < shapeProd x.shape then x.data ⟨fIdx, hlt⟩ else zero
      }

/-- Exact slice-list evaluator for `HighOp.split` via `Vane.IR.evalSlice`. -/
def evalSplitAux {α : Type} (x : TensorVal α) (axis : Nat) :
    Nat → List Nat → Option (List (TensorVal α))
  | _, [] => some []
  | curStart, sz :: rest =>
    let xArr := x.shape.toArray
    let beg := (Array.replicate xArr.size 0).set! axis curStart
    let en := xArr.set! axis (curStart + sz)
    let step := Array.replicate xArr.size 1
    match evalSlice beg en step x, evalSplitAux x axis (curStart + sz) rest with
    | some t, some ts => some (t :: ts)
    | _, _ => none

theorem evalSplitAux_length {α : Type} (x : TensorVal α) (axis : Nat) :
    ∀ curStart sizes ts, evalSplitAux x axis curStart sizes = some ts → ts.length = sizes.length := by
  intro curStart sizes
  induction sizes generalizing curStart with
  | nil =>
    intro ts h
    simp only [evalSplitAux, Option.some.injEq] at h
    subst h; rfl
  | cons sz rest ih =>
    intro ts h
    unfold evalSplitAux at h
    dsimp only at h
    split at h
    · rename_i t restTs hSl hRec
      simp only [Option.some.injEq] at h
      subst h
      simp [ih (curStart + sz) restTs hRec]
    · cases h

/-- Helper for 1D channel-vector lookup `[C]` returning `zero` out of bounds. -/
def read1D {α : Type} [ScalarField α] (t : TensorVal α) (i : Nat) : α :=
  if h : i < shapeProd t.shape then t.data ⟨i, h⟩ else zero

/-- Concrete, total, exact algebraic `HighOp` evaluator covering ALL 8 `HighOp` constructors
    (`core`, `gelu`, `pow`, `batchNorm`, `rmsNorm`, `layerNorm`, `softmax`, `split`) with
    zero uninterpreted callbacks. -/
def evalHighOpCore {α : Type} [ScalarField α] (ops : ScalarOps α)
    (coreSem : OpSemantics CoreOp α)
    (op : HighOp) (ins : List (TensorVal α)) (outTys : List TensorType) :
    Option (List (TensorVal α)) :=
  match op with
  | .core c => coreSem.evalOp c ins outTys
  | .gelu .exact =>
    match ins, outTys with
    | [x], [_] => some [mapTensor ops.gelu x]
    | _, _ => none
  | .pow kind =>
    match kind, ins, outTys with
    | .identity, [x], [_] => some [x]
    | .square, [x], [_] => some [mapTensor (fun v => mul v v) x]
    | .sqrt, [x], [_] => some [mapTensor ops.sqrt x]
    | .rsqrt, [x], [_] => some [mapTensor ops.rsqrt x]
    | .reciprocal, [x], [_] => some [mapTensor inv x]
    | _, _, _ => none
  | .batchNorm eps =>
    match ins, outTys with
    | [x, sc, b, mean, var], [_] =>
      let cOpt : Option Nat := match x.shape with
        | [1, c, h, w] => if c > 0 && h > 0 && w > 0 then some c else none
        | [1, c] => if c > 0 then some c else none
        | _ => none
      match cOpt with
      | some c =>
        if sc.shape == [c] && b.shape == [c] && mean.shape == [c] && var.shape == [c] then
          let epsA := ops.f64Val eps
          some [{
            shape := x.shape
            data := fun idx =>
              let oc := (unflatten x.shape idx.val).getD 1 0
              let invStd := ops.rsqrt (add (read1D var oc) epsA)
              evalBNScalar (x.data idx) (read1D sc oc) (read1D b oc) (read1D mean oc) invStd
          }]
        else none
      | none => none
    | _, _ => none
  | .softmax axis legacyOpset =>
    match ins, outTys with
    | [x], [_] =>
      match resolveSoftmaxRedAxes x.shape.length axis legacyOpset "" with
      | .error _ => none
      | .ok redAxes =>
        match evalReduceAxesTensor ops .max zero redAxes x with
        | none => none
        | some maxT =>
          match evalBinaryBroadcast sub x.shape x maxT with
          | none => none
          | some diffT =>
            let expT := mapTensor ops.exp diffT
            match evalReduceAxesTensor ops .sum zero redAxes expT with
            | none => none
            | some sumT =>
              (evalBinaryBroadcast div x.shape expT sumT).map fun y => [y]
    | _, _ => none
  | .rmsNorm axis eps hasScale =>
    match outTys with
    | [_] =>
      let parsed? : Option (TensorVal α × Option (TensorVal α)) :=
        if !hasScale then
          match ins with | [x] => some (x, none) | _ => none
        else
          match ins with | [x, sc] => some (x, some sc) | _ => none
      match parsed? with
      | none => none
      | some (x, sc?) =>
        match resolveRmsNormAxis x.shape.length axis "" with
        | .error _ => none
        | .ok axNat =>
          match evalReduceAxesTensor ops .rsqrtMeanSquare (ops.f64Val eps) #[axNat] x with
          | none => none
          | some invRmsT =>
            match evalBinaryBroadcast mul x.shape x invRmsT with
            | none => none
            | some normT =>
              match sc? with
              | none => some [normT]
              | some sc => (evalBinaryBroadcast mul x.shape normT sc).map fun y => [y]
    | _ => none
  | .layerNorm axis eps hasScale hasBias =>
    let parsed? : Option (TensorVal α × Option (TensorVal α) × Option (TensorVal α)) :=
      match hasScale, hasBias, ins with
      | false, false, [x] => some (x, none, none)
      | true, false, [x, sc] => some (x, some sc, none)
      | false, true, [x, b] => some (x, none, some b)
      | true, true, [x, sc, b] => some (x, some sc, some b)
      | _, _, _ => none
    match parsed? with
    | none => none
    | some (x, sc?, b?) =>
      match resolveLayerNormConfig x.shape.toArray axis "" with
      | .error _ => none
      | .ok (redAxes, _, _, _) =>
        match evalReduceAxesTensor ops .mean zero redAxes x with
        | none => none
        | some meanT =>
          match evalBinaryBroadcast sub x.shape x meanT with
          | none => none
          | some diffT =>
            let sqT := mapTensor (fun v => mul v v) diffT
            match evalReduceAxesTensor ops .mean zero redAxes sqT with
            | none => none
            | some varT =>
              let invStdT := mapTensor (fun v => ops.rsqrt (add v (ops.f64Val eps))) varT
              match evalBinaryBroadcast mul x.shape diffT invStdT with
              | none => none
              | some normT =>
                let scaled? : Option (TensorVal α) := match sc? with
                  | none => some normT
                  | some sc => evalBinaryBroadcast mul x.shape normT sc
                match scaled? with
                | none => none
                | some scT =>
                  let y? : Option (TensorVal α) := match b? with
                    | none => some scT
                    | some b => evalBinaryBroadcast add x.shape scT b
                  match y? with
                  | none => none
                  | some yT =>
                    match outTys with
                    | [_] => some [yT]
                    | [_, _] => some [yT, meanT]
                    | [_, _, _] => some [yT, meanT, invStdT]
                    | _ => none
  | .split axis sizes =>
    match ins with
    | [x] =>
      if sizes.size == outTys.length && axis < x.shape.length &&
         sumSizes sizes.toList == x.shape.getD axis 0 then
        evalSplitAux x axis 0 sizes.toList
      else none
    | _ => none

/-- Concrete `evalHigh` op-semantics constructor extending ANY core `OpSemantics CoreOp α`
    with exact algebraic semantics for all 8 `HighOp` constructors. -/
def mkHighSemantics {α : Type} [ScalarField α] (ops : ScalarOps α)
    (coreSem : OpSemantics CoreOp α) : OpSemantics HighOp α where
  evalOp := evalHighOpCore ops coreSem
  evalOp_len op ins outTys outs h := by
    cases op with
    | core c => exact coreSem.evalOp_len c ins outTys outs h
    | gelu ap =>
      cases ap with | exact =>
      dsimp only [evalHighOpCore] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · cases h
    | pow k =>
      dsimp only [evalHighOpCore] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h; rfl
      · simp only [Option.some.injEq] at h; subst h; rfl
      · simp only [Option.some.injEq] at h; subst h; rfl
      · simp only [Option.some.injEq] at h; subst h; rfl
      · simp only [Option.some.injEq] at h; subst h; rfl
      · cases h
    | batchNorm eps =>
      dsimp only [evalHighOpCore] at h
      repeat (first | cases h | (split at h <;> try cases h))
      simp_all
    | softmax axis legacy =>
      dsimp only [evalHighOpCore] at h
      repeat (first | cases h | (split at h <;> try cases h))
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h; rfl
    | rmsNorm axis eps hasScale =>
      dsimp only [evalHighOpCore] at h
      cases outTys with
      | nil => cases h
      | cons _ rest =>
        cases rest with
        | cons _ _ => cases h
        | nil =>
          dsimp only at h
          cases hP : (if !hasScale then match ins with | [x] => some (x, none) | _ => none
                      else match ins with | [x, sc] => some (x, some sc) | _ => none) with
          | none => rw [hP] at h; cases h
          | some p =>
            rcases p with ⟨x, sc?⟩
            rw [hP] at h
            dsimp only at h
            cases hAx : resolveRmsNormAxis x.shape.length axis "" with
            | error _ => rw [hAx] at h; cases h
            | ok axNat =>
              rw [hAx] at h; dsimp only at h
              cases hR : evalReduceAxesTensor ops .rsqrtMeanSquare (ops.f64Val eps) #[axNat] x with
              | none => rw [hR] at h; cases h
              | some invRmsT =>
                rw [hR] at h; dsimp only at h
                cases hN : evalBinaryBroadcast mul x.shape x invRmsT with
                | none => rw [hN] at h; cases h
                | some normT =>
                  rw [hN] at h; dsimp only at h
                  cases sc? with
                  | none => simp only [Option.some.injEq] at h; subst h; rfl
                  | some sc =>
                    simp only [Option.map_eq_some_iff] at h
                    obtain ⟨_, _, rfl⟩ := h; rfl
    | layerNorm axis eps hasScale hasBias =>
      dsimp only [evalHighOpCore] at h
      cases hP : (match hasScale, hasBias, ins with
        | false, false, [x] => some (x, none, none)
        | true, false, [x, sc] => some (x, some sc, none)
        | false, true, [x, b] => some (x, none, some b)
        | true, true, [x, sc, b] => some (x, some sc, some b)
        | _, _, _ => none) with
      | none => rw [hP] at h; cases h
      | some p =>
        rcases p with ⟨x, sc?, b?⟩
        rw [hP] at h; dsimp only at h
        cases hCfg : resolveLayerNormConfig x.shape.toArray axis "" with
        | error _ => rw [hCfg] at h; cases h
        | ok cfg =>
          rcases cfg with ⟨redAxes, _, _, _⟩
          rw [hCfg] at h; dsimp only at h
          cases hM : evalReduceAxesTensor ops .mean zero redAxes x with
          | none => rw [hM] at h; cases h
          | some meanT =>
            rw [hM] at h; dsimp only at h
            cases hD : evalBinaryBroadcast sub x.shape x meanT with
            | none => rw [hD] at h; cases h
            | some diffT =>
              rw [hD] at h; dsimp only at h
              cases hV : evalReduceAxesTensor ops .mean zero redAxes (mapTensor (fun v => mul v v) diffT) with
              | none => rw [hV] at h; cases h
              | some varT =>
                rw [hV] at h; dsimp only at h
                cases hN : evalBinaryBroadcast mul x.shape diffT (mapTensor (fun v => ops.rsqrt (add v (ops.f64Val eps))) varT) with
                | none => rw [hN] at h; cases h
                | some normT =>
                  rw [hN] at h; dsimp only at h
                  cases hSc : (match sc? with | none => some normT | some sc => evalBinaryBroadcast mul x.shape normT sc) with
                  | none => rw [hSc] at h; cases h
                  | some scT =>
                    rw [hSc] at h; dsimp only at h
                    cases hY : (match b? with | none => some scT | some b => evalBinaryBroadcast add x.shape scT b) with
                    | none => rw [hY] at h; cases h
                    | some yT =>
                      rw [hY] at h; dsimp only at h
                      cases outTys with
                      | nil => cases h
                      | cons _ r1 =>
                        cases r1 with
                        | nil => simp only [Option.some.injEq] at h; subst h; rfl
                        | cons _ r2 =>
                          cases r2 with
                          | nil => simp only [Option.some.injEq] at h; subst h; rfl
                          | cons _ r3 =>
                            cases r3 with
                            | nil => simp only [Option.some.injEq] at h; subst h; rfl
                            | cons _ _ => cases h
    | split axis sizes =>
      dsimp only [evalHighOpCore] at h
      cases ins with
      | nil => cases h
      | cons x rest =>
        cases rest with
        | cons _ _ => cases h
        | nil =>
          dsimp only at h
          split at h
          · rename_i hCond
            have hSzEq : sizes.size = outTys.length := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hCond
              exact hCond.1.1
            have hL := evalSplitAux_length x axis 0 sizes.toList outs h
            rw [hL, Array.length_toList, hSzEq]
          · cases h

/-- `mkHighSemantics` inherits `CoreViewLawful` directly from its underlying `coreSem`. -/
theorem mkHighSemantics_coreViewLawful {α : Type} [ScalarField α] (ops : ScalarOps α)
    (coreSem : OpSemantics CoreOp α) (hCore : CoreViewLawful coreSem) :
    CoreViewLawful (mkHighSemantics ops coreSem) := by
  constructor
  · intro op perm t outTy h
    cases op with
    | core c =>
      have hc : c = .transpose perm := Option.some.inj h
      subst hc
      exact hCore.transpose_law (.transpose perm) perm t outTy rfl
    | _ => cases h
  · intro op sh t outTy h
    cases op with
    | core c =>
      have hc : c = .reshape sh := Option.some.inj h
      subst hc
      exact hCore.reshape_law (.reshape sh) sh t outTy rfl
    | _ => cases h
  · intro op b e s t outTy h
    cases op with
    | core c =>
      have hc : c = .slice b e s := Option.some.inj h
      subst hc
      exact hCore.slice_law (.slice b e s) b e s t outTy rfl
    | _ => cases h
  · intro op ax ts outTy h
    cases op with
    | core c =>
      have hc : c = .concat ax := Option.some.inj h
      subst hc
      exact hCore.concat_law (.concat ax) ax ts outTy rfl
    | _ => cases h

/-- Denotational `evalHigh` evaluator alias matching `Vane.IR.evalCore`. -/
def evalHigh {α : Type} (sem : OpSemantics HighOp α) (g : SSAGraph HighOp) (env : Env α) :
    Option (Env α) :=
  evalGraph sem g env

-- ============================================================================
-- Section 3: Reusable SSA Graph-Level Semantic Substitution & Fusion Infrastructure
-- ============================================================================

theorem evalNodes_append_eq {Op α : Type} (sem : OpSemantics Op α) (env : Env α)
    (ns1 ns2 : List (IRNode Op)) :
    evalNodes sem env (ns1 ++ ns2) =
      match evalNodes sem env ns1 with
      | none => none
      | some env1 => evalNodes sem env1 ns2 := by
  induction ns1 generalizing env with
  | nil => rfl
  | cons nd rest ih =>
    simp only [List.cons_append, evalNodes]
    cases evalNode sem env nd with
    | none => rfl
    | some env' => exact ih env'

theorem bindOutputs_not_mem {α : Type} (env : Env α)
    (outs : List (ValueId × TensorType)) (vals : List (TensorVal α)) (v : ValueId)
    (hNot : v ∉ outs.map Prod.fst) :
    bindOutputs env outs vals v = env v := by
  induction outs generalizing env vals with
  | nil => rfl
  | cons o os ih =>
    cases vals with
    | nil => rfl
    | cons t ts =>
      simp only [bindOutputs]
      have hNe : v ≠ o.1 := fun h => hNot (by rw [h]; exact List.mem_cons_self)
      have hRest : v ∉ os.map Prod.fst := fun h => hNot (List.mem_cons_of_mem _ h)
      rw [ih (Env.set env o.1 t) ts hRest]
      simp [Env.set, hNe]

theorem evalNodes_preserves_unwritten {Op α : Type} (sem : OpSemantics Op α)
    (ns : List (IRNode Op)) (env env' : Env α) (v : ValueId)
    (hNot : v ∉ ns.flatMap IRNode.outputIds)
    (hev : evalNodes sem env ns = some env') :
    env' v = env v := by
  induction ns generalizing env with
  | nil =>
    simp only [evalNodes, Option.some.injEq] at hev
    rw [hev]
  | cons nd rest ih =>
    simp only [evalNodes] at hev
    cases hNd : evalNode sem env nd with
    | none => simp [hNd] at hev
    | some env1 =>
      simp only [hNd] at hev
      have hNotNd : v ∉ nd.outputIds := fun h => hNot (List.mem_flatMap.mpr ⟨nd, List.mem_cons_self, h⟩)
      have hNotRest : v ∉ rest.flatMap IRNode.outputIds := fun h => by
        rw [List.mem_flatMap] at h
        obtain ⟨x, hx, hv⟩ := h
        exact hNot (List.mem_flatMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hv⟩)
      rw [ih env1 hNotRest hev]
      unfold evalNode at hNd
      cases hLu : lookupAll env nd.inputs.toList with
      | none => simp [hLu] at hNd
      | some inVals =>
        simp only [hLu] at hNd
        cases hOp : sem.evalOp nd.op inVals (nd.outputs.toList.map Prod.snd) with
        | none => simp [hOp] at hNd
        | some outVals =>
          simp only [hOp] at hNd
          split at hNd
          · simp only [Option.some.injEq] at hNd
            rw [← hNd]
            exact bindOutputs_not_mem env nd.outputs.toList outVals v hNotNd
          · cases hNd

/-- Environment agreement on a set of IDs (under an optional alias mapping `remap`). -/
theorem lookupAll_congr {α : Type} (env1 env2 : Env α) (ids : List ValueId)
    (hEq : ∀ v ∈ ids, env2 v = env1 v) :
    lookupAll env2 ids = lookupAll env1 ids := by
  induction ids with
  | nil => rfl
  | cons v vs ih =>
    simp only [lookupAll]
    rw [hEq v List.mem_cons_self, ih (fun u hu => hEq u (List.mem_cons_of_mem _ hu))]

/-- General SSA simulation lemma for single-node replacement: replacing a single node `nd`
    in a sequential node list with a replacement sub-chain `repNodes` that produces the EXACT
    same output values for `nd.outputs` (using only fresh helper IDs disjoint from downstream
    live reads) preserves `evalNodes` on all non-helper `ValueId`s! -/
theorem evalNodes_replace_subchain {Op α : Type} (sem : OpSemantics Op α)
    (pre post repNodes : List (IRNode Op)) (nd : IRNode Op)
    (env envFinal : Env α) (liveOuts : List ValueId)
    (hHelperFreshPost : ∀ v ∈ repNodes.flatMap IRNode.outputIds, v ∉ nd.outputIds →
      (∀ m ∈ post, v ∉ m.inputs.toList) ∧ v ∉ liveOuts)
    (hHelperNotOverwritten : ∀ m ∈ post, ∀ v ∈ m.inputs.toList,
      v ∉ repNodes.flatMap IRNode.outputIds ∨ v ∈ nd.outputIds)
    (hRep : ∀ envPre envAfterNd,
      evalNodes sem env pre = some envPre →
      evalNode sem envPre nd = some envAfterNd →
      ∃ envAfterRep, evalNodes sem envPre repNodes = some envAfterRep ∧
        ∀ v, (v ∉ repNodes.flatMap IRNode.outputIds ∨ v ∈ nd.outputIds) →
          envAfterRep v = envAfterNd v)
    (hevOrig : evalNodes sem env (pre ++ [nd] ++ post) = some envFinal) :
    ∃ envFinal', evalNodes sem env (pre ++ repNodes ++ post) = some envFinal' ∧
      lookupAll envFinal' liveOuts = lookupAll envFinal liveOuts := by
  rw [evalNodes_append_eq, evalNodes_append_eq] at hevOrig
  cases hPre : evalNodes sem env pre with
  | none => simp [hPre] at hevOrig
  | some envPre =>
    simp only [hPre] at hevOrig
    cases hNd : evalNode sem envPre nd with
    | none => simp [evalNodes, hNd] at hevOrig
    | some envAfterNd =>
      simp only [evalNodes, hNd] at hevOrig
      obtain ⟨envAfterRep, hEvRep, hAgree⟩ := hRep envPre envAfterNd hPre hNd
      have hPostSim : ∀ (ps : List (IRNode Op)) (e1 e2 eEnd : Env α),
          (∀ m ∈ ps, ∀ v ∈ m.inputs.toList, v ∉ repNodes.flatMap IRNode.outputIds ∨ v ∈ nd.outputIds) →
          (∀ v, (v ∉ repNodes.flatMap IRNode.outputIds ∨ v ∈ nd.outputIds) → e2 v = e1 v) →
          evalNodes sem e1 ps = some eEnd →
          ∃ eEnd', evalNodes sem e2 ps = some eEnd' ∧
            ∀ v, (v ∉ repNodes.flatMap IRNode.outputIds ∨ v ∈ nd.outputIds) → eEnd' v = eEnd v := by
        intro ps
        induction ps with
        | nil =>
          intro e1 e2 eEnd _ hAg hE
          simp only [evalNodes, Option.some.injEq] at hE
          subst hE
          exact ⟨e2, rfl, hAg⟩
        | cons m ms ih =>
          intro e1 e2 eEnd hSafe hAg hE
          simp only [evalNodes] at hE ⊢
          cases hM1 : evalNode sem e1 m with
          | none => simp [hM1] at hE
          | some e1' =>
            simp only [hM1] at hE
            have hLuEq : lookupAll e2 m.inputs.toList = lookupAll e1 m.inputs.toList :=
              lookupAll_congr e1 e2 m.inputs.toList fun v hv => hAg v (hSafe m List.mem_cons_self v hv)
            unfold evalNode at hM1 ⊢
            rw [hLuEq]
            cases hLu : lookupAll e1 m.inputs.toList with
            | none => simp [hLu] at hM1
            | some inVals =>
              simp only [hLu] at hM1 ⊢
              cases hOp : sem.evalOp m.op inVals (m.outputs.toList.map Prod.snd) with
              | none => simp [hOp] at hM1
              | some outVals =>
                simp only [hOp] at hM1 ⊢
                split at hM1
                · rename_i hSm
                  simp only [hSm, ↓reduceIte, Option.some.injEq] at hM1 ⊢
                  subst hM1
                  have hAg' : ∀ v, (v ∉ repNodes.flatMap IRNode.outputIds ∨ v ∈ nd.outputIds) →
                      bindOutputs e2 m.outputs.toList outVals v =
                      bindOutputs e1 m.outputs.toList outVals v := by
                    intro v hv
                    have hBind : ∀ (os : List (ValueId × TensorType)) (vs : List (TensorVal α)) (a b : Env α),
                        a v = b v → bindOutputs a os vs v = bindOutputs b os vs v := by
                      intro os
                      induction os with
                      | nil => intro vs a b hab; exact hab
                      | cons o rest iho =>
                        intro vs a b hab
                        cases vs with
                        | nil => exact hab
                        | cons t ts =>
                          simp only [bindOutputs]
                          apply iho ts
                          simp only [Env.set]
                          split
                          · rfl
                          · exact hab
                    exact hBind m.outputs.toList outVals e2 e1 (hAg v hv)
                  exact ih (bindOutputs e1 m.outputs.toList outVals)
                    (bindOutputs e2 m.outputs.toList outVals) eEnd
                    (fun x hx => hSafe x (List.mem_cons_of_mem _ hx)) hAg' hE
                · cases hM1
      obtain ⟨envFinal', hPost2, hAgFinal⟩ := hPostSim post envAfterNd envAfterRep envFinal
        hHelperNotOverwritten hAgree hevOrig
      rw [evalNodes_append_eq, evalNodes_append_eq, hPre]
      dsimp only
      rw [hEvRep]
      dsimp only
      rw [hPost2]
      refine ⟨envFinal', rfl, ?_⟩
      apply lookupAll_congr envFinal envFinal' liveOuts
      intro v hv
      apply hAgFinal v
      by_cases hMem : v ∈ repNodes.flatMap IRNode.outputIds
      · by_cases hOut : v ∈ nd.outputIds
        · exact Or.inr hOut
        · exact absurd hv (hHelperFreshPost v hMem hOut).2
      · exact Or.inl hMem

/-- General SSA fusion theorem for collapsing a 2-node producer→consumer pair `(nd1, nd2)`
    (with `nd1` at `i1`, `nd2` at `i2 > i1`, `nd1` outputting `midId`, `nd2` outputting `outId`,
    replacing `nd1` with `fusedNd` outputting `midId`, dropping `nd2`, and redirecting `outId ↦ midId`,
    matching the exact pattern of `HighFuse` and `CoreFuse`!). -/
theorem evalNodes_fuse_pair_subst {Op α : Type} (sem : OpSemantics Op α)
    (pre mid post : List (IRNode Op)) (nd1 nd2 fusedNd : IRNode Op)
    (midId outId : ValueId) (midTy outTy : TensorType)
    (env envFinal : Env α) (liveOuts : List ValueId)
    (hNd1Out : nd1.outputs.toList = [(midId, midTy)])
    (hNd2Out : nd2.outputs.toList = [(outId, outTy)])
    (hMidNotUsedInMid : ∀ m ∈ mid, midId ∉ m.inputs.toList)
    (hMidNotDefInMid : midId ∉ mid.flatMap IRNode.outputIds)
    (hMidNotDefInPost : midId ∉ post.flatMap IRNode.outputIds)
    (hOutNotDefInPost : outId ∉ post.flatMap IRNode.outputIds)
    (hMidNotUsedInPost : ∀ m ∈ post, midId ∉ m.inputs.toList)
    (hMidNotLive : midId ∉ liveOuts)
    (hFused : ∀ envPre env1 env2 val2,
      evalNodes sem env pre = some envPre →
      evalNode sem envPre nd1 = some env1 →
      evalNodes sem env1 mid = some env2 →
      evalNode sem env2 nd2 = some (Env.set env2 outId val2) →
      evalNode sem envPre fusedNd = some (Env.set envPre midId val2))
    (hevOrig : evalNodes sem env (pre ++ [nd1] ++ mid ++ [nd2] ++ post) = some envFinal) :
    let subst := fun (v : ValueId) => if v == outId then midId else v
    let post' := post.map fun m => { m with inputs := m.inputs.map subst }
    ∃ envFinal', evalNodes sem env (pre ++ [fusedNd] ++ mid ++ post') = some envFinal' ∧
      lookupAll envFinal' (liveOuts.map subst) = lookupAll envFinal liveOuts := by
  intro subst post'
  rw [evalNodes_append_eq, evalNodes_append_eq, evalNodes_append_eq, evalNodes_append_eq] at hevOrig
  cases hPre : evalNodes sem env pre with
  | none => simp [hPre] at hevOrig
  | some envPre =>
    simp only [hPre] at hevOrig
    cases hNd1 : evalNode sem envPre nd1 with
    | none => simp [evalNodes, hNd1] at hevOrig
    | some env1 =>
      simp only [evalNodes, hNd1] at hevOrig
      cases hMid : evalNodes sem env1 mid with
      | none => simp [hMid] at hevOrig
      | some env2 =>
        simp only [hMid] at hevOrig
        cases hNd2 : evalNode sem env2 nd2 with
        | none => simp [hNd2] at hevOrig
        | some env3 =>
          simp only [hNd2] at hevOrig
          -- Extract `val2` from `hNd2`
          have hNd2Set : ∃ val2, env3 = Env.set env2 outId val2 := by
            unfold evalNode at hNd2
            rw [hNd2Out, List.map_cons, List.map_nil] at hNd2
            cases hLu : lookupAll env2 nd2.inputs.toList with
            | none => simp [hLu] at hNd2
            | some inVals =>
              simp only [hLu] at hNd2
              cases hOp : sem.evalOp nd2.op inVals [outTy] with
              | none => simp [hOp] at hNd2
              | some outVals =>
                simp only [hOp] at hNd2
                cases outVals with
                | nil => simp [shapesMatch] at hNd2
                | cons v2 rs =>
                  cases rs with
                  | cons _ _ => simp [shapesMatch] at hNd2
                  | nil =>
                    split at hNd2
                    · simp only [Option.some.injEq] at hNd2
                      exact ⟨v2, hNd2.symm⟩
                    · cases hNd2
          obtain ⟨val2, rfl⟩ := hNd2Set
          have hNd1Set : ∃ val1, env1 = Env.set envPre midId val1 := by
            unfold evalNode at hNd1
            rw [hNd1Out, List.map_cons, List.map_nil] at hNd1
            cases hLu : lookupAll envPre nd1.inputs.toList with
            | none => simp [hLu] at hNd1
            | some inVals =>
              simp only [hLu] at hNd1
              cases hOp : sem.evalOp nd1.op inVals [midTy] with
              | none => simp [hOp] at hNd1
              | some outVals =>
                simp only [hOp] at hNd1
                cases outVals with
                | nil => simp [shapesMatch] at hNd1
                | cons v1 rs =>
                  cases rs with
                  | cons _ _ => simp [shapesMatch] at hNd1
                  | nil =>
                    split at hNd1
                    · simp only [Option.some.injEq] at hNd1
                      exact ⟨v1, hNd1.symm⟩
                    · cases hNd1
          obtain ⟨val1, hEnv1Eq⟩ := hNd1Set
          have hFusedEv := hFused envPre env1 env2 val2 hPre hNd1 hMid hNd2
          -- Step `mid` under `Env.set envPre midId val2` vs `env1 = Env.set envPre midId val1`:
          -- since no node in `mid` reads `midId`, both produce environments agreeing on all `v ≠ midId`
          -- and `env2' midId = some val2`!
          have hMidSim : ∀ (ms : List (IRNode Op)) (a b eEnd : Env α),
              (∀ m ∈ ms, midId ∉ m.inputs.toList) →
              (midId ∉ ms.flatMap IRNode.outputIds) →
              (∀ v, v ≠ midId → b v = a v) →
              b midId = some val2 →
              evalNodes sem a ms = some eEnd →
              ∃ eEnd', evalNodes sem b ms = some eEnd' ∧
                (∀ v, v ≠ midId → eEnd' v = eEnd v) ∧ eEnd' midId = some val2 := by
            intro ms
            induction ms with
            | nil =>
              intro a b eEnd _ _ hAg hM hE
              simp only [evalNodes, Option.some.injEq] at hE
              subst hE
              exact ⟨b, rfl, hAg, hM⟩
            | cons m rest ih =>
              intro a b eEnd hNoUse hNoDef hAg hM hE
              simp only [evalNodes] at hE ⊢
              cases hMa : evalNode sem a m with
              | none => simp [hMa] at hE
              | some a' =>
                simp only [hMa] at hE
                have hLuEq : lookupAll b m.inputs.toList = lookupAll a m.inputs.toList :=
                  lookupAll_congr a b m.inputs.toList fun v hv =>
                    hAg v (fun heq => hNoUse m List.mem_cons_self (heq ▸ hv))
                unfold evalNode at hMa ⊢
                rw [hLuEq]
                cases hLu : lookupAll a m.inputs.toList with
                | none => simp [hLu] at hMa
                | some inVals =>
                  simp only [hLu] at hMa ⊢
                  cases hOp : sem.evalOp m.op inVals (m.outputs.toList.map Prod.snd) with
                  | none => simp [hOp] at hMa
                  | some outVals =>
                    simp only [hOp] at hMa ⊢
                    split at hMa
                    · rename_i hSm
                      simp only [hSm, ↓reduceIte, Option.some.injEq] at hMa ⊢
                      subst hMa
                      have hMidNotM : midId ∉ m.outputIds :=
                        fun hm => hNoDef (List.mem_flatMap.mpr ⟨m, List.mem_cons_self, hm⟩)
                      have hMidNotRest : midId ∉ rest.flatMap IRNode.outputIds := fun hm => by
                        rw [List.mem_flatMap] at hm
                        obtain ⟨x, hx, hxm⟩ := hm
                        exact hNoDef (List.mem_flatMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hxm⟩)
                      have hAg' : ∀ v, v ≠ midId →
                          bindOutputs b m.outputs.toList outVals v =
                          bindOutputs a m.outputs.toList outVals v := by
                        intro v hv
                        have hB : ∀ (os : List (ValueId × TensorType)) (vs : List (TensorVal α)) (x y : Env α),
                            x v = y v → bindOutputs x os vs v = bindOutputs y os vs v := by
                          intro os; induction os with
                          | nil => intro _ _ _ h; exact h
                          | cons o os' iho =>
                            intro vs x y hxy; cases vs with
                            | nil => exact hxy
                            | cons t ts =>
                              simp only [bindOutputs]
                              exact iho ts _ _ (by simp only [Env.set]; split; rfl; exact hxy)
                        exact hB m.outputs.toList outVals b a (hAg v hv)
                      have hM' : bindOutputs b m.outputs.toList outVals midId = some val2 := by
                        rw [bindOutputs_not_mem b m.outputs.toList outVals midId hMidNotM, hM]
                      exact ih (bindOutputs a m.outputs.toList outVals)
                        (bindOutputs b m.outputs.toList outVals) eEnd
                        (fun x hx => hNoUse x (List.mem_cons_of_mem _ hx)) hMidNotRest hAg' hM' hE
                    · cases hMa
          obtain ⟨env2', hMid2, hAg2, hMidVal2⟩ := hMidSim mid env1 (Env.set envPre midId val2) env2
            hMidNotUsedInMid hMidNotDefInMid
            (fun v hv => by rw [hEnv1Eq]; simp [Env.set, hv])
            (by simp [Env.set]) hMid
          -- Now `env2' (subst v) = (Env.set env2 outId val2) v` for all `v ≠ midId`!
          have hPostRel : ∀ v, v ≠ midId → env2' (subst v) = Env.set env2 outId val2 v := by
            intro v hv
            dsimp only [subst]
            simp only [Env.set]
            by_cases hvo : v = outId
            · subst hvo; simp [hMidVal2]
            · simp only [beq_iff_eq, hvo, ↓reduceIte]
              exact hAg2 v hv
          -- Simulate `post'` vs `post`
          have hPostSim : ∀ (ps : List (IRNode Op)) (a b eEnd : Env α),
              (∀ m ∈ ps, midId ∉ m.inputs.toList) →
              (midId ∉ ps.flatMap IRNode.outputIds) →
              (outId ∉ ps.flatMap IRNode.outputIds) →
              (∀ v, v ≠ midId → b (subst v) = a v) →
              evalNodes sem a ps = some eEnd →
              ∃ eEnd', evalNodes sem b (ps.map fun m => { m with inputs := m.inputs.map subst }) = some eEnd' ∧
                ∀ v, v ≠ midId → eEnd' (subst v) = eEnd v := by
            intro ps
            induction ps with
            | nil =>
              intro a b eEnd _ _ _ hRel hE
              simp only [List.map_nil, evalNodes, Option.some.injEq] at hE ⊢
              subst hE
              exact ⟨b, rfl, hRel⟩
            | cons m rest ih =>
              intro a b eEnd hNoUse hNoDefM hNoDefO hRel hE
              simp only [List.map_cons, evalNodes] at hE ⊢
              cases hMa : evalNode sem a m with
              | none => simp [hMa] at hE
              | some a' =>
                simp only [hMa] at hE
                have hLuEq : lookupAll b (m.inputs.map subst).toList = lookupAll a m.inputs.toList := by
                  rw [Array.toList_map]
                  have hGo : ∀ (xs : List ValueId), (∀ v ∈ xs, v ≠ midId) →
                      lookupAll b (xs.map subst) = lookupAll a xs := by
                    intro xs hxs
                    induction xs with
                    | nil => rfl
                    | cons x xs' ihx =>
                      simp only [List.map_cons, lookupAll]
                      rw [hRel x (hxs x List.mem_cons_self),
                          ihx (fun u hu => hxs u (List.mem_cons_of_mem _ hu))]
                  exact hGo m.inputs.toList fun v hv heq => hNoUse m List.mem_cons_self (heq ▸ hv)
                unfold evalNode at hMa ⊢
                rw [hLuEq]
                cases hLu : lookupAll a m.inputs.toList with
                | none => simp [hLu] at hMa
                | some inVals =>
                  simp only [hLu] at hMa ⊢
                  cases hOp : sem.evalOp m.op inVals (m.outputs.toList.map Prod.snd) with
                  | none => simp [hOp] at hMa
                  | some outVals =>
                    simp only [hOp] at hMa ⊢
                    split at hMa
                    · rename_i hSm
                      simp only [hSm, ↓reduceIte, Option.some.injEq] at hMa ⊢
                      subst hMa
                      have hNoM1 : midId ∉ m.outputIds :=
                        fun hm => hNoDefM (List.mem_flatMap.mpr ⟨m, List.mem_cons_self, hm⟩)
                      have hNoO1 : outId ∉ m.outputIds :=
                        fun hm => hNoDefO (List.mem_flatMap.mpr ⟨m, List.mem_cons_self, hm⟩)
                      have hNoMR : midId ∉ rest.flatMap IRNode.outputIds := fun hm => by
                        rw [List.mem_flatMap] at hm; obtain ⟨x, hx, hxm⟩ := hm
                        exact hNoDefM (List.mem_flatMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hxm⟩)
                      have hNoOR : outId ∉ rest.flatMap IRNode.outputIds := fun hm => by
                        rw [List.mem_flatMap] at hm; obtain ⟨x, hx, hxm⟩ := hm
                        exact hNoDefO (List.mem_flatMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hxm⟩)
                      have hRel' : ∀ v, v ≠ midId →
                          bindOutputs b m.outputs.toList outVals (subst v) =
                          bindOutputs a m.outputs.toList outVals v := by
                        intro v hv
                        have hB : ∀ (os : List (ValueId × TensorType)) (vs : List (TensorVal α)) (x y : Env α),
                            midId ∉ os.map Prod.fst → outId ∉ os.map Prod.fst →
                            x (subst v) = y v →
                            bindOutputs x os vs (subst v) = bindOutputs y os vs v := by
                          intro os; induction os with
                          | nil => intro _ _ _ _ _ h; exact h
                          | cons o os' iho =>
                            intro vs x y hnm hno hxy
                            cases vs with
                            | nil => exact hxy
                            | cons t ts =>
                              simp only [bindOutputs]
                              have hoNeM : o.1 ≠ midId := fun heq => hnm (by simp [heq])
                              have hoNeO : o.1 ≠ outId := fun heq => hno (by simp [heq])
                              apply iho ts _ _
                                (fun h => hnm (List.mem_cons_of_mem _ h))
                                (fun h => hno (List.mem_cons_of_mem _ h))
                              simp only [Env.set, subst]
                              by_cases hvo : v = outId
                              · have hvoT : (v == outId) = true := by simp [hvo]
                                simp only [hvoT, ↓reduceIte]
                                have h1 : (midId == o.1) = false := by simp [Ne.symm hoNeM]
                                have h2 : (v == o.1) = false := by rw [hvo]; simp [Ne.symm hoNeO]
                                rw [h1, h2]
                                dsimp only [subst] at hxy
                                rw [hvoT] at hxy
                                exact hxy
                              · have hvoB : (v == outId) = false := by simp [hvo]
                                simp only [hvoB, Bool.false_eq_true, ↓reduceIte]
                                split
                                · rfl
                                · dsimp only [subst] at hxy
                                  rw [hvoB] at hxy
                                  exact hxy
                        exact hB m.outputs.toList outVals b a hNoM1 hNoO1 (hRel v hv)
                      exact ih (bindOutputs a m.outputs.toList outVals)
                        (bindOutputs b m.outputs.toList outVals) eEnd
                        (fun x hx => hNoUse x (List.mem_cons_of_mem _ hx)) hNoMR hNoOR hRel' hE
                    · cases hMa
          obtain ⟨envFinal', hPost2, hFinalRel⟩ := hPostSim post (Env.set env2 outId val2) env2' envFinal
            hMidNotUsedInPost hMidNotDefInPost hOutNotDefInPost hPostRel hevOrig
          rw [evalNodes_append_eq, evalNodes_append_eq, evalNodes_append_eq, hPre]
          dsimp only
          simp only [evalNodes, hFusedEv, hMid2]
          refine ⟨envFinal', hPost2, ?_⟩
          have hLuOut : ∀ (xs : List ValueId), (∀ v ∈ xs, v ≠ midId) →
              lookupAll envFinal' (xs.map subst) = lookupAll envFinal xs := by
            intro xs hxs
            induction xs with
            | nil => rfl
            | cons x xs' ihx =>
              simp only [List.map_cons, lookupAll]
              rw [hFinalRel x (hxs x List.mem_cons_self),
                  ihx (fun u hu => hxs u (List.mem_cons_of_mem _ hu))]
          exact hLuOut liveOuts fun v hv heq => hMidNotLive (heq ▸ hv)


-- ----------------------------------------------------------------------------
-- Shared Cross-Pass Helpers (BN Affine, Range Loops, Diagonal 1x1 Conv)
-- ----------------------------------------------------------------------------

/-- Exact algebraic counterpart of `HighFuse.computeBNAffineF64`:
    `factor o = scale o * invStd o`, `biasShift o = bnBias o - mean o * factor o`. -/
def bnAffineFactor {α : Type} [ScalarField α] (scale invStd : Nat → α) (o : Nat) : α :=
  mul (scale o) (invStd o)

def bnAffineBiasShift {α : Type} [ScalarField α] (scale bnBias mean invStd : Nat → α) (o : Nat) : α :=
  sub (bnBias o) (mul (mean o) (bnAffineFactor scale invStd o))

/-- Reusable loop-to-foldl bridge for `for i in [:n]` over `Id`. -/
theorem forIn_range_id_yield_eq_foldl {β : Type} (n : Nat) (init : β) (step : Nat → β → β) :
    (forIn (m := Id) [:n] init fun i acc => pure (ForInStep.yield (step i acc))) =
    (List.range' 0 n 1).foldl (fun acc i => step i acc) init := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hSz : ([:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
  have hStart : ([:n] : Std.Legacy.Range).start = 0 := rfl
  have hStep : ([:n] : Std.Legacy.Range).step = 1 := rfl
  rw [hStart, hSz, hStep]
  have hL : ∀ (xs : List Nat) (acc : β),
      (forIn (m := Id) xs acc fun i a => pure (ForInStep.yield (step i a))) =
      xs.foldl (fun a i => step i a) acc := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x rest ih =>
      intro acc
      simp only [List.forIn_cons, List.foldl_cons, pure, bind]
      exact ih (step x acc)
  exact hL (List.range' 0 n 1) init

/-- Reusable loop-to-foldl bridge for `for i in [:n]` over `Except String`. -/
theorem forIn_range_except_yield_eq_foldl {β : Type} (n : Nat) (init : β) (step : Nat → β → β) :
    (forIn (m := Except String) [:n] init fun i acc => pure (ForInStep.yield (step i acc))) =
    .ok ((List.range' 0 n 1).foldl (fun acc i => step i acc) init) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hSz : ([:n] : Std.Legacy.Range).size = n := by simp [Std.Legacy.Range.size]
  have hStart : ([:n] : Std.Legacy.Range).start = 0 := rfl
  have hStep : ([:n] : Std.Legacy.Range).step = 1 := rfl
  rw [hStart, hSz, hStep]
  have hL : ∀ (xs : List Nat) (acc : β),
      (forIn (m := Except String) xs acc fun i a => pure (ForInStep.yield (step i a))) =
      .ok (xs.foldl (fun a i => step i a) acc) := by
    intro xs
    induction xs with
    | nil => intro acc; rfl
    | cons x rest ih =>
      intro acc
      simp only [List.forIn_cons, List.foldl_cons, pure, Except.pure, bind, Except.bind]
      exact ih (step x acc)
  exact hL (List.range' 0 n 1) init

/-- Diagonal 1x1 convolution exactness (directly justifying `Decompose.buildDiagWeights` used
    in `HighOp.batchNorm`, `HighOp.layerNorm`, and `LayoutSelect` fast per-channel ops!):
    a dense 1x1 conv with weights `W[oc, ic] = if oc = ic then factor oc else 0` and optional bias `b?`
    computes `factor oc * x[oc, y, x] + (b oc)` at EVERY `(oc, y, x)` with `oc < C`! -/
theorem diagConv1x1_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (C H W : Nat) (x : Nat → Nat → Nat → α) (factor : Nat → α) (bias? : Option (Nat → α))
    (oc oy ox : Nat) (hoc : oc < C) (hoy : oy < H) (hox : ox < W) :
    let diagW : Nat → Nat → Nat → Nat → α :=
      fun o i _ _ => if o = i then factor o else zero
    evalConvElem ops H W C C 1 1 1 1 0 0 x diagW bias? .none oc oy ox =
      match bias? with
      | some b => add (mul (factor oc) (x oc oy ox)) (b oc)
      | none => mul (factor oc) (x oc oy ox) := by
  intro diagW
  unfold evalConvElem applyConvAct
  dsimp only
  have hDiv : oc / C = 0 := Nat.div_eq_of_lt hoc
  have hMatch : ∀ a1 a2 : α, a1 = a2 →
      (match bias? with | some b => add a1 (b oc) | none => a1) =
      (match bias? with | some b => add a2 (b oc) | none => a2) := fun _ _ h => by rw [h]
  apply hMatch
  rw [sumFin_single C oc hoc]
  · simp only [sumFin, zero_add, diagW, ↓reduceIte, hDiv, Nat.zero_mul, Nat.zero_add]
    have hIn : (0 : Int) ≤ (oy : Int) * (1 : Int) + (0 : Int) - (0 : Int) ∧
               (oy : Int) * (1 : Int) + (0 : Int) - (0 : Int) < (H : Int) ∧
               (0 : Int) ≤ (ox : Int) * (1 : Int) + (0 : Int) - (0 : Int) ∧
               (ox : Int) * (1 : Int) + (0 : Int) - (0 : Int) < (W : Int) := by omega
    have hyE : ((oy : Int) * (1 : Int) + (0 : Int) - (0 : Int)).toNat = oy := by omega
    have hxE : ((ox : Int) * (1 : Int) + (0 : Int) - (0 : Int)).toNat = ox := by omega
    simp only [Int.ofNat_zero, Int.ofNat_one, hIn, and_self, ↓reduceIte, hyE, hxE]
  · intro i _ hne
    simp only [sumFin, zero_add, diagW, Ne.symm hne, ↓reduceIte, zero_mul]

-- ============================================================================
-- Section 5: L2 `evalAne` 4D Value Semantics & `LayoutSelect` Equivalence
-- ============================================================================

/-- Exact scalar Planar Engine unary op evaluation (`PeOp.abs`, `square`, `chain`). -/
def evalPeUnaryScalar {α : Type} [ScalarField α] (ops : ScalarOps α) (op : PeOp) (x : α) : α :=
  match op with
  | .abs => ops.abs x
  | .square => mul x x
  | .chain inScale? bias? scale? =>
    let v1 := match inScale? with | some s => mul x (ops.f16Val s) | none => x
    let v2 := match bias? with | some b => add v1 (ops.f16Val b) | none => v1
    match scale? with | some s => mul v2 (ops.f16Val s) | none => v2
  | .binary _ _ _ _ => x

/-- Exact scalar Planar Engine binary op evaluation (`PeBinOp` with optional `rev`). -/
def evalPeBinaryScalar {α : Type} [ScalarField α] (ops : ScalarOps α)
    (op : PeBinOp) (rev : Bool) (a b : α) : α :=
  let (lhs, rhs) := if rev then (b, a) else (a, b)
  match op with
  | .add => add lhs rhs
  | .sub => sub lhs rhs
  | .mul => mul lhs rhs
  | .max => ops.maxOp lhs rhs
  | .min => ops.minOp lhs rhs

/-- Exact 2D spatial pooling element at `(c, oy, ox)` for `PoolKind` (`.max` or `.avg`),
    with padding `(pt, pl)` and `excludePad`. -/
def evalPool2DElem {α : Type} [ScalarField α] (ops : ScalarOps α)
    (kind : PoolKind) (H W kh kw sh sw pt pl : Nat) (excludePad : Bool)
    (x : Nat → Nat → Nat → α) (c oy ox : Nat) : α :=
  match kind with
  | .max =>
    -- Collect in-bounds window values; for global valid pool `(pt=0, pl=0, kh=H, kw=W)`, all taps are in bounds
    let vals := (List.range kh).flatMap fun (ky : Nat) =>
      (List.range kw).filterMap fun (kx : Nat) =>
        let iy : Int := (oy * sh : Int) + (ky : Int) - (pt : Int)
        let ix : Int := (ox * sw : Int) + (kx : Int) - (pl : Int)
        if 0 ≤ iy ∧ iy < (H : Int) ∧ 0 ≤ ix ∧ ix < (W : Int) then
          some (x c iy.toNat ix.toNat)
        else
          none
    match vals with
    | [] => zero
    | v :: vs => vs.foldl ops.maxOp v
  | .avg =>
    let sumVal := sumFin kh fun ky =>
      sumFin kw fun kx =>
        let iy : Int := (oy * sh : Int) + (ky : Int) - (pt : Int)
        let ix : Int := (ox * sw : Int) + (kx : Int) - (pl : Int)
        if 0 ≤ iy ∧ iy < (H : Int) ∧ 0 ≤ ix ∧ ix < (W : Int) then
          x c iy.toNat ix.toNat
        else
          zero
    let cnt : Nat :=
      if excludePad then
        ((List.range kh).map fun (ky : Nat) =>
          ((List.range kw).filter fun (kx : Nat) =>
            let iy : Int := (oy * sh : Int) + (ky : Int) - (pt : Int)
            let ix : Int := (ox * sw : Int) + (kx : Int) - (pl : Int)
            decide (0 ≤ iy ∧ iy < (H : Int) ∧ 0 ≤ ix ∧ ix < (W : Int))).length).sum
      else
        kh * kw
    div sumVal (ofNat cnt)

end Vane.Proofs.C5SemanticPasses
