import Vane.Pe
import Vane.Program
import Vane.Spec.Machine

/-!
# What a PE op means (spec-owned, frozen)

`peUnarySem` gives the value of one output element of `abs` and `square`, and `peSem` of every
`PeOp`, written against the abstract scalar of `Machine.PeScalar`, so the exact instance and the
fp16 instance are covered by the same statements. The logical-tensor view reads and builds
surfaces in the layout the compiler uses for its I/O surfaces
(`Vane.Program.makeFp16Surface`).
-/

namespace Vane.Spec

open Vane.Binary
open Vane.Float16
open Vane.Pe
open Vane.Program
open Vane.Spec.Machine

/-- One output element of a unary PE op; `none` for every op that is not `abs` or `square`. -/
def peUnarySem {α : Type} [PeScalar α] (op : PeOp) (v : α) : Option α :=
  match op with
  | .abs => some (PeScalar.roundOut (PeScalar.abs v))
  | .square => some (PeScalar.roundOut (PeScalar.mul v v))
  | _ => none

/-- The rational value of an exact dyadic. -/
def ratOfExact (v : F16Exact) : Rat :=
  let m : Rat := if v.neg then -(v.mag : Rat) else v.mag
  if v.exp ≥ 0 then m * ((2 ^ v.exp.toNat : Nat) : Rat) else m / ((2 ^ (-v.exp).toNat : Nat) : Rat)

/-- Exact rational arithmetic: `roundOut` and `step` are the identity; a chain constant has the
    value the fp16 instance gives its register word. A non-finite chain constant is therefore the
    rational `±2^128` here and is not clamped, so this instance does not mirror the device on
    non-finite constants. -/
instance : PeScalar Rat where
  abs x := if x < 0 then -x else x
  mul x y := x * y
  roundOut x := x
  add x y := x + y
  sub x y := x - y
  max x y := if y ≤ x then x else y
  min x y := if x ≤ y then x else y
  const w := ratOfExact (F16Exact.ofReg w)
  step x := x

/-- A logical `(C, H, W)` tensor. -/
abbrev Tensor (α : Type) (d : TensorDims) := Fin d.c → Fin d.h → Fin d.w → α

/-- Row stride of a compiler I/O surface (`makeFp16Surface`: `alignUp (2 * W) 64`). -/
def surfRow (d : TensorDims) : Nat := alignUp (2 * d.w) dmaLineBytes

/-- Plane (channel) stride of a compiler I/O surface: `H * rowStride`. -/
def surfPlane (d : TensorDims) : Nat := d.h * surfRow d

/-- Byte span of a compiler I/O surface: `C * planeStride`. -/
def surfSpan (d : TensorDims) : Nat := d.c * surfPlane d

/-- Byte offset of element `(ch, y, x)` in a compiler I/O surface. -/
def surfOffset (d : TensorDims) (ch y x : Nat) : Nat :=
  ch * surfPlane d + y * surfRow d + 2 * x

/-- Element `(ch, y, x)` of a surface in the compiler's layout. -/
def elem {α : Type} (d : TensorDims) (s : Surface α) (ch y x : Nat) : Option α :=
  s.getD (surfOffset d ch y x / 2) none

/-- The surface holding tensor `x` in the compiler's layout; row padding holds no value. -/
def surfaceOf {α : Type} (d : TensorDims) (x : Tensor α d) : Surface α :=
  Array.ofFn (n := surfSpan d / 2) fun i =>
    let b := 2 * i.val
    let ch := b / surfPlane d
    let y := b % surfPlane d / surfRow d
    let xb := b % surfPlane d % surfRow d
    if hc : ch < d.c then
      if hy : y < d.h then
        if hx : xb / 2 < d.w then some (x ⟨ch, hc⟩ ⟨y, hy⟩ ⟨xb / 2, hx⟩) else none
      else none
    else none

/-! ## Every `PeOp` -/

/-- One output element of a chain on input element `v`: multiply by `inScale`, add `bias`,
    multiply by `scale`, skipping absent constants, with the intermediate rounding after each
    step and the writeback rounding at the end. A constant means what its binary32 register
    word `f16ToF32Bits c` means (`PeScalar.const`), which is all the hardware sees. -/
def peChainSem {α : Type} [PeScalar α] (inScale bias scale : Option UInt16) (v : α) : α :=
  let k (c : UInt16) : α := PeScalar.const (f16ToF32Bits c)
  let t := match inScale with | some c => PeScalar.step (PeScalar.mul v (k c)) | none => v
  let t := match bias with | some c => PeScalar.step (PeScalar.add t (k c)) | none => t
  let t := match scale with | some c => PeScalar.step (PeScalar.mul t (k c)) | none => t
  PeScalar.roundOut t

/-- One output element of a binary op on `a` (from `x`, surface 0) and `b` (from `z`,
    surface 1): `x op z`, or `z op x` when `rev`. -/
def peBinarySem {α : Type} [PeScalar α] (op : PeBinOp) (rev : Bool) (a b : α) : α :=
  let f : α → α → α := match op with
    | .add => PeScalar.add
    | .sub => PeScalar.sub
    | .mul => PeScalar.mul
    | .max => PeScalar.max
    | .min => PeScalar.min
  PeScalar.roundOut (if rev then f b a else f a b)

/-- Broadcast output shape of two input shapes: the per-axis maximum. Total; it is the shape of
    `x op z` whenever each axis pair is equal or has a 1. -/
def bcastDims (x z : TensorDims) : TensorDims :=
  { c := max x.c z.c, h := max x.h z.h, w := max x.w z.w }

/-- Element `(ch, y, x)` of a tensor read with broadcast: an axis of size 1 reads index 0.
    `none` when the index is outside the tensor. -/
def Tensor.bget {α : Type} {d : TensorDims} (t : Tensor α d) (ch y x : Nat) : Option α :=
  let ch := if d.c = 1 then 0 else ch
  let y := if d.h = 1 then 0 else y
  let x := if d.w = 1 then 0 else x
  if hc : ch < d.c then
    if hy : y < d.h then
      if hx : x < d.w then some (t ⟨ch, hc⟩ ⟨y, hy⟩ ⟨x, hx⟩) else none
    else none
  else none

/-- A broadcast read has a value whenever each index is in range or its axis has size 1. -/
theorem Tensor.bget_isSome {α : Type} {d : TensorDims} (t : Tensor α d) {ch y x : Nat}
    (hc : ch < d.c ∨ d.c = 1) (hy : y < d.h ∨ d.h = 1) (hx : x < d.w ∨ d.w = 1) :
    (t.bget ch y x).isSome = true := by
  have h1 : (if d.c = 1 then 0 else ch) < d.c := by split <;> omega
  have h2 : (if d.h = 1 then 0 else y) < d.h := by split <;> omega
  have h3 : (if d.w = 1 then 0 else x) < d.w := by split <;> omega
  simp [Tensor.bget, h1, h2, h3]

/-- The input tensors of an op compiled with primary dims `d`: `x : src1Dims` and
    `z : src2Dims` for a binary op (`d` is not used), one tensor of shape `d` otherwise. -/
abbrev PeInputs (α : Type) (op : PeOp) (d : TensorDims) : Type :=
  match op with
  | .binary _ xd zd _ => Tensor α xd × Tensor α zd
  | _ => Tensor α d

/-- The output shape of an op compiled with primary dims `d`. -/
def peOutDims (op : PeOp) (d : TensorDims) : TensorDims :=
  match op with
  | .binary _ xd zd _ => bcastDims xd zd
  | _ => d

/-- The input surfaces of an op, in surface order (`x`, then `z`). -/
def peInputSurfaces {α : Type} (op : PeOp) (d : TensorDims) (xs : PeInputs α op d) :
    Array (Surface α) :=
  match op, xs with
  | .binary _ xd zd _, (x, z) => #[surfaceOf xd x, surfaceOf zd z]
  | .abs, x => #[surfaceOf d x]
  | .square, x => #[surfaceOf d x]
  | .chain _ _ _, x => #[surfaceOf d x]

/-- Output element `(ch, y, x)` of any `PeOp`. It has a value at every index of `peOutDims op d`
    when the shapes of a binary op are non-empty and broadcast-compatible
    (`Tensor.bget_isSome`). -/
def peSem {α : Type} [PeScalar α] (op : PeOp) (d : TensorDims) (xs : PeInputs α op d)
    (ch y x : Nat) : Option α :=
  match op, xs with
  | .abs, t => (t.bget ch y x).map fun v => PeScalar.roundOut (PeScalar.abs v)
  | .square, t => (t.bget ch y x).map fun v => PeScalar.roundOut (PeScalar.mul v v)
  | .chain inScale bias scale, t => (t.bget ch y x).map (peChainSem inScale bias scale)
  | .binary op _ _ rev, (tx, tz) =>
    (tx.bget ch y x).bind fun a => (tz.bget ch y x).map fun b => peBinarySem op rev a b

example (v : Rat) : peUnarySem .abs v = some (if v < 0 then -v else v) := rfl
example (v : Rat) : peUnarySem .square v = some (v * v) := rfl
example : peUnarySem (α := Rat) (.chain none (some 0) none) 1 = none := rfl
example (v : Rat) : peSem (α := Rat) .abs ⟨1, 1, 1⟩ (fun _ _ _ => v) 0 0 0 = peUnarySem .abs v := rfl
example (v : Rat) : peSem (α := Rat) .square ⟨1, 1, 1⟩ (fun _ _ _ => v) 0 0 0 = peUnarySem .square v := rfl
example (a b : Rat) : peBinarySem .sub false a b = a - b := rfl
example (a b : Rat) : peBinarySem .sub true a b = b - a := rfl
example (a b : Rat) : peBinarySem .max false a b = if b ≤ a then a else b := rfl
example (v : Rat) (k : UInt16) :
    peChainSem none (some k) none v = v + ratOfExact (F16Exact.ofReg (f16ToF32Bits k)) := rfl
example (v : Rat) (a b : UInt16) :
    peChainSem (some a) none (some b) v =
      v * ratOfExact (F16Exact.ofReg (f16ToF32Bits a)) * ratOfExact (F16Exact.ofReg (f16ToF32Bits b)) := rfl
example : bcastDims ⟨4, 1, 16⟩ ⟨1, 8, 1⟩ = ⟨4, 8, 16⟩ := by decide
example : peOutDims (.binary .add ⟨4, 1, 16⟩ ⟨1, 8, 1⟩ true) ⟨9, 9, 9⟩ = ⟨4, 8, 16⟩ := by decide
example : surfRow { c := 2, h := 3, w := 33 } = 128 := by decide
example : surfOffset { c := 2, h := 3, w := 33 } 1 2 5 = 384 + 256 + 10 := by decide

end Vane.Spec
