import Vane.Pe
import Vane.Program
import Vane.Spec.Machine

/-!
# What a PE unary op means (spec-owned, frozen)

`peUnarySem` gives the value of one output element, written against the abstract scalar of
`Machine.PeScalar`, so the exact instance and the fp16 instance are covered by the same
statements. The logical-tensor view reads and builds surfaces in the layout the compiler
uses for its I/O surfaces (`Vane.Program.makeFp16Surface`).
-/

namespace Vane.Spec

open Vane.Binary
open Vane.Pe
open Vane.Program
open Vane.Spec.Machine

/-- One output element of a unary PE op; `none` for every op that is not `abs` or `square`. -/
def peUnarySem {α : Type} [PeScalar α] (op : PeOp) (v : α) : Option α :=
  match op with
  | .abs => some (PeScalar.roundOut (PeScalar.abs v))
  | .square => some (PeScalar.roundOut (PeScalar.mul v v))
  | _ => none

/-- Exact rational arithmetic: `roundOut` is the identity. -/
instance : PeScalar Rat where
  abs x := if x < 0 then -x else x
  mul x y := x * y
  roundOut x := x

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

example (v : Rat) : peUnarySem .abs v = some (if v < 0 then -v else v) := rfl
example (v : Rat) : peUnarySem .square v = some (v * v) := rfl
example : peUnarySem (α := Rat) (.chain none (some 0) none) 1 = none := rfl
example : surfRow { c := 2, h := 3, w := 33 } = 128 := by decide
example : surfOffset { c := 2, h := 3, w := 33 } 1 2 5 = 384 + 256 + 10 := by decide

end Vane.Spec
