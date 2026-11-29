import Vane.Proofs.Core.MachineRegs
import Vane.Spec.Semantics

/-!
# DMA ports and addressing in the machine model

Independent of the op a task computes:

* `decodePort_ok`, `checkPort_ok`: when the model resolves a port and accepts its bounds;
* `Port.coordOf_offset`: `coordOf` inverts `offset` on a port whose strides do not overlap;
* the compiler's surface layout (`surfRow`, `surfPlane`, `surfSpan`, `surfOffset`) as the port
  `surfPort`, with `checkPort_surfPort` and `elem_surfaceOf`;
* `portTable`, the output surface every task tabulates through its result port, with
  `elem_portTable`;
* `elem_surfaceOf_bget`: a read at a broadcast index is the tensor's broadcast read.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Hwx
open Vane.Pe
open Vane.Verify
open Vane.Spec
open Vane.Spec.Machine

/-! ## Resolving and checking a port -/

theorem surfaceDirection_bne_self (dir : SurfaceDirection) : (dir != dir) = false := by
  cases dir <;> rfl

/-- `decodePort` on a base pair tagged with a BAR slot that resolves to a surface of the
    expected direction. -/
theorem decodePort_ok (info : HwxInfo) (ws : Array DecodedWrite) (lo hi rowA planeA : Nat)
    (dir : SurfaceDirection) (name : String) (slot : UInt8) (s : ValidatedSurface)
    {vLo vHi row plane : UInt32} {sRow sPlane : Option UInt8}
    (hLo : Writes ws lo vLo (some slot)) (hHi : Writes ws hi vHi (some slot))
    (hBar : resolveBarTarget info slot = .ok (.surface s)) (hDir : s.direction = dir)
    (hRow : Writes ws rowA row sRow) (hPlane : Writes ws planeA plane sPlane) :
    decodePort info ws lo hi rowA planeA dir name =
      .ok (s, { base := (vHi.toNat <<< 32) ||| vLo.toNat, row := row.toNat, plane := plane.toNat }) := by
  obtain ⟨wLo, hLoF, rfl, hLoS⟩ := hLo
  obtain ⟨wHi, hHiF, rfl, hHiS⟩ := hHi
  subst hDir
  simp [decodePort, hLoF, hHiF, hLoS, hHiS, hBar, hRow.reg, hPlane.reg, surfaceDirection_bne_self, bind,
    Except.bind, pure, Except.pure]

/-- `checkPort` accepts a 64-byte aligned port whose strides do not overlap and whose extent
    lies inside the surface. -/
theorem checkPort_ok (s : ValidatedSurface) (p : Port) (c h w : Nat) (name : String)
    (hb : p.base % 64 = 0) (hr : p.row % 64 = 0) (hp : p.plane % 64 = 0)
    (hw : 2 * w ≤ p.row) (hh : h * p.row ≤ p.plane)
    (hext : p.base + alignUp (2 * w + (h - 1) * p.row + (c - 1) * p.plane) 64 ≤
      min s.span.toNat s.sect.size.toNat) :
    checkPort s p c h w name = .ok () := by
  simp [checkPort, hb, hr, hp, Nat.not_lt.mpr hw, Nat.not_lt.mpr hh, Nat.not_lt.mpr hext, pure,
    Except.pure]

/-! ## Addressing -/

/-- Splitting an offset `ch * P + y * R + xb` back into its three parts. -/
theorem offset_decompose (P R ch y xb : Nat) (hx : xb < R) (hy : y * R + xb < P) :
    (ch * P + y * R + xb) / P = ch ∧ (ch * P + y * R + xb) % P / R = y ∧
      (ch * P + y * R + xb) % P % R = xb := by
  have hP : 0 < P := by omega
  have h1 : (ch * P + y * R + xb) % P = y * R + xb := by
    rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hy]
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.add_assoc, Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt hy, Nat.add_zero]
  · rw [h1, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx, Nat.add_zero]
  · rw [h1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hx]

/-- With non-overlapping strides, an in-range row offset plus a whole element stays inside its
    plane. -/
theorem row_offset_lt_plane {P R h w y x : Nat} (hw : 2 * w ≤ R) (hh : h * R ≤ P) (hy : y < h)
    (hx : x < w) : y * R + 2 * x + 2 ≤ P := by
  have := Nat.mul_le_mul_right R (show y + 1 ≤ h from hy)
  rw [Nat.succ_mul] at this
  omega

/-- `coordOf` inverts `offset` on every coordinate of `c × h × w`. -/
theorem Port.coordOf_offset (p : Port) {c h w ch y x : Nat} (hw : 2 * w ≤ p.row)
    (hh : h * p.row ≤ p.plane) (hch : ch < c) (hy : y < h) (hx : x < w) :
    p.coordOf c h w (p.offset ch y x) = some (ch, y, x) := by
  have hlt := row_offset_lt_plane hw hh hy hx
  obtain ⟨h0, h1, h2⟩ := offset_decompose p.plane p.row ch y (2 * x) (by omega) (by omega)
  have hsub : p.offset ch y x - p.base = ch * p.plane + y * p.row + 2 * x := by
    unfold Port.offset; omega
  unfold Port.coordOf
  have hge : ¬ p.offset ch y x < p.base := by unfold Port.offset; omega
  simp [hge, hsub, h0, h1, h2, hch, hy, hx]

/-! ## The compiler's surface layout as a port -/

/-- The port that addresses a compiler I/O surface of `d` from its first byte. -/
def surfPort (d : TensorDims) : Port := { base := 0, row := surfRow d, plane := surfPlane d }

theorem surfPort_offset (d : TensorDims) (ch y x : Nat) : (surfPort d).offset ch y x = surfOffset d ch y x := by
  simp [surfPort, Port.offset, surfOffset]

theorem surfRow_ge (d : TensorDims) : 2 * d.w ≤ surfRow d := Vane.Proofs.alignUp_ge _ _

theorem surfRow_mod (d : TensorDims) : surfRow d % 64 = 0 := Vane.Proofs.alignUp_dvd _ 64 (by decide)

theorem surfPlane_mod (d : TensorDims) : surfPlane d % 64 = 0 := by
  rw [surfPlane, Nat.mul_mod, surfRow_mod, Nat.mul_zero, Nat.zero_mod]

/-- An in-range element lies wholly inside the surface, at an even offset. -/
theorem surfOffset_bounds (d : TensorDims) {ch y x : Nat} (hch : ch < d.c) (hy : y < d.h) (hx : x < d.w) :
    surfOffset d ch y x + 2 ≤ surfSpan d ∧ surfOffset d ch y x % 2 = 0 := by
  have hlt := row_offset_lt_plane (surfRow_ge d) (Nat.le_refl (surfPlane d)) hy hx
  have hc := Nat.mul_le_mul_right (surfPlane d) (show ch + 1 ≤ d.c from hch)
  rw [Nat.succ_mul] at hc
  have hR : 2 ∣ surfRow d := Nat.dvd_of_mod_eq_zero (by have := surfRow_mod d; omega)
  have hP : 2 ∣ surfPlane d := Nat.dvd_of_mod_eq_zero (by have := surfPlane_mod d; omega)
  have h2 : 2 ∣ surfOffset d ch y x :=
    Nat.dvd_add (Nat.dvd_add (Nat.dvd_trans hP (Nat.dvd_mul_left _ _)) (Nat.dvd_trans hR (Nat.dvd_mul_left _ _)))
      (Nat.dvd_mul_right _ _)
  refine ⟨?_, Nat.mod_eq_zero_of_dvd h2⟩
  unfold surfOffset surfSpan
  omega

/-- The cell of an in-range element: inside the surface, and twice its index is the offset. -/
theorem surfOffset_cell (d : TensorDims) {ch y x : Nat} (hch : ch < d.c) (hy : y < d.h) (hx : x < d.w) :
    surfOffset d ch y x / 2 < surfSpan d / 2 ∧ 2 * (surfOffset d ch y x / 2) = surfOffset d ch y x := by
  have := surfOffset_bounds d hch hy hx
  omega

/-- `surfaceOf` holds the tensor's elements at the compiler's offsets. -/
theorem elem_surfaceOf {α : Type} (d : TensorDims) (x : Tensor α d) (ch : Fin d.c) (y : Fin d.h)
    (col : Fin d.w) : elem d (surfaceOf d x) ch y col = some (x ch y col) := by
  obtain ⟨hlt, h2⟩ := surfOffset_cell d ch.isLt y.isLt col.isLt
  have hrow := row_offset_lt_plane (surfRow_ge d) (Nat.le_refl (surfPlane d)) y.isLt col.isLt
  obtain ⟨h0, h1, hx⟩ := offset_decompose (surfPlane d) (surfRow d) ch y (2 * col)
    (by have := surfRow_ge d; omega) (by unfold surfPlane at hrow ⊢; omega)
  unfold elem surfaceOf
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  unfold surfOffset at hlt h2 ⊢
  simp [hlt, h2, h0, h1, hx]

/-- The model accepts the access of all of `d` through `surfPort d` into a surface that has
    the compiler's layout. -/
theorem checkPort_surfPort (d : TensorDims) (name : String) (dir : SurfaceDirection)
    (s : ValidatedSurface) (hS : PeSurface d name dir s) (hc : 1 ≤ d.c) (hh : 1 ≤ d.h) (label : String) :
    checkPort s (surfPort d) d.c d.h d.w label = .ok () := by
  have hw := surfRow_ge d
  have hsz : s.span.toNat ≤ s.sect.size.toNat := UInt64.le_iff_toNat_le.mp hS.span_le_sect
  have hH := Nat.mul_le_mul_right (surfRow d) (show d.h - 1 + 1 ≤ d.h by omega)
  have hC := Nat.mul_le_mul_right (surfPlane d) (show d.c - 1 + 1 ≤ d.c by omega)
  rw [Nat.succ_mul] at hH hC
  have hle : 2 * d.w + (d.h - 1) * surfRow d + (d.c - 1) * surfPlane d ≤ surfSpan d := by
    unfold surfSpan; unfold surfPlane at hC ⊢; omega
  have hspan : surfSpan d % 64 = 0 := by
    rw [surfSpan, Nat.mul_mod, surfPlane_mod, Nat.mul_zero, Nat.zero_mod]
  have hal := alignUp_lt_add (2 * d.w + (d.h - 1) * surfRow d + (d.c - 1) * surfPlane d) 64 (by decide)
  have hmod := Vane.Proofs.alignUp_dvd (2 * d.w + (d.h - 1) * surfRow d + (d.c - 1) * surfPlane d) 64 (by decide)
  refine checkPort_ok s (surfPort d) d.c d.h d.w label (by simp [surfPort]) (surfRow_mod d) (surfPlane_mod d)
    hw (Nat.le_refl _) ?_
  simp only [surfPort, Nat.zero_add]
  rw [hS.span] at hsz ⊢
  omega

/-! ## The tabulated output surface -/

/-- The output surface a task tabulates: cell `i` holds `val` at the coordinate whose result-port
    offset is byte `2 * i`, and no value outside the port's coordinates. -/
def portTable {α : Type} (dst : Port) (c h w n : Nat) (val : Nat → Nat → Nat → Option α) : Surface α :=
  Array.ofFn (n := n) fun i =>
    match dst.coordOf c h w (2 * i.val) with
    | some (ch, y, x) => val ch y x
    | none => none

/-- One element of an output surface tabulated through `surfPort d`. -/
theorem elem_portTable {α : Type} (d : TensorDims) (val : Nat → Nat → Nat → Option α) (ch : Fin d.c)
    (r : Fin d.h) (col : Fin d.w) :
    elem d (portTable (surfPort d) d.c d.h d.w (surfSpan d / 2) val) ch r col = val ch r col := by
  obtain ⟨hlt, h2⟩ := surfOffset_cell d ch.isLt r.isLt col.isLt
  have hco : (surfPort d).coordOf d.c d.h d.w (2 * (surfOffset d ch r col / 2)) = some (ch.val, r.val, col.val) := by
    rw [h2, ← surfPort_offset]
    exact Port.coordOf_offset (surfPort d) (surfRow_ge d) (Nat.le_refl _) ch.isLt r.isLt col.isLt
  unfold elem portTable
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp [hlt, hco]

/-! ## Broadcast reads -/

theorem bcastIdx_lt {n i : Nat} (h : i < n ∨ n = 1) : bcastIdx n i < n := by
  unfold bcastIdx
  split <;> simp_all <;> omega

/-- On an axis of the output size, the broadcast index is the index. -/
theorem bcastIdx_of_lt {n i : Nat} (h : i < n) : bcastIdx n i = i := by
  unfold bcastIdx
  split <;> simp_all

/-- A read of `surfaceOf d t` at the broadcast index of a coordinate is the broadcast read of
    `t`, whenever each index is in range or its axis has size 1. -/
theorem elem_surfaceOf_bget {α : Type} (d : TensorDims) (t : Tensor α d) {ch y x : Nat}
    (hc : ch < d.c ∨ d.c = 1) (hy : y < d.h ∨ d.h = 1) (hx : x < d.w ∨ d.w = 1) :
    elem d (surfaceOf d t) (bcastIdx d.c ch) (bcastIdx d.h y) (bcastIdx d.w x) = t.bget ch y x := by
  have h1 := bcastIdx_lt hc
  have h2 := bcastIdx_lt hy
  have h3 := bcastIdx_lt hx
  have e := elem_surfaceOf d t ⟨_, h1⟩ ⟨_, h2⟩ ⟨_, h3⟩
  simp only [bcastIdx, beq_iff_eq] at h1 h2 h3 e ⊢
  simp only [e, Tensor.bget, h1, h2, h3, ↓reduceDIte]

/-- A read of `surfaceOf d t` at an in-range coordinate is the broadcast read of `t`. -/
theorem elem_surfaceOf_bget_of_lt {α : Type} (d : TensorDims) (t : Tensor α d) {ch y x : Nat}
    (hc : ch < d.c) (hy : y < d.h) (hx : x < d.w) : elem d (surfaceOf d t) ch y x = t.bget ch y x := by
  have e := elem_surfaceOf_bget d t (Or.inl hc) (Or.inl hy) (Or.inl hx)
  rwa [bcastIdx_of_lt hc, bcastIdx_of_lt hy, bcastIdx_of_lt hx] at e

/-- The broadcast read at an index of the tensor is its element. -/
theorem bget_fin {α : Type} {d : TensorDims} (t : Tensor α d) (ch : Fin d.c) (y : Fin d.h) (x : Fin d.w) :
    t.bget ch y x = some (t ch y x) :=
  (elem_surfaceOf_bget_of_lt d t ch.isLt y.isLt x.isLt).symm.trans (elem_surfaceOf d t ch y x)

/-- A source that fits the output shape is read in range, or along an axis of size 1, at every
    output coordinate. -/
theorem BcastInto.idx {s o : TensorDims} (h : BcastInto s o) {ch y x : Nat} (hc : ch < o.c) (hy : y < o.h)
    (hx : x < o.w) : (ch < s.c ∨ s.c = 1) ∧ (y < s.h ∨ s.h = 1) ∧ (x < s.w ∨ s.w = 1) := by
  obtain ⟨h1, h2, h3⟩ := h
  omega

end Vane.Proofs.Core
