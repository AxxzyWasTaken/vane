import Vane.Proofs.Core.Words
import Vane.Spec.FrozenPe

/-!
# What `lowerPeTask` writes, for every `PeOp`

`Vane.Pe.lowerPeTask` succeeds exactly when the tiling is legal and the output DMA plane stride
fits 32 bits, and then returns `peTaskDesc`: an explicit list of register writes, each value a
closed expression in the shapes, the tiling and the L2 layout.

A task is described by its hardware geometry (`PeGeom`: output shape, hardware source 1 with its
BAR slot, and for a two-source task hardware source 2 with its BAR slot) and its op. `peGeom`
gives the geometry `resolvePeGeometry` computes; `rev` only swaps the two sources there.
`validatePeTiling_ok_iff`, `resolvePeGeometry_ok_iff` and `lowerPeTask_ok_iff` give the success
conditions in explicit form; `computePeL2Layout_oneSrc` and `computePeL2Layout_twoSrc` the L2
layout field by field.

The writes are built from blocks that are each defined once and used both in the order
`lowerPeTask` emits them (`pePlain`) and in ascending address order (`peSorted`, in `PeWrites`):

* shared by every task: `peDimsBlock`, `peTargetCfgBlock`, `peSrc1L2Block`, `peResL2Block`,
  `peResDmaBlock`, and the DMA port pieces `peDmaCfg`, `peDmaStrides`, `peDmaFmt` for source 1;
* staged tilings only: `peStagedBlock` (through `peStagedPart`);
* two-source tasks only: `peBcastBlock`, the L2 strides and the DMA port pieces of source 2
  (through `PeGeom.src2Part`), built by the same functions as those of source 1;
* the op: `peOpBlock`, the only op-specific part: one `peOp` word for `abs`, `square` and the
  binary ops, up to three constant registers for a chain.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Tiling
open Vane.Program
open Vane.Pe
open Vane.Spec
open Vane.Proofs.HwxRoundTrip

/-! ## Shapes -/

theorem validateTensorDims_ok_iff (d : TensorDims) (label : String) :
    validateTensorDims d label = .ok () ↔ DimsInRange d := by
  unfold validateTensorDims DimsInRange
  simp only [except_if_throw_ok_iff, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, pure, Except.pure,
    and_true]
  omega

instance : LawfulBEq TensorDims where
  rfl := by intro d; cases d; simp [BEq.beq, instBEqTensorDims.beq]
  eq_of_beq := by
    intro a b h
    cases a; cases b
    simpa [BEq.beq, instBEqTensorDims.beq] using h

theorem tensorDims_bne_self (d : TensorDims) : (d != d) = false := by simp

/-- Two shapes broadcast against each other: on every axis the sizes are equal or one is 1. -/
def BcastCompat (x z : TensorDims) : Prop :=
  (x.c = z.c ∨ x.c = 1 ∨ z.c = 1) ∧ (x.h = z.h ∨ x.h = 1 ∨ z.h = 1) ∧ (x.w = z.w ∨ x.w = 1 ∨ z.w = 1)

instance (x z : TensorDims) : Decidable (BcastCompat x z) := by unfold BcastCompat; infer_instance

/-- `broadcastDims` succeeds exactly on in-range, broadcast-compatible shapes, and returns
    `Vane.Spec.bcastDims`. -/
theorem broadcastDims_ok_iff (s1 s2 o : TensorDims) :
    broadcastDims s1 s2 = .ok o ↔ DimsInRange s1 ∧ DimsInRange s2 ∧ BcastCompat s1 s2 ∧ o = bcastDims s1 s2 := by
  unfold broadcastDims validateBroadcastAxis
  simp only [except_bind_unit_ok_iff, validateTensorDims_ok_iff, except_if_throw_ok_iff, pure, Except.pure,
    Except.ok.injEq, and_true, Bool.and_eq_true, bne_iff_ne, ne_eq, BcastCompat, bcastDims]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩
    have a1 := h1
    have a2 := h2
    unfold DimsInRange at a1 a2
    exact ⟨h1, h2, ⟨by omega, by omega, by omega⟩, rfl⟩
  · rintro ⟨h1, h2, ⟨h3, h4, h5⟩, rfl⟩
    have a1 := h1
    have a2 := h2
    unfold DimsInRange at a1 a2
    exact ⟨h1, h2, by omega, by omega, by omega, by omega, by omega, by omega, rfl⟩

/-- The source shapes of a task fit its output shape: a one-source task reads the output shape,
    a two-source task broadcasts its sources to it. -/
def PeShapesOk (o s1 : TensorDims) : Option TensorDims → Prop
  | none => s1 = o
  | some s2 => DimsInRange s2 ∧ BcastCompat s1 s2 ∧ o = bcastDims s1 s2

/-! ## The L2 layout -/

/-- The L2 layout of a one-source task, field by field. -/
theorem computePeL2Layout_oneSrc (target : Target) (d : TensorDims) (t : PeTiling) :
    computePeL2Layout target d d none t =
      let row := 2 * min (alignUp d.w 8) (max (peStripWidth t.k) 32)
      let size1 := (if d.h > 1 then t.tileHeight else 1) * (d.c * row)
      let direct := peIsDirect target d.w t.k
      let resL2 := if direct then peDirectResBytes d.c row t.tileHeight else t.tileHeight * (d.c * row)
      { stripW := peStripWidth t.k, whole1 := false, row1 := row, u1 := d.c * row, size1 := size1,
        whole2 := false, src2Base := 0, row2 := 0, u2 := 0, size2 := 0, direct := direct,
        resBase := alignUp size1 dmaLineBytes, drow := row, du := d.c * row, resL2Bytes := resL2,
        l2UseBytes := alignUp size1 dmaLineBytes + resL2 } := by
  simp [computePeL2Layout]

/-- A two-source hardware source of shape `1 × 1 × W`, `W > 1`, is staged whole when the output
    has more than one row and the tile is lower than the output. -/
def peL2Whole (o s : TensorDims) (th : Nat) : Bool :=
  s.c == 1 && s.h == 1 && decide (s.w > 1) && decide (o.h > 1) && decide (th < o.h)

/-- L2 channel-row bytes of a port of width `s.w` at strip exponent `k`. -/
def peL2Row (k : Nat) (s : TensorDims) (whole : Bool) : Nat :=
  2 * (if whole then alignUp s.w 8 else min (alignUp s.w 8) (max (peStripWidth k) 32))

/-- L2 bytes of a source: one row when it has a single row, else `th` rows. -/
def peL2Size (s : TensorDims) (th row : Nat) : Nat := (if s.h > 1 then th else 1) * (s.c * row)

/-- The L2 layout of a two-source task, field by field. -/
theorem computePeL2Layout_twoSrc (target : Target) (o s1 s2 : TensorDims) (t : PeTiling) :
    computePeL2Layout target o s1 (some s2) t =
      let row1 := peL2Row t.k s1 (peL2Whole o s1 t.tileHeight)
      let row2 := peL2Row t.k s2 (peL2Whole o s2 t.tileHeight)
      let size1 := peL2Size s1 t.tileHeight row1
      let size2 := peL2Size s2 t.tileHeight row2
      let resBase := alignUp (alignUp size1 dmaLineBytes + size2) dmaLineBytes
      let drow := peL2Row t.k o false
      let direct := peIsDirect target o.w t.k
      let resL2 := if direct then peDirectResBytes o.c drow t.tileHeight else t.tileHeight * (o.c * drow)
      { stripW := peStripWidth t.k, whole1 := peL2Whole o s1 t.tileHeight, row1 := row1, u1 := s1.c * row1,
        size1 := size1, whole2 := peL2Whole o s2 t.tileHeight, src2Base := alignUp size1 dmaLineBytes,
        row2 := row2, u2 := s2.c * row2, size2 := size2, direct := direct, resBase := resBase, drow := drow,
        du := o.c * drow, resL2Bytes := resL2, l2UseBytes := resBase + resL2 } := by
  simp [computePeL2Layout, peL2Whole, peL2Row, peL2Size]

/-! ## Legal tilings -/

theorem except_bind_ok_iff {α β : Type} {m : Except String α} {k : α → Except String β} {b : β} :
    (m >>= k) = .ok b ↔ ∃ a, m = .ok a ∧ k a = .ok b := by
  cases m <;> simp [bind, Except.bind]

/-- `validatePeTiling`: shapes in range and fitting each other, `4 ≤ k ≤ peMaxK`,
    `1 ≤ tileHeight ≤ H`, and the L2 footprint within 2 MiB. The DMA line-floor checks never
    fail: `computePeL2Layout` builds every row at or above its floor. -/
theorem validatePeTiling_ok_iff (target : Target) (o s1 : TensorDims) (s2? : Option TensorDims) (t : PeTiling) :
    validatePeTiling target o s1 s2? t = .ok () ↔
      DimsInRange o ∧ DimsInRange s1 ∧ PeShapesOk o s1 s2? ∧ 4 ≤ t.k ∧ t.k ≤ peMaxK s2?.isSome ∧
      1 ≤ t.tileHeight ∧ t.tileHeight ≤ o.h ∧
      (computePeL2Layout target o s1 s2? t).l2UseBytes ≤ l2CapacityBytes := by
  unfold validatePeTiling
  have hRow : ∀ (s : TensorDims) (w : Bool),
      ¬ peL2Row t.k s w < 2 * min (alignUp s.w 8) (max (peStripWidth t.k) 32) := by
    intro s w
    unfold peL2Row
    split <;> omega
  rcases s2? with _ | s2
  · by_cases h : s1 = o
    · subst h
      simp only [computePeL2Layout_oneSrc, except_bind_unit_ok_iff, except_ite_err_ok_iff,
        validateTensorDims_ok_iff, PeShapesOk]
      simp [peMaxK]
      omega
    · simp [except_bind_unit_ok_iff, PeShapesOk, h]
  · simp only [computePeL2Layout_twoSrc, except_bind_unit_ok_iff, except_ite_err_ok_iff,
      validateTensorDims_ok_iff, PeShapesOk]
    simp only [except_bind_ok_iff, broadcastDims_ok_iff]
    simp [peMaxK, hRow, Nat.one_le_iff_ne_zero]
    intro _ h1
    simp [h1]

/-- `validatePeTiling` for a one-source task: dimension bounds, `4 ≤ k ≤ 9`,
    `1 ≤ tileHeight ≤ H`, and the L2 footprint within 2 MiB. -/
theorem validatePeTiling_oneSrc_ok_iff (target : Target) (d : TensorDims) (t : PeTiling) :
    validatePeTiling target d d none t = .ok () ↔
      (1 ≤ d.c ∧ d.c ≤ 65535 ∧ 1 ≤ d.h ∧ d.h ≤ 65535 ∧ 1 ≤ d.w ∧ d.w ≤ 65535) ∧
      4 ≤ t.k ∧ t.k ≤ 9 ∧ 1 ≤ t.tileHeight ∧ t.tileHeight ≤ d.h ∧
      (computePeL2Layout target d d none t).l2UseBytes ≤ l2CapacityBytes := by
  simp [validatePeTiling_ok_iff, PeShapesOk, peMaxK, DimsInRange]

theorem alignUp_lt_add (n a : Nat) (ha : 0 < a) : alignUp n a < n + a := by
  unfold alignUp
  have := Nat.mod_lt n ha
  by_cases h0 : n % a = 0 <;> simp [Nat.pos_iff_ne_zero.mp ha, h0] <;> omega

theorem peStripWidth_le (k : Nat) (hk : k ≤ 9) : peStripWidth k ≤ 512 := by
  unfold peStripWidth
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.pow_le_pow_right (by decide) hk

/-- Range facts about a legal tiling that make every checked conversion in `lowerPeTask`
    other than the DMA plane strides succeed, and bound the source shapes by the output shape. -/
theorem peTask_ranges (target : Target) (o s1 : TensorDims) (s2? : Option TensorDims) (t : PeTiling)
    (hv : validatePeTiling target o s1 s2? t = .ok ()) :
    let l2 := computePeL2Layout target o s1 s2? t
    o.c ≤ 65535 ∧ o.h ≤ 65535 ∧ o.w ≤ 65535 ∧ t.tileHeight ≤ 65535 ∧ t.k ≤ 9 ∧
    peTileM s2?.isSome t.k t.tileHeight ≤ 5 ∧ l2.row1 ≤ l2CapacityBytes ∧ l2.u1 ≤ l2CapacityBytes ∧
    l2.resBase ≤ l2CapacityBytes ∧ l2.drow ≤ 1024 ∧ l2.du ≤ 65535 * 1024 ∧
    l2.src2Base ≤ l2CapacityBytes ∧ l2.row2 ≤ l2CapacityBytes ∧ l2.u2 ≤ l2CapacityBytes ∧
    s1.h ≤ o.h ∧ s1.w ≤ o.w ∧ (s2?.getD o).h ≤ o.h ∧ (s2?.getD o).w ≤ o.w := by
  obtain ⟨ho, hs1, hsh, hk4, hk, hth1, hth, hl2⟩ := (validatePeTiling_ok_iff target o s1 s2? t).mp hv
  have hk9 : t.k ≤ 9 := by
    unfold peMaxK at hk
    split at hk <;> omega
  have hsw := peStripWidth_le t.k hk9
  have hM : peTileM s2?.isSome t.k t.tileHeight ≤ 5 := by
    have : peMaxK s2?.isSome ≤ 9 := by unfold peMaxK; split <;> omega
    unfold peTileM
    omega
  unfold DimsInRange at ho hs1
  have hdrow : 2 * min (alignUp o.w 8) (max (peStripWidth t.k) 32) ≤ 1024 := by omega
  have hdu := Nat.mul_le_mul ho.2.1 hdrow
  rcases s2? with _ | s2
  · obtain rfl : s1 = o := hsh
    rw [computePeL2Layout_oneSrc] at hl2 ⊢
    have hal := Vane.Proofs.alignUp_ge ((if s1.h > 1 then t.tileHeight else 1) *
      (s1.c * (2 * min (alignUp s1.w 8) (max (peStripWidth t.k) 32)))) dmaLineBytes
    have hz : s1.c * (2 * min (alignUp s1.w 8) (max (peStripWidth t.k) 32)) ≤
        (if s1.h > 1 then t.tileHeight else 1) * (s1.c * (2 * min (alignUp s1.w 8) (max (peStripWidth t.k) 32))) := by
      split
      · exact Nat.le_mul_of_pos_left _ hth1
      · omega
    unfold l2CapacityBytes at hl2 ⊢
    dsimp only at hl2 ⊢
    refine ⟨ho.2.1, ho.2.2.2.1, ho.2.2.2.2.2, by omega, hk9, hM, by omega, by omega, by omega, hdrow, hdu,
      Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  · obtain ⟨hs2, ⟨hbc, hbh, hbw⟩, rfl⟩ := hsh
    unfold DimsInRange at hs2
    rw [computePeL2Layout_twoSrc] at hl2 ⊢
    dsimp only at hl2 ⊢
    generalize peL2Row t.k s1 (peL2Whole (bcastDims s1 s2) s1 t.tileHeight) = row1 at hl2 ⊢
    generalize peL2Row t.k s2 (peL2Whole (bcastDims s1 s2) s2 t.tileHeight) = row2 at hl2 ⊢
    have hr1 : row1 ≤ s1.c * row1 := Nat.le_mul_of_pos_left _ hs1.1
    have hr2 : row2 ≤ s2.c * row2 := Nat.le_mul_of_pos_left _ hs2.1
    have hz1 : s1.c * row1 ≤ peL2Size s1 t.tileHeight row1 := by
      unfold peL2Size; split
      · exact Nat.le_mul_of_pos_left _ hth1
      · omega
    have hz2 : s2.c * row2 ≤ peL2Size s2 t.tileHeight row2 := by
      unfold peL2Size; split
      · exact Nat.le_mul_of_pos_left _ hth1
      · omega
    have ha1 := Vane.Proofs.alignUp_ge (peL2Size s1 t.tileHeight row1) dmaLineBytes
    have ha2 := Vane.Proofs.alignUp_ge (alignUp (peL2Size s1 t.tileHeight row1) dmaLineBytes +
      peL2Size s2 t.tileHeight row2) dmaLineBytes
    unfold l2CapacityBytes at hl2 ⊢
    refine ⟨ho.2.1, ho.2.2.2.1, ho.2.2.2.2.2, by omega, hk9, hM, by omega, by omega, by omega,
      by unfold peL2Row; simpa using hdrow, by unfold peL2Row; simpa using hdu, by omega, by omega, by omega,
      by unfold bcastDims; dsimp only; omega, by unfold bcastDims; dsimp only; omega,
      by unfold bcastDims; dsimp only [Option.getD_some]; omega,
      by unfold bcastDims; dsimp only [Option.getD_some]; omega⟩

/-! ## Hardware geometry -/

/-- The hardware geometry of a PE task: output shape, hardware source 1 and its BAR slot, and
    for a two-source task hardware source 2 and its BAR slot. -/
structure PeGeom where
  out : TensorDims
  src1 : TensorDims
  bar1 : UInt8
  src2 : Option (TensorDims × UInt8)

namespace PeGeom

/-- The one-source geometry of shape `d`: source on BAR slot 6. -/
def oneSrc (d : TensorDims) : PeGeom := { out := d, src1 := d, bar1 := 6, src2 := none }

@[pe_blocks] def src2Dims (g : PeGeom) : Option TensorDims := g.src2.map (·.1)

@[pe_blocks] def src2Bar (g : PeGeom) : Option UInt8 := g.src2.map (·.2)

@[pe_blocks] def twoSrc (g : PeGeom) : Bool := g.src2.isSome

/-- BAR slot of the result: after the input surfaces. -/
@[pe_blocks] def resBar (g : PeGeom) : UInt8 := if g.twoSrc then 8 else 7

/-- The L2 layout of the task at tiling `t`. -/
def l2 (g : PeGeom) (target : Target) (t : PeTiling) : PeL2Layout :=
  computePeL2Layout target g.out g.src1 g.src2Dims t

/-- The tiling is legal for the task (`validatePeTiling_ok_iff` says what that means). -/
def Valid (g : PeGeom) (target : Target) (t : PeTiling) : Prop :=
  validatePeTiling target g.out g.src1 g.src2Dims t = .ok ()

/-- The output DMA plane stride fits a 32-bit register. -/
def PlaneFits (g : PeGeom) : Prop := g.out.h * alignUp (2 * g.out.w) dmaLineBytes ≤ maxU32Nat

instance (g : PeGeom) : Decidable g.PlaneFits := by unfold PlaneFits; infer_instance

@[simp, pe_blocks] theorem oneSrc_out (d : TensorDims) : (oneSrc d).out = d := rfl
@[simp, pe_blocks] theorem oneSrc_src1 (d : TensorDims) : (oneSrc d).src1 = d := rfl
@[simp, pe_blocks] theorem oneSrc_bar1 (d : TensorDims) : (oneSrc d).bar1 = 6 := rfl
@[simp, pe_blocks] theorem oneSrc_src2 (d : TensorDims) : (oneSrc d).src2 = none := rfl
@[simp, pe_blocks] theorem oneSrc_src2Dims (d : TensorDims) : (oneSrc d).src2Dims = none := rfl
@[simp, pe_blocks] theorem oneSrc_src2Bar (d : TensorDims) : (oneSrc d).src2Bar = none := rfl
@[simp, pe_blocks] theorem oneSrc_twoSrc (d : TensorDims) : (oneSrc d).twoSrc = false := rfl
@[simp, pe_blocks] theorem oneSrc_resBar (d : TensorDims) : (oneSrc d).resBar = 7 := rfl
@[simp, pe_blocks] theorem oneSrc_l2 (d : TensorDims) (target : Target) (t : PeTiling) :
    (oneSrc d).l2 target t = computePeL2Layout target d d none t := rfl

end PeGeom

/-- The geometry `resolvePeGeometry` computes. A binary op with `rev` reads `z` (BAR slot 7) as
    hardware source 1 and `x` (BAR slot 6) as hardware source 2; without `rev` the other way
    round. Every other op is one-source on the primary dims. -/
def peGeom (op : PeOp) (d : TensorDims) : PeGeom :=
  match op with
  | .binary _ xd zd rev =>
    { out := bcastDims xd zd, src1 := if rev then zd else xd, bar1 := if rev then 7 else 6,
      src2 := some (if rev then (xd, 6) else (zd, 7)) }
  | _ => PeGeom.oneSrc d

theorem peGeom_oneSrc {op : PeOp} (d : TensorDims) (hop : op.isTwoSource = false) :
    peGeom op d = PeGeom.oneSrc d := by
  cases op <;> first | rfl | cases hop

theorem peGeom_out (op : PeOp) (d : TensorDims) : (peGeom op d).out = peOutDims op d := by
  cases op <;> rfl

/-- The inputs `resolvePeGeometry` accepts. -/
def PeGeomOk (op : PeOp) (d : TensorDims) : Prop :=
  match op with
  | .binary _ xd zd _ => DimsInRange xd ∧ DimsInRange zd ∧ BcastCompat xd zd
  | .chain inScale bias scale =>
    DimsInRange d ∧ (inScale.isSome = true ∨ bias.isSome = true ∨ scale.isSome = true)
  | _ => DimsInRange d

/-- `resolvePeGeometry` succeeds exactly on `PeGeomOk`, and returns the fields of `peGeom`. -/
theorem resolvePeGeometry_ok_iff (op : PeOp) (d : TensorDims)
    (r : TensorDims × TensorDims × Option TensorDims × UInt8 × Option UInt8) :
    resolvePeGeometry op d = .ok r ↔
      PeGeomOk op d ∧ r = ((peGeom op d).out, (peGeom op d).src1, (peGeom op d).src2Dims, (peGeom op d).bar1,
        (peGeom op d).src2Bar) := by
  unfold resolvePeGeometry
  rcases op with _ | _ | ⟨i, b, s⟩ | ⟨_, xd, zd, rev⟩
  case binary =>
    cases rev <;>
      simp [except_bind_ok_iff, broadcastDims_ok_iff, PeGeomOk, peGeom, PeGeom.src2Dims, PeGeom.src2Bar, pure,
        Except.pure] <;>
      exact ⟨fun ⟨_, ⟨h1, h2, h3, rfl⟩, h⟩ => ⟨⟨h1, h2, h3⟩, h.symm⟩,
        fun ⟨⟨h1, h2, h3⟩, h⟩ => ⟨_, ⟨h1, h2, h3, rfl⟩, h.symm⟩⟩
  case chain =>
    cases i <;> cases b <;> cases s <;>
      simp [except_bind_unit_ok_iff, validateTensorDims_ok_iff, PeGeomOk, peGeom,
        PeGeom.oneSrc, PeGeom.src2Dims, PeGeom.src2Bar, pure, Except.pure] <;>
      exact fun _ => eq_comm
  all_goals
    simp [except_bind_unit_ok_iff, validateTensorDims_ok_iff, PeGeomOk, peGeom, PeGeom.oneSrc, PeGeom.src2Dims,
      PeGeom.src2Bar, pure, Except.pure]
    exact fun _ => eq_comm

/-! ## The explicit task -/

/-- Dimension block `0x0004..0x0044`: shape, tile height, PE mode and tile word. -/
@[pe_blocks] def peDimsBlock (o : TensorDims) (t : PeTiling) (twoSrc : Bool) : List RegWrite := [
  { byteAddr := regWin, value := o.w.toUInt32 },
  { byteAddr := regHin, value := o.h.toUInt32 },
  { byteAddr := regCin, value := o.c.toUInt32 },
  { byteAddr := regWout, value := o.w.toUInt32 },
  { byteAddr := regHout, value := o.h.toUInt32 },
  { byteAddr := regCout, value := o.c.toUInt32 },
  { byteAddr := regBatchN, value := 1 },
  { byteAddr := regTH, value := t.tileHeight.toUInt32 },
  { byteAddr := regPeCommon, value := peCommonWord twoSrc },
  { byteAddr := regPeTile,
    value := t.k.toUInt32 ||| (peTileM twoSrc t.k t.tileHeight).toUInt32 <<< 4 }]

/-- `peBcast` (`0x0048`): one flag per source and axis, set where the source is broadcast. -/
def peBcastWord (o s1 s2 : TensorDims) : UInt32 :=
  peBcastFlag s1.w o.w ||| peBcastFlag s1.h o.h <<< 1 ||| peBcastFlag s1.c o.c <<< 3 |||
    peBcastFlag s2.w o.w <<< 4 ||| peBcastFlag s2.h o.h <<< 5 ||| peBcastFlag s2.c o.c <<< 7

/-- Broadcast flags `0x0048`; two-source tasks only. -/
@[pe_blocks] def peBcastBlock (o s1 s2 : TensorDims) : List RegWrite :=
  [{ byteAddr := regPeBcast, value := peBcastWord o s1 s2 }]

@[pe_blocks] def peTargetCfgBlock : List RegWrite := [{ byteAddr := regTargetCfg, value := 0 }]

/-- `src2Cfg`: DMA at `P = 1` for a two-source task, the idle value otherwise. -/
def peSrc2CfgWord (twoSrc : Bool) : UInt32 := if twoSrc then src2CfgEnabledValue else src2CfgValue

@[simp, pe_blocks] theorem peSrc2CfgWord_false : peSrc2CfgWord false = src2CfgValue := rfl
@[simp, pe_blocks] theorem peSrc2CfgWord_true : peSrc2CfgWord true = src2CfgEnabledValue := rfl

/-- Source port configuration `0x4104..0x4108`. -/
@[pe_blocks] def peSrcCfgBlock (twoSrc : Bool) : List RegWrite := [
  { byteAddr := regSrc1Cfg, value := peSrc1CfgWord },
  { byteAddr := regSrc2Cfg, value := peSrc2CfgWord twoSrc }]

/-- L2 placement of one source: base, channel stride, row stride and the two row-byte counts. -/
@[pe_blocks] def peSrcL2Block (aBase aChan aRow aBytesA aBytesB : Nat) (base : UInt32) (row u : Nat) :
    List RegWrite := [
  { byteAddr := aBase, value := base },
  { byteAddr := aChan, value := row.toUInt32 },
  { byteAddr := aRow, value := u.toUInt32 },
  { byteAddr := aBytesA, value := u.toUInt32 },
  { byteAddr := aBytesB, value := u.toUInt32 }]

/-- Source 1 in L2, `0x4110..0x4120`. -/
@[pe_blocks] def peSrc1L2Block (l2 : PeL2Layout) : List RegWrite :=
  peSrcL2Block regSrc1Base regSrc1ChanStride regSrc1RowStride regSrc1RowBytesA regSrc1RowBytesB 0 l2.row1 l2.u1

/-- Source 2 in L2, `0x4124..0x4134`; two-source tasks only. -/
@[pe_blocks] def peSrc2L2Block (l2 : PeL2Layout) : List RegWrite :=
  peSrcL2Block regSrc2Base regSrc2ChanStride regSrc2RowStride regSrc2RowBytesA regSrc2RowBytesB
    l2.src2Base.toUInt32 l2.row2 l2.u2

/-- Result port and base in L2, `0x4148..0x414c`. -/
@[pe_blocks] def peResL2Block (l2 : PeL2Layout) : List RegWrite := [
  { byteAddr := regResCfg, value := peResCfgWord l2.direct },
  { byteAddr := regResBase, value := l2.resBase.toUInt32 }]

/-- Staged result strides `0x4150..0x415c`; present only when the tiling is not direct. -/
@[pe_blocks] def peStagedBlock (l2 : PeL2Layout) : List RegWrite := [
  { byteAddr := regResChanStride, value := l2.drow.toUInt32 },
  { byteAddr := regResRowStride, value := l2.du.toUInt32 },
  { byteAddr := regResRowBytesA, value := l2.du.toUInt32 },
  { byteAddr := regResRowBytesB, value := l2.du.toUInt32 }]

/-- The staged block when the layout is staged, nothing when it is direct. -/
@[pe_blocks] def peStagedPart (l2 : PeL2Layout) : List RegWrite :=
  if l2.direct then [] else peStagedBlock l2

/-- DMA configuration of a source port. -/
@[pe_blocks] def peDmaCfg (addr : Nat) : List RegWrite := [{ byteAddr := addr, value := src1DmaCfgValue }]

/-- DMA strides of a port on a surface of shape `s`: the surface strides `alignUp (2 * W) 64`
    and `H * alignUp (2 * W) 64`. -/
@[pe_blocks] def peDmaStrides (aRow aPlane : Nat) (s : TensorDims) : List RegWrite := [
  { byteAddr := aRow, value := (alignUp (2 * s.w) dmaLineBytes).toUInt32 },
  { byteAddr := aPlane, value := (s.h * alignUp (2 * s.w) dmaLineBytes).toUInt32 }]

/-- DMA format of a source port. -/
@[pe_blocks] def peDmaFmt (addr : Nat) : List RegWrite := [{ byteAddr := addr, value := srcFmtWordP1 }]

/-- Result DMA, kernel stage and output stage, `0x5110..0x592c`. -/
@[pe_blocks] def peResDmaBlock (o : TensorDims) : List RegWrite :=
  peDmaStrides regResDmaRowStride regResDmaPlaneStride o ++ [
  { byteAddr := regResFmt, value := resFmtWordP1 },
  { byteAddr := regKernelStage, value := kernelStageNoKernValue },
  { byteAddr := regOut0, value := out0Value },
  { byteAddr := regOut1, value := out1Value },
  { byteAddr := regOut2, value := out2FormValue },
  { byteAddr := regOut3, value := out3Value },
  { byteAddr := regOut4, value := out4Value },
  { byteAddr := regOut5, value := out5Value }]

/-- The arithmetic block `0x4500..0x4510`, the only op-specific writes: the `peOp` word of
    `abs`, `square` or a binary op, or the constants a chain has (bias, scale, input scale),
    each widened to binary32. -/
def peOpBlock : PeOp → List RegWrite
  | .abs => [{ byteAddr := regPeOp, value := peOpAbsValue }]
  | .square => [{ byteAddr := regPeOp, value := peOpSquareValue }]
  | .chain inScale bias scale =>
    (bias.map fun c => ({ byteAddr := regPeBias, value := Vane.Float16.f16ToF32Bits c } : RegWrite)).toList ++
    (scale.map fun c => ({ byteAddr := regPeScale, value := Vane.Float16.f16ToF32Bits c } : RegWrite)).toList ++
    (inScale.map fun c => ({ byteAddr := regPeInScale, value := Vane.Float16.f16ToF32Bits c } : RegWrite)).toList
  | .binary op _ _ _ => [{ byteAddr := regPeOp, value := op.regValue }]

/-- Writes a two-source task has for its hardware source 2 (of shape `s2`); none otherwise. -/
@[pe_blocks] def PeGeom.src2Part (g : PeGeom) (f : TensorDims → List RegWrite) : List RegWrite :=
  match g.src2 with
  | some (s2, _) => f s2
  | none => []

@[simp, pe_blocks] theorem PeGeom.oneSrc_src2Part (d : TensorDims) (f : TensorDims → List RegWrite) :
    (PeGeom.oneSrc d).src2Part f = [] := rfl

/-- The plain writes of a PE task, in the order `lowerPeTask` emits them. -/
@[pe_blocks] def pePlain (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling) : Array RegWrite :=
  let l2 := g.l2 target t
  (peDimsBlock g.out t g.twoSrc ++ peTargetCfgBlock ++ peSrcCfgBlock g.twoSrc ++ peSrc1L2Block l2 ++
    peResL2Block l2 ++ peDmaCfg regSrc1DmaCfg ++
    peDmaStrides regSrc1DmaRowStride regSrc1DmaPlaneStride g.src1 ++ peDmaFmt regSrc1Fmt ++
    peResDmaBlock g.out ++ peStagedPart l2 ++
    g.src2Part (peBcastBlock g.out g.src1) ++ g.src2Part (fun _ => peSrc2L2Block l2) ++
    g.src2Part (fun _ => peDmaCfg regSrc2DmaCfg) ++
    g.src2Part (peDmaStrides regSrc2DmaRowStride regSrc2DmaPlaneStride) ++
    g.src2Part (fun _ => peDmaFmt regSrc2Fmt) ++ peOpBlock op).toArray

attribute [pe_blocks] Option.isSome_none Option.isSome_some Option.toList_none Option.toList_some Option.map_none
  Option.map_some List.map_nil List.map_cons List.map_append List.nil_append List.cons_append List.append_nil
  List.flatMap_nil List.flatMap_cons

/-- The BAR-tagged records of a PE task: the surface base of each source and of the result, then
    one dependency word per port (config slot 4). -/
@[pe_blocks] def peBar (target : Target) (g : PeGeom) (t : PeTiling) : Array BarRegWrite :=
  ([({ baseByteAddr := regSrc1BaseLo, barSlot := g.bar1, values := #[0, 0] } : BarRegWrite)] ++
    g.src2.toList.map
      (fun p => ({ baseByteAddr := regSrc2BaseLo, barSlot := p.2, values := #[0, 0] } : BarRegWrite)) ++
    [({ baseByteAddr := regResBaseLo, barSlot := g.resBar, values := #[0, 0] } : BarRegWrite),
     { baseByteAddr := regSrc1Dep, barSlot := 4, values := #[srcDepCodeDma] }] ++
    (if g.twoSrc then [({ baseByteAddr := regSrc2Dep, barSlot := 4, values := #[srcDepCodeDma] } : BarRegWrite)]
      else []) ++
    [({ baseByteAddr := regResDep, barSlot := 4,
        values := #[peResDepWord target (g.l2 target t).direct] } : BarRegWrite)]).toArray

/-- The task descriptor `lowerPeTask` returns. -/
def peTaskDesc (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling) : TaskDesc :=
  { taskId := 0, logNE := 0, eneOverride := some 0, header4 := taskHeaderWord4Const,
    plainWrites := pePlain target op g t, barWrites := peBar target g t, kernelRelocs := #[] }

/-! ## `lowerPeTask` -/

theorem alignUp_line_mono {a b : Nat} (h : a ≤ b) : alignUp a dmaLineBytes ≤ alignUp b dmaLineBytes := by
  unfold alignUp dmaLineBytes
  simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
  split <;> split <;> omega

/-- The DMA plane stride of a shape no taller and no wider than `o` is at most that of `o`. -/
theorem pePlane_le {s o : TensorDims} (hh : s.h ≤ o.h) (hw : s.w ≤ o.w) :
    s.h * alignUp (2 * s.w) dmaLineBytes ≤ o.h * alignUp (2 * o.w) dmaLineBytes :=
  Nat.mul_le_mul hh (alignUp_line_mono (by omega))

/-- Two checked plane-stride conversions in sequence fail when the second value does not fit. -/
theorem planeChecks_toOption_none {α : Type} (p1 pOut : Nat) (l1 l2 : String)
    (k : UInt32 → UInt32 → Except String α) (h : ¬ pOut ≤ maxU32Nat) :
    (natToU32Checked p1 l1 >>= fun a => natToU32Checked pOut l2 >>= fun b => k a b).toOption = none := by
  by_cases hp1 : p1 ≤ maxU32Nat
  · rw [natToU32Checked_of_le hp1, natToU32Checked_of_gt (Nat.lt_of_not_le h)]
    rfl
  · rw [natToU32Checked_of_gt (Nat.lt_of_not_le hp1)]
    rfl

-- One `simp` per (source count, direct or staged, op shape): 44 closed equalities between the task
-- `lowerPeTask` builds and `peTaskDesc`, each over about 50 register writes.
set_option maxHeartbeats 400000 in
/-- On a legal tiling, `lowerPeTask` returns the explicit task when the output DMA plane stride
    fits 32 bits (the source plane strides are no larger), and fails otherwise. -/
theorem lowerPeTask_toOption (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling) (hv : g.Valid target t) :
    (lowerPeTask target op g.out g.src1 g.src2Dims g.bar1 g.src2Bar t).toOption =
      if g.PlaneFits then some (peTaskDesc target op g t) else none := by
  obtain ⟨hc, hh, hw, hth, hk, hm, hrow, hu, hrb, hdrow, hdu, hb2, hrow2, hu2, hh1, hw1, hh2, hw2⟩ :=
    peTask_ranges target g.out g.src1 g.src2Dims t hv
  have hal := alignUp_lt_add (2 * g.out.w) dmaLineBytes (by decide)
  have N : ∀ (n : Nat), n ≤ maxU32Nat → ∀ lbl, natToU32Checked n lbl = .ok n.toUInt32 :=
    fun n h lbl => natToU32Checked_of_le h lbl
  have D : ∀ (n : Nat), n ≤ 65535 → ∀ name,
      encodeWord (dim16Layout name) #[("val", n.toUInt32)] = .ok n.toUInt32 := fun n h name =>
    (encodeWord_dim16 name _ _).mpr ⟨by rw [u32_toNat_of_le n (by unfold maxU32Nat; omega)]; omega, rfl⟩
  have hTile := (encodeWord_peTile t.k.toUInt32 (peTileM g.src2Dims.isSome t.k t.tileHeight).toUInt32 _).mpr
    ⟨by rw [u32_toNat_of_le _ (by unfold maxU32Nat; omega)]; omega,
     by rw [u32_toNat_of_le _ (by unfold maxU32Nat; omega)]; omega, rfl⟩
  have hBc : ∀ s2, encodeWord peBcastLayout #[("src1W", if g.src1.w != g.out.w then 1 else 0),
      ("src1H", if g.src1.h != g.out.h then 1 else 0), ("src1C", if g.src1.c != g.out.c then 1 else 0),
      ("src2W", if s2.w != g.out.w then 1 else 0), ("src2H", if s2.h != g.out.h then 1 else 0),
      ("src2C", if s2.c != g.out.c then 1 else 0)] = .ok (peBcastWord g.out g.src1 s2) := fun s2 =>
    (encodeWord_peBcast _ _ _ _ _ _ _).mpr ⟨peBcastFlag_lt _ _, peBcastFlag_lt _ _, peBcastFlag_lt _ _,
      peBcastFlag_lt _ _, peBcastFlag_lt _ _, peBcastFlag_lt _ _, rfl⟩
  have hmN := N _ (show peTileM g.src2Dims.isSome t.k t.tileHeight ≤ maxU32Nat by unfold maxU32Nat; omega)
  have hRowN : ∀ s : TensorDims, s.w ≤ g.out.w → ∀ lbl,
      natToU32Checked (alignUp (2 * s.w) dmaLineBytes) lbl = .ok (alignUp (2 * s.w) dmaLineBytes).toUInt32 :=
    fun s hs => N _ (Nat.le_trans (alignUp_line_mono (Nat.mul_le_mul_left 2 hs))
      (by unfold maxU32Nat dmaLineBytes at *; omega))
  have hRow1 := hRowN _ hw1
  have hRow2 := hRowN _ hw2
  have hRowO := hRowN _ (Nat.le_refl _)
  have hP1 := pePlane_le hh1 hw1
  have hP2 := pePlane_le hh2 hw2
  unfold l2CapacityBytes at hrow hu hrb hb2 hrow2 hu2
  unfold PeGeom.Valid at hv
  unfold PeGeom.PlaneFits
  generalize hL : computePeL2Layout target g.out g.src1 g.src2Dims t = L at hrow hu hrb hdrow hdu hb2 hrow2 hu2
  unfold lowerPeTask peTaskDesc pePlain peBar PeGeom.l2 PeGeom.resBar PeGeom.twoSrc PeGeom.src2Part
  rcases g with ⟨o, s1, b1, _ | ⟨s2, b2⟩⟩ <;>
    simp only [PeGeom.src2Dims, PeGeom.src2Bar, Option.map_none, Option.map_some, Option.isSome_none,
      Option.isSome_some, Option.getD_none, Option.getD_some] at * <;>
    simp only [hv, hL, N o.w (by unfold maxU32Nat; omega), N o.h (by unfold maxU32Nat; omega),
      N o.c (by unfold maxU32Nat; omega), N t.tileHeight (by unfold maxU32Nat; omega),
      N t.k (by unfold maxU32Nat; omega), hmN,
      N 0 (by unfold maxU32Nat; omega), N _ (show L.row1 ≤ maxU32Nat by unfold maxU32Nat; omega),
      N _ (show L.u1 ≤ maxU32Nat by unfold maxU32Nat; omega),
      N _ (show L.resBase ≤ maxU32Nat by unfold maxU32Nat; omega),
      N _ (show L.drow ≤ maxU32Nat by unfold maxU32Nat; omega),
      N _ (show L.du ≤ maxU32Nat by unfold maxU32Nat; omega),
      N _ (show L.src2Base ≤ maxU32Nat by unfold maxU32Nat; omega),
      N _ (show L.row2 ≤ maxU32Nat by unfold maxU32Nat; omega),
      N _ (show L.u2 ≤ maxU32Nat by unfold maxU32Nat; omega), hRow1, hRow2, hRowO,
      D o.w hw, D o.h hh, D t.tileHeight hth, hTile, hBc, Bool.false_eq_true, ↓reduceIte,
      encodeWord_peCommon_oneSrc, encodeWord_peCommon_twoSrc, encodeWord_src1Cfg, encodeWord_resCfg,
      encodeWord_srcFmt, encodeWord_resFmt,
      encodeWord_out2_task0, encodeWord_src1Dep_task0, encodeWord_resDep_task0, hwx_ok_bind] <;>
    by_cases hpo : o.h * alignUp (2 * o.w) dmaLineBytes ≤ maxU32Nat <;>
    simp only [hpo, ↓reduceIte]
  any_goals exact planeChecks_toOption_none _ _ _ _ _ hpo
  all_goals
    simp only [N _ hpo, N _ (Nat.le_trans hP1 hpo), N _ (Nat.le_trans hP2 hpo), hwx_ok_bind]
  all_goals
    cases hdir : L.direct <;> rcases op with _ | _ | ⟨_ | _, _ | _, _ | _⟩ | _ <;>
      simp [peDimsBlock, peTargetCfgBlock, peSrcCfgBlock, peSrc1L2Block, peSrc2L2Block, peSrcL2Block, peResL2Block,
        peStagedPart, peStagedBlock, peDmaCfg, peDmaStrides, peDmaFmt, peResDmaBlock, peBcastBlock, peOpBlock,
        hdir, pure, Except.pure, Except.toOption]

theorem except_toOption_eq_some {α : Type} {x : Except String α} {a : α} : x.toOption = some a ↔ x = .ok a := by
  cases x <;> simp [Except.toOption]

/-- `lowerPeTask` succeeds exactly on legal tilings whose output DMA plane stride fits 32 bits,
    and then returns `peTaskDesc`. -/
theorem lowerPeTask_ok_iff (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling) (td : TaskDesc) :
    lowerPeTask target op g.out g.src1 g.src2Dims g.bar1 g.src2Bar t = .ok td ↔
      g.Valid target t ∧ g.PlaneFits ∧ td = peTaskDesc target op g t := by
  constructor
  · intro h
    have hv : g.Valid target t := by
      unfold lowerPeTask at h
      obtain ⟨⟨⟩, hv, _⟩ := except_bind_ok_elim h
      exact hv
    have hO := lowerPeTask_toOption target op g t hv
    rw [h] at hO
    by_cases hp : g.PlaneFits
    · simp only [hp, ↓reduceIte] at hO
      exact ⟨hv, hp, Option.some.inj hO⟩
    · simp [hp, Except.toOption] at hO
  · rintro ⟨hv, hp, rfl⟩
    have hO := lowerPeTask_toOption target op g t hv
    simp only [hp, ↓reduceIte] at hO
    exact except_toOption_eq_some.mp hO

/-- On a legal tiling whose output DMA plane stride fits 32 bits, `lowerPeTask` returns the
    explicit task. -/
theorem lowerPeTask_of_valid (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling)
    (hv : g.Valid target t) (hplane : g.PlaneFits) :
    lowerPeTask target op g.out g.src1 g.src2Dims g.bar1 g.src2Bar t = .ok (peTaskDesc target op g t) :=
  (lowerPeTask_ok_iff target op g t _).mpr ⟨hv, hplane, rfl⟩

end Vane.Proofs.Core
