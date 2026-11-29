import Vane.Proofs.Core.Words

/-!
# What `lowerPeTask` writes for a unary op

For `abs` and `square`, `Vane.Pe.lowerPeTask` succeeds exactly when the tiling is legal and the
DMA plane stride fits 32 bits, and then returns `peUnaryTaskDesc`: an explicit list of register
writes, each value a closed expression in the dimensions, the tiling and the L2 layout.

The writes are given in four blocks (`peCommonBlock`, `peL2Block`, `peStagedBlock`,
`peDmaBlock`) so that the order `lowerPeTask` emits them in (`peUnaryPlain`) and the address
order they are packed and decoded in share the same block definitions. Direct and staged
tilings differ only in whether `peStagedBlock` is present; `abs` and `square` differ only in
`peUnaryOpWord`.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Tiling
open Vane.Program
open Vane.Pe
open Vane.Proofs.HwxRoundTrip

/-! ## Legal one-source tilings -/

theorem validateTensorDims_ok_iff (d : TensorDims) (label : String) :
    validateTensorDims d label = .ok () ↔
      1 ≤ d.c ∧ d.c ≤ 65535 ∧ 1 ≤ d.h ∧ d.h ≤ 65535 ∧ 1 ≤ d.w ∧ d.w ≤ 65535 := by
  unfold validateTensorDims
  simp only [except_if_throw_ok_iff, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, pure, Except.pure,
    and_true]
  omega

theorem tensorDims_bne_self (d : TensorDims) : (d != d) = false := by
  cases d
  simp [bne, BEq.beq, instBEqTensorDims.beq]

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

/-- `validatePeTiling` for a one-source task: dimension bounds, `4 ≤ k ≤ 9`,
    `1 ≤ tileHeight ≤ H`, and the L2 footprint within 2 MiB. -/
theorem validatePeTiling_oneSrc_ok_iff (target : Target) (d : TensorDims) (t : PeTiling) :
    validatePeTiling target d d none t = .ok () ↔
      (1 ≤ d.c ∧ d.c ≤ 65535 ∧ 1 ≤ d.h ∧ d.h ≤ 65535 ∧ 1 ≤ d.w ∧ d.w ≤ 65535) ∧
      4 ≤ t.k ∧ t.k ≤ 9 ∧ 1 ≤ t.tileHeight ∧ t.tileHeight ≤ d.h ∧
      (computePeL2Layout target d d none t).l2UseBytes ≤ l2CapacityBytes := by
  unfold validatePeTiling
  simp only [computePeL2Layout_oneSrc, except_bind_unit_ok_iff, except_ite_err_ok_iff,
    validateTensorDims_ok_iff]
  simp [peMaxK, tensorDims_bne_self]
  omega

/-! ## The explicit task -/

/-- The value of `peOp` (`0x4500`) for a unary op. -/
def peUnaryOpWord : PeOp → UInt32
  | .square => peOpSquareValue
  | _ => peOpAbsValue

/-- Common block `0x0004..0x004c`: dimensions, tile height, PE mode and tile word. -/
def peCommonBlock (d : TensorDims) (t : PeTiling) : List RegWrite := [
  { byteAddr := regWin, value := d.w.toUInt32 },
  { byteAddr := regHin, value := d.h.toUInt32 },
  { byteAddr := regCin, value := d.c.toUInt32 },
  { byteAddr := regWout, value := d.w.toUInt32 },
  { byteAddr := regHout, value := d.h.toUInt32 },
  { byteAddr := regCout, value := d.c.toUInt32 },
  { byteAddr := regBatchN, value := 1 },
  { byteAddr := regTH, value := t.tileHeight.toUInt32 },
  { byteAddr := regPeCommon, value := peCommonOneSrcValue },
  { byteAddr := regPeTile,
    value := t.k.toUInt32 ||| (peTileM false t.k t.tileHeight).toUInt32 <<< 4 },
  { byteAddr := regTargetCfg, value := 0 }]

/-- L2 staging block `0x4104..0x414c`: source port, source strides, result port and base. -/
def peL2Block (l2 : PeL2Layout) : List RegWrite := [
  { byteAddr := regSrc1Cfg, value := peSrc1CfgWord },
  { byteAddr := regSrc2Cfg, value := src2CfgValue },
  { byteAddr := regSrc1Base, value := 0 },
  { byteAddr := regSrc1ChanStride, value := l2.row1.toUInt32 },
  { byteAddr := regSrc1RowStride, value := l2.u1.toUInt32 },
  { byteAddr := regSrc1RowBytesA, value := l2.u1.toUInt32 },
  { byteAddr := regSrc1RowBytesB, value := l2.u1.toUInt32 },
  { byteAddr := regResCfg, value := peResCfgWord l2.direct },
  { byteAddr := regResBase, value := l2.resBase.toUInt32 }]

/-- Staged result strides `0x4150..0x415c`; present only when the tiling is not direct. -/
def peStagedBlock (l2 : PeL2Layout) : List RegWrite := [
  { byteAddr := regResChanStride, value := l2.drow.toUInt32 },
  { byteAddr := regResRowStride, value := l2.du.toUInt32 },
  { byteAddr := regResRowBytesA, value := l2.du.toUInt32 },
  { byteAddr := regResRowBytesB, value := l2.du.toUInt32 }]

/-- DMA, kernel-stage and output-stage block `0x4d08..0x592c`. Both DMA ports use the surface
    strides `alignUp (2 * W) 64` and `H * alignUp (2 * W) 64`. -/
def peDmaBlock (d : TensorDims) : List RegWrite := [
  { byteAddr := regSrc1DmaCfg, value := src1DmaCfgValue },
  { byteAddr := regSrc1DmaRowStride, value := (alignUp (2 * d.w) dmaLineBytes).toUInt32 },
  { byteAddr := regSrc1DmaPlaneStride, value := (d.h * alignUp (2 * d.w) dmaLineBytes).toUInt32 },
  { byteAddr := regSrc1Fmt, value := srcFmtWordP1 },
  { byteAddr := regResDmaRowStride, value := (alignUp (2 * d.w) dmaLineBytes).toUInt32 },
  { byteAddr := regResDmaPlaneStride, value := (d.h * alignUp (2 * d.w) dmaLineBytes).toUInt32 },
  { byteAddr := regResFmt, value := resFmtWordP1 },
  { byteAddr := regKernelStage, value := kernelStageNoKernValue },
  { byteAddr := regOut0, value := out0Value },
  { byteAddr := regOut1, value := out1Value },
  { byteAddr := regOut2, value := out2FormValue },
  { byteAddr := regOut3, value := out3Value },
  { byteAddr := regOut4, value := out4Value },
  { byteAddr := regOut5, value := out5Value }]

/-- The staged block when the layout is staged, nothing when it is direct. -/
def peStagedPart (l2 : PeL2Layout) : List RegWrite :=
  if l2.direct then [] else peStagedBlock l2

/-- The plain writes of a unary PE task, in the order `lowerPeTask` emits them. -/
def peUnaryPlain (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling) : Array RegWrite :=
  let l2 := computePeL2Layout target d d none t
  (peCommonBlock d t ++ peL2Block l2 ++ peDmaBlock d ++ peStagedPart l2 ++
    [({ byteAddr := regPeOp, value := peUnaryOpWord op } : RegWrite)]).toArray

/-- The BAR-tagged records of a unary PE task: source base (slot 6), result base (slot 7), and
    the two dependency words (config slot 4). -/
def peUnaryBar (target : Target) (d : TensorDims) (t : PeTiling) : Array BarRegWrite :=
  let l2 := computePeL2Layout target d d none t
  #[{ baseByteAddr := regSrc1BaseLo, barSlot := 6, values := #[0, 0] },
    { baseByteAddr := regResBaseLo, barSlot := 7, values := #[0, 0] },
    { baseByteAddr := regSrc1Dep, barSlot := 4, values := #[srcDepCodeDma] },
    { baseByteAddr := regResDep, barSlot := 4, values := #[peResDepWord target l2.direct] }]

/-- The task descriptor `lowerPeTask` returns for a unary op. -/
def peUnaryTaskDesc (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling) : TaskDesc :=
  { taskId := 0, logNE := 0, eneOverride := some 0, header4 := taskHeaderWord4Const,
    plainWrites := peUnaryPlain target op d t, barWrites := peUnaryBar target d t,
    kernelRelocs := #[] }

/-! ## `lowerPeTask` -/

theorem alignUp_lt_add (n a : Nat) (ha : 0 < a) : alignUp n a < n + a := by
  unfold alignUp
  have := Nat.mod_lt n ha
  by_cases h0 : n % a = 0 <;> simp [Nat.pos_iff_ne_zero.mp ha, h0] <;> omega

theorem peStripWidth_le (k : Nat) (hk : k ≤ 9) : peStripWidth k ≤ 512 := by
  unfold peStripWidth
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.pow_le_pow_right (by decide) hk

/-- Range facts about a legal one-source tiling that make every checked conversion in
    `lowerPeTask` succeed. -/
theorem peOneSrc_ranges (target : Target) (d : TensorDims) (t : PeTiling)
    (hv : validatePeTiling target d d none t = .ok ()) :
    let l2 := computePeL2Layout target d d none t
    d.c ≤ 65535 ∧ d.h ≤ 65535 ∧ d.w ≤ 65535 ∧ t.tileHeight ≤ 65535 ∧ t.k ≤ 9 ∧
    peTileM false t.k t.tileHeight ≤ 5 ∧ l2.row1 ≤ 1024 ∧ l2.u1 ≤ 65535 * 1024 ∧
    l2.resBase ≤ l2CapacityBytes ∧ l2.drow ≤ 1024 ∧ l2.du ≤ 65535 * 1024 ∧
    alignUp (2 * d.w) dmaLineBytes ≤ 131134 := by
  obtain ⟨⟨_, hc, _, hh, _, hw⟩, hk4, hk9, _, hth, hl2⟩ := (validatePeTiling_oneSrc_ok_iff target d t).mp hv
  have hsw := peStripWidth_le t.k hk9
  have hrow : 2 * min (alignUp d.w 8) (max (peStripWidth t.k) 32) ≤ 1024 := by omega
  have hu := Nat.mul_le_mul hc hrow
  have hal := alignUp_lt_add (2 * d.w) dmaLineBytes (by decide)
  rw [computePeL2Layout_oneSrc] at hl2 ⊢
  refine ⟨hc, hh, hw, by omega, hk9, ?_, hrow, hu, by dsimp only at hl2 ⊢; omega, hrow, hu, ?_⟩
  · unfold peTileM peMaxK; simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · unfold dmaLineBytes at hal ⊢; omega

/-- On a legal tiling, `lowerPeTask` fails only if the DMA plane stride `H * alignUp (2 * W) 64`
    does not fit 32 bits, and otherwise returns the explicit task. -/
theorem lowerPeTask_unary_eq (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling)
    (hop : op = .abs ∨ op = .square)
    (hv : validatePeTiling target d d none t = .ok ()) :
    lowerPeTask target op d d none 6 none t =
      (natToU32Checked (d.h * alignUp (2 * d.w) dmaLineBytes) "src1DmaPlaneStride").map
        (fun _ => peUnaryTaskDesc target op d t) := by
  obtain ⟨hc, hh, hw, hth, hk, hm, hrow, hu, hrb, hdrow, hdu, hal⟩ := peOneSrc_ranges target d t hv
  generalize hL : computePeL2Layout target d d none t = L at hrow hu hrb hdrow hdu
  have N : ∀ (n : Nat), n ≤ maxU32Nat → ∀ lbl, natToU32Checked n lbl = .ok n.toUInt32 :=
    fun n h lbl => natToU32Checked_of_le h lbl
  have D : ∀ (n : Nat), n ≤ 65535 → ∀ name,
      encodeWord (dim16Layout name) #[("val", n.toUInt32)] = .ok n.toUInt32 := fun n h name =>
    (encodeWord_dim16 name _ _).mpr ⟨by rw [u32_toNat_of_le n (by unfold maxU32Nat; omega)]; omega, rfl⟩
  have hTile := (encodeWord_peTile t.k.toUInt32 (peTileM false t.k t.tileHeight).toUInt32 _).mpr
    ⟨by rw [u32_toNat_of_le _ (by unfold maxU32Nat; omega)]; omega,
     by rw [u32_toNat_of_le _ (by unfold maxU32Nat; omega)]; omega, rfl⟩
  unfold l2CapacityBytes at hrb
  unfold lowerPeTask
  simp only [hv, hL, N d.w (by unfold maxU32Nat; omega), N d.h (by unfold maxU32Nat; omega),
    N d.c (by unfold maxU32Nat; omega), N t.tileHeight (by unfold maxU32Nat; omega),
    N t.k (by unfold maxU32Nat; omega),
    N _ (show peTileM false t.k t.tileHeight ≤ maxU32Nat by unfold maxU32Nat; omega),
    N 0 (by unfold maxU32Nat; omega), N _ (show L.row1 ≤ maxU32Nat by unfold maxU32Nat; omega),
    N _ (show L.u1 ≤ maxU32Nat by unfold maxU32Nat; omega),
    N _ (show L.resBase ≤ maxU32Nat by unfold maxU32Nat; omega),
    N _ (show L.drow ≤ maxU32Nat by unfold maxU32Nat; omega),
    N _ (show L.du ≤ maxU32Nat by unfold maxU32Nat; omega),
    N _ (show alignUp (2 * d.w) dmaLineBytes ≤ maxU32Nat by unfold maxU32Nat; omega),
    D d.w hw, D d.h hh, D t.tileHeight hth, hTile, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    encodeWord_peCommon_oneSrc, encodeWord_src1Cfg, encodeWord_resCfg, encodeWord_srcFmt, encodeWord_resFmt,
    encodeWord_out2_task0, encodeWord_src1Dep_task0, encodeWord_resDep_task0, hwx_ok_bind]
  by_cases hp : d.h * alignUp (2 * d.w) dmaLineBytes ≤ maxU32Nat
  · simp only [N _ hp, hwx_ok_bind]
    rcases hop with rfl | rfl <;> cases hdir : L.direct <;>
      simp [peUnaryTaskDesc, peUnaryPlain, peUnaryBar, peCommonBlock, peL2Block, peDmaBlock, peStagedPart,
        peStagedBlock, peUnaryOpWord, hL, hdir, pure, Except.pure, Except.map]
  · simp only [natToU32Checked_of_gt (Nat.lt_of_not_le hp)]
    rfl

/-- On a legal tiling whose DMA plane stride fits 32 bits, `lowerPeTask` returns the explicit task. -/
theorem lowerPeTask_unary_of_valid (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling)
    (hop : op = .abs ∨ op = .square)
    (hv : validatePeTiling target d d none t = .ok ())
    (hplane : d.h * alignUp (2 * d.w) dmaLineBytes ≤ maxU32Nat) :
    lowerPeTask target op d d none 6 none t = .ok (peUnaryTaskDesc target op d t) := by
  rw [lowerPeTask_unary_eq target op d t hop hv, natToU32Checked_of_le hplane]
  rfl

/-- `lowerPeTask` on a unary op succeeds exactly on legal tilings whose DMA plane stride fits
    32 bits, and then returns `peUnaryTaskDesc`. -/
theorem lowerPeTask_unary_ok_iff (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling)
    (hop : op = .abs ∨ op = .square) (td : TaskDesc) :
    lowerPeTask target op d d none 6 none t = .ok td ↔
      validatePeTiling target d d none t = .ok () ∧
      d.h * alignUp (2 * d.w) dmaLineBytes ≤ maxU32Nat ∧
      td = peUnaryTaskDesc target op d t := by
  constructor
  · intro h
    have hv : validatePeTiling target d d none t = .ok () := by
      unfold lowerPeTask at h
      obtain ⟨⟨⟩, hv, _⟩ := except_bind_ok_elim h
      exact hv
    rw [lowerPeTask_unary_eq target op d t hop hv] at h
    by_cases hp : d.h * alignUp (2 * d.w) dmaLineBytes ≤ maxU32Nat
    · rw [natToU32Checked_of_le hp] at h
      exact ⟨hv, hp, (Except.ok.inj h).symm⟩
    · rw [natToU32Checked_of_gt (Nat.lt_of_not_le hp)] at h
      cases h
  · rintro ⟨hv, hp, rfl⟩
    exact lowerPeTask_unary_of_valid target op d t hop hv hp

end Vane.Proofs.Core
