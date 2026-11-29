import Vane.Proofs.Core.PeLower
import Vane.Proofs.Core.PackSplit

/-!
# The decoded register writes of a PE task

`peTaskWrites` is the list of register writes (address, value, BAR slot) a PE task decodes to, in
stream order: the plain writes in ascending address order (`peSorted`), then the BAR-tagged
records in the order `lowerPeTask` lists them (`peBarKeys`). `packTaskRecordsSplit_pe_keys` shows
that the records `packTaskRecordsSplit` builds from `peTaskDesc` decode to exactly this list,
whatever grouping into sequential and bitmask records the packer chose.

`peSorted` is built from the same blocks as `pePlain`; only their order differs. The addresses
alone (`pePlainAddrs`, `peBarAddrs`) depend on the op only through the arithmetic block, which
lies in `0x4500..0x4510` between a lower and an upper part fixed by the source count and by
whether the tiling is staged.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Pe
open Vane.Proofs.HwxRoundTrip

/-! ## The writes -/

/-- The plain writes of a PE task in ascending address order. -/
@[pe_blocks] def peSorted (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling) : List RegWrite :=
  let l2 := g.l2 target t
  peDimsBlock g.out t g.twoSrc ++ g.src2Part (peBcastBlock g.out g.src1) ++ peTargetCfgBlock ++
    peSrcCfgBlock g.twoSrc ++ peSrc1L2Block l2 ++ g.src2Part (fun _ => peSrc2L2Block l2) ++ peResL2Block l2 ++
    peStagedPart l2 ++ peOpBlock op ++ peDmaCfg regSrc1DmaCfg ++ g.src2Part (fun _ => peDmaCfg regSrc2DmaCfg) ++
    peDmaStrides regSrc1DmaRowStride regSrc1DmaPlaneStride g.src1 ++
    g.src2Part (peDmaStrides regSrc2DmaRowStride regSrc2DmaPlaneStride) ++ peDmaFmt regSrc1Fmt ++
    g.src2Part (fun _ => peDmaFmt regSrc2Fmt) ++ peResDmaBlock g.out

/-- The writes of the BAR-tagged records: the 64-bit surface base of each source and of the
    result as low/high pairs, and one dependency word per port. -/
@[pe_blocks] def peBarKeys (target : Target) (g : PeGeom) (direct : Bool) : List WriteKey :=
  [(regSrc1BaseLo, 0, some g.bar1), (regSrc1BaseHi, 0, some g.bar1)] ++
    g.src2.toList.flatMap (fun p => [(regSrc2BaseLo, 0, some p.2), (regSrc2BaseHi, 0, some p.2)]) ++
    [(regResBaseLo, 0, some g.resBar), (regResBaseHi, 0, some g.resBar), (regSrc1Dep, srcDepCodeDma, some 4)] ++
    (if g.twoSrc then [(regSrc2Dep, srcDepCodeDma, some 4)] else []) ++
    [(regResDep, peResDepWord target direct, some 4)]

/-- Every register write of a PE task with geometry `g`, in the order the task stream decodes
    them. -/
@[pe_blocks] def peTaskWrites (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling) : List WriteKey :=
  (peSorted target op g t).map plainKey ++ peBarKeys target g (g.l2 target t).direct

/-- Every register write of the task `compilePe target op d` emits at tiling `t`. -/
def peWrites (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling) : List WriteKey :=
  peTaskWrites target op (peGeom op d) t

/-- Membership in `peTaskWrites`, block by block. -/
theorem mem_peTaskWrites (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling) (k : WriteKey) :
    k ∈ peTaskWrites target op g t ↔
      k ∈ (peDimsBlock g.out t g.twoSrc).map plainKey ∨
      k ∈ (g.src2Part (peBcastBlock g.out g.src1)).map plainKey ∨
      k ∈ peTargetCfgBlock.map plainKey ∨
      k ∈ (peSrcCfgBlock g.twoSrc).map plainKey ∨
      k ∈ (peSrc1L2Block (g.l2 target t)).map plainKey ∨
      k ∈ (g.src2Part (fun _ => peSrc2L2Block (g.l2 target t))).map plainKey ∨
      k ∈ (peResL2Block (g.l2 target t)).map plainKey ∨
      k ∈ (peStagedPart (g.l2 target t)).map plainKey ∨
      k ∈ (peOpBlock op).map plainKey ∨
      k ∈ (peDmaCfg regSrc1DmaCfg).map plainKey ∨
      k ∈ (g.src2Part (fun _ => peDmaCfg regSrc2DmaCfg)).map plainKey ∨
      k ∈ (peDmaStrides regSrc1DmaRowStride regSrc1DmaPlaneStride g.src1).map plainKey ∨
      k ∈ (g.src2Part (peDmaStrides regSrc2DmaRowStride regSrc2DmaPlaneStride)).map plainKey ∨
      k ∈ (peDmaFmt regSrc1Fmt).map plainKey ∨
      k ∈ (g.src2Part (fun _ => peDmaFmt regSrc2Fmt)).map plainKey ∨
      k ∈ (peResDmaBlock g.out).map plainKey ∨
      k ∈ peBarKeys target g (g.l2 target t).direct := by
  simp only [peTaskWrites, peSorted, List.map_append, List.mem_append, or_assoc]

/-- A one-source op (`abs`, `square`, chain) on `d` has the one-source geometry of `d`. -/
theorem peWrites_oneSrc (target : Target) {op : PeOp} (d : TensorDims) (t : PeTiling)
    (hop : op.isTwoSource = false) : peWrites target op d t = peTaskWrites target op (.oneSrc d) t := by
  rw [peWrites, peGeom_oneSrc d hop]

/-- Membership in the writes of a one-source task, block by block: the blocks of the unary task,
    with the op-specific arithmetic block `peOpBlock op`. -/
theorem mem_peWrites_oneSrc (target : Target) {op : PeOp} (d : TensorDims) (t : PeTiling)
    (hop : op.isTwoSource = false) (k : WriteKey) :
    k ∈ peWrites target op d t ↔
      k ∈ (peDimsBlock d t false).map plainKey ∨
      k ∈ peTargetCfgBlock.map plainKey ∨
      k ∈ (peSrcCfgBlock false).map plainKey ∨
      k ∈ (peSrc1L2Block (computePeL2Layout target d d none t)).map plainKey ∨
      k ∈ (peResL2Block (computePeL2Layout target d d none t)).map plainKey ∨
      k ∈ (peStagedPart (computePeL2Layout target d d none t)).map plainKey ∨
      k ∈ (peOpBlock op).map plainKey ∨
      k ∈ (peDmaCfg regSrc1DmaCfg).map plainKey ∨
      k ∈ (peDmaStrides regSrc1DmaRowStride regSrc1DmaPlaneStride d).map plainKey ∨
      k ∈ (peDmaFmt regSrc1Fmt).map plainKey ∨
      k ∈ (peResDmaBlock d).map plainKey ∨
      k ∈ peBarKeys target (.oneSrc d) (computePeL2Layout target d d none t).direct := by
  rw [peWrites_oneSrc target d t hop, mem_peTaskWrites]
  simp

/-! ## Emission order and address order -/

instance : LawfulBEq RegWrite where
  rfl := by intro w; cases w; simp [BEq.beq, instBEqRegWrite.beq]
  eq_of_beq := by
    intro a b h
    cases a; cases b
    simpa [BEq.beq, instBEqRegWrite.beq] using h

theorem pePlain_perm_sorted (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling) :
    (peSorted target op g t).Perm (pePlain target op g t).toList := by
  refine List.perm_iff_count.mpr fun w => ?_
  simp only [peSorted, pePlain, List.count_append]
  omega

/-! ## Addresses -/

/-- Addresses of the plain writes below the arithmetic block. -/
@[pe_blocks] def peLowAddrs (twoSrc direct : Bool) : List Nat :=
  [regWin, regHin, regCin, regWout, regHout, regCout, regBatchN, regTH, regPeCommon, regPeTile] ++
    (if twoSrc then [regPeBcast] else []) ++
    [regTargetCfg, regSrc1Cfg, regSrc2Cfg, regSrc1Base, regSrc1ChanStride, regSrc1RowStride, regSrc1RowBytesA,
      regSrc1RowBytesB] ++
    (if twoSrc then [regSrc2Base, regSrc2ChanStride, regSrc2RowStride, regSrc2RowBytesA, regSrc2RowBytesB]
      else []) ++
    [regResCfg, regResBase] ++
    (if direct then [] else [regResChanStride, regResRowStride, regResRowBytesA, regResRowBytesB])

/-- Addresses of the plain writes above the arithmetic block. -/
@[pe_blocks] def peHighAddrs (twoSrc : Bool) : List Nat :=
  [regSrc1DmaCfg] ++ (if twoSrc then [regSrc2DmaCfg] else []) ++ [regSrc1DmaRowStride, regSrc1DmaPlaneStride] ++
    (if twoSrc then [regSrc2DmaRowStride, regSrc2DmaPlaneStride] else []) ++ [regSrc1Fmt] ++
    (if twoSrc then [regSrc2Fmt] else []) ++
    [regResDmaRowStride, regResDmaPlaneStride, regResFmt, regKernelStage, regOut0, regOut1, regOut2, regOut3,
      regOut4, regOut5]

/-- Addresses of the BAR-tagged writes. -/
@[pe_blocks] def peBarAddrs (twoSrc : Bool) : List Nat :=
  [regSrc1BaseLo, regSrc1BaseHi] ++ (if twoSrc then [regSrc2BaseLo, regSrc2BaseHi] else []) ++
    [regResBaseLo, regResBaseHi, regSrc1Dep] ++ (if twoSrc then [regSrc2Dep] else []) ++ [regResDep]

/-- Addresses of the arithmetic block of an op. -/
@[pe_blocks] def peOpAddrs (op : PeOp) : List Nat := (peOpBlock op).map (·.byteAddr)

theorem peSorted_addrs (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling) :
    (peSorted target op g t).map (·.byteAddr) =
      peLowAddrs g.twoSrc (g.l2 target t).direct ++ peOpAddrs op ++ peHighAddrs g.twoSrc := by
  rcases g with ⟨o, s1, b1, _ | ⟨s2, b2⟩⟩ <;> cases hd : (PeGeom.l2 _ target t).direct <;>
    simp [peSorted, peLowAddrs, peHighAddrs, peOpAddrs, PeGeom.twoSrc, PeGeom.src2Part, peDimsBlock, peBcastBlock,
      peTargetCfgBlock, peSrcCfgBlock, peSrc1L2Block, peSrc2L2Block, peSrcL2Block, peResL2Block, peStagedPart,
      peStagedBlock, peDmaCfg, peDmaStrides, peDmaFmt, peResDmaBlock, hd]

theorem peBarKeys_addrs (target : Target) (g : PeGeom) (direct : Bool) :
    (peBarKeys target g direct).map (·.1) = peBarAddrs g.twoSrc := by
  rcases g with ⟨o, s1, b1, _ | ⟨s2, b2⟩⟩ <;> simp [peBarKeys, peBarAddrs, PeGeom.twoSrc]

/-- The addresses of every write of a task: they depend on the op only through `peOpAddrs`. -/
theorem peTaskWrites_addrs (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling) :
    (peTaskWrites target op g t).map (·.1) =
      peLowAddrs g.twoSrc (g.l2 target t).direct ++ peOpAddrs op ++ peHighAddrs g.twoSrc ++
        peBarAddrs g.twoSrc := by
  rw [peTaskWrites, List.map_append, peBarKeys_addrs, List.map_map, ← peSorted_addrs]
  rfl

/-- The arithmetic block is in ascending address order and lies in `0x4500..0x4510`. -/
theorem peOpAddrs_sorted (op : PeOp) :
    (peOpAddrs op).Pairwise (· < ·) ∧ ∀ a ∈ peOpAddrs op, regPeOp ≤ a ∧ a ≤ regPeInScale := by
  rcases op with _ | _ | ⟨_ | _, _ | _, _ | _⟩ | _ <;>
    simp (decide := true) [peOpAddrs, peOpBlock, regPeOp, regPeBias, regPeScale, regPeInScale]

theorem peSorted_ascending (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling) :
    ((peSorted target op g t).map (·.byteAddr)).Pairwise (· < ·) := by
  obtain ⟨hO, hB⟩ := peOpAddrs_sorted op
  rw [peSorted_addrs]
  have hLow : ∀ two direct, (peLowAddrs two direct).Pairwise (· < ·) ∧ ∀ a ∈ peLowAddrs two direct, a < regPeOp := by
    decide
  have hHigh : ∀ two, (peHighAddrs two).Pairwise (· < ·) ∧ ∀ a ∈ peHighAddrs two, regPeInScale < a := by decide
  refine List.pairwise_append.mpr ⟨List.pairwise_append.mpr ⟨(hLow _ _).1, hO, fun a ha b hb => ?_⟩, (hHigh _).1,
    fun a ha b hb => ?_⟩
  · exact Nat.lt_of_lt_of_le ((hLow _ _).2 a ha) (hB b hb).1
  · have hb' := (hHigh _).2 b hb
    rcases List.mem_append.mp ha with ha | ha
    · have := (hLow _ _).2 a ha
      unfold regPeOp regPeInScale at *
      omega
    · exact Nat.lt_of_le_of_lt (hB a ha).2 hb'

/-- No register is written twice. -/
theorem peTaskWrites_nodup (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling) :
    ((peTaskWrites target op g t).map (·.1)).Nodup := by
  have hAsc := peSorted_ascending target op g t
  obtain ⟨-, hB⟩ := peOpAddrs_sorted op
  rw [peTaskWrites_addrs, ← peSorted_addrs]
  have hBar : ∀ two direct, (peBarAddrs two).Nodup ∧
      ∀ b ∈ peBarAddrs two, regPeInScale < b ∧ b ∉ peLowAddrs two direct ∧ b ∉ peHighAddrs two := by decide
  refine List.nodup_append.mpr ⟨hAsc.imp (fun h => Nat.ne_of_lt h), (hBar _ true).1, fun a ha b hb hab => ?_⟩
  subst hab
  obtain ⟨h1, h2, h3⟩ := (hBar g.twoSrc (g.l2 target t).direct).2 a hb
  rw [peSorted_addrs] at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · exact h2 ha
    · exact absurd (hB a ha).2 (Nat.not_le.mpr h1)
  · exact h3 ha

theorem peWrites_nodup (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling) :
    ((peWrites target op d t).map (·.1)).Nodup :=
  peTaskWrites_nodup target op (peGeom op d) t

/-! ## The packed records -/

/-- Two lists of writes with strictly ascending addresses that are permutations of each other
    are equal. -/
theorem eq_of_perm_of_ascending {l₁ l₂ : List RegWrite} (hp : l₁.Perm l₂)
    (h₁ : (l₁.map (·.byteAddr)).Pairwise (· < ·)) (h₂ : (l₂.map (·.byteAddr)).Pairwise (· < ·)) :
    l₁ = l₂ :=
  List.Perm.eq_of_pairwise (le := fun a b => a.byteAddr < b.byteAddr)
    (fun _ _ _ _ hab hba => absurd hab (Nat.lt_asymm hba))
    (List.pairwise_map.mp h₁) (List.pairwise_map.mp h₂) hp

/-- The BAR-tagged records of a PE task decode to `peBarKeys`. -/
theorem peBar_keys (target : Target) (g : PeGeom) (t : PeTiling) :
    ((peBar target g t).map barRecord).toList.flatMap recKeys = peBarKeys target g (g.l2 target t).direct := by
  rcases g with ⟨o, s1, b1, _ | ⟨s2, b2⟩⟩ <;>
    simp (decide := true) [peBar, barRecord, recKeys, peBarKeys, PeGeom.twoSrc, List.ofFn, regSrc1BaseLo,
      regSrc1BaseHi, regSrc2BaseLo, regSrc2BaseHi, regResBaseLo, regResBaseHi, regSrc1Dep, regSrc2Dep, regResDep] <;>
    rfl

/-- The records packed from a PE task decode to `peTaskWrites`. -/
theorem packTaskRecordsSplit_pe_keys (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling)
    (plainRecs barRecs : Array RegRecord)
    (h : packTaskRecordsSplit (pePlain target op g t) (peBar target g t) = .ok (plainRecs, barRecs)) :
    (plainRecs ++ barRecs).toList.flatMap recKeys = peTaskWrites target op g t := by
  obtain ⟨hPlain, rfl⟩ := packTaskRecordsSplit_ok_elim _ _ _ _ h
  obtain ⟨sorted, hPerm, hAsc, hKeys⟩ := packPlainWrites_keys _ _ hPlain
  have hSorted : sorted = peSorted target op g t :=
    eq_of_perm_of_ascending (hPerm.trans (pePlain_perm_sorted target op g t).symm) hAsc
      (peSorted_ascending target op g t)
  rw [Array.toList_append, List.flatMap_append, hKeys, hSorted, peTaskWrites, peBar_keys]

end Vane.Proofs.Core
