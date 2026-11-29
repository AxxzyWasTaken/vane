import Vane.Proofs.Core.PeLower
import Vane.Proofs.Core.PackSplit

/-!
# The decoded register writes of a unary PE task

`peUnaryWrites` is the list of register writes (address, value, BAR slot) a unary PE task
decodes to, in stream order: the plain writes in ascending address order, then the BAR-tagged
records in the order `lowerPeTask` lists them. `packTaskRecordsSplit_peUnary_keys` shows that
the records `packTaskRecordsSplit` builds from `peUnaryTaskDesc` decode to exactly this list,
whatever grouping into sequential and bitmask records the packer chose.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Pe
open Vane.Proofs.HwxRoundTrip

/-- The plain writes of a unary PE task in ascending address order: the staged block and
    `peOp` sit between the L2 block and the DMA block. -/
def peUnarySorted (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling) : List RegWrite :=
  let l2 := computePeL2Layout target d d none t
  peCommonBlock d t ++ peL2Block l2 ++
    ((peStagedPart l2 ++ [({ byteAddr := regPeOp, value := peUnaryOpWord op } : RegWrite)]) ++ peDmaBlock d)

/-- The writes of the BAR-tagged records: 64-bit surface bases as low/high pairs, then the two
    dependency words. -/
def peUnaryBarKeys (target : Target) (direct : Bool) : List WriteKey := [
  (regSrc1BaseLo, 0, some 6), (regSrc1BaseHi, 0, some 6),
  (regResBaseLo, 0, some 7), (regResBaseHi, 0, some 7),
  (regSrc1Dep, srcDepCodeDma, some 4),
  (regResDep, peResDepWord target direct, some 4)]

/-- Every register write of a unary PE task, in the order the task stream decodes them. -/
def peUnaryWrites (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling) : List WriteKey :=
  (peUnarySorted target op d t).map plainKey ++
    peUnaryBarKeys target (computePeL2Layout target d d none t).direct

theorem peUnaryPlain_perm_sorted (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling) :
    (peUnarySorted target op d t).Perm (peUnaryPlain target op d t).toList := by
  simp only [peUnarySorted, peUnaryPlain]
  rw [List.append_assoc (_ ++ peDmaBlock d), List.append_assoc (peCommonBlock d t ++ _)]
  exact List.perm_append_comm.append_left _

theorem peUnarySorted_ascending (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling) :
    ((peUnarySorted target op d t).map (·.byteAddr)).Pairwise (· < ·) := by
  cases hd : (computePeL2Layout target d d none t).direct <;>
    simp only [peUnarySorted, peCommonBlock, peL2Block, peStagedPart, peStagedBlock, peDmaBlock, hd,
      Bool.false_eq_true, ↓reduceIte, List.map_append, List.map_cons, List.map_nil] <;>
    decide

/-- Two lists of writes with strictly ascending addresses that are permutations of each other
    are equal. -/
theorem eq_of_perm_of_ascending {l₁ l₂ : List RegWrite} (hp : l₁.Perm l₂)
    (h₁ : (l₁.map (·.byteAddr)).Pairwise (· < ·)) (h₂ : (l₂.map (·.byteAddr)).Pairwise (· < ·)) :
    l₁ = l₂ :=
  List.Perm.eq_of_pairwise (le := fun a b => a.byteAddr < b.byteAddr)
    (fun _ _ _ _ hab hba => absurd hab (Nat.lt_asymm hba))
    (List.pairwise_map.mp h₁) (List.pairwise_map.mp h₂) hp

/-- The records packed from a unary PE task decode to `peUnaryWrites`. -/
theorem packTaskRecordsSplit_peUnary_keys (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling)
    (plainRecs barRecs : Array RegRecord)
    (h : packTaskRecordsSplit (peUnaryPlain target op d t) (peUnaryBar target d t) = .ok (plainRecs, barRecs)) :
    (plainRecs ++ barRecs).toList.flatMap recKeys = peUnaryWrites target op d t := by
  obtain ⟨hPlain, rfl⟩ := packTaskRecordsSplit_ok_elim _ _ _ _ h
  obtain ⟨sorted, hPerm, hAsc, hKeys⟩ := packPlainWrites_keys _ _ hPlain
  have hSorted : sorted = peUnarySorted target op d t :=
    eq_of_perm_of_ascending (hPerm.trans (peUnaryPlain_perm_sorted target op d t).symm) hAsc
      (peUnarySorted_ascending target op d t)
  rw [Array.toList_append, List.flatMap_append, hKeys, hSorted, peUnaryWrites]
  congr 1
  simp (decide := true) [peUnaryBar, barRecord, recKeys, peUnaryBarKeys, List.ofFn, regSrc1BaseLo,
    regSrc1BaseHi, regResBaseLo, regResBaseHi, regSrc1Dep, regResDep]
  rfl

/-- No register is written twice. -/
theorem peUnaryWrites_nodup (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling) :
    ((peUnaryWrites target op d t).map (·.1)).Nodup := by
  cases hd : (computePeL2Layout target d d none t).direct <;>
    simp only [peUnaryWrites, peUnarySorted, peUnaryBarKeys, peCommonBlock, peL2Block, peStagedPart,
      peStagedBlock, peDmaBlock, plainKey, hd, Bool.false_eq_true, ↓reduceIte, List.map_append,
      List.map_cons, List.map_nil] <;>
    decide

end Vane.Proofs.Core
