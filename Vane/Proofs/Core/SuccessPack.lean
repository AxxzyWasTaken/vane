import Vane.Proofs.Core.PeWrites

/-!
# `packPlainWrites` and `packTaskRecordsSplit` succeed

`PackPlain` and `PackSplit` say what a successful packer run returns. This file gives the other
direction: the conditions under which the packers succeed.

* `encodeRegRecord_sequential_ok`, `encodeRegRecord_bitmask_ok`: the checks of `encodeRegRecord`;
* `packPlainWrites_ok`: plain writes at aligned, allowed, pairwise distinct addresses pack;
* `packTaskRecordsSplit_ok`: with BAR entries that are well formed, pairwise disjoint and
  disjoint from the plain writes, the split packer succeeds;
* `packTaskRecordsSplit_pe_ok`: every PE task packs, for every op, geometry and tiling.

Each statement also records that every returned record is accepted by `encodeRegRecord`, which
is what `encodeTaskStream` needs next.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Pe
open Vane.Proofs.HwxRoundTrip

/-! ## `encodeRegRecord` -/

/-- A range loop with no state succeeds when every step continues. -/
theorem except_forIn_range_unit_ok' (n : Nat) (f : Nat → Except String (ForInStep PUnit))
    (h : ∀ i, i < n → f i = .ok (.yield ())) :
    forIn (m := Except String) [:n] PUnit.unit (fun i _ => f i) = .ok PUnit.unit := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
  exact except_forIn_range_unit_ok 0 n f (fun i _ hi => h i (by omega))

theorem bit_beq_one_eq_testBit (m i : Nat) : (m >>> i &&& 1 == 1) = m.testBit i := by
  simp [Nat.testBit, Nat.and_comm]

/-- `encodeRegRecord` accepts a sequential record of 1 to 64 values at allowed registers. -/
theorem encodeRegRecord_sequential_ok (base : UInt16) (slot : Option UInt8) (vals : Array UInt32)
    (hb : base.toNat ≤ 0x7fff) (h1 : 1 ≤ vals.size) (h64 : vals.size ≤ 64)
    (hA : ∀ i, i < vals.size → isAllowedRegWord (base.toNat + i) = true)
    (hS : ∀ s, slot = some s → s.toNat ≤ 63) :
    ∃ e, encodeRegRecord (.sequential base slot vals) = .ok e := by
  have hE : ¬(vals.isEmpty || decide (vals.size > 64)) = true := by
    simp only [Array.isEmpty, Bool.or_eq_true, decide_eq_true_eq]; omega
  have hL := except_forIn_range_unit_ok' vals.size (fun i =>
      if (!isAllowedRegWord (base.toNat + i)) = true then do
        throw s!"sequential record register word {toHex (base.toNat + i)} (byte {toHex ((base.toNat + i) * 4)}) outside allowed blocks"
        pure (ForInStep.yield PUnit.unit)
      else pure (ForInStep.yield PUnit.unit)) (fun i hi => by simp [hA i hi]; rfl)
  unfold encodeRegRecord
  cases slot with
  | none => exact ⟨_, hwx_if_neg_ok (by omega) (hwx_if_neg_ok hE (except_bind_ok_intro hL rfl))⟩
  | some s =>
    exact ⟨_, hwx_if_neg_ok (by omega) (hwx_if_neg_ok hE (except_bind_ok_intro hL
      (hwx_if_neg_ok (by have := hS s rfl; omega) rfl)))⟩

/-- `encodeRegRecord` accepts a bitmask record with one value per addressed register, all of
    them allowed. -/
theorem encodeRegRecord_bitmask_ok (base mask : UInt16) (vals : Array UInt32)
    (hb : base.toNat ≤ 0x7fff) (hsz : vals.size = 1 + popcount16 mask)
    (hA0 : isAllowedRegWord base.toNat = true)
    (hA : ∀ i, i < 16 → mask.toNat.testBit i = true → isAllowedRegWord (base.toNat + i + 1) = true) :
    ∃ e, encodeRegRecord (.bitmask base mask vals) = .ok e := by
  unfold encodeRegRecord
  refine ⟨_, hwx_if_neg_ok (by omega) (hwx_if_neg_ok (by simp [hsz]) (hwx_if_neg_ok (by simp [hA0])
    (except_bind_ok_intro (except_forIn_range_unit_ok' 16 _ fun i hi => ?_) rfl)))⟩
  rw [bit_beq_one_eq_testBit]
  cases hbit : mask.toNat.testBit i with
  | false => rfl
  | true => rw [ite_eq_left rfl, ite_eq_right (by simp [hA i hi hbit])]; rfl

/-! ## The mask of an ascending run has one bit per word -/

theorem popcountBits_eq (m n : Nat) :
    popcountBits m n = ((List.range n).filter (m.testBit ·)).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [popcountBits, ih, bit_beq_one_eq_testBit, List.range_succ, List.filter_append,
      List.length_append]
    cases h : m.testBit n <;> simp [h]

/-- The set bits of the mask of a strictly ascending run in `(base, base + 16]` are the offsets
    of its words. -/
theorem maskOf_setBits (base : Nat) (ws : List Nat) (hAsc : ws.Pairwise (· < ·))
    (hR : ∀ w ∈ ws, base < w ∧ w ≤ base + 16) :
    (List.range 16).filter ((maskOf base ws 0).toNat.testBit ·) = ws.map (· - base - 1) := by
  refine Eq.trans (List.filter_congr fun i hi => ?_) (filter_range_mem 16 _ ?_ ?_)
  · rw [maskOf_testBit base i (List.mem_range.1 hi) ws 0 hR]; simp
  · rw [List.pairwise_map]
    exact hAsc.imp_of_mem fun ha hb h => by
      have := hR _ ha; have := hR _ hb; omega
  · intro i hi
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hi
    have := hR w hw; omega

theorem popcount16_maskOf (base : Nat) (ws : List Nat) (hAsc : ws.Pairwise (· < ·))
    (hR : ∀ w ∈ ws, base < w ∧ w ≤ base + 16) : popcount16 (maskOf base ws 0) = ws.length := by
  rw [popcount16, popcountBits_eq, maskOf_setBits base ws hAsc hR, List.length_map]

/-- A set bit of the mask of a run is the offset of one of its words. -/
theorem maskOf_bit_word (base : Nat) (ws : List Nat) (hR : ∀ w ∈ ws, base < w ∧ w ≤ base + 16)
    (i : Nat) (hi : i < 16) (hbit : (maskOf base ws 0).toNat.testBit i = true) : base + i + 1 ∈ ws := by
  rw [maskOf_testBit base i hi ws 0 hR] at hbit
  simp only [UInt16.toNat_zero, Nat.zero_testBit, Bool.false_or, decide_eq_true_eq] at hbit
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hbit
  have := hR w hw
  rwa [show base + (w - base - 1) + 1 = w by omega]

/-! ## The scans terminate -/

/-- A `while` loop that increments a counter as long as a bounded condition holds returns. -/
theorem loop_scan_ok (f : Unit → Nat → Except String (ForInStep Nat)) (c : Nat → Bool) (bound : Nat)
    (hf : ∀ n, f () n = if c n = true then pure (ForInStep.yield (n + 1))
      else pure (ForInStep.done n))
    (hc : ∀ n, c n = true → n < bound) :
    ∀ (d s : Nat), bound - s = d → ∃ r, forIn Lean.Loop.mk s f = .ok r := by
  intro d
  refine Nat.strongRecOn d (fun d ih => ?_)
  intro s hd
  rw [loop_forIn_eq, Lean.Loop.forIn_eq_of_monadTail, hf]
  cases hcs : c s with
  | false => exact ⟨s, rfl⟩
  | true =>
    have := hc s hcs
    obtain ⟨r, hr⟩ := ih (bound - (s + 1)) (by omega) (s + 1) rfl
    exact ⟨r, hr⟩

/-- The condition under which the contiguous-run scan extends the run. -/
def seqCond (sorted : Array RegWrite) (idx n : Nat) : Bool :=
  decide (idx + n < sorted.size) && decide (n < 64) &&
    (sorted[idx + n]!.byteAddr / 4 == sorted[idx]!.byteAddr / 4 + n)

theorem seqStep_eq (sorted : Array RegWrite) (idx n : Nat) :
    seqStep sorted idx (sorted[idx]!.byteAddr / 4) () n =
      if seqCond sorted idx n = true then pure (ForInStep.yield (n + 1))
      else pure (ForInStep.done n) := by
  by_cases h1 : (decide (idx + n < sorted.size) && decide (n < 64)) = true <;>
    by_cases h2 : (sorted[idx + n]!.byteAddr / 4 == sorted[idx]!.byteAddr / 4 + n) = true <;>
    simp only [seqStep, seqCond, h1, h2, Bool.and_true, Bool.and_false, ↓reduceIte,
      Bool.false_eq_true]

/-- The contiguous-run scan returns a length of at most 64. -/
theorem seqScan_ok (sorted : Array RegWrite) (idx : Nat) :
    ∃ r, forIn Lean.Loop.mk 1 (seqStep sorted idx (sorted[idx]!.byteAddr / 4)) = .ok r ∧ r ≤ 64 := by
  have hc : ∀ n, seqCond sorted idx n = true → n < 64 := fun n hn => by
    simp only [seqCond, Bool.and_eq_true, decide_eq_true_eq] at hn
    exact hn.1.2
  obtain ⟨r, hr⟩ := loop_scan_ok _ (seqCond sorted idx) 64 (seqStep_eq sorted idx) hc _ 1 rfl
  exact ⟨r, hr, loop_scan_inv _ (seqCond sorted idx) 64 (· ≤ 64) (seqStep_eq sorted idx) hc
    (fun n _ hn => by have := hc n hn; omega) _ 1 r rfl (by omega) hr⟩

/-- The bitmask-span scan returns. -/
theorem bmScan_ok (sorted : Array RegWrite) (idx : Nat) :
    ∃ r, forIn Lean.Loop.mk 1 (bmStep sorted idx (sorted[idx]!.byteAddr / 4)) = .ok r := by
  refine loop_scan_ok _ (fun n => decide (idx + n < sorted.size) &&
      decide (sorted[idx + n]!.byteAddr / 4 ≤ sorted[idx]!.byteAddr / 4 + 16)) (sorted.size - idx)
    (fun n => ?_) (fun n hn => ?_) _ 1 rfl
  · simp only [bmStep]
    by_cases h1 : idx + n < sorted.size <;> simp [h1]
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hn
    omega

/-! ## One step of the grouping loop -/

/-- The words of a bitmask run after its first are strictly ascending and lie in
    `(base, base + 16]`. -/
theorem bm_run_words (sorted : Array RegWrite) (idx b : Nat) (hb : idx + b ≤ sorted.size)
    (hAl : ∀ i, i < sorted.size → sorted[i]!.byteAddr % 4 = 0 ∧ sorted[i]!.byteAddr / 4 ≤ 0x7fff)
    (hAsc : ∀ i j, i < j → j < sorted.size → sorted[i]!.byteAddr < sorted[j]!.byteAddr)
    (hW : ∀ k, k < b → sorted[idx + k]!.byteAddr / 4 ≤ sorted[idx]!.byteAddr / 4 + 16) :
    ((List.range' 1 (b - 1)).map fun k => sorted[idx + k]!.byteAddr / 4).Pairwise (· < ·) ∧
    ∀ w ∈ (List.range' 1 (b - 1)).map fun k => sorted[idx + k]!.byteAddr / 4,
      sorted[idx]!.byteAddr / 4 < w ∧ w ≤ sorted[idx]!.byteAddr / 4 + 16 := by
  have hLt : ∀ i j, i < j → j < sorted.size →
      sorted[i]!.byteAddr / 4 < sorted[j]!.byteAddr / 4 := fun i j hij hj => by
    have := hAsc i j hij hj
    have := (hAl i (by omega)).1
    have := (hAl j hj).1
    omega
  refine ⟨?_, fun w hw => ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {x y} _ hy hxy => ?_)
      (List.pairwise_lt_range' (s := 1) (n := b - 1))
    have := (List.mem_range'_1.1 hy).2
    exact hLt _ _ (by omega) (by omega)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw
    have := List.mem_range'_1.1 hk
    exact ⟨hLt _ _ (by omega) (by omega), hW k (by omega)⟩

/-- At a valid index of strictly ascending, aligned, allowed writes, one step of the grouping
    loop appends one record that `encodeRegRecord` accepts and advances by `n ≥ 1` writes. -/
theorem packIter_ok (sorted : Array RegWrite) (out : Array RegRecord) (idx : Nat)
    (hIdx : idx < sorted.size)
    (hAl : ∀ i, i < sorted.size → sorted[i]!.byteAddr % 4 = 0 ∧ sorted[i]!.byteAddr / 4 ≤ 0x7fff)
    (hOk : ∀ i, i < sorted.size → isAllowedRegWord (sorted[i]!.byteAddr / 4) = true)
    (hAsc : ∀ i j, i < j → j < sorted.size → sorted[i]!.byteAddr < sorted[j]!.byteAddr) :
    ∃ regRec n, packIter sorted out idx = .ok (.yield (out.push regRec, idx + n)) ∧ 1 ≤ n ∧
      idx + n ≤ sorted.size ∧ ∃ e, encodeRegRecord regRec = .ok e := by
  obtain ⟨s, hs, hs64⟩ := seqScan_ok sorted idx
  obtain ⟨b, hb⟩ := bmScan_ok sorted idx
  have hS := seqScan_spec sorted idx s hIdx hs
  have hB := bmScan_spec sorted idx b hIdx hb
  have hbase : (sorted[idx]!.byteAddr / 4).toUInt16.toNat = sorted[idx]!.byteAddr / 4 := by
    have := (hAl idx hIdx).2
    simp; omega
  by_cases hgt : b > s
  · obtain ⟨hWsAsc, hWsR⟩ := bm_run_words sorted idx b hB.2.1 hAl hAsc hB.2.2
    obtain ⟨e, he⟩ := encodeRegRecord_bitmask_ok (sorted[idx]!.byteAddr / 4).toUInt16
      (maskOf (sorted[idx]!.byteAddr / 4)
        ((List.range' 1 (b - 1)).map fun k => sorted[idx + k]!.byteAddr / 4) 0)
      (#[sorted[idx]!.value] ++ ((List.range' 1 (b - 1)).map fun k => sorted[idx + k]!.value).toArray)
      (by rw [hbase]; exact (hAl idx hIdx).2)
      (by rw [popcount16_maskOf _ _ hWsAsc hWsR]; simp; omega)
      (by rw [hbase]; exact hOk idx hIdx)
      (fun i hi hbit => by
        rw [hbase]
        obtain ⟨k, hk, hw⟩ := List.mem_map.1 (maskOf_bit_word _ _ hWsR i hi hbit)
        have := List.mem_range'_1.1 hk
        rw [← hw]
        exact hOk _ (by omega))
    refine ⟨_, b, ?_, hB.1, hB.2.1, e, he⟩
    simp only [packIter, hs, hb, hgt, ↓reduceIte, hwx_ok_bind, Std.Legacy.Range.forIn_eq_forIn_range',
      maskLoop_eq, range_size_sub, he]
    rfl
  · obtain ⟨e, he⟩ := encodeRegRecord_sequential_ok (sorted[idx]!.byteAddr / 4).toUInt16 none
      (#[] ++ ((List.range' 0 s).map fun k => sorted[idx + k]!.value).toArray)
      (by rw [hbase]; exact (hAl idx hIdx).2) (by simpa using hS.1) (by simpa using hs64)
      (fun i hi => by
        have hi' : i < s := by simpa using hi
        rw [hbase, ← hS.2.2 i hi']
        exact hOk _ (by omega))
      (fun _ h => by cases h)
    refine ⟨_, s, ?_, hS.1, hS.2.1, e, he⟩
    simp only [packIter, hs, hb, hgt, ↓reduceIte, hwx_ok_bind, Std.Legacy.Range.forIn_eq_forIn_range',
      valLoop_eq, range_size_zero, he]
    rfl

/-! ## The grouping loop -/

/-- The grouping loop started at `(out, idx)` returns, and every record it adds is accepted by
    `encodeRegRecord`. -/
theorem packOuter_ok (sorted : Array RegWrite)
    (hAl : ∀ i, i < sorted.size → sorted[i]!.byteAddr % 4 = 0 ∧ sorted[i]!.byteAddr / 4 ≤ 0x7fff)
    (hOk : ∀ i, i < sorted.size → isAllowedRegWord (sorted[i]!.byteAddr / 4) = true)
    (hAsc : ∀ i j, i < j → j < sorted.size → sorted[i]!.byteAddr < sorted[j]!.byteAddr) :
    ∀ (d : Nat) (out : Array RegRecord) (idx : Nat), sorted.size - idx = d →
      (∀ r ∈ out, ∃ e, encodeRegRecord r = .ok e) →
      ∃ res, forIn Lean.Loop.mk (out, idx) (packOuterStep sorted) = .ok res ∧
        ∀ r ∈ res.1, ∃ e, encodeRegRecord r = .ok e := by
  intro d
  refine Nat.strongRecOn d (fun d ih => ?_)
  intro out idx hd hOut
  rw [loop_forIn_eq, Lean.Loop.forIn_eq_of_monadTail]
  by_cases hlt : idx < sorted.size
  · obtain ⟨regRec, n, hIter, hn1, hn2, hEnc⟩ := packIter_ok sorted out idx hlt hAl hOk hAsc
    obtain ⟨res, hres, hAll⟩ := ih (sorted.size - (idx + n)) (by omega) (out.push regRec) (idx + n) rfl
      (fun r hr => by
        rcases Array.mem_push.1 hr with h | rfl
        · exact hOut r h
        · exact hEnc)
    exact ⟨res, except_bind_ok_intro (a := ForInStep.yield (out.push regRec, idx + n))
      (by simp only [packOuterStep, hlt, ↓reduceIte]; exact hIter) hres,
      hAll⟩
  · exact ⟨(out, idx), except_bind_ok_intro
      (a := ForInStep.done (out, idx)) (by simp only [packOuterStep, hlt, ↓reduceIte]; rfl) rfl, hOut⟩

/-- `packPlainLoop` succeeds on strictly ascending, aligned, allowed writes, and
    `encodeRegRecord` accepts every record it returns. -/
theorem packPlainLoop_ok (sorted : Array RegWrite)
    (hAl : ∀ w ∈ sorted, w.byteAddr % 4 = 0 ∧ w.byteAddr / 4 ≤ 0x7fff ∧
      isAllowedRegWord (w.byteAddr / 4) = true)
    (hAsc : (sorted.toList.map (·.byteAddr)).Pairwise (· < ·)) :
    ∃ recs, packPlainLoop sorted = .ok recs ∧ ∀ r ∈ recs, ∃ e, encodeRegRecord r = .ok e := by
  have hMem : ∀ i, i < sorted.size → sorted[i]! ∈ sorted := fun i hi => by
    rw [getElem!_pos sorted i hi]; exact Array.getElem_mem hi
  have hAsc' : ∀ i j, i < j → j < sorted.size →
      sorted[i]!.byteAddr < sorted[j]!.byteAddr := fun i j hij hj => by
    rw [getElem!_pos sorted i (by omega), getElem!_pos sorted j hj]
    have := List.pairwise_iff_getElem.1 hAsc i j (by simp; omega) (by simpa using hj) hij
    simpa using this
  obtain ⟨res, hres, hAll⟩ := packOuter_ok sorted
    (fun i hi => ⟨(hAl _ (hMem i hi)).1, (hAl _ (hMem i hi)).2.1⟩)
    (fun i hi => (hAl _ (hMem i hi)).2.2) hAsc' _ #[] 0 rfl (fun r hr => by simp at hr)
  exact ⟨res.1, by rw [packPlainLoop_eq]; exact except_bind_ok_intro hres rfl, hAll⟩

/-! ## `packPlainWrites` -/

/-- A list loop with no state succeeds when every step continues. -/
theorem except_forIn_list_unit_ok {α : Type} (l : List α) (f : α → Except String (ForInStep PUnit))
    (h : ∀ a ∈ l, f a = .ok (.yield ())) :
    forIn (m := Except String) l PUnit.unit (fun a _ => f a) = .ok PUnit.unit := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, h a (List.mem_cons_self ..)]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

theorem packPlainWrites_ok (writes : Array RegWrite)
    (hAl : ∀ w ∈ writes, w.byteAddr % 4 = 0 ∧ w.byteAddr / 4 ≤ 0x7fff ∧
      isAllowedRegWord (w.byteAddr / 4) = true)
    (hNd : (writes.toList.map (·.byteAddr)).Nodup) :
    ∃ recs, packPlainWrites writes = .ok recs ∧ ∀ r ∈ recs, ∃ e, encodeRegRecord r = .ok e := by
  have hPerm := QSort.qsort_perm writes (fun a b => decide (a.byteAddr < b.byteAddr))
  have hSorted := QSort.qsort_sorted_key RegWrite.byteAddr writes
  have hStrict : ((writes.qsort fun a b => a.byteAddr < b.byteAddr).toList.map
      (·.byteAddr)).Pairwise (· < ·) :=
    (hSorted.and ((hPerm.map _).nodup_iff.2 hNd)).imp fun h => by omega
  obtain ⟨recs, hL, hAll⟩ := packPlainLoop_ok _
    (fun w hw => hAl w (Array.mem_def.2 (hPerm.mem_iff.1 (Array.mem_def.1 hw)))) hStrict
  refine ⟨recs, ?_, hAll⟩
  unfold packPlainWrites
  refine except_bind_ok_intro (a := PUnit.unit) ?_ (except_bind_ok_intro (a := PUnit.unit) ?_ hL)
  · rw [← Array.forIn_toList]
    refine except_forIn_list_unit_ok _ _ fun w hw => ?_
    obtain ⟨h1, h2, h3⟩ := hAl w (Array.mem_def.2 hw)
    exact hwx_if_neg_ok (by simp [h1]) (hwx_if_neg_ok (by omega) (hwx_if_neg_ok (by simp [h3]) rfl))
  · generalize (writes.qsort fun a b => decide (a.byteAddr < b.byteAddr)) = qs at hStrict
    rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_sub]
    refine except_forIn_range_unit_ok 1 _ _ fun i h1 h2 => hwx_if_neg_ok ?_ rfl
    have hi : i < qs.size := by omega
    have := List.pairwise_iff_getElem.1 hStrict (i - 1) i (by simp; omega) (by simpa using hi) (by omega)
    rw [beq_iff_eq, getElem!_pos qs (i - 1) (by omega), getElem!_pos qs i hi]
    simp only [List.getElem_map, Array.getElem_toList] at this
    omega

/-! ## `packTaskRecordsSplit` -/

/-- The register byte addresses a BAR entry writes. -/
def barAddrs (br : BarRegWrite) : List Nat :=
  (List.range' 0 br.values.size).map fun i => br.baseByteAddr + 4 * i

/-- A BAR entry that `packTaskRecordsSplit` accepts on its own: aligned base in the 15-bit word
    range, 1 to 64 values, a 6-bit slot, and only allowed registers. -/
def BarEntryOk (br : BarRegWrite) : Prop :=
  br.baseByteAddr % 4 = 0 ∧ 1 ≤ br.values.size ∧ br.values.size ≤ 64 ∧
  br.baseByteAddr / 4 ≤ 0x7fff ∧ br.barSlot.toNat ≤ 63 ∧
  ∀ i, i < br.values.size → isAllowedRegWord (br.baseByteAddr / 4 + i) = true

theorem barRecord_encodes (br : BarRegWrite) (h : BarEntryOk br) :
    ∃ e, encodeRegRecord (barRecord br) = .ok e := by
  obtain ⟨_, h1, h64, hw, hs, hA⟩ := h
  have hbase : (br.baseByteAddr / 4).toUInt16.toNat = br.baseByteAddr / 4 := by simp; omega
  exact encodeRegRecord_sequential_ok _ _ _ (by rw [hbase]; exact hw) h1 h64
    (fun i hi => by rw [hbase]; exact hA i hi) (fun s hs' => by cases hs'; exact hs)

/-- A loop that pushes one fresh address per index, failing on a repeated address, collects
    the addresses. -/
theorem freshAddrs_list_forIn (g : Nat → Nat) (f : Nat → Array Nat → Except String (ForInStep (Array Nat)))
    (hf : ∀ i a, a.contains (g i) = false → f i a = .ok (.yield (a.push (g i))))
    (idx : List Nat) (acc : Array Nat) (hNd : (acc.toList ++ idx.map g).Nodup) :
    forIn (m := Except String) idx acc f = .ok (acc ++ (idx.map g).toArray) := by
  induction idx generalizing acc with
  | nil => simp; rfl
  | cons i rest ih =>
    have hni : acc.contains (g i) = false := by
      have h := (List.nodup_append.1 hNd).2.2
      have : g i ∉ acc.toList := fun hm => h _ hm _ (List.mem_cons_self ..) rfl
      simpa using this
    rw [List.forIn_cons, hf i acc hni]
    refine (ih (acc.push (g i)) (by simpa [List.append_assoc] using hNd)).trans ?_
    simp

theorem freshAddrs_forIn (g : Nat → Nat) (f : Nat → Array Nat → Except String (ForInStep (Array Nat)))
    (hf : ∀ i a, a.contains (g i) = false → f i a = .ok (.yield (a.push (g i))))
    (n : Nat) (acc : Array Nat) (hNd : (acc.toList ++ (List.range' 0 n).map g).Nodup) :
    forIn (m := Except String) [:n] acc f = .ok (acc ++ ((List.range' 0 n).map g).toArray) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
  exact freshAddrs_list_forIn g f hf _ acc hNd

/-- The BAR loop of `packTaskRecordsSplit`: when each step, on fresh addresses, appends the
    entry's addresses and its record, the loop collects all addresses and records. -/
theorem barLoop_forIn
    (step : BarRegWrite → Array Nat × Array RegRecord →
      Except String (ForInStep (Array Nat × Array RegRecord)))
    (l : List BarRegWrite)
    (hstep : ∀ br ∈ l, ∀ a e, (a.toList ++ barAddrs br).Nodup →
      step br (a, e) = .ok (.yield (a ++ (barAddrs br).toArray, e.push (barRecord br))))
    (a : Array Nat) (e : Array RegRecord) (hNd : (a.toList ++ l.flatMap barAddrs).Nodup) :
    forIn (m := Except String) l (a, e) step =
      .ok (a ++ (l.flatMap barAddrs).toArray, e ++ (l.map barRecord).toArray) := by
  induction l generalizing a e with
  | nil => simp; rfl
  | cons br rest ih =>
    rw [List.flatMap_cons, ← List.append_assoc] at hNd
    rw [List.forIn_cons, hstep br (List.mem_cons_self ..) a e (List.nodup_append.1 hNd).1]
    refine (ih (fun b hb => hstep b (List.mem_cons_of_mem _ hb)) _ _ (by simpa using hNd)).trans ?_
    simp

/-- `packTaskRecordsSplit` succeeds when the plain writes are at aligned, allowed, pairwise
    distinct addresses, every BAR entry is well formed, and the BAR addresses are pairwise
    distinct and distinct from the plain addresses. `encodeRegRecord` accepts every record
    returned. -/
theorem packTaskRecordsSplit_ok (plain : Array RegWrite) (bars : Array BarRegWrite)
    (hAl : ∀ a ∈ plain.toList.map (·.byteAddr), a % 4 = 0 ∧ a / 4 ≤ 0x7fff ∧
      isAllowedRegWord (a / 4) = true)
    (hNd : (plain.toList.map (·.byteAddr)).Nodup)
    (hBar : ∀ br ∈ bars.toList, BarEntryOk br)
    (hBarNd : (bars.toList.flatMap barAddrs).Nodup)
    (hDisj : ∀ a ∈ plain.toList.map (·.byteAddr), a ∉ bars.toList.flatMap barAddrs) :
    ∃ pr br, packTaskRecordsSplit plain bars = .ok (pr, br) ∧
      ∀ r ∈ pr ++ br, ∃ e, encodeRegRecord r = .ok e := by
  have hMem : ∀ w ∈ plain, w.byteAddr ∈ plain.toList.map (·.byteAddr) := fun w hw =>
    List.mem_map.2 ⟨w, Array.mem_def.1 hw, rfl⟩
  obtain ⟨pr, hpr, hprAll⟩ := packPlainWrites_ok plain (fun w hw => hAl _ (hMem w hw)) hNd
  refine ⟨pr, #[] ++ (bars.toList.map barRecord).toArray, ?_, fun r hr => ?_⟩
  · unfold packTaskRecordsSplit
    refine except_bind_ok_intro (a := (#[] ++ (bars.toList.flatMap barAddrs).toArray,
      #[] ++ (bars.toList.map barRecord).toArray)) ?_ (except_bind_ok_intro (a := PUnit.unit) ?_
        (except_bind_ok_intro hpr rfl))
    · rw [← Array.forIn_toList]
      refine barLoop_forIn _ _ (fun br hbr a e hnd => ?_) #[] #[] (by simpa using hBarNd)
      obtain ⟨enc, henc⟩ := barRecord_encodes br (hBar br hbr)
      obtain ⟨h1, h2, h3, h4, _, _⟩ := hBar br hbr
      refine hwx_if_neg_ok (by simp [h1]) (hwx_if_neg_ok ?_ (hwx_if_neg_ok (by omega)
        (except_bind_ok_intro (freshAddrs_forIn (fun i => br.baseByteAddr + 4 * i) _
          (fun i a h => hwx_if_neg_ok (by rw [h]; decide) rfl) _ a hnd) (except_bind_ok_intro henc rfl))))
      simp only [Array.isEmpty, Bool.or_eq_true, decide_eq_true_eq]; omega
    · rw [← Array.forIn_toList]
      refine except_forIn_list_unit_ok _ _ fun w hw => hwx_if_neg_ok ?_ rfl
      have := hDisj _ (hMem w (Array.mem_def.2 hw))
      simpa using this
  · rcases Array.mem_append.1 hr with h | h
    · exact hprAll r h
    · obtain ⟨b, hb, rfl⟩ : ∃ b ∈ bars.toList, barRecord b = r := by simpa using h
      exact barRecord_encodes b (hBar b hb)

/-! ## The PE task -/

/-- `isAllowedRegWord` as a test on the nine blocks that kernel evaluation can decide. -/
def regWordAllowed (w : Nat) : Bool :=
  allowedRegBlocks.toList.any fun b => decide (b.1 ≤ w * 4) && decide (w * 4 < b.2)

theorem isAllowedRegWord_eq (w : Nat) : isAllowedRegWord w = regWordAllowed w := by
  simp only [isAllowedRegWord, regWordAllowed, Array.any_toList]

/-- The BAR slots of a task geometry fit the 6-bit slot field of a record header. -/
def PeGeom.BarsOk (g : PeGeom) : Prop := g.bar1.toNat ≤ 63 ∧ ∀ p, g.src2 = some p → p.2.toNat ≤ 63

theorem peGeom_barsOk (op : PeOp) (d : TensorDims) : (peGeom op d).BarsOk := by
  rcases op with _ | _ | _ | ⟨b, xd, zd, _ | _⟩ <;> refine ⟨by simp [peGeom, PeGeom.oneSrc], ?_⟩ <;> rintro p ⟨⟩ <;> simp

/-- The arithmetic block writes only its four registers. -/
theorem peOpAddrs_subset (op : PeOp) : ∀ a ∈ peOpAddrs op, a ∈ [regPeOp, regPeBias, regPeScale, regPeInScale] := by
  rcases op with _ | _ | ⟨_ | _, _ | _, _ | _⟩ | _ <;> simp [peOpAddrs, peOpBlock]

/-- The addresses of the BAR-tagged records. -/
theorem peBar_addrs (target : Target) (g : PeGeom) (t : PeTiling) :
    (peBar target g t).toList.flatMap barAddrs = peBarAddrs g.twoSrc := by
  rcases g with ⟨o, s1, b1, _ | ⟨s2, b2⟩⟩ <;> rfl

/-- A BAR entry at a fixed base with a slot in range is well formed when its addresses are. -/
theorem barEntryOk_intro (base : Nat) (slot : UInt8) (vals : Array UInt32) (hs : slot.toNat ≤ 63)
    (h : base % 4 = 0 ∧ 1 ≤ vals.size ∧ vals.size ≤ 64 ∧ base / 4 ≤ 0x7fff ∧
      ∀ i, i < vals.size → regWordAllowed (base / 4 + i) = true) :
    BarEntryOk { baseByteAddr := base, barSlot := slot, values := vals } :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hs, fun i hi => by rw [isAllowedRegWord_eq]; exact h.2.2.2.2 i hi⟩

/-- **Every PE task packs**, for every op, geometry and tiling, and `encodeRegRecord` accepts its
    records. The conditions of `packTaskRecordsSplit_ok` only concern the register addresses:
    the plain ones are a permutation of the ascending list `peSorted_addrs` gives, and all of
    them are pairwise distinct by `peTaskWrites_nodup`. -/
theorem packTaskRecordsSplit_pe_ok (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling) (hg : g.BarsOk) :
    ∃ pr br, packTaskRecordsSplit (pePlain target op g t) (peBar target g t) = .ok (pr, br) ∧
      ∀ r ∈ pr ++ br, ∃ e, encodeRegRecord r = .ok e := by
  have hNd := peTaskWrites_nodup target op g t
  rw [peTaskWrites_addrs, ← peSorted_addrs] at hNd
  obtain ⟨hNdP, hNdB, hDisj⟩ := List.nodup_append.mp hNd
  have hPerm : ((pePlain target op g t).toList.map (·.byteAddr)).Perm ((peSorted target op g t).map (·.byteAddr)) :=
    (pePlain_perm_sorted target op g t).symm.map _
  have hAddr : ∀ two direct, ∀ a ∈ peLowAddrs two direct ++ [regPeOp, regPeBias, regPeScale, regPeInScale] ++
      peHighAddrs two, a % 4 = 0 ∧ a / 4 ≤ 0x7fff ∧ regWordAllowed (a / 4) = true := by decide
  refine packTaskRecordsSplit_ok _ _ (fun a ha => ?_) (hPerm.nodup_iff.mpr hNdP) ?_
    (by rw [peBar_addrs]; exact hNdB) (fun a ha hb => hDisj a (hPerm.mem_iff.mp ha) a (peBar_addrs target g t ▸ hb) rfl)
  · have hm := hPerm.mem_iff.mp ha
    rw [peSorted_addrs] at hm
    rw [isAllowedRegWord_eq]
    refine hAddr g.twoSrc (g.l2 target t).direct a ?_
    simp only [List.mem_append] at hm ⊢
    exact hm.imp_left (Or.imp_right (peOpAddrs_subset op a))
  · obtain ⟨h1, h2⟩ := hg
    rcases g with ⟨o, s1, b1, _ | ⟨s2, b2⟩⟩ <;>
      simp only [pe_blocks, Bool.false_eq_true, ↓reduceIte, List.toList_toArray, List.forall_mem_cons,
        List.not_mem_nil, false_imp_iff, implies_true, and_true] <;>
      with_reducible (repeat' apply And.intro)
    all_goals
      refine barEntryOk_intro _ _ _ ?_ ?_ <;> first
        | exact h1
        | exact h2 _ rfl
        | decide
        | (simp only [List.size_toArray, List.length_cons, List.length_nil]; decide)

end Vane.Proofs.Core
