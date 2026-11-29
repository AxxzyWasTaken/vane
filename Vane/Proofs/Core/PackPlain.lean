import Vane.Proofs.Core.Records
import Vane.Proofs.Core.QSort

/-!
# Records produced by `packPlainWrites`

`packPlainWrites` checks every address, sorts the writes by byte address, rejects duplicates and
then groups the sorted writes into records: each step emits either the contiguous run at the
current index as a `sequential` record or all writes within 16 words of the current one as a
`bitmask` record.

This file shows that the emitted records decode (`recKeys`) to exactly the sorted writes:

* `packPlainLoop` is the grouping loop as a function of the sorted writes, and
  `packPlainWrites_ok_elim` relates a successful `packPlainWrites` to it;
* `decodeBitmaskAddrs_maskOf` is the bit-level fact that the mask built from an ascending run
  of word indices decodes to that run;
* `packIter_spec` describes one step of the grouping loop, `packOuter_keys` the whole loop;
* `packPlainLoop_keys` and `packPlainWrites_keys` are the resulting statements.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Proofs.HwxRoundTrip

/-- The record-building loop of `packPlainWrites`, as a function of the sorted writes
    (verbatim copy of the `do` block after the duplicate check). -/
def packPlainLoop (sorted : Array RegWrite) : Except String (Array RegRecord) := do
  let mut out : Array RegRecord := #[]
  let mut idx := 0
  while idx < sorted.size do
    let baseWord := sorted[idx]!.byteAddr / 4

    -- Count strictly contiguous run starting at idx (up to 64 words)
    let mut seqLen := 1
    while idx + seqLen < sorted.size && seqLen < 64 do
      let nextWord := sorted[idx + seqLen]!.byteAddr / 4
      if nextWord == baseWord + seqLen then
        seqLen := seqLen + 1
      else
        break

    -- Count words covered by a bitmask record at baseWord (span [baseWord, baseWord + 16])
    let mut bmLen := 1
    while idx + bmLen < sorted.size do
      let nextWord := sorted[idx + bmLen]!.byteAddr / 4
      if nextWord <= baseWord + 16 then
        bmLen := bmLen + 1
      else
        break

    if bmLen > seqLen then
      let mut mask : UInt16 := 0
      let mut vals : Array UInt32 := #[]
      vals := vals.push sorted[idx]!.value
      for k in [1 : bmLen] do
        let w := sorted[idx + k]!.byteAddr / 4
        let bit := w - baseWord - 1
        mask := mask ||| ((1 : UInt16) <<< bit.toUInt16)
        vals := vals.push sorted[idx + k]!.value
      let regRec := RegRecord.bitmask baseWord.toUInt16 mask vals
      let _ ← encodeRegRecord regRec
      out := out.push regRec
      idx := idx + bmLen
    else
      let mut vals : Array UInt32 := #[]
      for k in [:seqLen] do
        vals := vals.push sorted[idx + k]!.value
      let regRec := RegRecord.sequential baseWord.toUInt16 none vals
      let _ ← encodeRegRecord regRec
      out := out.push regRec
      idx := idx + seqLen

  pure out

/-- The key of a plain write: its address and value, with no BAR slot. -/
abbrev plainKey (w : RegWrite) : WriteKey := (w.byteAddr, w.value, none)

/-! ## The mask of an ascending run -/

/-- The mask accumulated, starting from `m`, from the word indices `ws` of a bitmask run based
    at word `base`. -/
def maskOf (base : Nat) (ws : List Nat) (m : UInt16) : UInt16 :=
  ws.foldl (fun m w => m ||| ((1 : UInt16) <<< (w - base - 1).toUInt16)) m

/-- Setting bit `b` of a 16-bit mask changes exactly bit `b`. -/
theorem testBit_or_one_shiftLeft (m : UInt16) (b i : Nat) (hb : b < 16) (hi : i < 16) :
    (m ||| ((1 : UInt16) <<< b.toUInt16)).toNat.testBit i =
      (m.toNat.testBit i || decide (b = i)) := by
  have hb' : b.toUInt16.toNat % 16 = b := by
    have : b.toUInt16.toNat = b % 65536 := by simp
    omega
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, Nat.testBit_or,
    UInt16.toNat_one, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, hb']
  by_cases h : b = i
  · subst h; simp [hi]
  · by_cases h2 : b ≤ i
    · have : Nat.testBit 1 (i - b) = false := by
        have : i - b = (i - b - 1) + 1 := by omega
        rw [this, Nat.testBit_succ]; simp
      simp [h, this]
    · simp [h, h2]

/-- Bit `i` of the accumulated mask is set iff it was set before or some word of the run sits
    at offset `i + 1` from the base. -/
theorem maskOf_testBit (base i : Nat) (hi : i < 16) (ws : List Nat) (m : UInt16)
    (hR : ∀ w ∈ ws, base < w ∧ w ≤ base + 16) :
    (maskOf base ws m).toNat.testBit i =
      (m.toNat.testBit i || decide (i ∈ ws.map (· - base - 1))) := by
  induction ws generalizing m with
  | nil => simp [maskOf]
  | cons w rest ih =>
    have hw := hR w (List.mem_cons_self ..)
    have := ih (m ||| ((1 : UInt16) <<< (w - base - 1).toUInt16))
      (fun x hx => hR x (List.mem_cons_of_mem _ hx))
    simp only [maskOf, List.foldl_cons] at this ⊢
    rw [this, testBit_or_one_shiftLeft m _ i (by omega) hi]
    simp only [List.map_cons, List.mem_cons, Bool.or_assoc, Bool.decide_or, eq_comm]

/-- `decodeBitmaskAddrsAux` lists the set bits below `n` in ascending order. -/
theorem decodeBitmaskAddrsAux_eq (base mask : Nat) (n : Nat) (acc : List Nat) :
    decodeBitmaskAddrsAux base mask n acc =
      ((List.range n).filter (mask.testBit ·)).map (fun i => (base + i + 1) * 4) ++ acc := by
  induction n generalizing acc with
  | zero => simp [decodeBitmaskAddrsAux]
  | succ n ih =>
    have hb : ((mask >>> n &&& 1) == 1) = mask.testBit n := by
      simp [Nat.testBit, Nat.and_comm]
    simp only [decodeBitmaskAddrsAux, ih, hb, List.range_succ, List.filter_append]
    cases hm : mask.testBit n <;> simp [hm]

/-- Filtering `0, …, n - 1` by membership in a strictly ascending list of numbers below `n`
    gives back that list. -/
theorem filter_range_mem (n : Nat) (l : List Nat) (hAsc : l.Pairwise (· < ·))
    (hR : ∀ i ∈ l, i < n) : (List.range n).filter (fun i => decide (i ∈ l)) = l := by
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h1 h2 => by omega)
    (List.pairwise_lt_range.filter _) hAsc ?_
  refine (List.perm_ext_iff_of_nodup ((List.nodup_range).filter _)
    (hAsc.imp Nat.ne_of_lt)).2 fun a => ?_
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨hR a h, h⟩⟩

/-- The mask built from a strictly ascending run of word indices in `(base, base + 16]` decodes
    to the base address followed by the addresses of the run. -/
theorem decodeBitmaskAddrs_maskOf (base : Nat) (ws : List Nat) (hAsc : ws.Pairwise (· < ·))
    (hR : ∀ w ∈ ws, base < w ∧ w ≤ base + 16) :
    decodeBitmaskAddrs base (maskOf base ws 0).toNat = (base * 4) :: ws.map (· * 4) := by
  have hF : (List.range 16).filter ((maskOf base ws 0).toNat.testBit ·) =
      ws.map (· - base - 1) := by
    refine Eq.trans (List.filter_congr fun i hi => ?_) (filter_range_mem 16 _ ?_ ?_)
    · rw [maskOf_testBit base i (List.mem_range.1 hi) ws 0 hR]; simp
    · rw [List.pairwise_map]
      exact hAsc.imp_of_mem fun ha hb h => by
        have := hR _ ha; have := hR _ hb; omega
    · intro i hi
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hi
      have := hR w hw; omega
  unfold decodeBitmaskAddrs
  rw [decodeBitmaskAddrsAux_eq, hF, List.append_nil, List.map_map]
  congr 1
  apply List.map_congr_left
  intro w hw
  have := hR w hw
  simp only [Function.comp]
  omega

/-! ## The scanning loops -/

/-- A `while` loop that increments a counter as long as a condition holds preserves any
    property that the condition carries from `n` to `n + 1`. -/
theorem loop_scan_inv (f : Unit → Nat → Except String (ForInStep Nat)) (c : Nat → Bool)
    (bound : Nat) (P : Nat → Prop)
    (hf : ∀ n, f () n = if c n = true then pure (ForInStep.yield (n + 1))
      else pure (ForInStep.done n))
    (hc : ∀ n, c n = true → n < bound) (hP : ∀ n, P n → c n = true → P (n + 1)) :
    ∀ (d s r : Nat), bound - s = d → P s → forIn Lean.Loop.mk s f = .ok r → P r := by
  intro d
  refine Nat.strongRecOn d (fun d ih => ?_)
  intro s r hd hs h
  rw [loop_forIn_eq, Lean.Loop.forIn_eq_of_monadTail, hf] at h
  cases hcs : c s with
  | false =>
    simp only [hcs, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind,
      Except.ok.injEq] at h
    exact h ▸ hs
  | true =>
    simp only [hcs, ↓reduceIte, pure, Except.pure, bind, Except.bind] at h
    have := hc s hcs
    exact ih (bound - (s + 1)) (by omega) (s + 1) r rfl (hP s hs hcs) h

/-- A scan that starts at length `1` and extends the run at `idx` while the next write exists
    and satisfies `Q` returns a run inside the array all of whose entries satisfy `Q`. -/
theorem scan_run (size idx : Nat) (Q : Nat → Prop)
    (f : Unit → Nat → Except String (ForInStep Nat)) (c : Nat → Bool)
    (hf : ∀ n, f () n = if c n = true then pure (ForInStep.yield (n + 1))
      else pure (ForInStep.done n))
    (hc : ∀ n, c n = true → idx + n < size ∧ Q n) (hQ0 : Q 0) (hIdx : idx < size) (r : Nat)
    (h : forIn Lean.Loop.mk 1 f = .ok r) :
    1 ≤ r ∧ idx + r ≤ size ∧ ∀ k, k < r → Q k := by
  refine loop_scan_inv f c (size - idx) (fun n => 1 ≤ n ∧ idx + n ≤ size ∧ ∀ k, k < n → Q k)
    hf (fun n hn => by have := (hc n hn).1; omega) ?_ _ 1 r rfl ⟨Nat.le_refl 1, hIdx, ?_⟩ h
  · intro n hn hcn
    refine ⟨by omega, by have := (hc n hcn).1; omega, fun k hk => ?_⟩
    by_cases hkn : k = n
    · exact hkn ▸ (hc n hcn).2
    · exact hn.2.2 k (by omega)
  · intro k hk
    have : k = 0 := by omega
    exact this ▸ hQ0

/-- Body of the contiguous-run scan of `packPlainLoop`. -/
def seqStep (sorted : Array RegWrite) (idx baseWord : Nat) :
    Unit → Nat → Except String (ForInStep Nat) := fun _ seqLen =>
  if (decide (idx + seqLen < sorted.size) && decide (seqLen < 64)) = true then
    if (sorted[idx + seqLen]!.byteAddr / 4 == baseWord + seqLen) = true then
      pure (ForInStep.yield (seqLen + 1))
    else pure (ForInStep.done seqLen)
  else pure (ForInStep.done seqLen)

/-- Body of the bitmask-span scan of `packPlainLoop`. -/
def bmStep (sorted : Array RegWrite) (idx baseWord : Nat) :
    Unit → Nat → Except String (ForInStep Nat) := fun _ bmLen =>
  if idx + bmLen < sorted.size then
    if sorted[idx + bmLen]!.byteAddr / 4 ≤ baseWord + 16 then
      pure (ForInStep.yield (bmLen + 1))
    else pure (ForInStep.done bmLen)
  else pure (ForInStep.done bmLen)

/-- The `seqLen` scan returns a run of consecutive word indices. -/
theorem seqScan_spec (sorted : Array RegWrite) (idx r : Nat) (hIdx : idx < sorted.size)
    (h : forIn Lean.Loop.mk 1 (seqStep sorted idx (sorted[idx]!.byteAddr / 4)) = .ok r) :
    1 ≤ r ∧ idx + r ≤ sorted.size ∧
      ∀ k, k < r → sorted[idx + k]!.byteAddr / 4 = sorted[idx]!.byteAddr / 4 + k := by
  refine scan_run sorted.size idx
    (fun k => sorted[idx + k]!.byteAddr / 4 = sorted[idx]!.byteAddr / 4 + k) _
    (fun n => decide (idx + n < sorted.size) && decide (n < 64) &&
      (sorted[idx + n]!.byteAddr / 4 == sorted[idx]!.byteAddr / 4 + n))
    (fun n => ?_) (fun n hn => ?_) rfl hIdx r h
  · simp only [seqStep]
    cases decide (idx + n < sorted.size) && decide (n < 64) <;>
      cases sorted[idx + n]!.byteAddr / 4 == sorted[idx]!.byteAddr / 4 + n <;> rfl
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hn
    exact ⟨hn.1.1, hn.2⟩

/-- The `bmLen` scan returns a run of word indices at most 16 above the base word. -/
theorem bmScan_spec (sorted : Array RegWrite) (idx r : Nat) (hIdx : idx < sorted.size)
    (h : forIn Lean.Loop.mk 1 (bmStep sorted idx (sorted[idx]!.byteAddr / 4)) = .ok r) :
    1 ≤ r ∧ idx + r ≤ sorted.size ∧
      ∀ k, k < r → sorted[idx + k]!.byteAddr / 4 ≤ sorted[idx]!.byteAddr / 4 + 16 := by
  refine scan_run sorted.size idx
    (fun k => sorted[idx + k]!.byteAddr / 4 ≤ sorted[idx]!.byteAddr / 4 + 16) _
    (fun n => decide (idx + n < sorted.size) &&
      decide (sorted[idx + n]!.byteAddr / 4 ≤ sorted[idx]!.byteAddr / 4 + 16))
    (fun n => ?_) (fun n hn => ?_) (by simp) hIdx r h
  · simp only [bmStep]
    by_cases h1 : idx + n < sorted.size <;> simp [h1]
  · simpa only [Bool.and_eq_true, decide_eq_true_eq] using hn

/-! ## The payload loops -/

/-- Body of the mask and value loop of a bitmask record. -/
def maskStep (sorted : Array RegWrite) (idx baseWord : Nat) :
    Nat → UInt16 × Array UInt32 → Except String (ForInStep (UInt16 × Array UInt32)) :=
  fun k s => pure (ForInStep.yield
    (s.1 ||| ((1 : UInt16) <<< (sorted[idx + k]!.byteAddr / 4 - baseWord - 1).toUInt16),
      s.2.push sorted[idx + k]!.value))

/-- Body of the value loop of a sequential record. -/
def valStep (sorted : Array RegWrite) (idx : Nat) :
    Nat → Array UInt32 → Except String (ForInStep (Array UInt32)) :=
  fun k vals => pure (ForInStep.yield (vals.push sorted[idx + k]!.value))

/-- The mask loop over offsets `ks` accumulates `maskOf` of the words and appends the values. -/
theorem maskLoop_eq (sorted : Array RegWrite) (idx baseWord : Nat) (ks : List Nat)
    (mask : UInt16) (vals : Array UInt32) :
    forIn ks (mask, vals) (maskStep sorted idx baseWord) =
      .ok (maskOf baseWord (ks.map fun k => sorted[idx + k]!.byteAddr / 4) mask,
        vals ++ (ks.map fun k => sorted[idx + k]!.value).toArray) := by
  induction ks generalizing mask vals with
  | nil => simp [maskOf, pure, Except.pure]
  | cons k ks ih =>
    rw [List.forIn_cons]
    refine (ih
      (mask ||| ((1 : UInt16) <<< (sorted[idx + k]!.byteAddr / 4 - baseWord - 1).toUInt16))
      (vals.push sorted[idx + k]!.value)).trans ?_
    simp [maskOf]

/-- The value loop over offsets `ks` appends the values. -/
theorem valLoop_eq (sorted : Array RegWrite) (idx : Nat) (ks : List Nat) (vals : Array UInt32) :
    forIn ks vals (valStep sorted idx) =
      .ok (vals ++ (ks.map fun k => sorted[idx + k]!.value).toArray) := by
  induction ks generalizing vals with
  | nil => simp [pure, Except.pure]
  | cons k ks ih =>
    rw [List.forIn_cons]
    refine (ih (vals.push sorted[idx + k]!.value)).trans ?_
    simp

/-! ## One step of the grouping loop -/

/-- One iteration of the outer loop of `packPlainLoop` at a valid index. -/
def packIter (sorted : Array RegWrite) (out : Array RegRecord) (idx : Nat) :
    Except String (ForInStep (Array RegRecord × Nat)) :=
  let baseWord := sorted[idx]!.byteAddr / 4
  do
    let seqLen ← forIn Lean.Loop.mk 1 (seqStep sorted idx baseWord)
    let bmLen ← forIn Lean.Loop.mk 1 (bmStep sorted idx baseWord)
    if bmLen > seqLen then
      let s ← forIn [1 : bmLen] ((0 : UInt16), #[sorted[idx]!.value])
        (maskStep sorted idx baseWord)
      let regRec := RegRecord.bitmask baseWord.toUInt16 s.1 s.2
      let _ ← encodeRegRecord regRec
      pure (ForInStep.yield (out.push regRec, idx + bmLen))
    else
      let vals ← forIn [: seqLen] #[] (valStep sorted idx)
      let regRec := RegRecord.sequential baseWord.toUInt16 none vals
      let _ ← encodeRegRecord regRec
      pure (ForInStep.yield (out.push regRec, idx + seqLen))

/-- Body of the outer loop of `packPlainLoop`. -/
def packOuterStep (sorted : Array RegWrite) :
    Unit → Array RegRecord × Nat → Except String (ForInStep (Array RegRecord × Nat)) :=
  fun _ s => if s.2 < sorted.size then packIter sorted s.1 s.2 else pure (ForInStep.done s)

/-- `packPlainLoop` is the outer loop over `packOuterStep`. -/
theorem packPlainLoop_eq (sorted : Array RegWrite) :
    packPlainLoop sorted =
      (forIn Lean.Loop.mk ((#[] : Array RegRecord), 0) (packOuterStep sorted)) >>=
        fun s => pure s.1 := rfl

/-- Keys of a record whose values are `v 0, …, v (n - 1)` and whose `j`-th address is `a j`. -/
theorem ofFn_keys (n : Nat) (vals : Array UInt32) (A a : Nat → Nat) (v : Nat → UInt32)
    (slot : Option UInt8) (hv : vals.toList = (List.range n).map v)
    (ha : ∀ j, j < n → A j = a j) :
    List.ofFn (n := vals.size) (fun j => ((A j.val, vals[j.val], slot) : WriteKey)) =
      (List.range n).map (fun k => (a k, v k, slot)) := by
  obtain ⟨l⟩ := vals
  simp only at hv
  subst hv
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [ha i h1]

/-- `0, …, c` is `0` followed by `1, …, c`. -/
theorem range_succ_eq_cons (c : Nat) : List.range (c + 1) = 0 :: List.range' 1 c := by
  simp [List.range_eq_range', List.range'_succ]

/-- A sequential record over a run of consecutive words decodes to the writes of the run. -/
theorem sequential_run_keys (sorted : Array RegWrite) (idx s : Nat)
    (hs : idx + s ≤ sorted.size) (h1 : 1 ≤ s)
    (hAl : ∀ i, i < sorted.size →
      sorted[i]!.byteAddr % 4 = 0 ∧ sorted[i]!.byteAddr / 4 ≤ 0x7fff)
    (hW : ∀ k, k < s → sorted[idx + k]!.byteAddr / 4 = sorted[idx]!.byteAddr / 4 + k) :
    recKeys (.sequential (sorted[idx]!.byteAddr / 4).toUInt16 none
        (#[] ++ ((List.range' 0 s).map fun k => sorted[idx + k]!.value).toArray)) =
      (List.range s).map (fun k => plainKey sorted[idx + k]!) := by
  have hbase : (sorted[idx]!.byteAddr / 4).toUInt16.toNat = sorted[idx]!.byteAddr / 4 := by
    have := (hAl idx (by omega)).2
    simp; omega
  simp only [recKeys, hbase]
  refine ofFn_keys s _ (fun j => (sorted[idx]!.byteAddr / 4 + j) * 4)
    (fun k => sorted[idx + k]!.byteAddr)
    (fun k => sorted[idx + k]!.value) none ?_ fun j hj => ?_
  · simp [List.range_eq_range']
  have := (hAl (idx + j) (by omega)).1
  have := hW j hj
  omega

/-- A bitmask record over a run of words within 16 of the base decodes to the writes of the
    run. -/
theorem bitmask_run_keys (sorted : Array RegWrite) (idx b : Nat)
    (hb : idx + b ≤ sorted.size) (h1 : 1 ≤ b)
    (hAl : ∀ i, i < sorted.size →
      sorted[i]!.byteAddr % 4 = 0 ∧ sorted[i]!.byteAddr / 4 ≤ 0x7fff)
    (hAsc : ∀ i j, i < j → j < sorted.size → sorted[i]!.byteAddr < sorted[j]!.byteAddr)
    (hW : ∀ k, k < b → sorted[idx + k]!.byteAddr / 4 ≤ sorted[idx]!.byteAddr / 4 + 16) :
    recKeys (.bitmask (sorted[idx]!.byteAddr / 4).toUInt16
        (maskOf (sorted[idx]!.byteAddr / 4)
          ((List.range' 1 (b - 1)).map fun k => sorted[idx + k]!.byteAddr / 4) 0)
        (#[sorted[idx]!.value] ++
          ((List.range' 1 (b - 1)).map fun k => sorted[idx + k]!.value).toArray)) =
      (List.range b).map (fun k => plainKey sorted[idx + k]!) := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  have hbase : (sorted[idx]!.byteAddr / 4).toUInt16.toNat = sorted[idx]!.byteAddr / 4 := by
    have := (hAl idx (by omega)).2
    simp; omega
  have hLt : ∀ i j, i < j → j < sorted.size →
      sorted[i]!.byteAddr / 4 < sorted[j]!.byteAddr / 4 := fun i j hij hj => by
    have := hAsc i j hij hj
    have := (hAl i (by omega)).1
    have := (hAl j hj).1
    omega
  have hDec := decodeBitmaskAddrs_maskOf (sorted[idx]!.byteAddr / 4)
    ((List.range' 1 c).map fun k => sorted[idx + k]!.byteAddr / 4)
    (by
      rw [List.pairwise_map]
      refine List.Pairwise.imp_of_mem (fun {x y} _ hy hxy => ?_)
        (List.pairwise_lt_range' (s := 1) (n := c))
      have := (List.mem_range'_1.1 hy).2
      exact hLt _ _ (by omega) (by omega))
    (fun w hw => by
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hw
      have := List.mem_range'_1.1 hk
      exact ⟨hLt _ _ (by omega) (by omega), hW k (by omega)⟩)
  have hAddrs : (sorted[idx]!.byteAddr / 4 * 4) ::
      ((List.range' 1 c).map fun k => sorted[idx + k]!.byteAddr / 4).map (· * 4) =
      (List.range (c + 1)).map fun k => sorted[idx + k]!.byteAddr := by
    rw [range_succ_eq_cons, List.map_cons, List.map_map]
    congr 1
    · have := (hAl idx (by omega)).1
      simp only [Nat.add_zero]; omega
    · apply List.map_congr_left
      intro k hk
      have := List.mem_range'_1.1 hk
      have := (hAl (idx + k) (by omega)).1
      simp only [Function.comp]; omega
  simp only [recKeys, hbase, Nat.add_sub_cancel, hDec, hAddrs]
  refine ofFn_keys (c + 1) _
    (fun j => ((List.range (c + 1)).map fun k => sorted[idx + k]!.byteAddr).getD j 0)
    (fun k => sorted[idx + k]!.byteAddr)
    (fun k => sorted[idx + k]!.value) none ?_ fun j hj => ?_
  · simp [range_succ_eq_cons]
  · simp [hj]

/-- One step of the grouping loop appends one record that decodes to the next `n ≥ 1` sorted
    writes and advances the index by `n`. -/
theorem packIter_spec (sorted : Array RegWrite) (out : Array RegRecord) (idx : Nat)
    (r : ForInStep (Array RegRecord × Nat)) (hIdx : idx < sorted.size)
    (hAl : ∀ i, i < sorted.size →
      sorted[i]!.byteAddr % 4 = 0 ∧ sorted[i]!.byteAddr / 4 ≤ 0x7fff)
    (hAsc : ∀ i j, i < j → j < sorted.size → sorted[i]!.byteAddr < sorted[j]!.byteAddr)
    (h : packIter sorted out idx = .ok r) :
    ∃ regRec n, r = .yield (out.push regRec, idx + n) ∧ 1 ≤ n ∧ idx + n ≤ sorted.size ∧
      recKeys regRec = (List.range n).map (fun k => plainKey sorted[idx + k]!) := by
  unfold packIter at h
  obtain ⟨s, hs, h⟩ := except_bind_ok_elim h
  obtain ⟨b, hb, h⟩ := except_bind_ok_elim h
  have hS := seqScan_spec sorted idx s hIdx hs
  have hB := bmScan_spec sorted idx b hIdx hb
  by_cases hgt : b > s
  · simp only [hgt, ↓reduceIte] at h
    rw [Std.Legacy.Range.forIn_eq_forIn_range', maskLoop_eq] at h
    obtain ⟨_, hm, h⟩ := except_bind_ok_elim h
    cases hm
    obtain ⟨_, _, h⟩ := except_bind_ok_elim h
    simp only [pure, Except.pure, Except.ok.injEq, range_size_sub] at h
    exact ⟨_, b, h.symm, hB.1, hB.2.1, bitmask_run_keys sorted idx b hB.2.1 hB.1 hAl hAsc hB.2.2⟩
  · simp only [hgt, ↓reduceIte] at h
    rw [Std.Legacy.Range.forIn_eq_forIn_range', valLoop_eq] at h
    obtain ⟨_, hm, h⟩ := except_bind_ok_elim h
    cases hm
    obtain ⟨_, _, h⟩ := except_bind_ok_elim h
    simp only [pure, Except.pure, Except.ok.injEq, range_size_zero] at h
    exact ⟨_, s, h.symm, hS.1, hS.2.1, sequential_run_keys sorted idx s hS.2.1 hS.1 hAl hS.2.2⟩

/-! ## The grouping loop -/

/-- The keys of the sorted writes from `idx` on split into the next `n` and the rest. -/
theorem drop_map_run (sorted : Array RegWrite) (idx n : Nat) (h : idx + n ≤ sorted.size) :
    (sorted.toList.drop idx).map plainKey =
      (List.range n).map (fun k => plainKey sorted[idx + k]!) ++
        (sorted.toList.drop (idx + n)).map plainKey := by
  have hT : (List.range n).map (fun k => plainKey sorted[idx + k]!) =
      ((sorted.toList.drop idx).take n).map plainKey := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      simp at h1
      simp [getElem!_pos sorted (idx + i) (by omega)]
  rw [hT, ← List.map_append, ← List.drop_drop, List.take_append_drop]

/-- The grouping loop started at `(out, idx)` appends records decoding to the sorted writes
    from `idx` on. -/
theorem packOuter_keys (sorted : Array RegWrite)
    (hAl : ∀ i, i < sorted.size →
      sorted[i]!.byteAddr % 4 = 0 ∧ sorted[i]!.byteAddr / 4 ≤ 0x7fff)
    (hAsc : ∀ i j, i < j → j < sorted.size → sorted[i]!.byteAddr < sorted[j]!.byteAddr) :
    ∀ (d : Nat) (out : Array RegRecord) (idx : Nat) (r : Array RegRecord × Nat),
      sorted.size - idx = d → idx ≤ sorted.size →
      forIn Lean.Loop.mk (out, idx) (packOuterStep sorted) = .ok r →
      r.1.toList.flatMap recKeys =
        out.toList.flatMap recKeys ++ (sorted.toList.drop idx).map plainKey := by
  intro d
  refine Nat.strongRecOn d (fun d ih => ?_)
  intro out idx r hd hle h
  rw [loop_forIn_eq, Lean.Loop.forIn_eq_of_monadTail] at h
  obtain ⟨st, hst, h⟩ := except_bind_ok_elim h
  by_cases hlt : idx < sorted.size
  · simp only [packOuterStep, hlt, ↓reduceIte] at hst
    obtain ⟨regRec, n, rfl, hn1, hn2, hk⟩ := packIter_spec sorted out idx st hlt hAl hAsc hst
    have := ih (sorted.size - (idx + n)) (by omega) _ _ r rfl hn2 h
    rw [this, drop_map_run sorted idx n hn2, ← hk]
    simp
  · simp only [packOuterStep, hlt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hst
    subst hst
    simp only [pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hNil : sorted.toList.drop idx = [] :=
      List.drop_eq_nil_of_le (by rw [Array.length_toList]; omega)
    simp [hNil]

/-! ## Main statements -/

/-- If a unit-state `for` loop over a list succeeded, and its body can only succeed by
    continuing and then establishes `P`, then `P` holds at every element. -/
theorem except_forIn_list_unit_prop {α : Type} (f : α → Except String (ForInStep PUnit))
    (l : List α) (P : α → Prop) (hf : ∀ a r, f a = .ok r → r = .yield () ∧ P a) (u : PUnit)
    (hOk : forIn (m := Except String) l () (fun a _ => f a) = .ok u) : ∀ a ∈ l, P a := by
  induction l with
  | nil => intro a ha; cases ha
  | cons x xs ih =>
    rw [List.forIn_cons] at hOk
    obtain ⟨r, hr, hOk⟩ := except_bind_ok_elim hOk
    obtain ⟨rfl, hx⟩ := hf x r hr
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hx
    · exact ih hOk a ha

/-- A successful `packPlainWrites` passed its address checks and duplicate check, and its result
    is `packPlainLoop` of the sorted writes. -/
theorem packPlainWrites_ok_elim (writes : Array RegWrite) (recs : Array RegRecord)
    (h : packPlainWrites writes = .ok recs) :
    (∀ w ∈ writes, w.byteAddr % 4 = 0 ∧ w.byteAddr / 4 ≤ 0x7fff ∧ isAllowedRegWord (w.byteAddr / 4) = true) ∧
    (∀ i, 0 < i → i < (writes.qsort fun a b => a.byteAddr < b.byteAddr).size →
      (writes.qsort fun a b => a.byteAddr < b.byteAddr)[i - 1]!.byteAddr ≠
        (writes.qsort fun a b => a.byteAddr < b.byteAddr)[i]!.byteAddr) ∧
    packPlainLoop (writes.qsort fun a b => a.byteAddr < b.byteAddr) = .ok recs := by
  unfold packPlainWrites at h
  obtain ⟨_, hChk, h⟩ := except_bind_ok_elim h
  obtain ⟨_, hDup, h⟩ := except_bind_ok_elim h
  rw [← Array.forIn_toList] at hChk
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hDup
  refine ⟨fun w hw => except_forIn_list_unit_prop _ _ (fun w => w.byteAddr % 4 = 0 ∧
      w.byteAddr / 4 ≤ 0x7fff ∧ isAllowedRegWord (w.byteAddr / 4) = true)
      (fun w r hr => ?_) _ hChk w (Array.mem_def.1 hw),
    fun i hi0 hi => except_forIn_list_unit_prop _ _ (fun i =>
      (writes.qsort fun a b => a.byteAddr < b.byteAddr)[i - 1]!.byteAddr ≠
        (writes.qsort fun a b => a.byteAddr < b.byteAddr)[i]!.byteAddr)
      (fun i r hr => ?_) _ hDup i (by simp; omega), h⟩
  · by_cases h1 : w.byteAddr % 4 = 0 <;> by_cases h2 : w.byteAddr / 4 > 0x7fff <;>
      cases h3 : isAllowedRegWord (w.byteAddr / 4) <;>
      simp [h1, h2, h3, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
        Except.pure] at hr
    exact ⟨hr.symm, h1, by omega, rfl⟩
  · by_cases heq : (writes.qsort fun a b => a.byteAddr < b.byteAddr)[i - 1]!.byteAddr =
        (writes.qsort fun a b => a.byteAddr < b.byteAddr)[i]!.byteAddr <;>
      simp [heq, throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure,
        Except.pure] at hr
    exact ⟨hr.symm, heq⟩

/-- On strictly ascending, aligned, 15-bit-addressable writes, the records `packPlainLoop` emits
    decode to exactly those writes, in order. -/
theorem packPlainLoop_keys (sorted : Array RegWrite) (recs : Array RegRecord)
    (h : packPlainLoop sorted = .ok recs)
    (hAl : ∀ w ∈ sorted, w.byteAddr % 4 = 0 ∧ w.byteAddr / 4 ≤ 0x7fff)
    (hAsc : (sorted.toList.map (·.byteAddr)).Pairwise (· < ·)) :
    recs.toList.flatMap recKeys =
      sorted.toList.map (fun w => (w.byteAddr, w.value, (none : Option UInt8))) := by
  rw [packPlainLoop_eq] at h
  obtain ⟨r, hr, h⟩ := except_bind_ok_elim h
  simp only [pure, Except.pure, Except.ok.injEq] at h
  subst h
  have hAl' : ∀ i, i < sorted.size →
      sorted[i]!.byteAddr % 4 = 0 ∧ sorted[i]!.byteAddr / 4 ≤ 0x7fff := fun i hi => by
    rw [getElem!_pos sorted i hi]
    exact hAl _ (Array.getElem_mem hi)
  have hAsc' : ∀ i j, i < j → j < sorted.size →
      sorted[i]!.byteAddr < sorted[j]!.byteAddr := fun i j hij hj => by
    rw [getElem!_pos sorted i (by omega), getElem!_pos sorted j hj]
    have := List.pairwise_iff_getElem.1 hAsc i j (by simp; omega) (by simpa using hj) hij
    simpa using this
  have := packOuter_keys sorted hAl' hAsc' _ #[] 0 r rfl (Nat.zero_le _) hr
  simpa using this

/-- What `packPlainWrites` emits: its records decode to the input writes sorted by address. -/
theorem packPlainWrites_keys (writes : Array RegWrite) (recs : Array RegRecord)
    (h : packPlainWrites writes = .ok recs) :
    ∃ sorted : List RegWrite, sorted.Perm writes.toList ∧
      (sorted.map (·.byteAddr)).Pairwise (· < ·) ∧
      recs.toList.flatMap recKeys = sorted.map (fun w => (w.byteAddr, w.value, (none : Option UInt8))) := by
  obtain ⟨hA, hD, hL⟩ := packPlainWrites_ok_elim writes recs h
  have hPerm := QSort.qsort_perm writes (fun a b => decide (a.byteAddr < b.byteAddr))
  have hSorted := QSort.qsort_sorted_key RegWrite.byteAddr writes
  generalize (writes.qsort fun a b => a.byteAddr < b.byteAddr) = qs at hPerm hSorted hD hL
  have hStrict : (qs.toList.map (·.byteAddr)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hSorted ⊢
    intro i j hi hj hij
    have hj' : j < qs.size := by simpa using hj
    have hne := hD j (by omega) hj'
    rw [getElem!_pos qs (j - 1) (by omega), getElem!_pos qs j hj'] at hne
    have h2 := hSorted (j - 1) j (by simp; omega) hj (by omega)
    simp only [List.getElem_map, Array.getElem_toList] at h2 ⊢
    by_cases hi' : i = j - 1
    · subst hi'; omega
    · have h1 := hSorted i (j - 1) hi (by simp; omega) (by omega)
      simp only [List.getElem_map, Array.getElem_toList] at h1
      omega
  refine ⟨qs.toList, hPerm, hStrict, packPlainLoop_keys qs recs hL (fun w hw => ?_) hStrict⟩
  have := hA w (Array.mem_def.2 (hPerm.mem_iff.1 (Array.mem_def.1 hw)))
  exact ⟨this.1, this.2.1⟩

end Vane.Proofs.Core
