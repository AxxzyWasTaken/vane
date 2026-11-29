import Vane.Proofs.Core.SuccessPack
import Vane.Proofs.Core.PeEmit

/-!
# `encodeTaskStream` succeeds on a single task

`Decode` describes the bytes of a successfully encoded single-task stream. This file gives the
conditions under which the encoder succeeds, and the two record counts `emitHwx` checks next.

* `recordWordsCount_bounds`: a task whose records all encode has between `2` words per record
  and `2` words per register write;
* `encodeTaskStream_single_ok`: a 9-word header, encodable records and at most `0x7ff` words
  are enough for `encodeTaskStream` on `singleTaskStream`;
* `pe_stream_ok`: packing, header size and stream encoding of every PE task succeed.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Pe
open Vane.Proofs.HwxRoundTrip

/-! ## Word count of a record list -/

/-- `recordWordsCount` is one header word per record plus one word per register write. -/
theorem recordWordsCount_eq_sum (recs : Array RegRecord) :
    recordWordsCount recs = (recs.toList.map fun r => 1 + (recKeys r).length).sum := by
  have key : ∀ (rs : List RegRecord) (acc : Nat),
      rs.foldl (fun acc r => match r with
        | .sequential _ _ vals => acc + 1 + vals.size
        | .bitmask _ _ vals => acc + 1 + vals.size) acc =
      acc + (rs.map fun r => 1 + (recKeys r).length).sum := by
    intro rs
    induction rs with
    | nil => intro acc; rfl
    | cons r rest ih =>
      intro acc
      rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      cases r <;> simp only [recKeys, List.length_ofFn] <;> omega
  rw [recordWordsCount, ← Array.foldl_toList]
  exact (key _ 0).trans (Nat.zero_add _)

/-- A record that `encodeRegRecord` accepts writes at least one register. -/
theorem recKeys_length_pos (r : RegRecord) (h : ∃ e, encodeRegRecord r = .ok e) :
    1 ≤ (recKeys r).length := by
  obtain ⟨⟨hdr, vals⟩, he⟩ := h
  cases r with
  | sequential base barSlot values =>
    have := (encodeRegRecord_sequential_header base barSlot values hdr vals he).2.1
    simpa [recKeys] using this
  | bitmask base mask values =>
    have := (encodeRegRecord_bitmask_header base mask values hdr vals he).2.1
    simp only [recKeys, List.length_ofFn]
    omega

/-- Records that all encode take at least two words each and at most two words per register
    write. -/
theorem recordWordsCount_bounds (recs : Array RegRecord)
    (hEnc : ∀ r ∈ recs, ∃ e, encodeRegRecord r = .ok e) :
    2 * recs.size ≤ recordWordsCount recs ∧
    recordWordsCount recs ≤ 2 * (recs.toList.flatMap recKeys).length := by
  have key : ∀ rs : List RegRecord, (∀ r ∈ rs, 1 ≤ (recKeys r).length) →
      2 * rs.length ≤ (rs.map fun r => 1 + (recKeys r).length).sum ∧
      (rs.map fun r => 1 + (recKeys r).length).sum ≤ 2 * (rs.flatMap recKeys).length := by
    intro rs
    induction rs with
    | nil => intro _; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    | cons r rest ih =>
      intro h
      have h1 := h r (List.mem_cons_self ..)
      have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, List.sum_cons, List.length_cons, List.flatMap_cons, List.length_append]
      omega
  rw [recordWordsCount_eq_sum, ← Array.length_toList]
  exact key _ fun r hr => recKeys_length_pos r (hEnc r (Array.mem_def.2 hr))

/-! ## The loops of `encodeTaskStream`, forwards -/

theorem encodesTo_of_forall (recs : List RegRecord)
    (h : ∀ r ∈ recs, ∃ e, encodeRegRecord r = .ok e) : ∃ encs, EncodesTo recs encs := by
  induction recs with
  | nil => exact ⟨[], .nil⟩
  | cons r rest ih =>
    obtain ⟨e, he⟩ := h r (List.mem_cons_self ..)
    obtain ⟨es, hes⟩ := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    exact ⟨e :: es, .cons he hes⟩

theorem EncodesTo.length_eq {recs : List RegRecord} {encs : List (UInt32 × Array UInt32)}
    (h : EncodesTo recs encs) : encs.length = recs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The record-encoding loop succeeds on records that encode. -/
theorem encodeRecs_forIn_ok (recs : List RegRecord) (encs : List (UInt32 × Array UInt32))
    (h : EncodesTo recs encs) (acc : Array (UInt32 × Array UInt32)) (n : Nat) :
    forIn (m := Except String) recs (acc, n) (fun r st =>
        encodeRegRecord r >>= fun enc =>
          pure (ForInStep.yield (st.1.push enc, st.2 + 1 + enc.2.size))) =
      .ok (acc ++ encs.toArray, n + encodedWords encs) := by
  induction h generalizing acc n with
  | nil => simp [encodedWords]; rfl
  | @cons r e rs es hr _ ih =>
    rw [List.forIn_cons, hr]
    refine (ih (acc.push e) (n + 1 + e.2.size)).trans ?_
    simp only [encodedWords, List.map_cons, List.sum_cons, Array.push_eq_append, Array.append_assoc,
      List.append_toArray, List.cons_append, List.nil_append]
    congr 2; omega

theorem encodeRecs_range_forIn_ok (recs : Array RegRecord) (encs : List (UInt32 × Array UInt32))
    (h : EncodesTo recs.toList encs) :
    forIn (m := Except String) [:recs.size] ((#[] : Array (UInt32 × Array UInt32)), 0)
      (fun ri st => encodeRegRecord recs[ri]! >>= fun enc =>
          pure (ForInStep.yield (st.1.push enc, st.2 + 1 + enc.2.size))) =
      .ok (encs.toArray, encodedWords encs) := by
  have h' := encodeRecs_forIn_ok recs.toList encs h #[] 0
  rw [← range'_map_getElem! recs, List.forIn_map] at h'
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
  simpa using h'

/-- A loop whose every successful step continues and increments a counter in its state
    increments it once per element. -/
theorem except_forIn_list_count {α β : Type} (f : α → β → Except String (ForInStep β)) (g : β → Nat)
    (hf : ∀ a b s, f a b = .ok s → ∃ b', s = .yield b' ∧ g b' = g b + 1)
    (l : List α) (b r : β) (h : forIn l b f = .ok r) : g r = g b + l.length := by
  have := except_forIn_list_append f (fun b => List.replicate (g b) ()) (fun _ => ())
    (fun a b s hs => by
      obtain ⟨b', hb', hg⟩ := hf a b s hs
      exact ⟨b', hb', by rw [hg, List.replicate_succ']⟩) l b r h
  simpa using congrArg List.length this

/-! ## `encodeTaskStream` on a single task -/

/-- The bytes of a single-task stream up to the end of the 9-word header, with `words` stamped
    into the word-count field of header word 0. -/
def singleTaskHeaderBytes (prologue : UInt32) (header : Array UInt32) (words : Nat) : ByteArray :=
  pushU32LEs (pushU32LE (pushZeros (pushU32LE ByteArray.empty prologue) 12)
    (header[0]! &&& ~~~((0x7ff : UInt32) <<< 16) ||| (words.toUInt32 &&& 0x7ff) <<< 16))
    (header.toList.drop 1)

theorem singleTaskHeaderBytes_size (prologue : UInt32) (header : Array UInt32) (words : Nat)
    (h : 1 ≤ header.size) : (singleTaskHeaderBytes prologue header words).size = 16 + 4 * header.size := by
  rw [singleTaskHeaderBytes, pushU32LEs_size, pushU32LE_size, ba_size_pushZeros, pushU32LE_size,
    List.length_drop, Array.length_toList]
  show 0 + 4 + 12 + 4 + 4 * (header.size - 1) = _
  omega

theorem defaultPrologue_valid (target : Target) :
    target.profile.isValidPrologue target.profile.defaultPrologue = true := by
  cases target <;> rfl

/-- `encodeTaskStream` succeeds on a single task with a 9-word header whose records all encode
    and whose word count fits the 11-bit field. The encoder counts one record per input record,
    the record limit is at least that, and the stream is the 16-byte frame plus the task. -/
theorem encodeTaskStream_single_ok (target : Target) (header : Array UInt32) (recs : Array RegRecord)
    (hHdr : header.size = 9) (h8 : (header[8]! &&& 3) ≠ 3)
    (hEnc : ∀ r ∈ recs, ∃ e, encodeRegRecord r = .ok e)
    (hW : 9 + recordWordsCount recs ≤ 0x7ff) :
    ∃ enc, encodeTaskStream target (singleTaskStream target header recs) = .ok enc ∧
      enc.recordCount = recs.size ∧ recs.size ≤ enc.recordLimit ∧
      enc.bytes.size = 16 + 4 * (9 + recordWordsCount recs) := by
  obtain ⟨encs, hEncs⟩ := encodesTo_of_forall recs.toList fun r hr => hEnc r (Array.mem_def.2 hr)
  have hWords := recordWordsCount_eq recs encs hEncs
  have hLo := (recordWordsCount_bounds recs hEnc).1
  rw [hWords] at hW hLo ⊢
  have hHdrSz := singleTaskHeaderBytes_size target.profile.defaultPrologue header
    (header.size + encodedWords encs) (by omega)
  obtain ⟨cnt', sites', h3⟩ := emitRecs_range_forIn 0 encs.toArray
    (singleTaskHeaderBytes target.profile.defaultPrologue header (header.size + encodedWords encs)) 0 #[]
  have hCnt : cnt' = recs.size := by
    have h3' := h3
    rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at h3'
    have := except_forIn_list_count _ (fun st => st.2.1) (fun ri st s hs => ?_) _ _ _ h3'
    · simpa [hEncs.length_eq] using this
    · rcases he : encs.toArray[ri]! with ⟨hdr, vals⟩
      simp only [he] at hs
      obtain ⟨x, _, hs⟩ := except_bind_ok_elim hs
      cases hs
      exact ⟨_, rfl, rfl⟩
  have hSize : (pushEncoded (singleTaskHeaderBytes target.profile.defaultPrologue header
      (header.size + encodedWords encs)) encs).size = 16 + 4 * (9 + encodedWords encs) := by
    rw [pushEncoded_size, hHdrSz, hHdr]; omega
  refine ⟨{
      bytes := pushEncoded (singleTaskHeaderBytes target.profile.defaultPrologue header
        (header.size + encodedWords encs)) encs
      taskCount := 1
      recordCount := cnt'
      recordLimit := 0 + ((pushEncoded (singleTaskHeaderBytes target.profile.defaultPrologue header
          (header.size + encodedWords encs)) encs).size - (singleTaskHeaderBytes
          target.profile.defaultPrologue header (header.size + encodedWords encs)).size) / 8
      payloadSites := sites' }, ?eq, hCnt, ?_, hSize⟩
  case eq =>
    unfold encodeTaskStream singleTaskStream
    refine hwx_if_neg_ok (by rw [defaultPrologue_valid]; decide) (hwx_if_neg_ok (by simp)
      (hwx_if_neg_ok (by simp) ?_))
    refine except_bind_ok_intro (a := (pushEncoded (singleTaskHeaderBytes
        target.profile.defaultPrologue header (header.size + encodedWords encs)) encs, cnt',
        0 + ((pushEncoded (singleTaskHeaderBytes target.profile.defaultPrologue header
          (header.size + encodedWords encs)) encs).size - (singleTaskHeaderBytes
          target.profile.defaultPrologue header (header.size + encodedWords encs)).size) / 8, sites'))
      (forIn_range_one _ _ _ ?body) ?rest
    case body =>
      refine hwx_if_neg_ok (Nat.lt_irrefl 0) ?_
      refine hwx_if_neg_ok (show ¬(header.size != 9 && header.size != 10) = true by simp [hHdr])
        (hwx_if_neg_ok (show ¬(header.size == 9 && (header[8]! &&& 3 == 3)) = true by simp [h8])
          (hwx_if_neg_ok (show ¬(header.size == 10 && !(header[8]! &&& 3 == 3)) = true by simp [hHdr]) ?_))
      refine except_bind_ok_intro (a := (encs.toArray, encodedWords encs))
        (encodeRecs_range_forIn_ok recs encs hEncs) ?_
      refine hwx_if_neg_ok (show ¬(decide (header.size + encodedWords encs < 9) ||
        decide (header.size + encodedWords encs > 2047)) = true by
          simp only [hHdr, Bool.or_eq_true, decide_eq_true_eq]; omega) ?_
      refine except_bind_ok_intro (pushHeaderTail_forIn header _) ?_
      refine except_bind_ok_intro h3 ?_
      exact hwx_if_neg_ok (by simp) rfl
    case rest =>
      refine hwx_if_neg_ok (Nat.lt_irrefl 0) (hwx_if_neg_ok ?_ (hwx_if_neg_ok ?_ rfl))
      · rw [hSize]; simp [maxTextSize]; omega
      · rw [hSize]; simp
  · show recs.size ≤ 0 + (ByteArray.size _ - ByteArray.size _) / 8
    rw [hSize, hHdrSz, hHdr]; omega

/-! ## The PE task -/

/-- A PE task writes between 1 and 64 registers. -/
theorem peTaskWrites_length (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling) :
    1 ≤ (peTaskWrites target op g t).length ∧ (peTaskWrites target op g t).length ≤ 64 := by
  have hLen := congrArg List.length (peTaskWrites_addrs target op g t)
  rw [List.length_map] at hLen
  have hFix : ∀ two direct, 1 ≤ (peLowAddrs two direct).length ∧
      (peLowAddrs two direct).length + (peHighAddrs two).length + (peBarAddrs two).length ≤ 60 := by decide
  have hOp : (peOpAddrs op).length ≤ 4 := by
    rcases op with _ | _ | ⟨_ | _, _ | _, _ | _⟩ | _ <;> simp [peOpAddrs, peOpBlock]
  have := hFix g.twoSrc (g.l2 target t).direct
  rw [hLen]
  simp only [List.length_append]
  omega

/-- Every PE task packs, its word count fits the header, and its single-task stream encodes,
    with the record counts `emitHwx` requires and the stream size. -/
theorem pe_stream_ok (target : Target) (op : PeOp) (g : PeGeom) (t : PeTiling) (hg : g.BarsOk) :
    ∃ (pr br : Array RegRecord) (enc : EncodedTaskStream),
      packTaskRecordsSplit (pePlain target op g t) (peBar target g t) = .ok (pr, br) ∧
      (∀ r ∈ pr ++ br, ∃ e, encodeRegRecord r = .ok e) ∧
      9 + recordWordsCount (pr ++ br) ≤ 0x7ff ∧
      encodeTaskStream target (singleTaskStream target
        (peTaskHeader target (9 + recordWordsCount (pr ++ br))) (pr ++ br)) = .ok enc ∧
      1 ≤ enc.recordCount ∧ enc.recordCount ≤ enc.recordLimit ∧
      enc.bytes.size = 16 + 4 * (9 + recordWordsCount (pr ++ br)) := by
  obtain ⟨pr, br, hPack, hEnc⟩ := packTaskRecordsSplit_pe_ok target op g t hg
  have hKeys := packTaskRecordsSplit_pe_keys target op g t pr br hPack
  have hB := recordWordsCount_bounds (pr ++ br) hEnc
  obtain ⟨hLen1, hLen⟩ := peTaskWrites_length target op g t
  have hW : 9 + recordWordsCount (pr ++ br) ≤ 0x7ff := by rw [hKeys] at hB; omega
  have hNe : 1 ≤ (pr ++ br).size := by
    rcases Nat.eq_zero_or_pos (pr ++ br).size with h0 | h
    · have hNil : (pr ++ br).toList = [] :=
        List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact h0)
      rw [← hKeys, hNil] at hLen1
      exact absurd hLen1 (by decide)
    · exact h
  obtain ⟨enc, hOk, hCnt, hLim, hSz⟩ := encodeTaskStream_single_ok target
    (peTaskHeader target (9 + recordWordsCount (pr ++ br))) (pr ++ br) rfl
    (show (peHeader8Word &&& 3) ≠ 3 by decide) hEnc hW
  exact ⟨pr, br, enc, hPack, hEnc, hW, hOk, by omega, by omega, hSz⟩

end Vane.Proofs.Core
