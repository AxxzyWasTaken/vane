import Vane.Proofs.Core.Records

/-!
# Single-task decode round trip

`decodeTaskStream` inverts `encodeTaskStream` on a stream with one task and a 9-word header.
The encoder side shows that the emitted bytes are the opening frame, the header with the word
count stamped into word 0, and the records as laid out by the model encoder
`Vane.Proofs.encodeRecordList`. The decoder side runs the task loop of `decodeTaskStream` once
on such bytes and delegates the record area to `Vane.Proofs.decodeTaskRecords_roundTrip`.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Proofs.HwxRoundTrip

/-! ## Control-flow steps in `Except` -/

/-- A guard `if c then throw msg` followed by a continuation succeeds only if `c` fails. -/
theorem jp_throw_ok_elim {α : Type} {c : Prop} [Decidable c] {msg : String}
    {jp : PUnit → Except String α} {b : α}
    (h : (if c then (throw msg : Except String PUnit) >>= jp else jp ()) = .ok b) :
    ¬c ∧ jp () = .ok b := by
  by_cases hc : c
  · rw [ite_eq_left hc] at h; cases h
  · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩

/-- Take the `else` branch of a conditional whose condition is false. -/
theorem ite_neg_elim {α : Type} {c : Prop} [Decidable c] {t e r : α}
    (h : (if c then t else e) = r) (hc : ¬c) : e = r := by
  rw [ite_eq_right hc] at h; exact h

/-- A range loop over one index runs its body once. -/
theorem forIn_range_one_elim {β : Type} {n : Nat} {init r : β}
    {f : Nat → β → Except String (ForInStep β)}
    (h : forIn (m := Except String) [:n] init f = .ok r) (hn : n = 1) :
    ∃ s, f 0 init = .ok s ∧ s.value = r := by
  subst hn
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero, List.range'_one,
    List.forIn_cons, List.forIn_nil] at h
  obtain ⟨s, hs, h⟩ := except_bind_ok_elim h
  refine ⟨s, hs, ?_⟩
  cases s <;> cases h <;> rfl

/-! ## Index lists of an array -/

theorem range'_map_getElem! {α : Type} [Inhabited α] (a : Array α) :
    (List.range' 0 a.size).map (fun i => a[i]!) = a.toList := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp at h1
    simp [h1]

theorem range'_one_map_getElem! {α : Type} [Inhabited α] (a : Array α) :
    (List.range' 1 (a.size - 1)).map (fun i => a[i]!) = a.toList.drop 1 := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp at h1
    have : i + 1 < a.size := by omega
    simp [this, Nat.add_comm]

/-- Replacing word 0 of a non-empty array. -/
theorem toList_set!_zero {α : Type} (a : Array α) (v : α) (h : 0 < a.size) :
    (a.set! 0 v).toList = v :: a.toList.drop 1 := by
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
  cases hl : a.toList with
  | nil => rw [← Array.length_toList, hl] at h; cases h
  | cons x t => rfl

/-! ## Byte layout of encoded records -/

/-- Append encoded records (header word, then payload words) to `bs`. -/
def pushEncoded (bs : ByteArray) (encs : List (UInt32 × Array UInt32)) : ByteArray :=
  encs.foldl (fun bs e => pushU32LEs (pushU32LE bs e.1) e.2.toList) bs

/-- Total number of words of a list of encoded records. -/
def encodedWords (encs : List (UInt32 × Array UInt32)) : Nat :=
  (encs.map fun e => 1 + e.2.size).sum

/-- `encs` are the encodings of `recs`, in order. -/
inductive EncodesTo : List RegRecord → List (UInt32 × Array UInt32) → Prop
  | nil : EncodesTo [] []
  | cons {r : RegRecord} {e : UInt32 × Array UInt32} {rs : List RegRecord}
      {es : List (UInt32 × Array UInt32)} :
      encodeRegRecord r = .ok e → EncodesTo rs es → EncodesTo (r :: rs) (e :: es)

theorem bytePrefix_pushU32LEs (bs : ByteArray) (vals : List UInt32) :
    BytePrefix bs (pushU32LEs bs vals) := by
  induction vals generalizing bs with
  | nil => exact bytePrefix_refl bs
  | cons v rest ih => exact bytePrefix_trans (bytePrefix_pushU32LE bs v) (ih _)

theorem pushEncoded_size (bs : ByteArray) (encs : List (UInt32 × Array UInt32)) :
    (pushEncoded bs encs).size = bs.size + 4 * encodedWords encs := by
  induction encs generalizing bs with
  | nil => rfl
  | cons e rest ih =>
    rw [pushEncoded, List.foldl_cons, ← pushEncoded, ih, pushU32LEs_size, pushU32LE_size]
    simp only [encodedWords, List.map_cons, List.sum_cons, Array.length_toList]
    omega

theorem bytePrefix_pushEncoded (bs : ByteArray) (encs : List (UInt32 × Array UInt32)) :
    BytePrefix bs (pushEncoded bs encs) := by
  induction encs generalizing bs with
  | nil => exact bytePrefix_refl bs
  | cons e rest ih =>
    exact bytePrefix_trans
      (bytePrefix_trans (bytePrefix_pushU32LE bs e.1) (bytePrefix_pushU32LEs _ _)) (ih _)

/-- The payload of an encoded record is the record's value array. -/
theorem encodeRegRecord_words (r : RegRecord) (e : UInt32 × Array UInt32)
    (h : encodeRegRecord r = .ok e) :
    1 + e.2.size = match (generalizing := false) r with
      | .sequential _ _ vals => 1 + vals.size
      | .bitmask _ _ vals => 1 + vals.size := by
  obtain ⟨hdr, vals⟩ := e
  cases r with
  | sequential base barSlot values =>
    have := (encodeRegRecord_sequential_header base barSlot values hdr vals h).1
    subst this; rfl
  | bitmask base mask values =>
    have := (encodeRegRecord_bitmask_header base mask values hdr vals h).1
    subst this; rfl

theorem recordWordsCount_eq (recs : Array RegRecord) (encs : List (UInt32 × Array UInt32))
    (h : EncodesTo recs.toList encs) : recordWordsCount recs = encodedWords encs := by
  have key : ∀ (rs : List RegRecord) (encs : List (UInt32 × Array UInt32)) (acc : Nat),
      EncodesTo rs encs →
      rs.foldl (fun acc r => match r with
        | .sequential _ _ vals => acc + 1 + vals.size
        | .bitmask _ _ vals => acc + 1 + vals.size) acc = acc + encodedWords encs := by
    intro rs encs acc h
    induction h generalizing acc with
    | nil => rfl
    | cons hr _ ih =>
      rw [List.foldl_cons, ih]
      have := encodeRegRecord_words _ _ hr
      simp only [encodedWords, List.map_cons, List.sum_cons]
      split at this <;> omega
  rw [recordWordsCount, ← Array.foldl_toList]
  exact (key _ _ 0 h).trans (Nat.zero_add _)

/-- The model encoder lays the records out as `pushEncoded`. -/
theorem encodeRecordList_of_encodesTo (bs : ByteArray) (recs : List RegRecord)
    (encs : List (UInt32 × Array UInt32)) (h : EncodesTo recs encs) :
    ∃ ws, encodeRecordList bs recs = .ok (pushEncoded bs encs, ws) := by
  induction h generalizing bs with
  | nil => exact ⟨[], rfl⟩
  | @cons r e rs es hr _ ih =>
    obtain ⟨ws, hws⟩ := ih (pushU32LEs (pushU32LE bs e.1) e.2.toList)
    refine ⟨expectedRecordWrites bs.size r ++ ws, ?_⟩
    rw [encodeRecordList, hr]
    exact except_bind_ok_intro rfl (except_bind_ok_intro hws rfl)

/-! ## The loops of `encodeTaskStream` -/

/-- The record-encoding loop collects the encodings and their word total. -/
theorem encodeRecs_forIn (recs : List RegRecord) (acc : Array (UInt32 × Array UInt32)) (n : Nat)
    (res : Array (UInt32 × Array UInt32) × Nat)
    (h : forIn (m := Except String) recs (acc, n) (fun r st =>
        encodeRegRecord r >>= fun enc =>
          pure (ForInStep.yield (st.1.push enc, st.2 + 1 + enc.2.size))) = .ok res) :
    ∃ encs, EncodesTo recs encs ∧ res = (acc ++ encs.toArray, n + encodedWords encs) := by
  induction recs generalizing acc n with
  | nil =>
    cases h
    exact ⟨[], .nil, by simp [encodedWords]⟩
  | cons r rest ih =>
    rw [List.forIn_cons] at h
    obtain ⟨st, hst, h⟩ := except_bind_ok_elim h
    obtain ⟨e, he, hst⟩ := except_bind_ok_elim hst
    cases hst
    obtain ⟨encs, hencs, hres⟩ := ih _ _ h
    refine ⟨e :: encs, .cons he hencs, ?_⟩
    rw [hres]
    simp only [encodedWords, List.map_cons, List.sum_cons, Array.push_eq_append,
      Array.append_assoc, List.append_toArray, List.cons_append, List.nil_append]
    congr 1; omega

theorem encodeRecs_range_forIn (recs : Array RegRecord)
    (res : Array (UInt32 × Array UInt32) × Nat)
    (h : forIn (m := Except String) [:recs.size] ((#[] : Array (UInt32 × Array UInt32)), 0)
      (fun ri st => encodeRegRecord recs[ri]! >>= fun enc =>
          pure (ForInStep.yield (st.1.push enc, st.2 + 1 + enc.2.size))) = .ok res) :
    ∃ encs, EncodesTo recs.toList encs ∧ res = (encs.toArray, encodedWords encs) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at h
  have h' := encodeRecs_forIn recs.toList #[] 0 res
    (by rw [← range'_map_getElem! recs, List.forIn_map]; exact h)
  simpa using h'

/-- The header loop pushes the indexed words in order. -/
theorem pushWords_forIn (a : Array UInt32) (idx : List Nat) (out : ByteArray) :
    forIn (m := Except String) idx out
      (fun i st => pure (ForInStep.yield (pushU32LE st a[i]!))) =
      .ok (pushU32LEs out (idx.map fun i => a[i]!)) := by
  induction idx generalizing out with
  | nil => rfl
  | cons i rest ih => rw [List.forIn_cons]; exact ih _

/-- The payload loop pushes the indexed words in order, whatever it records as sites. -/
theorem pushPayload_list_forIn {σ : Type} (a : Array UInt32) (g : Nat → ByteArray → σ → σ)
    (idx : List Nat) (out : ByteArray) (sites : σ) :
    ∃ sites', forIn (m := Except String) idx (out, sites)
      (fun i st => pure (ForInStep.yield (pushU32LE st.1 a[i]!, g i st.1 st.2))) =
      .ok (pushU32LEs out (idx.map fun i => a[i]!), sites') := by
  induction idx generalizing out sites with
  | nil => exact ⟨sites, rfl⟩
  | cons i rest ih => rw [List.forIn_cons]; exact ih _ _

theorem pushPayload_forIn {σ : Type} (a : Array UInt32) (g : Nat → ByteArray → σ → σ)
    (out : ByteArray) (sites : σ) :
    ∃ sites', forIn (m := Except String) [:a.size] (out, sites)
      (fun i st => pure (ForInStep.yield (pushU32LE st.1 a[i]!, g i st.1 st.2))) =
      .ok (pushU32LEs out a.toList, sites') := by
  obtain ⟨s', hs'⟩ := pushPayload_list_forIn a g (List.range' 0 a.size) out sites
  rw [range'_map_getElem!] at hs'
  exact ⟨s', by rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]; exact hs'⟩

/-- The emit loop lays the encoded records out as `pushEncoded`, whatever the bookkeeping. -/
theorem emitRecs_forIn (ti : Nat) (encs : Array (UInt32 × Array UInt32)) (idx : List Nat)
    (out : ByteArray) (cnt : Nat) (sites : Array (Nat × Nat × Nat × Nat)) :
    ∃ cnt' sites', forIn (m := Except String) idx (out, cnt, sites)
      (fun ri st =>
        match encs[ri]! with
        | (hdr, vals) =>
          forIn (m := Except String) [:vals.size] (pushU32LE st.1 hdr, st.2.2)
            (fun pi st' => pure (ForInStep.yield
              (pushU32LE st'.1 vals[pi]!, st'.2.push (ti, ri, pi, st'.1.size)))) >>= fun s =>
          pure (ForInStep.yield (s.1, st.2.1 + 1, s.2))) =
      .ok (pushEncoded out (idx.map fun i => encs[i]!), cnt', sites') := by
  induction idx generalizing out cnt sites with
  | nil => exact ⟨cnt, sites, rfl⟩
  | cons ri rest ih =>
    rw [List.forIn_cons]
    rcases he : encs[ri]! with ⟨hdr, vals⟩
    obtain ⟨s', hs'⟩ := pushPayload_forIn vals
      (fun pi o (s : Array (Nat × Nat × Nat × Nat)) => s.push (ti, ri, pi, o.size))
      (pushU32LE out hdr) sites
    obtain ⟨cnt', sites', h⟩ := ih (pushU32LEs (pushU32LE out hdr) vals.toList) (cnt + 1) s'
    refine ⟨cnt', sites', ?_⟩
    rw [List.map_cons, he]
    exact except_bind_ok_intro
      (a := ForInStep.yield (pushU32LEs (pushU32LE out hdr) vals.toList, cnt + 1, s'))
      (except_bind_ok_intro hs' rfl) h

theorem emitRecs_range_forIn (ti : Nat) (encs : Array (UInt32 × Array UInt32))
    (out : ByteArray) (cnt : Nat) (sites : Array (Nat × Nat × Nat × Nat)) :
    ∃ cnt' sites', forIn (m := Except String) [:encs.size] (out, cnt, sites)
      (fun ri st =>
        match encs[ri]! with
        | (hdr, vals) =>
          forIn (m := Except String) [:vals.size] (pushU32LE st.1 hdr, st.2.2)
            (fun pi st' => pure (ForInStep.yield
              (pushU32LE st'.1 vals[pi]!, st'.2.push (ti, ri, pi, st'.1.size)))) >>= fun s =>
          pure (ForInStep.yield (s.1, st.2.1 + 1, s.2))) =
      .ok (pushEncoded out encs.toList, cnt', sites') := by
  obtain ⟨cnt', sites', h⟩ := emitRecs_forIn ti encs (List.range' 0 encs.size) out cnt sites
  rw [range'_map_getElem!] at h
  exact ⟨cnt', sites', by rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]; exact h⟩

/-- The header loop pushes words `1 ..` of the header. -/
theorem pushHeaderTail_forIn (a : Array UInt32) (out : ByteArray) :
    forIn (m := Except String) [1:a.size] out
      (fun i st => pure (ForInStep.yield (pushU32LE st a[i]!))) =
      .ok (pushU32LEs out (a.toList.drop 1)) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_sub, pushWords_forIn,
    range'_one_map_getElem!]

/-! ## Encoder side -/

/-- Header word 0 with its word-count field (bits `[26:16]`) set to `n`, as `encodeTaskStream`
    stamps it. -/
def stampWords (w0 : UInt32) (n : Nat) : UInt32 :=
  (w0 &&& ~~~((0x7ff : UInt32) <<< 16)) ||| ((n.toUInt32 &&& 0x7ff) <<< 16)

/-- The bytes of a single-task stream up to the end of the task header: the 16-byte opening
    frame followed by the header words. -/
def singleTaskPrefix (prologue : UInt32) (header : Array UInt32) : ByteArray :=
  pushU32LEs (pushZeros (pushU32LE ByteArray.empty prologue) 12) header.toList

theorem singleTaskPrefix_size (prologue : UInt32) (header : Array UInt32) :
    (singleTaskPrefix prologue header).size = 16 + 4 * header.size := by
  rw [singleTaskPrefix, pushU32LEs_size, ba_size_pushZeros, pushU32LE_size, Array.length_toList]
  rfl

/-- The bytes `encodeTaskStream` emits for a single task with a 9-word header: the prefix with
    the stamped header, then the encoded records. -/
theorem encodeTaskStream_single_layout
    (target : Target) (prologue : UInt32) (header : Array UInt32) (records : Array RegRecord)
    (enc : EncodedTaskStream) (hHdr : header.size = 9)
    (hEnc : encodeTaskStream target
      { prologue := prologue, tasks := #[{ header := header, records := records }],
        trailingZeroBlocks := 0 } = .ok enc) :
    ∃ encs, EncodesTo records.toList encs ∧ (header[8]! &&& 3) ≠ 3 ∧
      9 + encodedWords encs ≤ 0x7ff ∧
      enc.bytes = pushEncoded (singleTaskPrefix prologue
        (header.set! 0 (stampWords header[0]! (9 + encodedWords encs)))) encs := by
  unfold encodeTaskStream at hEnc
  obtain ⟨_, hEnc⟩ := jp_throw_ok_elim hEnc
  obtain ⟨_, hEnc⟩ := jp_throw_ok_elim hEnc
  obtain ⟨_, hEnc⟩ := jp_throw_ok_elim hEnc
  obtain ⟨r, hLoop, hEnc⟩ := except_bind_ok_elim hEnc
  obtain ⟨s, hBody, hr⟩ := forIn_range_one_elim hLoop rfl
  replace hBody := ite_neg_elim hBody (Nat.lt_irrefl 0)
  obtain ⟨_, hBody⟩ := jp_throw_ok_elim hBody
  obtain ⟨hW8, hBody⟩ := jp_throw_ok_elim hBody
  obtain ⟨_, hBody⟩ := jp_throw_ok_elim hBody
  obtain ⟨s1, hRecs, hBody⟩ := except_bind_ok_elim hBody
  obtain ⟨hWords, hBody⟩ := jp_throw_ok_elim hBody
  obtain ⟨s2, hHdrLoop, hBody⟩ := except_bind_ok_elim hBody
  obtain ⟨s3, hEmit, hBody⟩ := except_bind_ok_elim hBody
  replace hBody := ite_neg_elim hBody (by simp)
  replace hEnc := ite_neg_elim hEnc (Nat.lt_irrefl 0)
  obtain ⟨_, hEnc⟩ := jp_throw_ok_elim hEnc
  obtain ⟨_, hEnc⟩ := jp_throw_ok_elim hEnc
  obtain ⟨encs, hEncs, hs1⟩ := encodeRecs_range_forIn records s1 hRecs
  subst hs1
  have hW8' : ¬(header.size == 9 && (header[8]! &&& 3) == 3) = true := hW8
  have hWords' : ¬(decide (header.size + encodedWords encs < 9) ||
      decide (header.size + encodedWords encs > 2047)) = true := hWords
  simp only [hHdr, beq_self_eq_true, Bool.true_and, beq_iff_eq] at hW8'
  simp only [hHdr, Bool.or_eq_true, decide_eq_true_eq, not_or] at hWords'
  have hs2 := (pushHeaderTail_forIn header _).symm.trans hHdrLoop
  obtain ⟨cnt', sites', h3⟩ := emitRecs_range_forIn 0 encs.toArray s2 0 #[]
  have hs3 := h3.symm.trans hEmit
  cases hs2; cases hs3; cases hBody; cases hEnc
  refine ⟨encs, hEncs, hW8', by omega, ?_⟩
  subst hr
  rw [show 9 + encodedWords encs = header.size + encodedWords encs by rw [hHdr],
    singleTaskPrefix, toList_set!_zero _ _ (by omega)]
  rfl

/-! ## Decoder side -/

theorem ite_pos_intro {α : Type} {c : Prop} [Decidable c] {t e r : α}
    (hc : c) (h : t = r) : (if c then t else e) = r := by
  rw [ite_eq_left hc]; exact h

theorem ite_neg_intro {α : Type} {c : Prop} [Decidable c] {t e r : α}
    (hc : ¬c) (h : e = r) : (if c then t else e) = r := by
  rw [ite_eq_right hc]; exact h

/-- A `while` loop whose body continues once and then stops. -/
theorem loop_forIn_two_steps {β : Type} (f : Unit → β → Except String (ForInStep β))
    (b0 b1 : β) (h0 : f () b0 = .ok (.yield b1)) (h1 : f () b1 = .ok (.done b1)) :
    forIn (m := Except String) Lean.Loop.mk b0 f = .ok b1 := by
  rw [loop_forIn_eq, Lean.Loop.forIn_eq_of_monadTail, h0]
  show Lean.Loop.forIn Lean.Loop.mk b1 f = .ok b1
  rw [Lean.Loop.forIn_eq_of_monadTail, h1]
  rfl

/-- A loop reading consecutive words collects them in order. -/
theorem readWords_list_forIn (bs : ByteArray) (c : Nat) (a : Array UInt32) (len start : Nat)
    (acc : Array UInt32)
    (h : ∀ i, i < start + len → readU32LE bs (c + 4 * i) = .ok a[i]!) :
    forIn (m := Except String) (List.range' start len) acc
      (fun hi st => readU32LE bs (c + 4 * hi) >>= fun w => pure (ForInStep.yield (st.push w))) =
      .ok (acc ++ ((List.range' start len).map fun i => a[i]!).toArray) := by
  induction len generalizing start acc with
  | zero => simp; rfl
  | succ l ih =>
    rw [List.range'_succ, List.forIn_cons, h start (by omega)]
    refine (ih (start + 1) (acc.push a[start]!) (fun i hi => h i (by omega))).trans ?_
    simp

theorem readWords_forIn (bs : ByteArray) (c : Nat) (a : Array UInt32)
    (h : ∀ i, i < a.size → readU32LE bs (c + 4 * i) = .ok a[i]!) :
    forIn (m := Except String) [:a.size] (#[] : Array UInt32)
      (fun hi st => readU32LE bs (c + 4 * hi) >>= fun w => pure (ForInStep.yield (st.push w))) =
      .ok a := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero,
    readWords_list_forIn bs c a a.size 0 #[] (by simpa using h), range'_map_getElem!]
  simp

/-- `decodeTaskStream` on validated bytes consisting of a 16-byte frame `pre`, a 9-word header
    whose word 0 carries the task's word count, and records laid out by the model encoder. -/
theorem decodeTaskStream_single_layout (target : Target) (bs pre : ByteArray)
    (info : TaskStreamInfo) (hdr : Array UInt32) (recs : List RegRecord)
    (ws : List DecodedWrite)
    (hVal : validateTaskStream target bs = .ok info)
    (hPre : pre.size = 16) (hHdr : hdr.size = 9) (hW8 : (hdr[8]! &&& 3) ≠ 3)
    (hWords : 9 ≤ ((hdr[0]! >>> 16) &&& 0x7ff).toNat)
    (hSize : bs.size = 16 + 4 * ((hdr[0]! >>> 16) &&& 0x7ff).toNat)
    (hPrefix : BytePrefix (pushU32LEs pre hdr.toList) bs)
    (hRecs : encodeRecordList (pushU32LEs pre hdr.toList) recs = .ok (bs, ws)) :
    decodeTaskStream target bs =
      .ok #[{ taskIndex := 0, startOffset := 16, header := hdr, writes := ws.toArray }] := by
  have hRead : ∀ i, i < hdr.size → readU32LE bs (16 + 4 * i) = .ok hdr[i]! := by
    intro i hi
    have h := bytePrefix_readU32LE hPrefix
      (readU32LE_pushU32LEs_at pre hdr.toList i (by simpa using hi))
    simpa [hPre, hi] using h
  have h9 : (if ((hdr[8]! &&& 3) == 3) = true then 10 else 9) = 9 :=
    ite_eq_right (by simpa using hW8)
  have hLoop := readWords_forIn bs 16 hdr hRead
  have hDec := decodeTaskRecords_roundTrip _ ByteArray.empty recs bs ws #[] hRecs
  rw [ByteArray.append_empty, pushU32LEs_size, hPre, Array.length_toList, hHdr, hSize,
    Array.empty_append] at hDec
  rw [hHdr] at hLoop
  unfold decodeTaskStream
  refine except_bind_ok_intro hVal (except_bind_ok_intro (loop_forIn_two_steps _ _
    (16 + 4 * ((hdr[0]! >>> 16) &&& 0x7ff).toNat,
      #[{ taskIndex := 0, startOffset := 16, header := hdr, writes := ws.toArray }], 1)
    ?_ ?_) rfl)
  · refine ite_pos_intro (show 16 < bs.size by omega) ?_
    refine except_bind_ok_intro (hRead 0 (by omega)) ?_
    refine ite_neg_intro
      (show ¬(((hdr[0]! >>> 16) &&& 0x7ff).toNat == 0) = true by rw [beq_iff_eq]; omega) ?_
    refine except_bind_ok_intro (hRead 8 (by omega)) ?_
    rw [h9]
    refine except_bind_ok_intro (a := hdr) hLoop ?_
    refine except_bind_ok_intro (a := ws.toArray) hDec ?_
    exact ite_neg_intro (Nat.not_lt.mpr (Nat.le_of_eq hSize)) rfl
  · exact ite_neg_intro (Nat.not_lt.mpr (Nat.le_of_eq hSize)) rfl

/-! ## Round trip -/

/-- The stamped header keeps its size and word 8, and its word 0 decodes to the word count. -/
theorem stamped_header_facts (header : Array UInt32) (n : Nat) (hHdr : header.size = 9)
    (hn : n ≤ 0x7ff) :
    (header.set! 0 (stampWords header[0]! n)).size = 9 ∧
    (header.set! 0 (stampWords header[0]! n))[8]! = header[8]! ∧
    (((header.set! 0 (stampWords header[0]! n))[0]! >>> 16) &&& 0x7ff).toNat = n := by
  have h0 : (header.set! 0 (stampWords header[0]! n))[0]! = stampWords header[0]! n := by
    simp [hHdr]
  refine ⟨by simp [hHdr], by simp [hHdr], ?_⟩
  rw [h0]
  exact ts_header0_words_decode header[0]! n hn

/-- **Single-task round trip.** If `encodeTaskStream` accepts a stream with one task (9-word
    header, no leading or trailing zero blocks), then `decodeTaskStream` on the encoded bytes
    returns exactly one task: index 0 at offset 16, the same header except that word 0 carries
    the task's word count, and the writes the model encoder `encodeRecordList` assigns to the
    task's records (hence their addresses, values and BAR slots are `recKeys` of the records). -/
theorem decodeTaskStream_encodeTaskStream_single
    (target : Target) (prologue : UInt32) (header : Array UInt32) (records : Array RegRecord)
    (enc : EncodedTaskStream) (hHdr : header.size = 9)
    (hEnc : encodeTaskStream target
      { prologue := prologue, tasks := #[{ header := header, records := records }],
        trailingZeroBlocks := 0 } = .ok enc) :
    ∃ (ws : List DecodedWrite) (nWords : Nat),
      nWords = 9 + recordWordsCount records ∧ nWords ≤ 0x7ff ∧
      enc.bytes.size = 16 + 4 * nWords ∧
      encodeRecordList (singleTaskPrefix prologue (header.set! 0 (stampWords header[0]! nWords)))
        records.toList = .ok (enc.bytes, ws) ∧
      decodeTaskStream target enc.bytes =
        .ok #[{ taskIndex := 0, startOffset := 16,
                header := header.set! 0 (stampWords header[0]! nWords), writes := ws.toArray }] ∧
      ws.map writeKey = records.toList.flatMap recKeys := by
  obtain ⟨encs, hEncs, hW8, hLe, hBytes⟩ :=
    encodeTaskStream_single_layout target prologue header records enc hHdr hEnc
  obtain ⟨info, hVal, _⟩ := encodeTaskStream_validateTaskStream_roundTrip target _ enc hEnc
  obtain ⟨hSz, h8, hW0⟩ := stamped_header_facts header (9 + encodedWords encs) hHdr hLe
  obtain ⟨ws, hModel⟩ := encodeRecordList_of_encodesTo (singleTaskPrefix prologue
    (header.set! 0 (stampWords header[0]! (9 + encodedWords encs)))) records.toList encs hEncs
  have hSize : enc.bytes.size = 16 + 4 * (9 + encodedWords encs) := by
    rw [hBytes, pushEncoded_size, singleTaskPrefix_size, hSz]; omega
  rw [← hBytes] at hModel
  refine ⟨ws, 9 + encodedWords encs, by rw [recordWordsCount_eq records encs hEncs], hLe, hSize,
    hModel, ?_, encodeRecordList_keys _ _ _ _ hModel⟩
  refine decodeTaskStream_single_layout target enc.bytes _ info _ records.toList ws hVal
    (by rw [ba_size_pushZeros, pushU32LE_size]; rfl) hSz (by rw [h8]; exact hW8)
    (by rw [hW0]; omega) (by rw [hW0]; exact hSize) ?_ hModel
  rw [hBytes]
  exact bytePrefix_pushEncoded _ encs

end Vane.Proofs.Core
