import Vane.Proofs.Core.Decode

/-!
# The BAR slots `validateTaskStream` collects

`validateHwx` stores the result of the TCB `validateTaskStream` in `info.taskStream`; its
`barSlots` field lists the distinct BAR slots of the BAR-tagged sequential records, in order of
first appearance. The existing round trip leaves that field unspecified. This module pins it
down for a single-task stream: `validateTaskStream_single_barSlots` gives it as a fold of
`recSlotStep` over the task's records.

`inner_step` is the record loop of `validateTaskStream` unfolded by one record, as an equation;
`inner_slots` iterates it over a record list laid out in the bytes (`RecListAt`).
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Proofs.HwxRoundTrip

/-- The BAR slot list after a record with encoded header `hdr`: a BAR-tagged sequential record
    appends its slot unless it is already listed. -/
def hdrSlotStep (B : Array UInt8) (hdr : UInt32) : Array UInt8 :=
  if ((hdr >>> 31) &&& 1) == 1 then B
  else if ((hdr >>> 29) &&& 1) == 1 then
    if B.contains ((hdr >>> 23) &&& 0x3f).toUInt8 then B else B.push ((hdr >>> 23) &&& 0x3f).toUInt8
  else B

theorem pushSites_forIn (basePos len start : Nat) (acc : Array Nat) :
    forIn (m := Except String) (List.range' start len) acc
      (fun i ps => Except.ok (ForInStep.yield (ps.push (basePos + 4 * i)))) =
    .ok (acc ++ ((List.range' start len).map (fun i => basePos + 4 * i)).toArray) := by
  induction len generalizing start acc with
  | zero => simp [pure, Except.pure]
  | succ l ih =>
    simp only [List.range', List.forIn_cons, List.map_cons, bind, Except.bind]
    rw [ih (start + 1) (acc.push (basePos + 4 * start))]
    congr 1; apply Array.toList_inj.mp
    simp

theorem inner_step (bs : ByteArray) (cursor taskEnd : Nat) (hdr : UInt32) (vals : Array UInt32) (pos rc : Nat)
    (B0 : Array UInt8) (ps : Array Nat) (hVal : EncodedRecValid hdr vals) (hRd : readU32LE bs pos = .ok hdr)
    (hLe : pos + 4 + 4 * vals.size ≤ taskEnd) :
    validateTaskStreamInnerLoop bs cursor taskEnd rc B0 ps pos =
      validateTaskStreamInnerLoop bs cursor taskEnd (rc + 1) (hdrSlotStep B0 hdr)
        (ps ++ ((List.range' 0 vals.size).map (fun i => pos + 4 + 4 * i)).toArray) (pos + 4 + 4 * vals.size) := by
  unfold validateTaskStreamInnerLoop
  dsimp only
  rw [loop_forIn_eq, Lean.Loop.forIn_eq_of_monadTail]
  simp only [show pos < taskEnd by omega, show ¬ (pos + 4 > taskEnd) by omega,
    ↓reduceIte, hRd, bind, except_bind_ok_val, Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
  unfold EncodedRecValid at hVal
  unfold hdrSlotStep
  cases hBm : ((hdr >>> 31) &&& 1) == 1
  · simp only [hBm, Bool.false_eq_true, ↓reduceIte] at hVal ⊢
    obtain ⟨hSeqOk, hSzEq⟩ := hVal
    rw [except_forIn_range_unit_ok 0 ((((hdr >>> 15) &&& 0x3f).toNat) + 1) _ (fun i _ hi => by
      simp only [hSeqOk i (by omega), Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure])]
    cases hBar : ((hdr >>> 29) &&& 1) == 1 <;> cases hCont : B0.contains ((hdr >>> 23) &&& 0x3f).toUInt8 <;>
    · simp only [Bool.false_eq_true, ↓reduceIte, ← hSzEq, show ¬ (pos + 4 + 4 * vals.size > taskEnd) by omega,
        pure, Except.pure, except_bind_ok_val, pushSites_forIn, Bool.not_true, Bool.not_false]
      rfl
  · simp only [hBm, ↓reduceIte] at hVal ⊢
    obtain ⟨hBaseOk, hMaskOk, hSzEq⟩ := hVal
    simp only [hBaseOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [except_forIn_range_unit_ok 0 16 _ (fun i _ hi => by
      by_cases hb : (((((hdr >>> 15) &&& 0xffff).toUInt16).toNat >>> i) &&& 1) == 1
      · simp only [hb, hMaskOk i (by omega) hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
      · simp only [hb, Bool.false_eq_true, ↓reduceIte, pure, Except.pure])]
    simp only [← hSzEq, show ¬ (pos + 4 + 4 * vals.size > taskEnd) by omega, ↓reduceIte,
      pure, Except.pure, except_bind_ok_val, pushSites_forIn]
    rfl

/-- The record loop over records laid out at `pos`: it counts them, collects their BAR slots
    and payload sites, and stops at the task end. -/
theorem inner_slots (bs : ByteArray) (cursor taskEnd : Nat) (recs : List (UInt32 × Array UInt32)) :
    ∀ (pos : Nat) (sites : List Nat) (rc : Nat) (B0 : Array UInt8) (ps : Array Nat),
      RecListAt bs pos recs taskEnd sites →
      validateTaskStreamInnerLoop bs cursor taskEnd rc B0 ps pos =
        .ok (rc + recs.length, recs.foldl (fun B e => hdrSlotStep B e.1) B0, ps ++ sites.toArray, taskEnd) := by
  induction recs with
  | nil =>
    rintro pos sites rc B0 ps ⟨rfl, rfl⟩
    unfold validateTaskStreamInnerLoop
    dsimp only
    rw [loop_forIn_eq, Lean.Loop.forIn_eq_of_monadTail]
    simp [bind, Except.bind, pure, Except.pure]
  | cons r tl ih =>
    rcases r with ⟨hdr, vals⟩
    rintro pos sites rc B0 ps ⟨hVal, _, hRd, tlSites, hTl, rfl⟩
    rw [inner_step bs cursor taskEnd hdr vals pos rc B0 ps hVal hRd (recListAt_bounds_and_sorted hTl).1,
      ih _ tlSites _ _ _ hTl]
    congr 1
    simp only [List.length_cons, List.foldl_cons, Prod.mk.injEq]
    refine ⟨by omega, trivial, ?_, trivial⟩
    apply Array.toList_inj.mp
    simp

/-- Encoded records appended to a buffer are laid out there as `RecListAt` describes. -/
theorem recListAt_pushEncoded (encs : List (UInt32 × Array UInt32)) (hV : ∀ e ∈ encs, EncodedRecValid e.1 e.2) :
    ∀ pre : ByteArray, ∃ sites,
      RecListAt (pushEncoded pre encs) pre.size encs (pre.size + 4 * encodedWords encs) sites := by
  induction encs with
  | nil => exact fun pre => ⟨[], by simp [encodedWords], rfl⟩
  | cons e rest ih =>
    rcases e with ⟨hdr, vals⟩
    intro pre
    obtain ⟨sites, hS⟩ := ih (fun e he => hV e (List.mem_cons_of_mem _ he))
      (pushU32LEs (pushU32LE pre hdr) vals.toList)
    have hSz : (pushU32LEs (pushU32LE pre hdr) vals.toList).size = pre.size + 4 + 4 * vals.size := by
      rw [pushU32LEs_size, pushU32LE_size, Array.length_toList]
    have hEq : pushEncoded pre ((hdr, vals) :: rest) =
        pushEncoded (pushU32LEs (pushU32LE pre hdr) vals.toList) rest := rfl
    have hPre : BytePrefix (pushU32LE pre hdr) (pushEncoded pre ((hdr, vals) :: rest)) :=
      hEq ▸ bytePrefix_trans (bytePrefix_pushU32LEs _ _) (bytePrefix_pushEncoded _ rest)
    rw [hSz] at hS
    have hv : EncodedRecValid hdr vals := hV (hdr, vals) (List.mem_cons_self ..)
    have hFit : pre.size + 4 + 4 * vals.size ≤ (pushEncoded pre ((hdr, vals) :: rest)).size := by
      rw [hEq, pushEncoded_size, hSz]; omega
    have hRd : readU32LE (pushEncoded pre ((hdr, vals) :: rest)) pre.size = .ok hdr :=
      bytePrefix_readU32LE hPre (readU32LE_pushU32LE pre hdr)
    have hEnd : pre.size + 4 * encodedWords ((hdr, vals) :: rest) =
        pre.size + 4 + 4 * vals.size + 4 * encodedWords rest := by
      simp only [encodedWords, List.map_cons, List.sum_cons]; omega
    have hTl : RecListAt (pushEncoded pre ((hdr, vals) :: rest)) (pre.size + 4 + 4 * vals.size) rest
        (pre.size + 4 * encodedWords ((hdr, vals) :: rest)) sites := by
      rw [hEnd]; exact hS
    exact ⟨(List.range' 0 vals.size).map (fun i => pre.size + 4 + 4 * i) ++ sites, hv, hFit, hRd, sites, hTl, rfl⟩

/-! ## A single-task stream -/

/-- The task loop of `validateTaskStream` on a stream holding exactly one task: 16-byte frame,
    9-word header whose word 0 carries the word count, then the encoded records. -/
theorem outer_single (bs pre : ByteArray) (hdr : Array UInt32) (encs : List (UInt32 × Array UInt32))
    (hPre : pre.size = 16) (hHdr : hdr.size = 9) (hW8 : (hdr[8]! &&& 3) ≠ 3)
    (hWords : ((hdr[0]! >>> 16) &&& 0x7ff).toNat = 9 + encodedWords encs)
    (hBytes : bs = pushEncoded (pushU32LEs pre hdr.toList) encs)
    (hV : ∀ e ∈ encs, EncodedRecValid e.1 e.2) :
    ∃ r, validateTaskStreamOuterLoop bs 16 0 0 0 0 #[] #[] = .ok r ∧
      r.2.2.2.2.2.1 = encs.foldl (fun B e => hdrSlotStep B e.1) #[] := by
  have hPSz : (pushU32LEs pre hdr.toList).size = 52 := by rw [pushU32LEs_size, hPre, Array.length_toList, hHdr]
  have hSize : bs.size = 16 + 4 * (9 + encodedWords encs) := by rw [hBytes, pushEncoded_size, hPSz]; omega
  obtain ⟨sites, hRecs⟩ := recListAt_pushEncoded encs hV (pushU32LEs pre hdr.toList)
  rw [← hBytes, hPSz, show 52 + 4 * encodedWords encs = bs.size by omega] at hRecs
  have hRead : ∀ i, i < hdr.size → readU32LE bs (16 + 4 * i) = .ok hdr[i]! := by
    intro i hi
    have h := bytePrefix_readU32LE (hBytes ▸ bytePrefix_pushEncoded _ encs)
      (readU32LE_pushU32LEs_at pre hdr.toList i (by simpa using hi))
    simpa [hPre, hi] using h
  have hR0 : readU32LE bs 16 = .ok hdr[0]! := hRead 0 (by omega)
  have hR8 : readU32LE bs (16 + 32) = .ok hdr[8]! := hRead 8 (by omega)
  have hInner := inner_slots bs 16 bs.size encs (16 + 4 * 9) sites 0 #[] #[] hRecs
  unfold validateTaskStreamInnerLoop at hInner
  dsimp only at hInner
  simp only [bind, pure, Except.pure, except_bind_ok_val, except_bind_eta4] at hInner
  unfold validateTaskStreamOuterLoop
  dsimp only
  rw [loop_forIn_eq, Lean.Loop.forIn_eq_of_monadTail]
  have hAl16 : taskFrameAlignBytes = 16 := rfl
  simp only [show 16 < bs.size by omega, show ¬ (16 + taskFrameAlignBytes > bs.size) by rw [hAl16]; omega,
    ↓reduceIte, hR0, hWords, show ((9 + encodedWords encs) == 0) = false by simp,
    show ¬ (9 + encodedWords encs < 9) by omega, ← hSize, show ¬ (bs.size > bs.size) by omega,
    hR8, show (hdr[8]! &&& 3 == 3) = false by simpa using hW8, Bool.false_eq_true,
    bind, pure, Except.pure, except_bind_ok_val]
  rw [hInner]
  simp only [except_bind_ok_val, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  rw [Lean.Loop.forIn_eq_of_monadTail]
  simp only [Nat.lt_irrefl, ↓reduceIte, bind, pure, Except.pure, except_bind_ok_val]
  exact ⟨_, rfl, rfl⟩

/-- `validateTaskStream`'s `barSlots` on a single-task byte layout, by encoded record headers. -/
theorem validateTaskStream_layout_barSlots (target : Target) (bs pre : ByteArray) (info : TaskStreamInfo)
    (hdr : Array UInt32) (encs : List (UInt32 × Array UInt32))
    (hVal : validateTaskStream target bs = .ok info)
    (hPre : pre.size = 16) (hHdr : hdr.size = 9) (hW8 : (hdr[8]! &&& 3) ≠ 3)
    (hWords : ((hdr[0]! >>> 16) &&& 0x7ff).toNat = 9 + encodedWords encs)
    (hBytes : bs = pushEncoded (pushU32LEs pre hdr.toList) encs)
    (hV : ∀ e ∈ encs, EncodedRecValid e.1 e.2) :
    info.barSlots = encs.foldl (fun B e => hdrSlotStep B e.1) #[] := by
  obtain ⟨r, hOuter, hr⟩ := outer_single bs pre hdr encs hPre hHdr hW8 hWords hBytes hV
  unfold validateTaskStreamOuterLoop at hOuter
  dsimp only at hOuter
  obtain ⟨r', hLoop', hPure⟩ := except_bind_ok_elim hOuter
  unfold validateTaskStream at hVal
  obtain ⟨_, hVal⟩ := except_if_throw_ok_elim hVal
  obtain ⟨_, hVal⟩ := except_if_throw_ok_elim hVal
  obtain ⟨_, _, hVal⟩ := except_bind_ok_elim hVal
  obtain ⟨_, hVal⟩ := except_if_throw_ok_elim hVal
  obtain ⟨_, _, hVal⟩ := except_bind_ok_elim hVal
  obtain ⟨r0, hLoop, hVal⟩ := except_bind_ok_elim hVal
  obtain rfl : r0 = r' := Except.ok.inj (hLoop.symm.trans hLoop')
  have hr0 : r0.2.2.2.2.2.1 = encs.foldl (fun B e => hdrSlotStep B e.1) #[] := by
    rw [← hr, ← Except.ok.inj hPure]
  obtain ⟨_, hVal⟩ := except_if_throw_ok_elim hVal
  obtain ⟨_, hVal⟩ := except_if_throw_ok_elim hVal
  cases hVal
  exact hr0

/-! ## In terms of the records -/

/-- The BAR slot list after record `r`: a BAR-tagged sequential record appends its slot unless
    it is already listed; plain and bitmask records leave the list unchanged. -/
def recSlotStep (B : Array UInt8) : RegRecord → Array UInt8
  | .sequential _ (some s) _ => if B.contains s then B else B.push s
  | _ => B

/-- The slot step read off an encoded header is the slot step of the record. -/
theorem hdrSlotStep_of_encode (r : RegRecord) (e : UInt32 × Array UInt32) (h : encodeRegRecord r = .ok e)
    (B : Array UInt8) : hdrSlotStep B e.1 = recSlotStep B r := by
  obtain ⟨hdr, vals⟩ := e
  cases r with
  | sequential base barSlot values =>
    obtain ⟨_, _, _, hBm, _, _, hSlot⟩ := Vane.Proofs.encodeRegRecord_sequential_header base barSlot values hdr vals h
    unfold hdrSlotStep
    simp only [hBm]
    cases hBar : ((hdr >>> 29) &&& 1) == 1 <;> simp only [hBar] at hSlot <;> subst hSlot <;>
      simp [recSlotStep]
  | bitmask base mask values =>
    obtain ⟨_, _, hBm, _, _⟩ := Vane.Proofs.encodeRegRecord_bitmask_header base mask values hdr vals h
    unfold hdrSlotStep
    simp [hBm, recSlotStep]

theorem encodesTo_slots {recs : List RegRecord} {encs : List (UInt32 × Array UInt32)} (h : EncodesTo recs encs) :
    (∀ e ∈ encs, EncodedRecValid e.1 e.2) ∧
    ∀ B, encs.foldl (fun B e => hdrSlotStep B e.1) B = recs.foldl recSlotStep B := by
  induction h with
  | nil => exact ⟨fun _ he => (by cases he), fun _ => rfl⟩
  | cons hr _ ih =>
    refine ⟨fun e he => ?_, fun B => ?_⟩
    · rcases List.mem_cons.1 he with rfl | he
      · exact encodeRegRecord_valid _ _ _ hr
      · exact ih.1 e he
    · rw [List.foldl_cons, List.foldl_cons, hdrSlotStep_of_encode _ _ hr, ih.2]

/-- **BAR slots of a single-task stream.** On the bytes `encodeTaskStream` emits for one task
    (9-word header, no zero blocks), the TCB `validateTaskStream` reports as `barSlots` the BAR
    slots of the task's BAR-tagged sequential records, without repetition, in order of first
    appearance. -/
theorem validateTaskStream_single_barSlots (target : Target) (prologue : UInt32) (header : Array UInt32)
    (records : Array RegRecord) (enc : EncodedTaskStream) (ts : TaskStreamInfo) (hHdr : header.size = 9)
    (hEnc : encodeTaskStream target
      { prologue := prologue, tasks := #[{ header := header, records := records }],
        trailingZeroBlocks := 0 } = .ok enc)
    (hVal : validateTaskStream target enc.bytes = .ok ts) :
    ts.barSlots = records.toList.foldl recSlotStep #[] := by
  obtain ⟨encs, hEncs, hW8, hLe, hBytes⟩ :=
    encodeTaskStream_single_layout target prologue header records enc hHdr hEnc
  obtain ⟨hSz, h8, hW0⟩ := stamped_header_facts header (9 + encodedWords encs) hHdr hLe
  obtain ⟨hValid, hFold⟩ := encodesTo_slots hEncs
  rw [← hFold]
  exact validateTaskStream_layout_barSlots target enc.bytes (pushZeros (pushU32LE ByteArray.empty prologue) 12) ts
    _ encs hVal (by rw [ba_size_pushZeros, pushU32LE_size]; rfl) hSz (by rw [h8]; exact hW8) hW0 hBytes hValid

end Vane.Proofs.Core
