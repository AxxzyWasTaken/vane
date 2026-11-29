import Vane.Proofs

/-!
# Register writes of a record list

`writeKey` is the part of a decoded register write that the machine model and the verifier's PE
path read: byte address, value and BAR slot. `recKeys` gives the keys a `RegRecord` decodes to,
independently of where the record sits in the stream, so packer facts (which records are
produced) and decoder facts (what the bytes decode to) meet at one list of keys.

A `DecodedWrite` also carries `payloadOffset` and `recordLen`; those depend on how the packer
groups writes into records and are described by `Vane.Proofs.expectedRecordWrites`.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Proofs.HwxRoundTrip

/-- Byte address, value and BAR slot of a register write. -/
abbrev WriteKey := Nat × UInt32 × Option UInt8

/-- The address, value and BAR slot of a decoded write. -/
def writeKey (w : DecodedWrite) : WriteKey := (w.byteAddr, w.value, w.barSlot)

/-- The keys one register record decodes to, in payload order. -/
def recKeys : RegRecord → List WriteKey
  | .sequential base barSlot values =>
    List.ofFn (n := values.size) fun j => ((base.toNat + j.val) * 4, values[j.val], barSlot)
  | .bitmask base mask values =>
    List.ofFn (n := values.size) fun j =>
      ((decodeBitmaskAddrs base.toNat mask.toNat).getD j.val 0, values[j.val], none)

theorem expectedRecordWrites_keys (off : Nat) (r : RegRecord) :
    (expectedRecordWrites off r).map writeKey = recKeys r := by
  cases r <;> simp [expectedRecordWrites, recKeys, writeKey, List.map_ofFn, Function.comp_def]

/-- Keys of the writes the model encoder `encodeRecordList` reports. -/
theorem encodeRecordList_keys (bs : ByteArray) (recs : List RegRecord) (outBs : ByteArray)
    (ws : List DecodedWrite) (h : encodeRecordList bs recs = .ok (outBs, ws)) :
    ws.map writeKey = recs.flatMap recKeys := by
  induction recs generalizing bs outBs ws with
  | nil =>
    simp only [encodeRecordList, Except.ok.injEq, Prod.mk.injEq] at h
    simp [← h.2]
  | cons r rest ih =>
    unfold encodeRecordList at h
    obtain ⟨⟨hdr, vals⟩, _, h⟩ := except_bind_ok_elim h
    obtain ⟨⟨outBs', restWs⟩, hrest, h⟩ := except_bind_ok_elim h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.2, List.map_append, expectedRecordWrites_keys, ih _ _ _ hrest, List.flatMap_cons]

/-- `find?` by a predicate on keys commutes with taking keys. -/
theorem find?_writeKey (ws : Array DecodedWrite) (p : WriteKey → Bool) :
    (ws.find? (fun w => p (writeKey w))).map writeKey = (ws.toList.map writeKey).find? p := by
  rw [← Array.find?_toList, List.find?_map]; rfl

end Vane.Proofs.Core
