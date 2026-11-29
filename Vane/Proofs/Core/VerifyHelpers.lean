import Vane.Proofs.Core.VerifyPriv
import Vane.Proofs.Core.Records

/-!
# Acceptance lemmas for the verifier's write-level helpers

The task verifiers in `Vane/Verify.lean` read a decoded task through a handful of shared helpers:
register lookup (`findDecodedWrite`, `requireDecodedWrite`) and four passes over all writes or
over a list of addresses (`vCheckNoDuplicateWrites`, `vCheckNoUnmodelledDmaRegs`,
`vCheckOmitted`, `vCheckAllowedRegs`). This module says when each of them accepts, in terms of
the list of write keys (address, value, BAR slot) of the task, so that a task verifier can be
evaluated from that list alone. The passes only need a list that contains the task's addresses
(`AddrsIn`), so a task whose op-specific writes vary is handled with one list.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Verify
open Vane.Proofs.HwxRoundTrip

/-! ## Loops in `Except` -/

/-- A `for` loop over a list whose body, from any state satisfying the invariant, continues with
    a state satisfying the invariant for the rest of the list, succeeds. -/
theorem except_forIn_list_ok {α β : Type} (f : α → β → Except String (ForInStep β))
    (I : List α → β → Prop)
    (hstep : ∀ a rest b, I (a :: rest) b → ∃ b', f a b = .ok (.yield b') ∧ I rest b') :
    ∀ (l : List α) (b : β), I l b → ∃ r, forIn l b f = .ok r ∧ I [] r := by
  intro l
  induction l with
  | nil => exact fun b hb => ⟨b, rfl, hb⟩
  | cons a rest ih =>
    intro b hb
    obtain ⟨b', hf, hb'⟩ := hstep a rest b hb
    obtain ⟨r, hr, hI⟩ := ih b' hb'
    exact ⟨r, by rw [List.forIn_cons, hf]; exact hr, hI⟩

/-- A stateless `for` loop over an array whose body continues at every element succeeds. -/
theorem except_forIn_array_unit_ok {α : Type} (f : α → PUnit.{1} → Except String (ForInStep PUnit.{1}))
    (as : Array α) (hf : ∀ a ∈ as, f a PUnit.unit = .ok (.yield PUnit.unit)) :
    forIn as PUnit.unit f = .ok PUnit.unit := by
  rw [← Array.forIn_toList]
  obtain ⟨r, hr, _⟩ := except_forIn_list_ok f (fun l _ => ∀ a ∈ l, a ∈ as)
    (fun a rest _ h => ⟨PUnit.unit, hf a (h a (List.mem_cons_self ..)),
      fun x hx => h x (List.mem_cons_of_mem _ hx)⟩)
    as.toList PUnit.unit (fun a ha => Array.mem_def.2 ha)
  exact hr

/-! ## Register lookup -/

/-- The decoded write at address `a` (the default write when there is none). -/
def regAt (ws : Array DecodedWrite) (a : Nat) : DecodedWrite := (vFindWrite ws a).getD default

/-- In a list of keys with distinct addresses, looking an address up finds its key. -/
theorem find?_key_of_mem {L : List WriteKey} (hNd : (L.map (·.1)).Nodup) {k : WriteKey} (hk : k ∈ L) :
    L.find? (fun x => x.1 == k.1) = some k := by
  induction L with
  | nil => cases hk
  | cons x rest ih =>
    rw [List.map_cons, List.nodup_cons] at hNd
    rcases List.mem_cons.1 hk with rfl | hk'
    · simp
    · have hne : x.1 ≠ k.1 := fun h => hNd.1 (h ▸ List.mem_map_of_mem hk')
      rw [List.find?_cons_of_neg (by simpa using hne)]
      exact ih hNd.2 hk'

/-- Register `a` is written with value `v` and BAR slot `slot`, and the verifier's lookup finds
    that write as `regAt ws a`. -/
def RegIs (ws : Array DecodedWrite) (a : Nat) (v : UInt32) (slot : Option UInt8) : Prop :=
  vFindWrite ws a = some (regAt ws a) ∧ (regAt ws a).value = v ∧ (regAt ws a).barSlot = slot

/-- Every key of a task with distinct addresses is found by the verifier's lookup, as `regAt`,
    with the key's value and BAR slot. -/
theorem regs_of_keys {ws : Array DecodedWrite} {L : List WriteKey} (hK : ws.toList.map writeKey = L)
    (hNd : (L.map (·.1)).Nodup) : ∀ k ∈ L, RegIs ws k.1 k.2.1 k.2.2 := by
  intro k hk
  have hF := find?_writeKey ws (fun x => x.1 == k.1)
  rw [hK, find?_key_of_mem hNd hk] at hF
  have hF' : (vFindWrite ws k.1).map writeKey = some k := hF
  cases hw : vFindWrite ws k.1 with
  | none => rw [hw] at hF'; cases hF'
  | some w =>
    rw [hw] at hF'
    have hk' : writeKey w = k := Option.some.inj hF'
    have hR : regAt ws k.1 = w := by simp [regAt, hw]
    unfold RegIs
    rw [hw, hR, ← hk']
    exact ⟨rfl, rfl, rfl⟩

/-- The addresses of a task's writes all lie in `A`. -/
def AddrsIn (ws : Array DecodedWrite) (A : List Nat) : Prop := ∀ w ∈ ws.toList, w.byteAddr ∈ A

/-- An address outside every list that contains the task's addresses is not found. -/
theorem find_none_of_keys {ws : Array DecodedWrite} {A : List Nat} (hA : AddrsIn ws A)
    {a : Nat} (ha : a ∉ A) : vFindWrite ws a = none := by
  rw [vFindWrite_def, Array.find?_eq_none]
  intro w hw
  have : w.byteAddr ∈ A := hA w (Array.mem_def.1 hw)
  simpa using fun h : w.byteAddr = a => ha (h ▸ this)

/-- A found register is returned by `requireDecodedWrite`. -/
theorem vRequireWrite_ok {ws : Array DecodedWrite} {a : Nat} {w : DecodedWrite} (h : vFindWrite ws a = some w)
    (label : String) : vRequireWrite ws a label = .ok w := by
  rw [vRequireWrite_def, h]
  rfl

/-! ## Passes over the writes -/

/-- No register written twice: accepted when the addresses are distinct. -/
theorem vCheckNoDuplicateWrites_ok (ws : Array DecodedWrite) (msg : String)
    (hNd : (ws.toList.map (·.byteAddr)).Nodup) : vCheckNoDuplicateWrites ws msg = .ok () := by
  rw [vCheckNoDuplicateWrites_def, ← Array.forIn_toList]
  obtain ⟨r, hr, _⟩ := except_forIn_list_ok
    (fun (w : DecodedWrite) (seen : Array Nat) =>
      if seen.contains w.byteAddr = true then
        (throw (toString msg ++ toString ": duplicate write to register " ++ toString (toHex w.byteAddr)) :
          Except String PUnit) >>= fun _ => pure (ForInStep.yield (seen.push w.byteAddr))
      else pure (ForInStep.yield (seen.push w.byteAddr)))
    (fun l seen => (l.map (·.byteAddr)).Nodup ∧ ∀ w ∈ l, w.byteAddr ∉ seen)
    (fun w rest seen h => by
      rw [List.map_cons, List.nodup_cons] at h
      refine ⟨seen.push w.byteAddr, ?_, h.1.2, fun x hx => ?_⟩
      · simp [h.2 w (List.mem_cons_self ..), pure, Except.pure]
      · have := h.2 x (List.mem_cons_of_mem _ hx)
        have hne : x.byteAddr ≠ w.byteAddr := fun he => h.1.1 (he ▸ List.mem_map_of_mem hx)
        simp [this, hne])
    ws.toList #[] ⟨hNd, by simp⟩
  exact (congrArg (· >>= fun _ => pure ()) hr).trans rfl

/-- No unmodelled DMA register: accepted when none of the three addresses is written. -/
theorem vCheckNoUnmodelledDmaRegs_ok (ws : Array DecodedWrite) (msg : String) {A : List Nat}
    (hA : AddrsIn ws A)
    (h : regSrc1DmaCrop ∉ A ∧ regResDmaViewOff ∉ A ∧ regResDmaWarWait ∉ A) :
    vCheckNoUnmodelledDmaRegs ws msg = .ok () := by
  rw [vCheckNoUnmodelledDmaRegs_def, except_forIn_array_unit_ok]
  · rfl
  · intro w hw
    have hm : w.byteAddr ∈ A := hA w (Array.mem_def.1 hw)
    have h1 : w.byteAddr ≠ regSrc1DmaCrop := fun e => h.1 (e ▸ hm)
    have h2 : w.byteAddr ≠ regResDmaViewOff := fun e => h.2.1 (e ▸ hm)
    have h3 : w.byteAddr ≠ regResDmaWarWait := fun e => h.2.2 (e ▸ hm)
    simp [h1, h2, h3, pure, Except.pure]

/-- Registers that must be omitted: accepted when none of them is written. -/
theorem vCheckOmitted_ok (ws : Array DecodedWrite) (addrs : Array (Nat × String)) (reason msg : String)
    {A : List Nat} (hA : AddrsIn ws A) (h : ∀ p ∈ addrs.toList, p.1 ∉ A) :
    vCheckOmitted ws addrs reason msg = .ok () := by
  rw [vCheckOmitted_def, except_forIn_array_unit_ok]
  · rfl
  · rintro ⟨a, nm⟩ hp
    simp [find_none_of_keys hA (h _ (Array.mem_def.1 hp)), pure, Except.pure]

/-- Register allowlist: accepted when every written address is in the list. -/
theorem vCheckAllowedRegs_ok (ws : Array DecodedWrite) (allowed : Array Nat) (msg : String)
    {A : List Nat} (hA : AddrsIn ws A) (h : ∀ a ∈ A, a ∈ allowed.toList) :
    vCheckAllowedRegs ws allowed msg = .ok () := by
  rw [vCheckAllowedRegs_def, except_forIn_array_unit_ok]
  · rfl
  · intro w hw
    have hm : w.byteAddr ∈ A := hA w (Array.mem_def.1 hw)
    simp [Array.mem_def.2 (h _ hm), pure, Except.pure]

end Vane.Proofs.Core
