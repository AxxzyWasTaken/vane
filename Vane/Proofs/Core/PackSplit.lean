import Vane.Proofs.Core.PackPlain

/-!
# Records produced by `packTaskRecordsSplit`

`packTaskRecordsSplit` packs the plain writes with `packPlainWrites` and turns every BAR write
list entry into one BAR-tagged sequential record (`barRecord`), in caller order.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Proofs.HwxRoundTrip

/-- The record a BAR-tagged write list entry is packed into. -/
def barRecord (br : BarRegWrite) : RegRecord :=
  .sequential (br.baseByteAddr / 4).toUInt16 (some br.barSlot) br.values

/-- A `for` loop over a list in `Except` whose every successful step continues and appends one
    element (a function of the loop variable) to a list-valued projection of its state. -/
theorem except_forIn_list_append {α β γ : Type} (f : α → β → Except String (ForInStep β))
    (g : β → List γ) (m : α → γ)
    (hf : ∀ a b s, f a b = .ok s → ∃ b', s = .yield b' ∧ g b' = g b ++ [m a])
    (l : List α) (b r : β) (h : forIn l b f = .ok r) : g r = g b ++ l.map m := by
  induction l generalizing b with
  | nil =>
    simp only [List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h
    simp [← h]
  | cons a l ih =>
    rw [List.forIn_cons] at h
    obtain ⟨s, hs, h⟩ := except_bind_ok_elim h
    obtain ⟨b', rfl, hb'⟩ := hf a b s hs
    rw [ih b' h, hb', List.map_cons, List.append_assoc, List.singleton_append]

theorem packTaskRecordsSplit_ok_elim (plain : Array RegWrite) (bars : Array BarRegWrite)
    (plainRecs barRecs : Array RegRecord)
    (h : packTaskRecordsSplit plain bars = .ok (plainRecs, barRecs)) :
    packPlainWrites plain = .ok plainRecs ∧ barRecs = bars.map barRecord := by
  unfold packTaskRecordsSplit at h
  obtain ⟨r, hBar, h⟩ := except_bind_ok_elim h
  obtain ⟨_, _, h⟩ := except_bind_ok_elim h
  obtain ⟨p, hPlain, h⟩ := except_bind_ok_elim h
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨hPlain, ?_⟩
  rw [← Array.forIn_toList] at hBar
  have hApp := except_forIn_list_append _ (fun s : Array Nat × Array RegRecord => s.2.toList) barRecord
    (fun br b s hs => ?_) bars.toList _ r hBar
  · apply Array.toList_inj.mp
    simpa using hApp
  · dsimp only at hs
    obtain ⟨_, hs⟩ := except_if_throw_ok_elim hs
    obtain ⟨_, hs⟩ := except_if_throw_ok_elim hs
    obtain ⟨_, hs⟩ := except_if_throw_ok_elim hs
    obtain ⟨addrs, _, hs⟩ := except_bind_ok_elim hs
    obtain ⟨_, _, hs⟩ := except_bind_ok_elim hs
    simp only [pure, Except.pure, Except.ok.injEq] at hs
    exact ⟨_, hs.symm, by simp [barRecord]⟩

end Vane.Proofs.Core
