import Vane.Proofs.Core.VerifyHelpers

/-!
# Writing fields into a zeroed buffer and reading them back

The load sections are built by `putU32LE` / `putU64LE` into a zero-filled buffer and validated by
`readU32LE` / `readU64LE` / `checkAllZero`. `Frame a b lo hi` says that `b` is `a` with only the
bytes in `[lo, hi)` possibly changed; a put is a frame over the field it writes, frames compose,
and a read outside a frame is unchanged. `except_forIn_range_ok` is the loop rule the section
builders and their validator are stepped with.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.Proofs.HwxRoundTrip

/-- A `for` loop over `0, …, n - 1` whose body, from a state satisfying the invariant at `i`,
    continues with a state satisfying it at `i + 1`, succeeds with the invariant at `n`. -/
theorem except_forIn_range_ok {β : Type} (f : Nat → β → Except String (ForInStep β)) (I : Nat → β → Prop)
    (n : Nat) (b : β) (h0 : I 0 b)
    (hstep : ∀ i b, i < n → I i b → ∃ b', f i b = .ok (.yield b') ∧ I (i + 1) b') :
    ∃ r, forIn (List.range' 0 n) b f = .ok r ∧ I n r := by
  obtain ⟨r, hr, i, hNil, hi, hI⟩ := except_forIn_list_ok f
    (fun rest b => ∃ i, rest = List.range' i (n - i) ∧ i ≤ n ∧ I i b)
    (fun a rest b ⟨i, hRest, hi, hI⟩ => by
      have hlt : i < n := by
        rcases Nat.lt_or_ge i n with h | h
        · exact h
        · rw [show n - i = 0 by omega] at hRest; cases hRest
      rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ] at hRest
      obtain ⟨rfl, rfl⟩ := List.cons.inj hRest
      obtain ⟨b', hf, hI'⟩ := hstep a b hlt hI
      exact ⟨b', hf, a + 1, rfl, hlt, hI'⟩)
    (List.range' 0 n) b ⟨0, rfl, Nat.zero_le _, h0⟩
  have : i = n := by
    rcases Nat.lt_or_ge i n with h | h
    · rw [show n - i = (n - (i + 1)) + 1 by omega, List.range'_succ] at hNil; cases hNil
    · omega
  exact ⟨r, hr, this ▸ hI⟩

/-- `b` has the size of `a` and agrees with it outside `[lo, hi)`. -/
def Frame (a b : ByteArray) (lo hi : Nat) : Prop :=
  b.size = a.size ∧ ∀ i, i < lo ∨ hi ≤ i → b.get! i = a.get! i

theorem Frame.refl (a : ByteArray) (lo hi : Nat) : Frame a a lo hi := ⟨rfl, fun _ _ => rfl⟩

theorem Frame.trans {a b c : ByteArray} {lo hi lo' hi' lo'' hi'' : Nat} (h1 : Frame a b lo hi)
    (h2 : Frame b c lo' hi') (hlo : lo'' ≤ lo ∧ lo'' ≤ lo') (hhi : hi ≤ hi'' ∧ hi' ≤ hi'') :
    Frame a c lo'' hi'' :=
  ⟨h2.1.trans h1.1, fun i hi => (h2.2 i (by omega)).trans (h1.2 i (by omega))⟩

theorem Frame.read32 {a b : ByteArray} {lo hi : Nat} (h : Frame a b lo hi) (off : Nat) (hIn : off + 4 ≤ a.size)
    (hOut : off + 4 ≤ lo ∨ hi ≤ off) : readU32LE b off = readU32LE a off :=
  readU32LE_localize b a off off (by rw [h.1]; exact hIn) hIn (fun k _ => h.2 (off + k) (by omega))

theorem Frame.read64 {a b : ByteArray} {lo hi : Nat} (h : Frame a b lo hi) (off : Nat) (hIn : off + 8 ≤ a.size)
    (hOut : off + 8 ≤ lo ∨ hi ≤ off) : readU64LE b off = readU64LE a off :=
  readU64LE_localize b a off off (by rw [h.1]; exact hIn) hIn (fun k _ => h.2 (off + k) (by omega))

/-- A 32-bit put succeeds inside the buffer, is a frame over its four bytes and reads back. -/
theorem putU32LE_frame (bs : ByteArray) (off : Nat) (v : UInt32) (h : off + 4 ≤ bs.size) :
    ∃ out, putU32LE bs off v = .ok out ∧ Frame bs out off (off + 4) ∧ readU32LE out off = .ok v := by
  obtain ⟨out, hOk, hSz, hRd, hPres⟩ := putU32LE_ok bs off v h
  exact ⟨out, hOk, ⟨hSz, hPres⟩, hRd⟩

/-- A 64-bit put succeeds inside the buffer, is a frame over its eight bytes and reads back. -/
theorem putU64LE_frame (bs : ByteArray) (off : Nat) (v : UInt64) (h : off + 8 ≤ bs.size) :
    ∃ out, putU64LE bs off v = .ok out ∧ Frame bs out off (off + 8) ∧ readU64LE out off = .ok v := by
  obtain ⟨out, hOk, hSz, hRd, hPres⟩ := putU64LE_ok bs off v h
  exact ⟨out, hOk, ⟨hSz, hPres⟩, hRd⟩

/-- Four zero bytes read as the word `0`. -/
theorem readU32LE_of_zero (bs : ByteArray) (off : Nat) (h : off + 4 ≤ bs.size)
    (hz : ∀ k, k < 4 → bs.get! (off + k) = 0) : readU32LE bs off = .ok 0 := by
  rw [readU32LE_localize bs (zeroBytes bs.size) off off h (by rw [ba_size_zeroBytes]; exact h)
    (fun k hk => by rw [hz k hk, ba_get!_zeroBytes])]
  exact readU32LE_zeroBytes _ _ h

end Vane.Proofs.Core
