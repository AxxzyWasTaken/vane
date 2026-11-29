import Vane.Proofs.Core.SuccessSectionsBytes

/-!
# The OPERATION load section: bindings written and read back

`OpSpec op S` states what the validator reads from a single-record OPERATION section holding the
`(slot, tag)` bindings `S`. `opBuild_ok` shows that the puts `buildSectionsFromInfo` performs on a
zeroed 1040-byte buffer produce such a section.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.Proofs.HwxRoundTrip

/-- The contents of a single-record OPERATION section as `validateSectionsWithInfo` reads them. -/
structure OpSpec (op : ByteArray) (S : Array (UInt32 × UInt32)) : Prop where
  size : op.size = 1040
  records : readU32LE op 0 = .ok 1
  head0 : readU32LE op 4 = .ok 0
  head4 : readU32LE op 8 = .ok 0
  count : readU32LE op 12 = .ok S.size.toUInt32
  slot : ∀ j, j < S.size → readU32LE op (16 + 8 * j) = .ok S[j]!.1
  tag : ∀ j, j < S.size → readU32LE op (20 + 8 * j) = .ok S[j]!.2
  rest : ∀ i, 16 + 8 * S.size ≤ i → op.get! i = 0

/-- The two puts of binding `j`, followed by `k`. -/
def opPairPuts {β : Type} (op : ByteArray) (j : Nat) (p : UInt32 × UInt32)
    (k : ByteArray → Except String β) : Except String β :=
  putU32LE op (16 + 8 * j) p.1 >>= fun op => putU32LE op (20 + 8 * j) p.2 >>= fun op => k op

/-- The binding loop over a buffer of 1040 bytes: it succeeds, changes only the binding area and
    leaves every binding readable. -/
theorem opLoop_ok (S : Array (UInt32 × UInt32)) (hS : S.size ≤ 64) (o : ByteArray) (hSz : o.size = 1040) :
    ∃ oF, forIn (m := Except String) (List.range' 0 S.size) o
        (fun j op => opPairPuts op j S[j]! fun op => pure (ForInStep.yield op)) = .ok oF ∧
      Frame o oF 16 (16 + 8 * S.size) ∧
      ∀ j, j < S.size → readU32LE oF (16 + 8 * j) = .ok S[j]!.1 ∧ readU32LE oF (20 + 8 * j) = .ok S[j]!.2 := by
  obtain ⟨oF, hOk, hF, hE⟩ := except_forIn_range_ok
    (fun j op => opPairPuts op j S[j]! fun op => pure (ForInStep.yield op))
    (fun i g => Frame o g 16 (16 + 8 * i) ∧
      ∀ j, j < i → readU32LE g (16 + 8 * j) = .ok S[j]!.1 ∧ readU32LE g (20 + 8 * j) = .ok S[j]!.2)
    S.size o ⟨Frame.refl _ _ _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    (fun a g hlt ⟨hF, hE⟩ => by
      have hg := hF.1
      obtain ⟨g1, p1, f1, r1⟩ := putU32LE_frame g (16 + 8 * a) S[a]!.1 (by omega)
      obtain ⟨g2, p2, f2, r2⟩ := putU32LE_frame g1 (20 + 8 * a) S[a]!.2 (by rw [f1.1]; omega)
      have s1 := f1.1
      refine ⟨g2, by simp only [opPairPuts, p1, p2, hwx_ok_bind]; rfl,
        (hF.trans f1 (lo'' := 16) (hi'' := 16 + 8 * (a + 1)) (by omega) (by omega)).trans f2 (by omega) (by omega),
        fun j hj => ?_⟩
      rcases Nat.lt_or_ge j a with h | h
      · rw [f2.read32 _ (by omega) (by omega), f1.read32 _ (by omega) (by omega),
          f2.read32 _ (by omega) (by omega), f1.read32 _ (by omega) (by omega)]
        exact hE j h
      · obtain rfl : j = a := by omega
        exact ⟨by rw [f2.read32 _ (by omega) (by omega)]; exact r1, r2⟩)
  exact ⟨oF, hOk, hF, hE⟩

/-- Building the OPERATION section for at most 64 bindings succeeds and satisfies `OpSpec`. -/
theorem opBuild_ok (S : Array (UInt32 × UInt32)) (hS : S.size ≤ 64) :
    ∃ o1 o2 op, putU32LE (zeroBytes 1040) 0 1 = .ok o1 ∧ putU32LE o1 12 S.size.toUInt32 = .ok o2 ∧
      forIn (m := Except String) (List.range' 0 S.size) o2
        (fun j op => opPairPuts op j S[j]! fun op => pure (ForInStep.yield op)) = .ok op ∧ OpSpec op S := by
  have hz := ba_size_zeroBytes 1040
  obtain ⟨o1, p1, f1, r1⟩ := putU32LE_frame (zeroBytes 1040) 0 1 (by omega)
  obtain ⟨o2, p2, f2, r2⟩ := putU32LE_frame o1 12 S.size.toUInt32 (by rw [f1.1]; omega)
  have s1 := f1.1; have s2 := f2.1
  obtain ⟨op, hLoop, f3, hE⟩ := opLoop_ok S hS o2 (by omega)
  have s3 := f3.1
  have hZero : ∀ i, (4 ≤ i ∧ i < 12) ∨ 16 + 8 * S.size ≤ i → op.get! i = 0 := fun i hi => by
    rw [f3.2 i (by omega), f2.2 i (by omega), f1.2 i (by omega), ba_get!_zeroBytes]
  exact ⟨o1, o2, op, p1, p2, hLoop,
    { size := by omega
      records := by rw [f3.read32 _ (by omega) (by omega), f2.read32 _ (by omega) (by omega)]; exact r1
      head0 := readU32LE_of_zero _ _ (by omega) (fun k hk => hZero _ (by omega))
      head4 := readU32LE_of_zero _ _ (by omega) (fun k hk => hZero _ (by omega))
      count := by rw [f3.read32 _ (by omega) (by omega)]; exact r2
      slot := fun j hj => (hE j hj).1
      tag := fun j hj => (hE j hj).2
      rest := fun i hi => hZero i (Or.inr hi) }⟩

end Vane.Proofs.Core
