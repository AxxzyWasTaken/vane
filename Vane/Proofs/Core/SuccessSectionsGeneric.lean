import Vane.Proofs.Core.SuccessSectionsBytes

/-!
# The GENERIC load section: entries written and read back

`GenEntry g base bid dir sz` states what the validator reads from the 48-byte entry at `base` of a
GENERIC section. `genEntry_put` shows that the six puts `buildSectionsFromInfo` performs on a
zeroed entry produce such an entry, and `genLoop_ok` runs them over all entries.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.Proofs.HwxRoundTrip

/-- The fields of one GENERIC entry as `validateSectionsWithInfo` reads them. -/
structure GenEntry (g : ByteArray) (base : Nat) (bid dir : UInt32) (sz : UInt64) : Prop where
  inside : base + 48 ≤ g.size
  kind : readU32LE g (base + 0) = .ok 1
  bufId : readU32LE g (base + 4) = .ok bid
  dirM1 : readU32LE g (base + 8) = .ok (dir - 1)
  pad0c : readU32LE g (base + 12) = .ok 0
  dir : readU32LE g (base + 16) = .ok dir
  reserved : ∀ k, k < 12 → g.get! (base + 20 + k) = 0
  size : readU64LE g (base + 32) = .ok sz
  tail : readU32LE g (base + 40) = .ok 65535
  pad2c : readU32LE g (base + 44) = .ok 0

/-- An entry is unaffected by a change confined to bytes outside it. -/
theorem GenEntry.frame {g g' : ByteArray} {base lo hi : Nat} {bid dir : UInt32} {sz : UInt64}
    (h : GenEntry g base bid dir sz) (hF : Frame g g' lo hi) (hOut : base + 48 ≤ lo ∨ hi ≤ base) :
    GenEntry g' base bid dir sz := by
  have hIn := h.inside
  exact
    { inside := by rw [hF.1]; exact hIn
      kind := by rw [hF.read32 _ (by omega) (by omega)]; exact h.kind
      bufId := by rw [hF.read32 _ (by omega) (by omega)]; exact h.bufId
      dirM1 := by rw [hF.read32 _ (by omega) (by omega)]; exact h.dirM1
      pad0c := by rw [hF.read32 _ (by omega) (by omega)]; exact h.pad0c
      dir := by rw [hF.read32 _ (by omega) (by omega)]; exact h.dir
      reserved := fun k hk => by rw [hF.2 _ (by omega)]; exact h.reserved k hk
      size := by rw [hF.read64 _ (by omega) (by omega)]; exact h.size
      tail := by rw [hF.read32 _ (by omega) (by omega)]; exact h.tail
      pad2c := by rw [hF.read32 _ (by omega) (by omega)]; exact h.pad2c }

/-- The six puts of one GENERIC entry, followed by `k`. -/
def genEntryPuts {β : Type} (g : ByteArray) (base : Nat) (bid dir : UInt32) (sz : UInt64)
    (k : ByteArray → Except String β) : Except String β :=
  putU32LE g (base + 0) 1 >>= fun g => putU32LE g (base + 4) bid >>= fun g =>
  putU32LE g (base + 8) (dir - 1) >>= fun g => putU32LE g (base + 16) dir >>= fun g =>
  putU64LE g (base + 32) sz >>= fun g => putU32LE g (base + 40) 65535 >>= fun g => k g

/-- Writing an entry into 48 zero bytes succeeds, changes only those bytes, and yields the
    entry the validator expects. -/
theorem genEntry_put (g : ByteArray) (base : Nat) (bid dir : UInt32) (sz : UInt64) (hIn : base + 48 ≤ g.size)
    (hz : ∀ i, base ≤ i → i < base + 48 → g.get! i = 0) :
    ∃ g', Frame g g' base (base + 48) ∧ GenEntry g' base bid dir sz ∧
      ∀ (β : Type) (k : ByteArray → Except String β), genEntryPuts g base bid dir sz k = k g' := by
  obtain ⟨g1, p1, f1, r1⟩ := putU32LE_frame g (base + 0) 1 (by omega)
  obtain ⟨g2, p2, f2, r2⟩ := putU32LE_frame g1 (base + 4) bid (by rw [f1.1]; omega)
  obtain ⟨g3, p3, f3, r3⟩ := putU32LE_frame g2 (base + 8) (dir - 1) (by rw [f2.1, f1.1]; omega)
  obtain ⟨g4, p4, f4, r4⟩ := putU32LE_frame g3 (base + 16) dir (by rw [f3.1, f2.1, f1.1]; omega)
  obtain ⟨g5, p5, f5, r5⟩ := putU64LE_frame g4 (base + 32) sz (by rw [f4.1, f3.1, f2.1, f1.1]; omega)
  obtain ⟨g6, p6, f6, r6⟩ := putU32LE_frame g5 (base + 40) 65535 (by rw [f5.1, f4.1, f3.1, f2.1, f1.1]; omega)
  have s1 := f1.1; have s2 := f2.1; have s3 := f3.1; have s4 := f4.1; have s5 := f5.1; have s6 := f6.1
  have hAll : Frame g g6 base (base + 48) :=
    ((((f1.trans f2 (lo'' := base) (hi'' := base + 48) (by omega) (by omega)).trans f3 (lo'' := base)
      (hi'' := base + 48) (by omega) (by omega)).trans f4 (lo'' := base) (hi'' := base + 48) (by omega)
      (by omega)).trans f5 (lo'' := base) (hi'' := base + 48) (by omega) (by omega)).trans f6 (lo'' := base)
      (hi'' := base + 48) (by omega) (by omega)
  have hGet : ∀ i, (i < base + 0 ∨ base + 4 ≤ i) → (i < base + 4 ∨ base + 8 ≤ i) → (i < base + 8 ∨ base + 12 ≤ i) →
      (i < base + 16 ∨ base + 20 ≤ i) → (i < base + 32 ∨ base + 44 ≤ i) → g6.get! i = g.get! i :=
    fun i h1 h2 h3 h4 h5 => by
      rw [f6.2 i (by omega), f5.2 i (by omega), f4.2 i h4, f3.2 i (by omega), f2.2 i (by omega), f1.2 i h1]
  refine ⟨g6, hAll, ?_, fun β k => ?_⟩
  · exact
      { inside := by omega
        kind := by
          rw [f6.read32 _ (by omega) (by omega), f5.read32 _ (by omega) (by omega), f4.read32 _ (by omega) (by omega),
            f3.read32 _ (by omega) (by omega), f2.read32 _ (by omega) (by omega)]
          exact r1
        bufId := by
          rw [f6.read32 _ (by omega) (by omega), f5.read32 _ (by omega) (by omega), f4.read32 _ (by omega) (by omega),
            f3.read32 _ (by omega) (by omega)]
          exact r2
        dirM1 := by
          rw [f6.read32 _ (by omega) (by omega), f5.read32 _ (by omega) (by omega), f4.read32 _ (by omega) (by omega)]
          exact r3
        pad0c := readU32LE_of_zero _ _ (by omega) (fun k hk => by
          rw [hGet _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hz _ (by omega) (by omega))
        dir := by
          rw [f6.read32 _ (by omega) (by omega), f5.read32 _ (by omega) (by omega)]
          exact r4
        reserved := fun k hk => by
          rw [hGet _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hz _ (by omega) (by omega)
        size := by
          rw [f6.read64 _ (by omega) (by omega)]
          exact r5
        tail := r6
        pad2c := readU32LE_of_zero _ _ (by omega) (fun k hk => by
          rw [hGet _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hz _ (by omega) (by omega)) }
  · simp only [genEntryPuts, p1, p2, p3, p4, p5, p6, hwx_ok_bind]

/-- The entry loop: starting from a buffer that is zero from offset 520 on, writing entries
    `0, …, n - 1` succeeds, changes only the entry area, and leaves every entry readable. -/
theorem genLoop_ok (n : Nat) (bid dir : Nat → UInt32) (sz : Nat → UInt64) (g0 : ByteArray)
    (hSz : 520 + n * 48 ≤ g0.size) (hz : ∀ i, 520 ≤ i → g0.get! i = 0) :
    ∃ gF, forIn (m := Except String) (List.range' 0 n) g0
        (fun i g => genEntryPuts g (520 + i * 48) (bid i) (dir i) (sz i) fun g => pure (ForInStep.yield g)) = .ok gF ∧
      Frame g0 gF 520 (520 + n * 48) ∧ ∀ i, i < n → GenEntry gF (520 + i * 48) (bid i) (dir i) (sz i) := by
  obtain ⟨gF, hOk, hF, hE⟩ := except_forIn_range_ok
    (fun i g => genEntryPuts g (520 + i * 48) (bid i) (dir i) (sz i) fun g => pure (ForInStep.yield g))
    (fun i g => Frame g0 g 520 (520 + i * 48) ∧ ∀ j, j < i → GenEntry g (520 + j * 48) (bid j) (dir j) (sz j))
    n g0 ⟨Frame.refl _ _ _, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    (fun a g hlt ⟨hF, hE⟩ => by
      obtain ⟨g', hF', hE', hK⟩ := genEntry_put g (520 + a * 48) (bid a) (dir a) (sz a) (by rw [hF.1]; omega)
        (fun p h1 h2 => by rw [hF.2 p (by omega)]; exact hz p (by omega))
      refine ⟨g', hK _ _, hF.trans hF' (by omega) (by omega), fun j hj => ?_⟩
      rcases Nat.lt_or_ge j a with h | h
      · exact (hE j h).frame hF' (by omega)
      · exact (show j = a by omega) ▸ hE')
  exact ⟨gF, hOk, hF, hE⟩

end Vane.Proofs.Core
