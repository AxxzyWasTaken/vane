import Vane.Proofs.C5HwxBytes

/-!
# Sub-Milestone C5b — TaskStream Roundtrip (`encodeTaskStream` → `validateTaskStream` + `isPayloadSite`)
-/

namespace Vane.Proofs.C5HwxRoundTrip

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify

-- ============================================================================
-- Part B: TaskStream Roundtrip (`encodeTaskStream` → `validateTaskStream` + `isPayloadSite`)
-- ============================================================================

theorem alignUp_ge_local (n a : Nat) : n ≤ alignUp n a := by
  unfold alignUp
  split
  · omega
  · dsimp only; split <;> omega

theorem alignUp_dvd_local (n a : Nat) (ha : a > 0) : alignUp n a % a = 0 := by
  unfold alignUp
  have hne : (a == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i h; simpa using h
  · rename_i h
    have hlt : n % a < a := Nat.mod_lt n ha
    have hdiv : a * (n / a) + n % a = n := Nat.div_add_mod n a
    have hmul : (n / a + 1) * a = a * (n / a) + a := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    have h1 : n + (a - n % a) = (n / a + 1) * a := by omega
    rw [h1, Nat.mul_mod_left]

theorem ba_size_padToAlign (bs : ByteArray) (a : Nat) :
    (padToAlign bs a).size = alignUp bs.size a := by
  unfold padToAlign
  rw [ba_size_pushZeros]
  have := alignUp_ge_local bs.size a
  omega

-- Bitfield extraction lemmas for TaskStream word encodings (pure BitVec, zero bv_decide)

theorem u32_testBit_iff (v : UInt32) (i : Nat) (hi : i < 32) :
    v.toBitVec[i] = v.toNat.testBit i := by
  rw [BitVec.getElem_eq_testBit_toNat]; rfl

theorem u32_and_two_pow_sub_one_toNat (v : UInt32) (k : Nat) (hk : k ≤ 32) :
    (v &&& ((1 <<< k) - 1 : Nat).toUInt32).toNat = v.toNat % 2 ^ k := by
  have hm : ((1 : Nat) <<< k) - 1 = 2 ^ k - 1 := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hlt : 2 ^ k - 1 < 2 ^ 32 := by
    have : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by omega) hk
    have : 0 < 2 ^ k := Nat.two_pow_pos k
    omega
  have hMod : (2 ^ k - 1 : Nat).toUInt32.toNat = 2 ^ k - 1 := by
    change (2 ^ k - 1) % 2 ^ 32 = 2 ^ k - 1
    exact Nat.mod_eq_of_lt hlt
  rw [hm]
  change (v.toNat &&& (2 ^ k - 1 : Nat).toUInt32.toNat) = v.toNat % 2 ^ k
  rw [hMod, Nat.and_two_pow_sub_one_eq_mod]

theorem ts_header0_words_decode (w0Orig : UInt32) (totalWords : Nat)
    (hBound : totalWords ≤ 0x7ff) :
    let w0Cleared := w0Orig &&& (~~~((0x7ff : UInt32) <<< 16))
    let w0 := w0Cleared ||| ((totalWords.toUInt32 &&& 0x7ff) <<< 16)
    ((w0 >>> 16) &&& 0x7ff).toNat = totalWords := by
  intro w0Cleared w0
  have hEq : ((w0 >>> 16) &&& 0x7ff) = totalWords.toUInt32 := by
    apply u32_eq_of_testBit; intro i hi
    have hm11 : (0x7ff : UInt32).toNat = 2 ^ 11 - 1 := rfl
    have h16 : (16 : UInt32).toNat % 32 = 16 := rfl
    have hNotMask : i < 11 → (~~~((0x7ff : UInt32) <<< 16)).toNat.testBit (16 + i) = false := by
      intro h11
      have hC : (~~~((0x7ff : UInt32) <<< 16)).toNat = 0xf800ffff := by decide
      rw [hC]
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp only [w0, w0Cleared, UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_or,
      UInt32.toNat_shiftLeft, hm11, h16,
      Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases h11 : i < 11
    · have h16i : 16 + i < 32 := by omega
      have hNM := hNotMask h11
      rw [hNM]
      simp [h11, h16i, show 16 + i ≥ 16 by omega, show 16 + i - 16 = i by omega]
    · have hTFalse : (totalWords % 4294967296).testBit i = false := by
        apply Nat.testBit_lt_two_pow
        have h1 : totalWords % 4294967296 ≤ totalWords := Nat.mod_le _ _
        have h2 : 2 ^ 11 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      simp only [h11, decide_false, Bool.and_false]
      exact hTFalse.symm
  rw [hEq]
  change totalWords % 2 ^ 32 = totalWords
  exact Nat.mod_eq_of_lt (by omega)

theorem ts_seq_header_decode (base : UInt16) (barSlot : Option UInt8) (n : Nat)
    (hBase : base.toNat ≤ 0x7fff) (hN : 1 ≤ n ∧ n ≤ 64)
    (hBar : ∀ s, barSlot = some s → s.toNat ≤ 63) :
    let barBits : UInt32 := match barSlot with
      | none => 0
      | some slot => ((1 : UInt32) <<< 29) ||| (slot.toUInt32 <<< 23)
    let hdr : UInt32 := barBits ||| (((n - 1).toUInt32 &&& 0x3f) <<< 15) ||| (base.toUInt32 &&& 0x7fff)
    (hdr &&& 0x7fff).toNat = base.toNat ∧
    ((hdr >>> 31) &&& 1) = 0 ∧
    (((hdr >>> 15) &&& 0x3f).toNat) + 1 = n := by
  intro barBits hdr
  have hBaseToU32 : base.toUInt32.toNat = base.toNat := UInt16.toNat_toUInt32 base
  have h15 : (15 : UInt32).toNat % 32 = 15 := rfl
  have h23 : (23 : UInt32).toNat % 32 = 23 := rfl
  have h29 : (29 : UInt32).toNat % 32 = 29 := rfl
  have h31 : (31 : UInt32).toNat % 32 = 31 := rfl
  have hm1 : (1 : UInt32).toNat = 2 ^ 1 - 1 := rfl
  have hm6 : (0x3f : UInt32).toNat = 2 ^ 6 - 1 := rfl
  have hm15 : (0x7fff : UInt32).toNat = 2 ^ 15 - 1 := rfl
  have hBarLo : ∀ i, i < 23 → barBits.toNat.testBit i = false := by
    intro i hi
    cases barSlot with
    | none => simp [barBits]
    | some slot =>
      simp only [barBits, UInt32.toNat_or, UInt32.toNat_shiftLeft, h29, h23,
        Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
      simp [show ¬ (29 ≤ i) by omega, show ¬ (23 ≤ i) by omega]
  have hBar31 : barBits.toNat.testBit 31 = false := by
    dsimp only [barBits]
    cases barSlot with
    | none => simp
    | some slot =>
      have hs := hBar slot rfl
      have hSl8 : slot.toNat.testBit 8 = false := by
        apply Nat.testBit_lt_two_pow; omega
      simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, h29, h23,
        Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
      have h1U : (1 : UInt32).toNat = 1 := rfl
      have h1 : Nat.testBit 1 (31 - 29) = false := by decide
      rw [h1U, h1]
      simp [hSl8]
  refine ⟨?_, ?_, ?_⟩
  · have hEq : (hdr &&& 0x7fff) = base.toUInt32 := by
      apply u32_eq_of_testBit; intro i hi
      simp only [hdr, UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_shiftLeft, h15, hm15, hBaseToU32,
        Nat.testBit_and, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one]
      by_cases hlt : i < 15
      · simp [hlt, hBarLo i (by omega), show ¬ (15 ≤ i) by omega]
      · have hbf : base.toNat.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 2 ^ 15 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hlt, hbf]
    rw [hEq, hBaseToU32]
  · apply u32_eq_of_testBit; intro i hi
    simp only [hdr, UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_or,
      UInt32.toNat_shiftLeft, h31, h15, hm1, hm6, hm15,
      Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases hi0 : i = 0
    · subst hi0; simp [hBar31]
    · simp [show ¬ (i < 1) by omega]
  · have hEq : ((hdr >>> 15) &&& 0x3f) = (n - 1).toUInt32 := by
      apply u32_eq_of_testBit; intro i hi
      simp only [hdr, UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_or,
        UInt32.toNat_shiftLeft, h15, hm6, hm15,
        Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases h6 : i < 6
      · simp [h6, show 15 + i < 32 by omega, show ¬ (15 + i < 15) by omega, hBarLo (15 + i) (by omega)]
      · have hnf : ((n - 1) % 4294967296).testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have h1 : (n - 1) % 4294967296 ≤ n - 1 := Nat.mod_le _ _
          have h2 : 2 ^ 6 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [h6]
        exact hnf
    rw [hEq]
    have hMod : (n - 1).toUInt32.toNat = n - 1 := by
      change (n - 1) % 2 ^ 32 = n - 1; exact Nat.mod_eq_of_lt (by omega)
    omega

theorem ts_bm_header_decode (base mask : UInt16) (hBase : base.toNat ≤ 0x7fff) :
    let hdr : UInt32 := ((1 : UInt32) <<< 31) ||| (mask.toUInt32 <<< 15) ||| (base.toUInt32 &&& 0x7fff)
    (hdr &&& 0x7fff).toNat = base.toNat ∧
    ((hdr >>> 31) &&& 1) = 1 ∧
    ((hdr >>> 15) &&& 0xffff).toUInt16 = mask := by
  intro hdr
  have hBaseToU32 : base.toUInt32.toNat = base.toNat := UInt16.toNat_toUInt32 base
  have hMaskToU32 : mask.toUInt32.toNat = mask.toNat := UInt16.toNat_toUInt32 mask
  have h15 : (15 : UInt32).toNat % 32 = 15 := rfl
  have h31 : (31 : UInt32).toNat % 32 = 31 := rfl
  have hm1 : (1 : UInt32).toNat = 2 ^ 1 - 1 := rfl
  have hm15 : (0x7fff : UInt32).toNat = 2 ^ 15 - 1 := rfl
  have hm16 : (0xffff : UInt32).toNat = 2 ^ 16 - 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · have hEq : (hdr &&& 0x7fff) = base.toUInt32 := by
      apply u32_eq_of_testBit; intro i hi
      simp only [hdr, UInt32.toNat_and, UInt32.toNat_or, UInt32.toNat_shiftLeft, h15, h31, hm15, hBaseToU32,
        Nat.testBit_and, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one]
      by_cases hlt : i < 15
      · simp [hlt, show ¬ (31 ≤ i) by omega, show ¬ (15 ≤ i) by omega]
      · have hbf : base.toNat.testBit i = false := by
          apply Nat.testBit_lt_two_pow
          have : 2 ^ 15 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        simp [hlt, hbf]
    rw [hEq, hBaseToU32]
  · apply u32_eq_of_testBit; intro i hi
    simp only [hdr, UInt32.toNat_and, UInt32.toNat_shiftRight, UInt32.toNat_or,
      UInt32.toNat_shiftLeft, h31, h15, hm1, hm15,
      Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · simp [show ¬ (i < 1) by omega]
  · apply u16_eq_of_testBit; intro i hi
    simp only [hdr, UInt32.toNat_toUInt16, UInt32.toNat_and, UInt32.toNat_shiftRight,
      UInt32.toNat_or, UInt32.toNat_shiftLeft, h15, h31, hm15, hm16, hMaskToU32,
      Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    simp [hi, show 15 + i < 32 by omega, show ¬ (31 ≤ 15 + i) by omega, show ¬ (15 + i < 15) by omega]

/-- Validated register-record invariant: the encoded `(hdr, vals)` is accepted by `validateTaskStream`'s
    record decoder and produces `vals.size` payload words. -/
def EncodedRecValid (hdr : UInt32) (vals : Array UInt32) : Prop :=
  let base := (hdr &&& 0x7fff).toNat
  let isBitmask := ((hdr >>> 31) &&& 1) == 1
  if isBitmask then
    let mask := ((hdr >>> 15) &&& 0xffff).toUInt16
    isAllowedRegWord base = true ∧
    (∀ i, i < 16 → ((mask.toNat >>> i) &&& 1) == 1 → isAllowedRegWord (base + i + 1) = true) ∧
    vals.size = 1 + popcount16 mask
  else
    let cnt := (((hdr >>> 15) &&& 0x3f).toNat) + 1
    (∀ i, i < cnt → isAllowedRegWord (base + i) = true) ∧
    vals.size = cnt

theorem encodeRegRecord_valid (rec : RegRecord) (hdr : UInt32) (vals : Array UInt32)
    (h : encodeRegRecord rec = .ok (hdr, vals)) :
    EncodedRecValid hdr vals := by
  unfold encodeRegRecord at h
  cases rec with
  | sequential base barSlot values =>
    simp only at h
    by_cases hB : base.toNat > 0x7fff
    · simp only [hB, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      cases h
    · simp only [hB, ↓reduceIte] at h
      by_cases hV : (values.isEmpty || decide (values.size > 64)) = true
      · simp only [hV, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        cases h
      · have hVF : (values.isEmpty || decide (values.size > 64)) = false := by
          cases h' : (values.isEmpty || decide (values.size > 64)) <;> simp_all
        simp only [hVF, Bool.false_eq_true, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at h
        have hN : 1 ≤ values.size ∧ values.size ≤ 64 := by
          simp only [Bool.or_eq_false_iff, Array.isEmpty, decide_eq_false_iff_not] at hVF
          have hne : values.size ≠ 0 := by simpa using hVF.1
          omega
        let stepSeq : Nat → PUnit → Except String (ForInStep PUnit) := fun i _ =>
          if (!isAllowedRegWord (base.toNat + i)) = true then do
            throw s!"sequential record register word {toHex (base.toNat + i)} (byte {toHex ((base.toNat + i) * 4)}) outside allowed blocks"
            pure (.yield ())
          else pure (.yield ())
        change (do
          let _ ← forIn (m := Except String) (List.range' 0 values.size) () stepSeq
          let barBits : UInt32 ← match barSlot with
            | none => pure 0
            | some slot =>
              if slot.toNat > 63 then throw s!"sequential record BAR slot {slot} exceeds 0..63"
              else pure (((1 : UInt32) <<< 29) ||| (slot.toUInt32 <<< 23))
          let cntBits : UInt32 := (((values.size - 1).toUInt32 &&& 0x3f) <<< 15)
          let baseBits : UInt32 := base.toUInt32 &&& 0x7fff
          pure (barBits ||| cntBits ||| baseBits, values)) = .ok (hdr, vals) at h
        cases hLoop : forIn (m := Except String) (List.range' 0 values.size) () stepSeq with
        | error e => simp [hLoop, bind, Except.bind] at h
        | ok _ =>
          have hAll : ∀ i, i < values.size → isAllowedRegWord (base.toNat + i) = true := by
            intro i hi
            have hInv := except_forIn_range_unit_inv 0 values.size (fun j => stepSeq j ()) (fun j _ _ => by
              dsimp only [stepSeq]
              cases ha : isAllowedRegWord (base.toNat + j) with
              | false => right; simp only [Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]; exact ⟨_, rfl⟩
              | true => left; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]) hLoop i (by omega) (by omega)
            dsimp only [stepSeq] at hInv
            cases ha : isAllowedRegWord (base.toNat + i) with
            | false => simp [ha, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hInv
            | true => rfl
          simp only [hLoop, bind, Except.bind] at h
          cases barSlot with
          | none =>
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hDec := ts_seq_header_decode base none values.size (by omega) hN (fun _ hs => by cases hs)
            unfold EncodedRecValid
            simp only [hDec.1, hDec.2.1, hDec.2.2, show ((0 : UInt32) == 1) = false from rfl,
              Bool.false_eq_true, ↓reduceIte]
            exact ⟨hAll, trivial⟩
          | some slot =>
            by_cases hgt : slot.toNat > 63
            · simp only [hgt, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h
              cases h
            · simp only [hgt, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have hDec := ts_seq_header_decode base (some slot) values.size (by omega) hN
                (fun s hs => by cases hs; omega)
              unfold EncodedRecValid
              simp only [hDec.1, hDec.2.1, hDec.2.2, show ((0 : UInt32) == 1) = false from rfl,
                Bool.false_eq_true, ↓reduceIte]
              exact ⟨hAll, trivial⟩
  | bitmask base mask values =>
    simp only at h
    by_cases hB : base.toNat > 0x7fff
    · simp only [hB, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
      cases h
    · simp only [hB, ↓reduceIte] at h
      by_cases hSz : (values.size != 1 + popcount16 mask) = true
      · simp only [hSz, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        cases h
      · have hSzF : (values.size != 1 + popcount16 mask) = false := by
          cases h' : (values.size != 1 + popcount16 mask) <;> simp_all
        simp only [hSzF, Bool.false_eq_true, ↓reduceIte] at h
        have hSzEq : values.size = 1 + popcount16 mask := by simpa using hSzF
        cases hBaseOk : isAllowedRegWord base.toNat with
        | false =>
          simp only [hBaseOk, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
          cases h
        | true =>
          simp only [hBaseOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at h
          let stepBm : Nat → PUnit → Except String (ForInStep PUnit) := fun i _ =>
            if (((mask.toNat >>> i) &&& 1) == 1) = true then
              if (!isAllowedRegWord (base.toNat + i + 1)) = true then do
                throw s!"bitmask record register word {toHex (base.toNat + i + 1)} (byte {toHex ((base.toNat + i + 1) * 4)}) outside allowed blocks"
                pure (.yield ())
              else pure (.yield ())
            else pure (.yield ())
          change (do
            let _ ← forIn (m := Except String) (List.range' 0 16) () stepBm
            let hdr : UInt32 := ((1 : UInt32) <<< 31) ||| (mask.toUInt32 <<< 15) ||| (base.toUInt32 &&& 0x7fff)
            pure (hdr, values)) = .ok (hdr, vals) at h
          cases hLoop : forIn (m := Except String) (List.range' 0 16) () stepBm with
          | error e => simp [hLoop, bind, Except.bind] at h
          | ok _ =>
            have hAll : ∀ i, i < 16 → ((mask.toNat >>> i) &&& 1) == 1 → isAllowedRegWord (base.toNat + i + 1) = true := by
              intro i hi hBit
              have hInv := except_forIn_range_unit_inv 0 16 (fun j => stepBm j ()) (fun j _ _ => by
                dsimp only [stepBm]
                by_cases hjb : (((mask.toNat >>> j) &&& 1) == 1) = true
                · simp only [hjb, ↓reduceIte]
                  cases ha : isAllowedRegWord (base.toNat + j + 1) with
                  | false => right; simp only [Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]; exact ⟨_, rfl⟩
                  | true => left; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
                · left; simp only [ite_eq_right (fun h => absurd h hjb), pure, Except.pure]) hLoop i (by omega) (by omega)
              dsimp only [stepBm] at hInv
              simp only [hBit, ↓reduceIte] at hInv
              cases ha : isAllowedRegWord (base.toNat + i + 1) with
              | false => simp [ha, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hInv
              | true => rfl
            simp only [hLoop, bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hDec := ts_bm_header_decode base mask (by omega)
            unfold EncodedRecValid
            simp only [hDec.1, hDec.2.1, hDec.2.2, beq_self_eq_true, ↓reduceIte]
            exact ⟨hBaseOk, hAll, hSzEq⟩

/-- **Binary search soundness on `TaskStreamInfo.isPayloadSite`**:
    If `info.payloadSites` is strictly increasing and `offset` appears in `info.payloadSites`,
    then `info.isPayloadSite offset = true`. -/
theorem loop_forIn_eq {m : Type → Type} [Monad m] {β : Type} (init : β)
    (f : Unit → β → m (ForInStep β)) :
    forIn (m := m) Lean.Loop.mk init f = Lean.Loop.forIn Lean.Loop.mk init f := rfl

theorem except_err_bind {α β : Type} (e : String) (f : α → Except String β) :
    ((Except.error e : Except String α) >>= f) = .error e := rfl

theorem except_bind_ok_val {α β : Type} (a : α) (f : α → Except String β) :
    Except.bind (Except.ok a) f = f a := rfl

theorem except_bind_err_val {α β : Type} (e : String) (f : α → Except String β) :
    Except.bind (Except.error e) f = Except.error e := rfl

theorem except_bind_eta4 {α β γ δ : Type} (x : Except String (α × β × γ × δ)) :
    Except.bind x (fun v => Except.ok (v.1, v.2.1, v.2.2.1, v.2.2.2)) = x := by
  cases x <;> rfl

theorem except_bind_eta7 {α β γ δ ε ζ η : Type} (x : Except String (α × β × γ × δ × ε × ζ × η)) :
    Except.bind x (fun v => Except.ok (v.1, v.2.1, v.2.2.1, v.2.2.2.1, v.2.2.2.2.1, v.2.2.2.2.2.1, v.2.2.2.2.2.2)) = x := by
  cases x <;> rfl

def isPayloadSiteLoop (arr : Array Nat) (offset lo0 hi0 : Nat) : Bool :=
  Id.run do
    let mut lo := lo0
    let mut hi := hi0
    while lo < hi do
      let mid := (lo + hi) / 2
      let v := arr[mid]!
      if v == offset then
        return true
      else if v < offset then
        lo := mid + 1
      else
        hi := mid
    return false

theorem isPayloadSite_of_mem_sorted (info : TaskStreamInfo) (idx : Nat)
    (hSorted : ∀ i j, i < j → j < info.payloadSites.size → info.payloadSites[i]! < info.payloadSites[j]!)
    (hIdx : idx < info.payloadSites.size) :
    info.isPayloadSite info.payloadSites[idx]! = true := by
  unfold TaskStreamInfo.isPayloadSite
  have hNonEmpty : info.payloadSites.isEmpty = false := by
    simp [Array.isEmpty, show info.payloadSites.size ≠ 0 by omega]
  simp only [hNonEmpty, Bool.false_eq_true, ↓reduceIte]
  have hSearch : ∀ (d : Nat), ∀ (lo hi : Nat), hi - lo = d → lo ≤ idx → idx < hi → hi ≤ info.payloadSites.size →
      isPayloadSiteLoop info.payloadSites info.payloadSites[idx]! lo hi = true := by
    intro d
    refine Nat.strongRecOn d (fun d ih => ?_)
    intro lo hi hd hlo hhi hsz
    unfold isPayloadSiteLoop
    dsimp only [Id.run]
    rw [loop_forIn_eq, Lean.Loop.forIn_eq_of_monadTail]
    have hlt : lo < hi := by omega
    let mid := (lo + hi) / 2
    have hMidB : lo ≤ mid ∧ mid < hi := ⟨by omega, by omega⟩
    simp only [hlt, ↓reduceIte, bind, pure]
    by_cases hEq : info.payloadSites[mid]! = info.payloadSites[idx]!
    · simp [mid, hEq]
    · have hne : (info.payloadSites[mid]! == info.payloadSites[idx]!) = false := by simp [hEq]
      simp only [mid, hne, Bool.false_eq_true, ↓reduceIte]
      by_cases hLt : info.payloadSites[mid]! < info.payloadSites[idx]!
      · simp only [mid, hLt, ↓reduceIte]
        have hMidLtIdx : mid < idx := by
          by_cases hc : idx ≤ mid
          · by_cases he : idx = mid
            · subst he; exact absurd rfl hEq
            · have := hSorted idx mid (by omega) (by omega); omega
          · omega
        have hRec := ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl (by omega) hhi hsz
        unfold isPayloadSiteLoop at hRec
        dsimp only [Id.run] at hRec
        rw [loop_forIn_eq] at hRec
        exact hRec
      · simp only [mid, hLt, ↓reduceIte]
        have hIdxLtMid : idx < mid := by
          by_cases hc : mid ≤ idx
          · by_cases he : mid = idx
            · subst he; exact absurd rfl hEq
            · have := hSorted mid idx (by omega) (by omega); omega
          · omega
        have hRec := ih (mid - lo) (by omega) lo mid rfl hlo hIdxLtMid (by omega)
        unfold isPayloadSiteLoop at hRec
        dsimp only [Id.run] at hRec
        rw [loop_forIn_eq] at hRec
        exact hRec
  exact hSearch info.payloadSites.size 0 info.payloadSites.size (by omega) (by omega) hIdx (Nat.le_refl _)

-- `BytePrefix`: append-only byte-preservation relation (lifts all reads from any prefix to the final binary!)

def BytePrefix (a b : ByteArray) : Prop :=
  a.size ≤ b.size ∧ ∀ i, i < a.size → b.get! i = a.get! i

theorem bytePrefix_refl (a : ByteArray) : BytePrefix a a :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem bytePrefix_trans {a b c : ByteArray} (h1 : BytePrefix a b) (h2 : BytePrefix b c) :
    BytePrefix a c :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => by
    have := h1.1
    rw [h2.2 i (by omega), h1.2 i hi]⟩

theorem bytePrefix_append_left (a b : ByteArray) : BytePrefix a (a ++ b) :=
  ⟨by rw [ByteArray.size_append]; omega, fun i hi => ba_get!_append_left a b i hi⟩

theorem bytePrefix_push (a : ByteArray) (v : UInt8) : BytePrefix a (a.push v) :=
  ⟨by rw [ByteArray.size_push]; omega, fun i hi => ba_get!_push_lt a v i hi⟩

theorem bytePrefix_pushU8 (a : ByteArray) (v : UInt8) : BytePrefix a (pushU8 a v) :=
  bytePrefix_push a v

theorem bytePrefix_pushU16LE (a : ByteArray) (v : UInt16) : BytePrefix a (pushU16LE a v) :=
  bytePrefix_trans (bytePrefix_push a _) (bytePrefix_push _ _)

theorem bytePrefix_pushU32LE (a : ByteArray) (v : UInt32) : BytePrefix a (pushU32LE a v) :=
  ⟨by rw [pushU32LE_size]; omega, fun i hi => pushU32LE_get!_lt a v i hi⟩

theorem bytePrefix_pushU64LE (a : ByteArray) (v : UInt64) : BytePrefix a (pushU64LE a v) :=
  ⟨by rw [pushU64LE_size]; omega, fun i hi => pushU64LE_get!_lt a v i hi⟩

theorem bytePrefix_pushZeros (a : ByteArray) (n : Nat) : BytePrefix a (pushZeros a n) :=
  ⟨by rw [ba_size_pushZeros]; omega, fun i hi => ba_get!_pushZeros_left a n i hi⟩

theorem bytePrefix_padToAlign (a : ByteArray) (al : Nat) : BytePrefix a (padToAlign a al) :=
  bytePrefix_pushZeros a _

theorem bytePrefix_readU8 {a b : ByteArray} (h : BytePrefix a b) {off : Nat} {v : UInt8}
    (hr : readU8 a off = .ok v) : readU8 b off = .ok v := by
  have hSz := h.1
  unfold readU8 at hr ⊢
  by_cases hge : off ≥ a.size
  · simp [hge, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hr
  · simp only [hge, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hr
    have hlt : off < a.size := by omega
    simp only [show ¬ (off ≥ b.size) by omega, ↓reduceIte, h.2 off hlt, hr, pure, Except.pure]

theorem bytePrefix_readU32LE {a b : ByteArray} (h : BytePrefix a b) {off : Nat} {v : UInt32}
    (hr : readU32LE a off = .ok v) : readU32LE b off = .ok v := by
  have hSz := h.1
  have hB : off + 4 ≤ a.size := by
    unfold readU32LE at hr
    by_cases hgt : off + 4 > a.size
    · simp [hgt, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hr
    · omega
  rw [readU32LE_localize b a off off (by omega) hB (fun k hk => h.2 (off + k) (by omega))]
  exact hr

theorem bytePrefix_readU64LE {a b : ByteArray} (h : BytePrefix a b) {off : Nat} {v : UInt64}
    (hr : readU64LE a off = .ok v) : readU64LE b off = .ok v := by
  have hSz := h.1
  have hB : off + 8 ≤ a.size := by
    unfold readU64LE at hr
    by_cases hgt : off + 8 > a.size
    · simp [hgt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hr
    · omega
  rw [readU64LE_localize b a off off (by omega) hB (fun k hk => h.2 (off + k) (by omega))]
  exact hr

theorem bytePrefix_readSlice {a b : ByteArray} (h : BytePrefix a b) {off len : Nat} {sl : ByteArray}
    (hr : readSlice a off len = .ok sl) : readSlice b off len = .ok sl := by
  have hSz := h.1
  unfold readSlice at hr ⊢
  by_cases hgt : off + len > a.size
  · simp [hgt, throw, throwThe, MonadExceptOf.throw, Functor.map, Except.map] at hr
  · simp only [hgt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hr
    subst sl
    simp only [show ¬ (off + len > b.size) by omega, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
    apply ba_ext_get!
    · rw [ByteArray.size_extract, ByteArray.size_extract]; omega
    · intro i hi
      have hszE : (b.extract off (off + len)).size = len := by rw [ByteArray.size_extract]; omega
      rw [hszE] at hi
      rw [ba_get!_extract b off (off + len) i (by omega) (by omega),
          ba_get!_extract a off (off + len) i (by omega) (by omega)]
      exact h.2 (off + i) (by omega)

-- Structured layout description of an encoded task stream, bridging `encodeTaskStream` → `validateTaskStream`

def RecListAt (bs : ByteArray) : Nat → List (UInt32 × Array UInt32) → Nat → List Nat → Prop
  | pos, [], endPos, sites => pos = endPos ∧ sites = []
  | pos, (hdr, vals) :: tl, endPos, sites =>
    EncodedRecValid hdr vals ∧
    pos + 4 + 4 * vals.size ≤ bs.size ∧
    readU32LE bs pos = .ok hdr ∧
    ∃ tlSites,
      RecListAt bs (pos + 4 + 4 * vals.size) tl endPos tlSites ∧
      sites = (List.range' 0 vals.size).map (fun i => pos + 4 + 4 * i) ++ tlSites

theorem recListAt_mono {a b : ByteArray} (h : BytePrefix a b)
    {pos endPos : Nat} {recs : List (UInt32 × Array UInt32)} {sites : List Nat}
    (hr : RecListAt a pos recs endPos sites) : RecListAt b pos recs endPos sites := by
  have hSz := h.1
  induction recs generalizing pos sites with
  | nil => exact hr
  | cons r tl ih =>
    rcases r with ⟨hdr, vals⟩
    obtain ⟨hVal, hFit, hRd, tlSites, hTl, hSites⟩ := hr
    exact ⟨hVal, by omega, bytePrefix_readU32LE h hRd, tlSites, ih hTl, hSites⟩

theorem recListAt_bounds_and_sorted {bs : ByteArray} {pos endPos : Nat}
    {recs : List (UInt32 × Array UInt32)} {sites : List Nat}
    (hr : RecListAt bs pos recs endPos sites) :
    pos ≤ endPos ∧
    (∀ s ∈ sites, pos ≤ s ∧ s < endPos) ∧
    sites.Pairwise (· < ·) := by
  induction recs generalizing pos sites with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hr
    exact ⟨Nat.le_refl _, fun _ h => by simp at h, List.Pairwise.nil⟩
  | cons r tl ih =>
    rcases r with ⟨hdr, vals⟩
    obtain ⟨_, _, _, tlSites, hTl, rfl⟩ := hr
    obtain ⟨hLe, hTlB, hTlP⟩ := ih hTl
    have hHeadB : ∀ s ∈ (List.range' 0 vals.size).map (fun i => pos + 4 + 4 * i),
        pos ≤ s ∧ s < pos + 4 + 4 * vals.size := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨i, hi, rfl⟩
      rw [List.mem_range'] at hi
      omega
    have hHeadP : ((List.range' 0 vals.size).map (fun i => pos + 4 + 4 * i)).Pairwise (· < ·) := by
      have hGen : ∀ (len start : Nat), ((List.range' start len).map (fun i => pos + 4 + 4 * i)).Pairwise (· < ·) := by
        intro len
        induction len with
        | zero => intro _; simp [List.range']
        | succ l ihl =>
          intro start
          simp only [List.range', List.map_cons, List.pairwise_cons]
          refine ⟨?_, ihl (start + 1)⟩
          intro y hy
          rcases List.mem_map.mp hy with ⟨j, hj, rfl⟩
          rw [List.mem_range'] at hj; omega
      exact hGen vals.size 0
    refine ⟨by omega, ?_, ?_⟩
    · intro s hs
      simp only [List.mem_append] at hs
      rcases hs with h1 | h2
      · have := hHeadB s h1; omega
      · have := hTlB s h2; omega
    · rw [List.pairwise_append]
      refine ⟨hHeadP, hTlP, fun a ha b hb => ?_⟩
      have := hHeadB a ha; have := hTlB b hb; omega

structure TaskLayout where
  leadZeros : Nat
  startPos : Nat
  totalWords : Nat
  headerWords : Nat
  recs : List (UInt32 × Array UInt32)
  endPos : Nat
  nextPos : Nat
  sites : List Nat

def TaskLayoutAt (bs : ByteArray) (t : TaskLayout) (isLast : Bool) (hasTrailing : Bool) : Prop :=
  t.startPos + 4 * t.totalWords = t.endPos ∧
  t.endPos ≤ bs.size ∧
  t.nextPos = (if !isLast || hasTrailing then alignUp t.endPos taskFrameAlignBytes else t.endPos) ∧
  t.nextPos ≤ bs.size ∧
  9 ≤ t.totalWords ∧ t.totalWords ≤ 0x7ff ∧
  (t.headerWords = 9 ∨ t.headerWords = 10) ∧
  t.headerWords ≤ t.totalWords ∧
  t.leadZeros * 16 ≤ t.startPos ∧
  (∀ i, i < t.leadZeros * 16 → bs.get! (t.startPos - t.leadZeros * 16 + i) = 0) ∧
  (∃ w0, readU32LE bs t.startPos = .ok w0 ∧ ((w0 >>> 16) &&& 0x7ff).toNat = t.totalWords) ∧
  (∃ w8, readU32LE bs (t.startPos + 32) = .ok w8 ∧ (if (w8 &&& 3) == 3 then 10 else 9) = t.headerWords) ∧
  RecListAt bs (t.startPos + 4 * t.headerWords) t.recs t.endPos t.sites ∧
  (∀ i, i < t.nextPos - t.endPos → bs.get! (t.endPos + i) = 0)

theorem taskLayoutAt_mono {a b : ByteArray} (h : BytePrefix a b)
    {t : TaskLayout} {isLast hasTrailing : Bool}
    (ht : TaskLayoutAt a t isLast hasTrailing) : TaskLayoutAt b t isLast hasTrailing := by
  have hSz := h.1
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hLZ, ⟨w0, hw0, hw0v⟩, ⟨w8, hw8, hw8v⟩, hRecs, hPad⟩ := ht
  refine ⟨h1, by omega, h3, by omega, h5, h6, h7, h8, h9, ?_,
    ⟨w0, bytePrefix_readU32LE h hw0, hw0v⟩, ⟨w8, bytePrefix_readU32LE h hw8, hw8v⟩,
    recListAt_mono h hRecs, ?_⟩
  · intro i hi; rw [h.2 _ (by omega)]; exact hLZ i hi
  · intro i hi; rw [h.2 _ (by omega)]; exact hPad i hi

-- Inner `while recPos < taskEnd` loop soundness in `validateTaskStream` (exact `do`-notation match!)

def validateTaskStreamInnerLoop (bs : ByteArray) (cursor taskEnd : Nat)
    (recCount0 : Nat) (barSlots0 : Array UInt8) (payloadSites0 : Array Nat) (pos : Nat) :
    Except String (Nat × Array UInt8 × Array Nat × Nat) := do
  let mut recordCount := recCount0
  let mut barSlots := barSlots0
  let mut payloadSites := payloadSites0
  let mut recPos := pos
  while recPos < taskEnd do
    if recPos + 4 > taskEnd then
      throw s!"task at {toHex cursor}: truncated register record header at {toHex recPos}"
    let h ← readU32LE bs recPos
    recPos := recPos + 4
    let base := (h &&& 0x7fff).toNat
    let isBitmask := ((h >>> 31) &&& 1) == 1
    let count ←
      if isBitmask then
        let mask := ((h >>> 15) &&& 0xffff).toUInt16
        if !isAllowedRegWord base then
          throw s!"task at {toHex cursor}, bitmask record: base register word {toHex base} (byte {toHex (base * 4)}) outside allowed blocks"
        for i in [:16] do
          if ((mask.toNat >>> i) &&& 1) == 1 then
            let reg := base + i + 1
            if !isAllowedRegWord reg then
              throw s!"task at {toHex cursor}, bitmask record: register word {toHex reg} (byte {toHex (reg * 4)}) outside allowed blocks"
        pure (1 + popcount16 mask)
      else
        let cnt := (((h >>> 15) &&& 0x3f).toNat) + 1
        for i in [:cnt] do
          let reg := base + i
          if !isAllowedRegWord reg then
            throw s!"task at {toHex cursor}, sequential record: register word {toHex reg} (byte {toHex (reg * 4)}) outside allowed blocks"
        if ((h >>> 29) &&& 1) == 1 then
          let slot := ((h >>> 23) &&& 0x3f).toUInt8
          if !barSlots.contains slot then
            barSlots := barSlots.push slot
        pure cnt
    if recPos + 4 * count > taskEnd then
      throw s!"task at {toHex cursor}: register record at {toHex (recPos - 4)} payload ({count} words) overruns task end {toHex taskEnd}"
    for i in [:count] do
      payloadSites := payloadSites.push (recPos + 4 * i)
    recPos := recPos + 4 * count
    recordCount := recordCount + 1
  pure (recordCount, barSlots, payloadSites, recPos)

theorem validateTaskStream_inner_loop
    (bs : ByteArray) (cursor taskEnd : Nat)
    (recs : List (UInt32 × Array UInt32)) (pos : Nat) (sites : List Nat)
    (recCount0 : Nat) (barSlots0 : Array UInt8) (payloadSites0 : Array Nat)
    (hRecs : RecListAt bs pos recs taskEnd sites) :
    ∃ barSlots1,
      validateTaskStreamInnerLoop bs cursor taskEnd recCount0 barSlots0 payloadSites0 pos =
        .ok (recCount0 + recs.length, barSlots1, payloadSites0 ++ sites.toArray, taskEnd) := by
  have hPushSites : ∀ (basePos len start : Nat) (acc : Array Nat),
      forIn (m := Except String) (List.range' start len) acc
        (fun i ps => Except.ok (ForInStep.yield (ps.push (basePos + 4 * i)))) =
      .ok (acc ++ ((List.range' start len).map (fun i => basePos + 4 * i)).toArray) := by
    intro basePos len
    induction len with
    | zero => intro _ acc; simp [List.range', List.forIn_nil, pure, Except.pure, Array.append_empty]
    | succ l ihl =>
      intro start acc
      simp only [List.range', List.forIn_cons, List.map_cons, bind, Except.bind]
      rw [ihl (start + 1) (acc.push (basePos + 4 * start))]
      congr 1; apply Array.toList_inj.mp
      simp only [Array.toList_append, Array.toList_push, List.append_assoc, List.singleton_append]
  induction recs generalizing pos sites recCount0 barSlots0 payloadSites0 with
  | nil =>
    obtain ⟨rfl, rfl⟩ := hRecs
    refine ⟨barSlots0, ?_⟩
    unfold validateTaskStreamInnerLoop
    dsimp only
    rw [loop_forIn_eq, Lean.Loop.forIn_eq_of_monadTail]
    simp [bind, Except.bind, pure, Except.pure]
  | cons r tl ih =>
    rcases r with ⟨hdr, vals⟩
    obtain ⟨hVal, hFit, hRd, tlSites, hTl, rfl⟩ := hRecs
    have hTlLe := (recListAt_bounds_and_sorted hTl).1
    unfold validateTaskStreamInnerLoop
    dsimp only
    rw [loop_forIn_eq, Lean.Loop.forIn_eq_of_monadTail]
    simp only [show pos < taskEnd by omega, show ¬ (pos + 4 > taskEnd) by omega,
      ↓reduceIte, hRd, bind, except_bind_ok_val, Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
    unfold EncodedRecValid at hVal
    by_cases hBm : ((hdr >>> 31) &&& 1) == 1
    · simp only [hBm, ↓reduceIte] at hVal ⊢
      obtain ⟨hBaseOk, hMaskOk, hSzEq⟩ := hVal
      simp only [hBaseOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [except_forIn_range_unit_ok 0 16 _ (fun i _ hi => by
        by_cases hb : (((((hdr >>> 15) &&& 0xffff).toUInt16).toNat >>> i) &&& 1) == 1
        · simp only [hb, hMaskOk i (by omega) hb, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, pure, Except.pure])]
      simp only [← hSzEq, show ¬ (pos + 4 + 4 * vals.size > taskEnd) by omega, ↓reduceIte,
        pure, Except.pure, except_bind_ok_val]
      rw [hPushSites (pos + 4) vals.size 0 payloadSites0]
      simp only [except_bind_ok_val, except_bind_eta4]
      obtain ⟨bs1, hRec⟩ := ih (pos + 4 + 4 * vals.size) tlSites (recCount0 + 1) barSlots0
        (payloadSites0 ++ ((List.range' 0 vals.size).map (fun i => pos + 4 + 4 * i)).toArray) hTl
      unfold validateTaskStreamInnerLoop at hRec
      dsimp only at hRec
      rw [loop_forIn_eq] at hRec
      simp only [bind, pure, Except.pure, except_bind_ok_val, except_bind_eta4,
        Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at hRec
      refine ⟨bs1, ?_⟩
      rw [hRec]
      congr 1
      simp only [List.length_cons, Prod.mk.injEq]
      refine ⟨by omega, trivial, ?_, trivial⟩
      apply Array.toList_inj.mp
      simp only [Array.toList_append, List.append_assoc]
    · simp only [hBm, Bool.false_eq_true, ↓reduceIte] at hVal ⊢
      obtain ⟨hSeqOk, hSzEq⟩ := hVal
      rw [except_forIn_range_unit_ok 0 ((((hdr >>> 15) &&& 0x3f).toNat) + 1) _ (fun i _ hi => by
        simp only [hSeqOk i (by omega), Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, Except.pure])]
      simp only [pure, Except.pure, except_bind_ok_val]
      by_cases hBar : (((hdr >>> 29) &&& 1) == 1) = true
      · simp only [hBar, ↓reduceIte]
        by_cases hCont : (!barSlots0.contains ((hdr >>> 23) &&& 0x3f).toUInt8) = true
        · simp only [hCont, ↓reduceIte, ← hSzEq, show ¬ (pos + 4 + 4 * vals.size > taskEnd) by omega]
          rw [hPushSites (pos + 4) vals.size 0 payloadSites0]
          simp only [except_bind_ok_val, except_bind_eta4]
          obtain ⟨bs1, hRec⟩ := ih (pos + 4 + 4 * vals.size) tlSites (recCount0 + 1)
            (barSlots0.push ((hdr >>> 23) &&& 0x3f).toUInt8)
            (payloadSites0 ++ ((List.range' 0 vals.size).map (fun i => pos + 4 + 4 * i)).toArray) hTl
          unfold validateTaskStreamInnerLoop at hRec; dsimp only at hRec; rw [loop_forIn_eq] at hRec
          simp only [bind, pure, Except.pure, except_bind_ok_val, except_bind_eta4,
            Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at hRec
          refine ⟨bs1, ?_⟩
          rw [hRec]; congr 1; simp only [List.length_cons, Prod.mk.injEq]
          refine ⟨by omega, trivial, ?_, trivial⟩
          apply Array.toList_inj.mp; simp only [Array.toList_append, List.append_assoc]
        · have hContF := Bool.eq_false_iff.mpr hCont
          simp only [hContF, Bool.false_eq_true, ↓reduceIte, ← hSzEq, show ¬ (pos + 4 + 4 * vals.size > taskEnd) by omega]
          rw [hPushSites (pos + 4) vals.size 0 payloadSites0]
          simp only [except_bind_ok_val, except_bind_eta4]
          obtain ⟨bs1, hRec⟩ := ih (pos + 4 + 4 * vals.size) tlSites (recCount0 + 1) barSlots0
            (payloadSites0 ++ ((List.range' 0 vals.size).map (fun i => pos + 4 + 4 * i)).toArray) hTl
          unfold validateTaskStreamInnerLoop at hRec; dsimp only at hRec; rw [loop_forIn_eq] at hRec
          simp only [bind, pure, Except.pure, except_bind_ok_val, except_bind_eta4,
            Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at hRec
          refine ⟨bs1, ?_⟩
          rw [hRec]; congr 1; simp only [List.length_cons, Prod.mk.injEq]
          refine ⟨by omega, trivial, ?_, trivial⟩
          apply Array.toList_inj.mp; simp only [Array.toList_append, List.append_assoc]
      · have hBarF := Bool.eq_false_iff.mpr hBar
        simp only [hBarF, Bool.false_eq_true, ↓reduceIte, ← hSzEq, show ¬ (pos + 4 + 4 * vals.size > taskEnd) by omega]
        rw [hPushSites (pos + 4) vals.size 0 payloadSites0]
        simp only [except_bind_ok_val, except_bind_eta4]
        obtain ⟨bs1, hRec⟩ := ih (pos + 4 + 4 * vals.size) tlSites (recCount0 + 1) barSlots0
          (payloadSites0 ++ ((List.range' 0 vals.size).map (fun i => pos + 4 + 4 * i)).toArray) hTl
        unfold validateTaskStreamInnerLoop at hRec; dsimp only at hRec; rw [loop_forIn_eq] at hRec
        simp only [bind, pure, Except.pure, except_bind_ok_val, except_bind_eta4,
          Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at hRec
        refine ⟨bs1, ?_⟩
        rw [hRec]; congr 1; simp only [List.length_cons, Prod.mk.injEq]
        refine ⟨by omega, trivial, ?_, trivial⟩
        apply Array.toList_inj.mp; simp only [Array.toList_append, List.append_assoc]

-- Outer `while cursor < bs.size` loop & full `encodeTaskStream_validateTaskStream_roundTrip`

def TaskLayoutsChain (bs : ByteArray) (hasTrailing : Bool) : Nat → List TaskLayout → Nat → Nat → Nat → List Nat → Prop
  | pos, [], endPos, totalRecs, totalLim, sites =>
    pos = endPos ∧ totalRecs = 0 ∧ totalLim = 0 ∧ sites = []
  | pos, t :: tl, endPos, totalRecs, totalLim, sites =>
    t.startPos = pos + t.leadZeros * 16 ∧
    TaskLayoutAt bs t tl.isEmpty hasTrailing ∧
    ∃ tlRecs tlLim tlSites,
      TaskLayoutsChain bs hasTrailing t.nextPos tl endPos tlRecs tlLim tlSites ∧
      totalRecs = t.recs.length + tlRecs ∧
      totalLim = (t.endPos - (t.startPos + 4 * t.headerWords)) / 8 + tlLim ∧
      sites = t.sites ++ tlSites

theorem taskLayoutsChain_mono {a b : ByteArray} (h : BytePrefix a b)
    {hasTrailing : Bool} {pos endPos totalRecs totalLim : Nat} {ts : List TaskLayout} {sites : List Nat}
    (hc : TaskLayoutsChain a hasTrailing pos ts endPos totalRecs totalLim sites) :
    TaskLayoutsChain b hasTrailing pos ts endPos totalRecs totalLim sites := by
  induction ts generalizing pos totalRecs totalLim sites with
  | nil => exact hc
  | cons t tl ih =>
    obtain ⟨hSt, hAt, tlRecs, tlLim, tlSites, hTl, hR, hL, hS⟩ := hc
    exact ⟨hSt, taskLayoutAt_mono h hAt, tlRecs, tlLim, tlSites, ih hTl, hR, hL, hS⟩

theorem taskLayoutsChain_bounds_and_sorted {bs : ByteArray} {hasTrailing : Bool}
    {pos endPos r l : Nat} {ts : List TaskLayout} {sites : List Nat}
    (hc : TaskLayoutsChain bs hasTrailing pos ts endPos r l sites) :
    pos ≤ endPos ∧
    (∀ s ∈ sites, pos ≤ s ∧ s < endPos) ∧
    sites.Pairwise (· < ·) := by
  induction ts generalizing pos r l sites with
  | nil =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hc
    exact ⟨Nat.le_refl _, fun _ h => by simp at h, List.Pairwise.nil⟩
  | cons t tl ih =>
    obtain ⟨hSt, hAt, tlRecs, tlLim, tlSites, hTl, _, _, rfl⟩ := hc
    obtain ⟨hEndEq, _, hNextEq, _, _, _, _, _, _, _, _, _, hRecs, _⟩ := hAt
    obtain ⟨hRecLe, hSitesB, hSitesP⟩ := recListAt_bounds_and_sorted hRecs
    obtain ⟨hTlLe, hTlB, hTlP⟩ := ih hTl
    have hEndLeNext : t.endPos ≤ t.nextPos := by
      rw [hNextEq]; split
      · exact alignUp_ge_local _ _
      · exact Nat.le_refl _
    refine ⟨by omega, ?_, ?_⟩
    · intro s hs
      simp only [List.mem_append] at hs
      rcases hs with h1 | h2
      · have := hSitesB s h1; omega
      · have := hTlB s h2; omega
    · rw [List.pairwise_append]
      refine ⟨hSitesP, hTlP, fun a ha b hb => ?_⟩
      have := hSitesB a ha; have := hTlB b hb; omega

theorem encodeTaskStream_produces_chain (target : Target) (stream : TaskStream) (enc : EncodedTaskStream)
    (hEnc : encodeTaskStream target stream = .ok enc) :
    let hasTrailing : Bool := decide (stream.trailingZeroBlocks > 0)
    16 ≤ enc.bytes.size ∧ enc.bytes.size ≤ maxTextSize ∧ enc.bytes.size % 4 = 0 ∧
    target.profile.isValidPrologue stream.prologue = true ∧
    (target.profile.requireTightEnd = true → stream.trailingZeroBlocks = 0) ∧
    stream.tasks.size ≥ 1 ∧
    enc.taskCount = stream.tasks.size ∧
    readU32LE enc.bytes 0 = .ok stream.prologue ∧
    (∀ i, i < 12 → enc.bytes.get! (4 + i) = 0) ∧
    ∃ (ts : List TaskLayout) (tasksEnd : Nat),
      ts.length = stream.tasks.size ∧
      TaskLayoutsChain enc.bytes hasTrailing 16 ts tasksEnd enc.recordCount enc.recordLimit
        ((enc.payloadSites.map (fun (_, _, _, off) => off)).toList) ∧
      enc.bytes.size = tasksEnd + stream.trailingZeroBlocks * 16 ∧
      (∀ i, i < stream.trailingZeroBlocks * 16 → enc.bytes.get! (tasksEnd + i) = 0) := by
  intro hasTrailing
  unfold encodeTaskStream at hEnc
  cases hProl : target.profile.isValidPrologue stream.prologue with
  | false =>
    simp only [hProl, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, except_err_bind] at hEnc
    cases hEnc
  | true =>
    simp only [hProl, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEnc
    by_cases hTight : (target.profile.requireTightEnd && (stream.trailingZeroBlocks != 0)) = true
    · simp only [hTight, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, except_err_bind] at hEnc
      cases hEnc
    · have hTightF : (target.profile.requireTightEnd && (stream.trailingZeroBlocks != 0)) = false :=
        Bool.eq_false_iff.mpr hTight
      simp only [hTightF, Bool.false_eq_true, ↓reduceIte] at hEnc
      have hTightImpl : target.profile.requireTightEnd = true → stream.trailingZeroBlocks = 0 := by
        intro hr
        simp only [hr, Bool.true_and, bne_eq_false_iff_eq] at hTightF
        exact hTightF
      by_cases hEmp : stream.tasks.isEmpty = true
      · simp only [hEmp, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, except_err_bind] at hEnc
        cases hEnc
      · have hEmpF : stream.tasks.isEmpty = false := Bool.eq_false_iff.mpr hEmp
        simp only [hEmpF, Bool.false_eq_true, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at hEnc
        have hTasksPos : stream.tasks.size ≥ 1 := by
          have : stream.tasks.size ≠ 0 := by simpa [Array.isEmpty] using hEmpF
          omega
        let out0 := pushZeros (pushU32LE ByteArray.empty stream.prologue) 12
        have hOut0Sz : out0.size = 16 := by simp [out0, ba_size_pushZeros, pushU32LE_size]
        have hOut0Prol : readU32LE out0 0 = .ok stream.prologue :=
          bytePrefix_readU32LE (bytePrefix_pushZeros _ 12) (readU32LE_pushU32LE ByteArray.empty stream.prologue)
        have hOut0Zeros : ∀ i, i < 12 → out0.get! (4 + i) = 0 := by
          intro i hi
          exact ba_get!_pushZeros_right (pushU32LE ByteArray.empty stream.prologue) 12 (4 + i)
            (by rw [pushU32LE_size]; simp) (by rw [pushU32LE_size]; simp; omega)
        have hPushHdrTail : ∀ (hdr : Array UInt32) (len start : Nat) (acc : ByteArray),
            start + len ≤ hdr.size →
            ∃ res,
              forIn (m := Except String) (List.range' start len) acc
                (fun hi o => pure (.yield (pushU32LE o hdr[hi]!))) = .ok res ∧
              BytePrefix acc res ∧ res.size = acc.size + 4 * len ∧
              (∀ k, k < len → readU32LE res (acc.size + 4 * k) = .ok hdr[start + k]!) := by
          intro hdr len
          induction len with
          | zero =>
            intro start acc _
            exact ⟨acc, rfl, bytePrefix_refl acc, by omega, fun _ h => by omega⟩
          | succ l ih =>
            intro start acc hB
            simp only [List.range', List.forIn_cons, pure, Except.pure, bind, Except.bind]
            obtain ⟨res, hRes, hPre, hSz, hRd⟩ := ih (start + 1) (pushU32LE acc hdr[start]!) (by omega)
            refine ⟨res, hRes, bytePrefix_trans (bytePrefix_pushU32LE acc _) hPre, by rw [hSz, pushU32LE_size]; omega, ?_⟩
            intro k hk
            by_cases hk0 : k = 0
            · subst k; simpa using bytePrefix_readU32LE hPre (readU32LE_pushU32LE acc hdr[start]!)
            · have := hRd (k - 1) (by omega)
              rw [pushU32LE_size] at this
              have h1 : acc.size + 4 + 4 * (k - 1) = acc.size + 4 * k := by omega
              have h2 : start + 1 + (k - 1) = start + k := by omega
              rwa [h1, h2] at this
        have hEncRecs : ∀ (recs : Array RegRecord) (len start : Nat) (acc : Array (UInt32 × Array UInt32)) (rw0 : Nat)
            (res : Array (UInt32 × Array UInt32) × Nat),
            start + len ≤ recs.size →
            forIn (m := Except String) (List.range' start len) (acc, rw0) (fun ri st => do
              let enc ← encodeRegRecord recs[ri]!
              pure (.yield (st.1.push enc, st.2 + 1 + enc.2.size))) = .ok res →
            ∃ added : List (UInt32 × Array UInt32),
              res.1 = acc ++ added.toArray ∧
              res.2 = rw0 + (added.map (fun p => 1 + p.2.size)).sum ∧
              (∀ p ∈ added, EncodedRecValid p.1 p.2) := by
          intro recs len
          induction len with
          | zero =>
            intro start acc rw0 res _ hF
            simp only [List.range', List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hF
            subst res; exact ⟨[], by simp, by simp, fun _ h => by simp at h⟩
          | succ l ih =>
            intro start acc rw0 res hB hF
            simp only [List.range', List.forIn_cons] at hF
            cases he : encodeRegRecord recs[start]! with
            | error e => simp [he, bind, Except.bind] at hF
            | ok p =>
              have hVal := encodeRegRecord_valid recs[start]! p.1 p.2 he
              simp only [he, bind, Except.bind] at hF
              obtain ⟨added, hA, hW, hAll⟩ := ih (start + 1) (acc.push p) (rw0 + 1 + p.2.size) res (by omega) hF
              refine ⟨p :: added, ?_, ?_, ?_⟩
              · rw [hA]; apply Array.toList_inj.mp
                simp only [Array.toList_append, Array.toList_push, List.append_assoc, List.singleton_append]
              · simp only [List.map_cons, List.sum_cons]; omega
              · intro q hq; simp only [List.mem_cons] at hq
                rcases hq with rfl | ht
                · exact hVal
                · exact hAll q ht
        have hPushVals : ∀ (ti ri : Nat) (vals : Array UInt32) (len start : Nat) (o0 : ByteArray) (s0 : Array (Nat × Nat × Nat × Nat)),
            start + len ≤ vals.size →
            ∃ res,
              forIn (m := Except String) (List.range' start len) (o0, s0)
                (fun pi st => pure (.yield (pushU32LE st.1 vals[pi]!, st.2.push (ti, ri, pi, st.1.size)))) = .ok res ∧
              BytePrefix o0 res.1 ∧ res.1.size = o0.size + 4 * len ∧
              (res.2.map (fun (_, _, _, off) => off)).toList =
                (s0.map (fun (_, _, _, off) => off)).toList ++ (List.range' 0 len).map (fun i => o0.size + 4 * i) := by
          intro ti ri vals len
          induction len with
          | zero =>
            intro start o0 s0 _
            exact ⟨(o0, s0), rfl, bytePrefix_refl o0, by simp, by simp [List.range']⟩
          | succ l ih =>
            intro start o0 s0 hB
            simp only [List.range', List.forIn_cons, pure, Except.pure, bind, Except.bind]
            obtain ⟨res, hRes, hPre, hSz, hSites⟩ := ih (start + 1) (pushU32LE o0 vals[start]!) (s0.push (ti, ri, start, o0.size)) (by omega)
            refine ⟨res, hRes, bytePrefix_trans (bytePrefix_pushU32LE o0 _) hPre, by rw [hSz, pushU32LE_size]; omega, ?_⟩
            rw [hSites]
            have hMapPush : ((s0.push (ti, ri, start, o0.size)).map (fun (_, _, _, off) => off)).toList =
                (s0.map (fun (_, _, _, off) => off)).toList ++ [o0.size] := by
              simp [Array.map_push]
            rw [hMapPush, pushU32LE_size]
            have hShift : (List.range' 0 l).map (fun i => o0.size + 4 + 4 * i) =
                (List.range' 1 l).map (fun i => o0.size + 4 * i) := by
              have hGen : ∀ (k a : Nat), (List.range' a k).map (fun i => o0.size + 4 + 4 * i) =
                  (List.range' (a + 1) k).map (fun i => o0.size + 4 * i) := by
                intro k; induction k with
                | zero => intro _; rfl
                | succ k ihk =>
                  intro a; simp only [List.range', List.map_cons, ihk (a + 1)]
                  congr 1; omega
              exact hGen l 0
            simp only [List.map_cons, Nat.mul_zero, Nat.add_zero, List.append_assoc, List.singleton_append, hShift]
        have hEmitRecs : ∀ (ti : Nat) (encRecs : Array (UInt32 × Array UInt32)) (len start : Nat)
            (o0 : ByteArray) (rc0 : Nat) (s0 : Array (Nat × Nat × Nat × Nat)),
            start + len ≤ encRecs.size →
            (∀ k, start ≤ k → k < start + len → EncodedRecValid encRecs[k]!.1 encRecs[k]!.2) →
            let recSlice := (List.range' start len).map (fun k => encRecs[k]!)
            ∃ res,
              forIn (m := Except String) (List.range' start len) (o0, rc0, s0)
                (fun ri st => do
                  let pv ← forIn (m := Except String) (List.range' 0 encRecs[ri]!.2.size) (pushU32LE st.1 encRecs[ri]!.1, st.2.2)
                    (fun pi pst => pure (.yield (pushU32LE pst.1 encRecs[ri]!.2[pi]!, pst.2.push (ti, ri, pi, pst.1.size))))
                  pure (.yield (pv.1, st.2.1 + 1, pv.2))) = .ok res ∧
              BytePrefix o0 res.1 ∧
              res.1.size = o0.size + 4 * (recSlice.map (fun p => 1 + p.2.size)).sum ∧
              res.2.1 = rc0 + len ∧
              ∃ newSites : List Nat,
                RecListAt res.1 o0.size recSlice res.1.size newSites ∧
                (res.2.2.map (fun (_, _, _, off) => off)).toList =
                  (s0.map (fun (_, _, _, off) => off)).toList ++ newSites := by
          intro ti encRecs len
          induction len with
          | zero =>
            intro start o0 rc0 s0 _ _
            exact ⟨(o0, rc0, s0), rfl, bytePrefix_refl o0, by simp [List.range'], by simp, [], ⟨rfl, rfl⟩, by simp⟩
          | succ l ih =>
            intro start o0 rc0 s0 hB hAllV
            let hdr := encRecs[start]!.1
            let vals := encRecs[start]!.2
            have hV0 := hAllV start (by omega) (by omega)
            obtain ⟨pvRes, hPVEq, hPVPre, hPVSz, hPVSites⟩ := hPushVals ti start vals vals.size 0 (pushU32LE o0 hdr) s0 (by omega)
            obtain ⟨res, hResEq, hPreTl, hSzTl, hRcTl, tlSites, hRecTl, hSitesTl⟩ :=
              ih (start + 1) pvRes.1 (rc0 + 1) pvRes.2 (by omega) (fun k hk1 hk2 => hAllV k (by omega) (by omega))
            have hPre0ToPv : BytePrefix o0 pvRes.1 := bytePrefix_trans (bytePrefix_pushU32LE o0 hdr) hPVPre
            have hPre0ToEnd : BytePrefix o0 res.1 := bytePrefix_trans hPre0ToPv hPreTl
            have hPvSz' : pvRes.1.size = o0.size + 4 + 4 * vals.size := by
              rw [hPVSz, pushU32LE_size]
            have hRdHdr : readU32LE res.1 o0.size = .ok hdr :=
              bytePrefix_readU32LE (bytePrefix_trans hPVPre hPreTl) (readU32LE_pushU32LE o0 hdr)
            refine ⟨res, ?_, hPre0ToEnd, ?_, by omega,
              (List.range' 0 vals.size).map (fun i => o0.size + 4 + 4 * i) ++ tlSites, ?_, ?_⟩
            · simp only [List.range', List.forIn_cons]
              dsimp only [hdr, vals] at hPVEq
              rw [hPVEq]; simp only [bind, Except.bind, pure, Except.pure]
              exact hResEq
            · simp only [List.range', List.map_cons, List.sum_cons]
              dsimp only [vals] at hPvSz'
              rw [hSzTl, hPvSz']; simp only [Nat.mul_add, Nat.mul_one]; omega
            · simp only [List.range', List.map_cons]
              have hFit0 : o0.size + 4 + 4 * vals.size ≤ res.1.size := by rw [hSzTl, hPvSz']; omega
              refine ⟨hV0, hFit0, hRdHdr, tlSites, ?_, rfl⟩
              rwa [hPvSz'] at hRecTl
            · rw [hSitesTl, hPVSites, pushU32LE_size, List.append_assoc]
        let taskBody : Nat → ByteArray × Nat × Nat × Array (Nat × Nat × Nat × Nat) →
            Except String (ForInStep (ByteArray × Nat × Nat × Array (Nat × Nat × Nat × Nat))) :=
          fun ti (out, totalRecords, totalRecordLimit, sites) => do
            let task := stream.tasks[ti]!
            let mut out := out
            if task.leadingZeroBlocks > 0 then
              out := pushZeros out (task.leadingZeroBlocks * 16)
            if task.header.size != 9 && task.header.size != 10 then
              throw s!"task {ti}: header must have 9 or 10 words, got {task.header.size}"
            let w8 := task.header[8]!
            let is10 := (w8 &&& 3) == 3
            if task.header.size == 9 && is10 then
              throw s!"task {ti}: 9-word header must not have (word[8] & 3) == 3"
            if task.header.size == 10 && !is10 then
              throw s!"task {ti}: 10-word header must have (word[8] & 3) == 3"
            let mut encodedRecs : Array (UInt32 × Array UInt32) := #[]
            let mut recWords := 0
            for ri in [:task.records.size] do
              let enc ← encodeRegRecord task.records[ri]!
              encodedRecs := encodedRecs.push enc
              recWords := recWords + 1 + enc.2.size
            let totalWords := task.header.size + recWords
            if totalWords < 9 || totalWords > 0x7ff then
              throw s!"task {ti}: total word count {totalWords} out of range 9..{0x7ff}"
            let w0Cleared := task.header[0]! &&& (~~~((0x7ff : UInt32) <<< 16))
            let w0 := w0Cleared ||| ((totalWords.toUInt32 &&& 0x7ff) <<< 16)
            out := pushU32LE out w0
            for hi in [1 : task.header.size] do
              out := pushU32LE out task.header[hi]!
            let recStart := out.size
            let mut totalRecords := totalRecords
            let mut sites := sites
            for ri in [:encodedRecs.size] do
              let (hdr, vals) := encodedRecs[ri]!
              out := pushU32LE out hdr
              for pi in [:vals.size] do
                let payloadOff := out.size
                sites := sites.push (ti, ri, pi, payloadOff)
                out := pushU32LE out vals[pi]!
              totalRecords := totalRecords + 1
            let taskEnd := out.size
            let totalRecordLimit := totalRecordLimit + (taskEnd - recStart) / 8
            let isLast := ti + 1 == stream.tasks.size
            if !isLast || stream.trailingZeroBlocks > 0 then
              out := padToAlign out 16
            pure (.yield (out, totalRecords, totalRecordLimit, sites))
        have hTaskLoop : ∀ (len start : Nat) (o0 : ByteArray) (r0 l0 : Nat) (s0 : Array (Nat × Nat × Nat × Nat))
            (res : ByteArray × Nat × Nat × Array (Nat × Nat × Nat × Nat)),
            start + len = stream.tasks.size →
            forIn (m := Except String) (List.range' start len) (o0, r0, l0, s0) taskBody = .ok res →
            BytePrefix o0 res.1 ∧
            ∃ (ts : List TaskLayout) (newSites : List Nat),
              ts.length = len ∧
              TaskLayoutsChain res.1 hasTrailing o0.size ts res.1.size (res.2.1 - r0) (res.2.2.1 - l0) newSites ∧
              r0 ≤ res.2.1 ∧ l0 ≤ res.2.2.1 ∧
              (res.2.2.2.map (fun (_, _, _, off) => off)).toList =
                (s0.map (fun (_, _, _, off) => off)).toList ++ newSites := by
          intro len
          induction len with
            | zero =>
              intro start o0 r0 l0 s0 res _ hF
              simp only [List.range', List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hF
              subst res; dsimp only
              exact ⟨bytePrefix_refl o0, [], [], rfl, ⟨rfl, Nat.sub_self _, Nat.sub_self _, rfl⟩,
                Nat.le_refl _, Nat.le_refl _, by simp⟩
            | succ l ih =>
              intro start o0 r0 l0 s0 res hB hF
              simp only [List.range', List.forIn_cons] at hF
              let task := stream.tasks[start]!
              let oLZ := if task.leadingZeroBlocks > 0 then pushZeros o0 (task.leadingZeroBlocks * 16) else o0
              have hLZPre : BytePrefix o0 oLZ := by
                dsimp only [oLZ]; split
                · exact bytePrefix_pushZeros o0 _
                · exact bytePrefix_refl o0
              have hLZSz : oLZ.size = o0.size + task.leadingZeroBlocks * 16 := by
                dsimp only [oLZ]; split
                · exact ba_size_pushZeros o0 _
                · omega
              have hLZZeros : ∀ i, i < task.leadingZeroBlocks * 16 → oLZ.get! (o0.size + i) = 0 := by
                intro i hi; dsimp only [oLZ]; split
                · exact ba_get!_pushZeros_right o0 _ (o0.size + i) (by omega) (by omega)
                · omega
              have hTaskBodyCollapse : taskBody start (o0, r0, l0, s0) = (do
                  if task.header.size != 9 && task.header.size != 10 then
                    throw s!"task {start}: header must have 9 or 10 words, got {task.header.size}"
                  let w8 := task.header[8]!
                  let is10 := (w8 &&& 3) == 3
                  if task.header.size == 9 && is10 then
                    throw s!"task {start}: 9-word header must not have (word[8] & 3) == 3"
                  if task.header.size == 10 && !is10 then
                    throw s!"task {start}: 10-word header must have (word[8] & 3) == 3"
                  let mut encodedRecs : Array (UInt32 × Array UInt32) := #[]
                  let mut recWords := 0
                  for ri in [:task.records.size] do
                    let enc ← encodeRegRecord task.records[ri]!
                    encodedRecs := encodedRecs.push enc
                    recWords := recWords + 1 + enc.2.size
                  let totalWords := task.header.size + recWords
                  if totalWords < 9 || totalWords > 0x7ff then
                    throw s!"task {start}: total word count {totalWords} out of range 9..{0x7ff}"
                  let w0Cleared := task.header[0]! &&& (~~~((0x7ff : UInt32) <<< 16))
                  let w0 := w0Cleared ||| ((totalWords.toUInt32 &&& 0x7ff) <<< 16)
                  let mut out := pushU32LE oLZ w0
                  for hi in [1 : task.header.size] do
                    out := pushU32LE out task.header[hi]!
                  let recStart := out.size
                  let mut totalRecords := r0
                  let mut sites := s0
                  for ri in [:encodedRecs.size] do
                    let (hdr, vals) := encodedRecs[ri]!
                    out := pushU32LE out hdr
                    for pi in [:vals.size] do
                      let payloadOff := out.size
                      sites := sites.push (start, ri, pi, payloadOff)
                      out := pushU32LE out vals[pi]!
                    totalRecords := totalRecords + 1
                  let taskEnd := out.size
                  let totalRecordLimit := l0 + (taskEnd - recStart) / 8
                  let isLast := start + 1 == stream.tasks.size
                  if !isLast || stream.trailingZeroBlocks > 0 then
                    out := padToAlign out 16
                  pure (.yield (out, totalRecords, totalRecordLimit, sites))) := by
                dsimp only [taskBody, oLZ, task]
                by_cases hLZ0 : stream.tasks[start]!.leadingZeroBlocks > 0 <;> simp only [hLZ0, ↓reduceIte]
              rw [hTaskBodyCollapse] at hF
              by_cases hHdrBad : ((task.header.size != 9) && (task.header.size != 10)) = true
              · simp only [hHdrBad, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, except_err_bind] at hF
                cases hF
              · have hHdrBadF := Bool.eq_false_iff.mpr hHdrBad
                simp only [hHdrBadF, Bool.false_eq_true, ↓reduceIte] at hF
                have hHdrSz : task.header.size = 9 ∨ task.header.size = 10 := by
                  simp only [Bool.and_eq_true, bne_iff_ne, not_and] at hHdrBad
                  by_cases h9 : task.header.size = 9
                  · exact Or.inl h9
                  · right; by_cases h10 : task.header.size = 10
                    · exact h10
                    · exact absurd h10 (hHdrBad h9)
                let w8 := task.header[8]!
                let is10 := (w8 &&& 3) == 3
                by_cases h9Bad : ((task.header.size == 9) && ((task.header[8]! &&& 3) == 3)) = true
                · simp only [h9Bad, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, except_err_bind] at hF
                  cases hF
                · have h9BadF := Bool.eq_false_iff.mpr h9Bad
                  simp only [h9BadF, Bool.false_eq_true, ↓reduceIte] at hF
                  by_cases h10Bad : ((task.header.size == 10) && !((task.header[8]! &&& 3) == 3)) = true
                  · simp only [h10Bad, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, except_err_bind] at hF
                    cases hF
                  · have h10BadF := Bool.eq_false_iff.mpr h10Bad
                    simp only [h10BadF, Bool.false_eq_true, ↓reduceIte,
                      Std.Legacy.Range.forIn_eq_forIn_range', range_size_sub, Nat.sub_zero] at hF
                    have hW8Matches : (if (w8 &&& 3) == 3 then 10 else 9) = task.header.size := by
                      rcases hHdrSz with h9 | h10
                      · simp only [h9, beq_self_eq_true, Bool.true_and] at h9Bad
                        have hW8F : ((w8 &&& 3) == 3) = false := Bool.eq_false_iff.mpr h9Bad
                        rw [hW8F]; simp [h9]
                      · simp only [h10, beq_self_eq_true, Bool.true_and, Bool.not_eq_true'] at h10Bad
                        cases hc : ((w8 &&& 3) == 3)
                        · simp [w8] at hc; simp [hc] at h10Bad
                        · simp [h10]
                    cases hRecLoop : forIn (m := Except String) (List.range' 0 task.records.size) (#[], 0)
                        (fun ri st => do
                          let enc ← encodeRegRecord task.records[ri]!
                          pure (.yield (st.1.push enc, st.2 + 1 + enc.2.size))) with
                    | error e =>
                      rw [hRecLoop] at hF; simp only [except_err_bind] at hF; cases hF
                    | ok recPair =>
                      obtain ⟨addedRecs, hRecsEq, hRecWordsEq, hRecsValid⟩ :=
                        hEncRecs task.records task.records.size 0 #[] 0 recPair (by omega) hRecLoop
                      rw [hRecLoop] at hF
                      simp only [bind, Except.bind] at hF
                      let totalWords := task.header.size + recPair.2
                      by_cases hTWBad : (decide (task.header.size + recPair.2 < 9) || decide (task.header.size + recPair.2 > 0x7ff)) = true
                      · simp only [hTWBad, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hF
                        cases hF
                      · have hTWBadF := Bool.eq_false_iff.mpr hTWBad
                        simp only [hTWBadF, Bool.false_eq_true, ↓reduceIte] at hF
                        have hTWRange : 9 ≤ totalWords ∧ totalWords ≤ 0x7ff := by
                          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hTWBad; omega
                        let w0 := (task.header[0]! &&& (~~~((0x7ff : UInt32) <<< 16))) ||| ((totalWords.toUInt32 &&& 0x7ff) <<< 16)
                        have hW0Dec := ts_header0_words_decode task.header[0]! totalWords hTWRange.2
                        let oW0 := pushU32LE oLZ w0
                        obtain ⟨oHdr, hOHdrEq, hHTPre, hHTSz, hHTRd⟩ := hPushHdrTail task.header (task.header.size - 1) 1 oW0 (by omega)
                        have hOHdrSz : oHdr.size = oLZ.size + 4 * task.header.size := by
                          rw [hHTSz, pushU32LE_size]; omega
                        have hOHdrW0 : readU32LE oHdr oLZ.size = .ok w0 :=
                          bytePrefix_readU32LE hHTPre (readU32LE_pushU32LE oLZ w0)
                        have hOHdrW8 : readU32LE oHdr (oLZ.size + 32) = .ok w8 := by
                          have := hHTRd 7 (by omega)
                          rw [pushU32LE_size] at this
                          simpa [w8] using this
                        have hRecsLen : recPair.1.size = addedRecs.length := by rw [hRecsEq]; simp
                        have hRecsAllV : ∀ k, 0 ≤ k → k < 0 + recPair.1.size →
                            EncodedRecValid recPair.1[k]!.1 recPair.1[k]!.2 := by
                          intro k _ hk
                          have hk' : k < addedRecs.length := by omega
                          have hmem : recPair.1[k]! ∈ addedRecs := by
                            rw [hRecsEq]; simp only [Array.empty_append]
                            rw [getElem!_pos _ k (by simpa using hk')]
                            exact List.getElem_mem hk'
                          exact hRecsValid _ hmem
                        obtain ⟨erRes, hEREq, hERPre, hERSz, hERRc, tSites, hRecListAt, hSitesTask⟩ :=
                          hEmitRecs start recPair.1 recPair.1.size 0 oHdr r0 s0 (by omega) hRecsAllV
                        have hRecSliceEq : (List.range' 0 recPair.1.size).map (fun k => recPair.1[k]!) = addedRecs := by
                          apply List.ext_getElem
                          · simp [hRecsLen]
                          · intro i h1 h2
                            simp only [List.getElem_map, List.getElem_range', Nat.zero_add]
                            rw [hRecsEq]; simp [getElem!_pos, h2]
                        have hTaskEndSz : erRes.1.size = oLZ.size + 4 * totalWords := by
                          rw [hRecSliceEq, hOHdrSz] at hERSz
                          have h2 : recPair.2 = (addedRecs.map (fun p => 1 + p.2.size)).sum := by simpa using hRecWordsEq
                          dsimp only [totalWords]; omega
                        let isLast : Bool := decide (l = 0)
                        have hIsLastEq : (start + 1 == stream.tasks.size) = isLast := by
                          dsimp only [isLast]
                          by_cases hl0 : l = 0
                          · simp [hl0, show start + 1 = stream.tasks.size by omega]
                          · simp [hl0, show start + 1 ≠ stream.tasks.size by omega]
                        let oNext := if !isLast || hasTrailing then padToAlign erRes.1 16 else erRes.1
                        have hNextPre : BytePrefix erRes.1 oNext := by
                          dsimp only [oNext]; split
                          · exact bytePrefix_padToAlign erRes.1 16
                          · exact bytePrefix_refl erRes.1
                        have hNextSz : oNext.size = if !isLast || hasTrailing then alignUp erRes.1.size taskFrameAlignBytes else erRes.1.size := by
                          dsimp only [oNext, taskFrameAlignBytes]; split
                          · exact ba_size_padToAlign erRes.1 16
                          · rfl
                        have hPadZeros : ∀ i, i < oNext.size - erRes.1.size → oNext.get! (erRes.1.size + i) = 0 := by
                          intro i hi; dsimp only [oNext] at hi ⊢
                          by_cases hc : (!isLast || hasTrailing) = true
                          · simp only [hc, ↓reduceIte] at hi ⊢
                            unfold padToAlign
                            exact ba_get!_pushZeros_right erRes.1 _ (erRes.1.size + i) (by omega)
                              (by rw [ba_size_padToAlign] at hi; have := alignUp_ge_local erRes.1.size 16; omega)
                          · have hcF := Bool.eq_false_iff.mpr hc
                            simp only [hcF, Bool.false_eq_true, ↓reduceIte] at hi; omega
                        have hStepBind : forIn (m := Except String) (List.range' (start + 1) l)
                            (oNext, erRes.2.1, l0 + (erRes.1.size - oHdr.size) / 8, erRes.2.2) taskBody = .ok res := by
                          have hHasTr : decide (stream.trailingZeroBlocks > 0) = hasTrailing := rfl
                          dsimp only [oLZ, oW0, w0, totalWords, task] at hOHdrEq hEREq
                          rw [hOHdrEq] at hF
                          dsimp only at hF
                          simp only [bind, Except.bind] at hEREq
                          rw [hEREq] at hF
                          by_cases hc : (!isLast || hasTrailing) = true
                          · simpa only [oNext, hIsLastEq, hHasTr, hc, ↓reduceIte, pure, Except.pure] using hF
                          · have hcF := Bool.eq_false_iff.mpr hc
                            simpa only [oNext, hIsLastEq, hHasTr, hcF, Bool.false_eq_true, ↓reduceIte, pure, Except.pure] using hF
                        obtain ⟨hTlPre, tlTs, tlSites, hTlLen, hTlChain, hRLe, hLLe, hTlSites⟩ :=
                          ih (start + 1) oNext erRes.2.1 (l0 + (erRes.1.size - oHdr.size) / 8) erRes.2.2 res (by omega) hStepBind
                        rw [hRecSliceEq] at hRecListAt
                        have hPre0ToNext : BytePrefix o0 oNext :=
                          bytePrefix_trans hLZPre (bytePrefix_trans (bytePrefix_pushU32LE oLZ w0)
                            (bytePrefix_trans hHTPre (bytePrefix_trans hERPre hNextPre)))
                        have hPre0ToRes : BytePrefix o0 res.1 := bytePrefix_trans hPre0ToNext hTlPre
                        let tLay : TaskLayout := {
                          leadZeros := task.leadingZeroBlocks
                          startPos := oLZ.size
                          totalWords := totalWords
                          headerWords := task.header.size
                          recs := addedRecs
                          endPos := erRes.1.size
                          nextPos := oNext.size
                          sites := tSites
                        }
                        have hTAt : TaskLayoutAt oNext tLay isLast hasTrailing := by
                          refine ⟨hTaskEndSz.symm, hNextPre.1, hNextSz, Nat.le_refl _,
                            hTWRange.1, hTWRange.2, hHdrSz, by dsimp only [tLay, totalWords]; omega,
                            by dsimp only [tLay]; rw [hLZSz]; omega, ?_,
                            ⟨w0, bytePrefix_readU32LE (bytePrefix_trans hERPre hNextPre) hOHdrW0, hW0Dec⟩,
                            ⟨w8, bytePrefix_readU32LE (bytePrefix_trans hERPre hNextPre) hOHdrW8, hW8Matches⟩,
                            ?_, hPadZeros⟩
                          · intro i hi
                            dsimp only [tLay] at hi ⊢
                            have hSub : oLZ.size - task.leadingZeroBlocks * 16 = o0.size := by omega
                            rw [hSub]
                            have hPreLZ : BytePrefix oLZ oNext :=
                              bytePrefix_trans (bytePrefix_pushU32LE oLZ w0) (bytePrefix_trans hHTPre (bytePrefix_trans hERPre hNextPre))
                            rw [hPreLZ.2 _ (by omega)]
                            exact hLZZeros i hi
                          · rw [← hOHdrSz]
                            exact recListAt_mono hNextPre hRecListAt
                        have hIsLastTl : tlTs.isEmpty = isLast := by
                          cases tlTs with
                          | nil => simp [isLast]; simp at hTlLen; omega
                          | cons _ _ => simp [isLast]; simp at hTlLen; omega
                        refine ⟨hPre0ToRes, tLay :: tlTs, tSites ++ tlSites, by simp [hTlLen], ?_,
                          by omega, by omega, ?_⟩
                        · refine ⟨hLZSz, ?_, res.2.1 - erRes.2.1, res.2.2.1 - (l0 + (erRes.1.size - oHdr.size) / 8), tlSites,
                            hTlChain, ?_, ?_, rfl⟩
                          · rw [hIsLastTl]; exact taskLayoutAt_mono hTlPre hTAt
                          · dsimp only [tLay]; omega
                          · dsimp only [tLay]; rw [← hOHdrSz]; omega
                        · rw [hTlSites, hSitesTask, List.append_assoc]
        cases hMainLoop : forIn (m := Except String) (List.range' 0 stream.tasks.size) (out0, 0, 0, #[]) taskBody with
        | error e =>
          simp only [out0, taskBody, Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at hMainLoop
          rw [hMainLoop] at hEnc; simp only [except_err_bind] at hEnc; cases hEnc
        | ok loopRes =>
          obtain ⟨hPre0, ts, allSites, hTsLen, hChain, _, _, hSitesEq⟩ :=
            hTaskLoop stream.tasks.size 0 out0 0 0 #[] loopRes (by omega) hMainLoop
          simp only [out0, taskBody, Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at hMainLoop
          rw [hMainLoop] at hEnc
          simp only [bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hEnc
          let finalOut := if stream.trailingZeroBlocks > 0 then pushZeros loopRes.1 (stream.trailingZeroBlocks * 16) else loopRes.1
          have hPreFin : BytePrefix loopRes.1 finalOut := by
            dsimp only [finalOut]; split
            · exact bytePrefix_pushZeros loopRes.1 _
            · exact bytePrefix_refl loopRes.1
          have hFinSz : finalOut.size = loopRes.1.size + stream.trailingZeroBlocks * 16 := by
            dsimp only [finalOut]; split
            · exact ba_size_pushZeros loopRes.1 _
            · omega
          have hFinTrZeros : ∀ i, i < stream.trailingZeroBlocks * 16 → finalOut.get! (loopRes.1.size + i) = 0 := by
            intro i hi; dsimp only [finalOut]; split
            · exact ba_get!_pushZeros_right loopRes.1 _ (loopRes.1.size + i) (by omega) (by omega)
            · omega
          have hFinCollapse : (if stream.trailingZeroBlocks > 0 then
              (if decide ((pushZeros loopRes.1 (stream.trailingZeroBlocks * 16)).size < 16) ||
                  decide ((pushZeros loopRes.1 (stream.trailingZeroBlocks * 16)).size > maxTextSize) then
                Except.error s!"encoded task stream size {(pushZeros loopRes.1 (stream.trailingZeroBlocks * 16)).size} out of range 16..{maxTextSize}"
              else if (pushZeros loopRes.1 (stream.trailingZeroBlocks * 16)).size % 4 != 0 then
                Except.error s!"encoded task stream size {(pushZeros loopRes.1 (stream.trailingZeroBlocks * 16)).size} is not 4-byte aligned"
              else
                pure (EncodedTaskStream.mk (pushZeros loopRes.1 (stream.trailingZeroBlocks * 16)) stream.tasks.size
                  loopRes.2.1 loopRes.2.2.1 loopRes.2.2.2))
            else
              (if decide (loopRes.1.size < 16) || decide (loopRes.1.size > maxTextSize) then
                Except.error s!"encoded task stream size {loopRes.1.size} out of range 16..{maxTextSize}"
              else if loopRes.1.size % 4 != 0 then
                Except.error s!"encoded task stream size {loopRes.1.size} is not 4-byte aligned"
              else
                pure (EncodedTaskStream.mk loopRes.1 stream.tasks.size
                  loopRes.2.1 loopRes.2.2.1 loopRes.2.2.2))) =
            (if decide (finalOut.size < 16) || decide (finalOut.size > maxTextSize) then
              Except.error s!"encoded task stream size {finalOut.size} out of range 16..{maxTextSize}"
            else if finalOut.size % 4 != 0 then
              Except.error s!"encoded task stream size {finalOut.size} is not 4-byte aligned"
            else
              pure (EncodedTaskStream.mk finalOut stream.tasks.size
                loopRes.2.1 loopRes.2.2.1 loopRes.2.2.2)) := by
            dsimp only [finalOut]
            by_cases hTrPos : stream.trailingZeroBlocks > 0 <;> simp only [hTrPos, ↓reduceIte]
          rw [hFinCollapse] at hEnc
          by_cases hSzBad : (decide (finalOut.size < 16) || decide (finalOut.size > maxTextSize)) = true
          · simp only [hSzBad, ↓reduceIte] at hEnc
            cases hEnc
          · have hSzBadF := Bool.eq_false_iff.mpr hSzBad
            simp only [hSzBadF, Bool.false_eq_true, ↓reduceIte] at hEnc
            by_cases hMod4 : (finalOut.size % 4 != 0) = true
            · simp only [hMod4, ↓reduceIte] at hEnc
              cases hEnc
            · have hMod4F := Bool.eq_false_iff.mpr hMod4
              simp only [hMod4F, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hEnc
              subst enc
              have hSzOk : 16 ≤ finalOut.size ∧ finalOut.size ≤ maxTextSize := by
                simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hSzBad; omega
              have hMod4Ok : finalOut.size % 4 = 0 := by simpa using hMod4
              have hPreAll : BytePrefix out0 finalOut := bytePrefix_trans hPre0 hPreFin
              refine ⟨hSzOk.1, hSzOk.2, hMod4Ok, rfl, hTightImpl, hTasksPos, rfl,
                bytePrefix_readU32LE hPreAll hOut0Prol,
                fun i hi => by rw [hPreAll.2 (4 + i) (by omega)]; exact hOut0Zeros i hi,
                ts, loopRes.1.size, hTsLen, ?_, hFinSz, hFinTrZeros⟩
              have hChFin := taskLayoutsChain_mono hPreFin hChain
              rw [hOut0Sz] at hChFin
              have hSitesClean : (loopRes.2.2.2.map (fun (_, _, _, off) => off)).toList = allSites := by
                simpa using hSitesEq
              rw [hSitesClean]
              exact hChFin

def validateTaskStreamOuterLoop (bs : ByteArray)
    (cursor0 taskCount0 recordCount0 recordLimit0 finalTaskEnd0 : Nat)
    (barSlots0 : Array UInt8) (payloadSites0 : Array Nat) :
    Except String (Nat × Nat × Nat × Nat × Nat × Array UInt8 × Array Nat) := do
  let mut cursor := cursor0
  let mut taskCount := taskCount0
  let mut recordCount := recordCount0
  let mut recordLimit := recordLimit0
  let mut finalTaskEnd := finalTaskEnd0
  let mut barSlots := barSlots0
  let mut payloadSites := payloadSites0
  while cursor < bs.size do
    if cursor + taskFrameAlignBytes > bs.size then
      throw s!"task stream at offset {toHex cursor}: fewer than {taskFrameAlignBytes} bytes remain ({bs.size - cursor})"
    let w0 ← readU32LE bs cursor
    let words := ((w0 >>> 16) &&& 0x7ff).toNat
    if words == 0 then
      checkAllZero bs cursor taskFrameAlignBytes s!"task stream zero block at {toHex cursor}"
      cursor := cursor + taskFrameAlignBytes
    else
      if words < 9 then
        throw s!"task at {toHex cursor}: word count {words} < 9"
      let taskBytes := 4 * words
      if cursor + taskBytes > bs.size then
        throw s!"task at {toHex cursor}: extends past end of __text ({cursor + taskBytes} > {bs.size})"
      let taskEnd := cursor + taskBytes
      let w8 ← readU32LE bs (cursor + 32)
      let headerWords := if (w8 &&& 3) == 3 then 10 else 9
      if words < headerWords then
        throw s!"task at {toHex cursor}: word count {words} < header words {headerWords}"
      let recStart := cursor + 4 * headerWords
      recordLimit := recordLimit + (taskEnd - recStart) / 8
      let mut recPos := recStart
      while recPos < taskEnd do
        if recPos + 4 > taskEnd then
          throw s!"task at {toHex cursor}: truncated register record header at {toHex recPos}"
        let h ← readU32LE bs recPos
        recPos := recPos + 4
        let base := (h &&& 0x7fff).toNat
        let isBitmask := ((h >>> 31) &&& 1) == 1
        let count ←
          if isBitmask then
            let mask := ((h >>> 15) &&& 0xffff).toUInt16
            if !isAllowedRegWord base then
              throw s!"task at {toHex cursor}, bitmask record: base register word {toHex base} (byte {toHex (base * 4)}) outside allowed blocks"
            for i in [:16] do
              if ((mask.toNat >>> i) &&& 1) == 1 then
                let reg := base + i + 1
                if !isAllowedRegWord reg then
                  throw s!"task at {toHex cursor}, bitmask record: register word {toHex reg} (byte {toHex (reg * 4)}) outside allowed blocks"
            pure (1 + popcount16 mask)
          else
            let cnt := (((h >>> 15) &&& 0x3f).toNat) + 1
            for i in [:cnt] do
              let reg := base + i
              if !isAllowedRegWord reg then
                throw s!"task at {toHex cursor}, sequential record: register word {toHex reg} (byte {toHex (reg * 4)}) outside allowed blocks"
            if ((h >>> 29) &&& 1) == 1 then
              let slot := ((h >>> 23) &&& 0x3f).toUInt8
              if !barSlots.contains slot then
                barSlots := barSlots.push slot
            pure cnt
        if recPos + 4 * count > taskEnd then
          throw s!"task at {toHex cursor}: register record at {toHex (recPos - 4)} payload ({count} words) overruns task end {toHex taskEnd}"
        for i in [:count] do
          payloadSites := payloadSites.push (recPos + 4 * i)
        recPos := recPos + 4 * count
        recordCount := recordCount + 1
      if recPos != taskEnd then
        throw s!"task at {toHex cursor}: register records ended at {toHex recPos} != task end {toHex taskEnd}"
      taskCount := taskCount + 1
      finalTaskEnd := taskEnd
      if taskEnd < bs.size then
        let nextCursor := alignUp taskEnd taskFrameAlignBytes
        if nextCursor > bs.size then
          throw s!"task at {toHex cursor}: inter-task alignment target {toHex nextCursor} exceeds __text size {toHex bs.size}"
        checkAllZero bs taskEnd (nextCursor - taskEnd) s!"inter-task zero padding after {toHex taskEnd}"
        cursor := nextCursor
      else
        cursor := taskEnd
  pure (cursor, taskCount, recordCount, recordLimit, finalTaskEnd, barSlots, payloadSites)

/-- **TaskStream Roundtrip Theorem (Real `encodeTaskStream` → Real TCB `validateTaskStream`)**:
    Every `TaskStream` accepted by `encodeTaskStream target stream = .ok enc` passes the REAL TCB
    validator `validateTaskStream target enc.bytes = .ok tsInfo` with exact preservation of
    `prologue`, `taskCount`, `recordCount`, `recordLimit`, exact `payloadSites` matching
    `enc.payloadSites.map (·.2.2.2)`, and strict ascending order of `tsInfo.payloadSites`. -/
theorem encodeTaskStream_validateTaskStream_roundTrip
    (target : Target) (stream : TaskStream) (enc : EncodedTaskStream)
    (hEnc : encodeTaskStream target stream = .ok enc) :
    ∃ tsInfo : TaskStreamInfo,
      validateTaskStream target enc.bytes = .ok tsInfo ∧
      tsInfo.prologue = stream.prologue ∧
      tsInfo.taskCount = enc.taskCount ∧
      tsInfo.recordCount = enc.recordCount ∧
      tsInfo.recordLimit = enc.recordLimit ∧
      tsInfo.payloadSites = enc.payloadSites.map (fun (_, _, _, off) => off) ∧
      (∀ i j, i < j → j < tsInfo.payloadSites.size → tsInfo.payloadSites[i]! < tsInfo.payloadSites[j]!) := by
  obtain ⟨hSzGe, hSzLe, hMod4, hProl, hTight, hTasksPos, hTC, hRdProl, hOpenZ,
    ts, tasksEnd, hTsLen, hChain, hFinSz, hTrZ⟩ := encodeTaskStream_produces_chain target stream enc hEnc
  let hasTrailing : Bool := decide (stream.trailingZeroBlocks > 0)
  obtain ⟨_, _, hSitesPairwise⟩ := taskLayoutsChain_bounds_and_sorted hChain
  unfold validateTaskStream
  have hProl16 : prologueFrameBytes = 16 := rfl
  have hSzNotBad : (decide (enc.bytes.size < prologueFrameBytes) || decide (enc.bytes.size > maxTextSize)) = false := by
    rw [hProl16]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hMod4F : (enc.bytes.size % 4 != 0) = false := by simp [hMod4]
  have hOpenCheck : checkAllZero enc.bytes 4 (prologueFrameBytes - 4) "task stream opening frame" = .ok () :=
    checkAllZero_of_forall enc.bytes 4 12 _ (by omega) hOpenZ
  simp only [hSzNotBad, hMod4F, hRdProl, hProl, hOpenCheck, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte, bind, pure, Except.pure, except_bind_ok_val]
  have hConsumeZeros : ∀ (k pos tc0 rc0 rl0 fte0 : Nat) (bs0 : Array UInt8) (ps0 : Array Nat),
      pos + k * 16 ≤ enc.bytes.size →
      (∀ i, i < k * 16 → enc.bytes.get! (pos + i) = 0) →
      validateTaskStreamOuterLoop enc.bytes pos tc0 rc0 rl0 fte0 bs0 ps0 =
      validateTaskStreamOuterLoop enc.bytes (pos + k * 16) tc0 rc0 rl0 fte0 bs0 ps0 := by
    intro k
    induction k with
    | zero => intro pos tc0 rc0 rl0 fte0 bs0 ps0 _ _; simp
    | succ k ih =>
      intro pos tc0 rc0 rl0 fte0 bs0 ps0 hFit hZ
      unfold validateTaskStreamOuterLoop
      dsimp only
      rw [loop_forIn_eq, Lean.Loop.forIn_eq_of_monadTail]
      have hW0 : readU32LE enc.bytes pos = .ok 0 := by
        unfold readU32LE
        have h0 := hZ 0 (by omega); have h1 := hZ 1 (by omega); have h2 := hZ 2 (by omega); have h3 := hZ 3 (by omega)
        simp only [Nat.add_zero] at h0
        simp [show ¬ (pos + 4 > enc.bytes.size) by omega, h0, h1, h2, h3]; rfl
      have hChk : checkAllZero enc.bytes pos taskFrameAlignBytes s!"task stream zero block at {toHex pos}" = .ok () :=
        checkAllZero_of_forall enc.bytes pos 16 _ (by omega) (fun i hi => hZ i (by omega))
      have hAl16 : taskFrameAlignBytes = 16 := rfl
      simp only [show pos < enc.bytes.size by omega,
        show ¬ (pos + taskFrameAlignBytes > enc.bytes.size) by rw [hAl16]; omega, ↓reduceIte, hW0,
        show (((0 : UInt32) >>> 16) &&& 0x7ff).toNat = 0 from rfl, beq_self_eq_true,
        hChk, bind, pure, Except.pure, except_bind_ok_val, except_bind_eta7]
      have hNext := ih (pos + 16) tc0 rc0 rl0 fte0 bs0 ps0 (by omega) (fun i hi => by
        have := hZ (16 + i) (by omega); simpa [Nat.add_assoc] using this)
      unfold validateTaskStreamOuterLoop at hNext
      dsimp only at hNext
      rw [loop_forIn_eq, loop_forIn_eq] at hNext
      simp only [bind, pure, Except.pure, except_bind_eta7] at hNext
      have hAdd : pos + 16 + k * 16 = pos + (k + 1) * 16 := by omega
      rw [hAdd] at hNext
      exact hNext
  have hWalkChain : ∀ (rem : List TaskLayout) (pos tc0 rc0 rl0 fte0 : Nat)
      (bs0 : Array UInt8) (ps0 : Array Nat) (rRem lRem : Nat) (sRem : List Nat),
      TaskLayoutsChain enc.bytes hasTrailing pos rem tasksEnd rRem lRem sRem →
      ∃ (fte1 : Nat) (bs1 : Array UInt8),
        validateTaskStreamOuterLoop enc.bytes pos tc0 rc0 rl0 fte0 bs0 ps0 =
          .ok (enc.bytes.size, tc0 + rem.length, rc0 + rRem, rl0 + lRem, fte1, bs1, ps0 ++ sRem.toArray) ∧
        (rem ≠ [] → hasTrailing = false → fte1 = enc.bytes.size) := by
    intro rem
    induction rem with
    | nil =>
      intro pos tc0 rc0 rl0 fte0 bs0 ps0 rRem lRem sRem hC
      obtain ⟨hPosEq, rfl, rfl, rfl⟩ := hC
      subst hPosEq
      refine ⟨fte0, bs0, ?_, fun h => absurd rfl h⟩
      rw [hConsumeZeros stream.trailingZeroBlocks pos tc0 rc0 rl0 fte0 bs0 ps0 (by omega) hTrZ, ← hFinSz]
      unfold validateTaskStreamOuterLoop
      dsimp only
      rw [loop_forIn_eq, Lean.Loop.forIn_eq_of_monadTail]
      simp [bind, Except.bind, pure, Except.pure]
    | cons t tl ih =>
      intro pos tc0 rc0 rl0 fte0 bs0 ps0 rRem lRem sRem hC
      obtain ⟨hSt, hAt, tlRecs, tlLim, tlSites, hTl, hR, hL, hS⟩ := hC
      obtain ⟨hEndEq, hEndLe, hNextEq, hNextLe, hTWGe, hTWLe, hHdrSz, hHdrLe, _, hLZZ,
        ⟨w0, hRdW0, hW0V⟩, ⟨w8, hRdW8, hW8V⟩, hRecs, hPadZ⟩ := hAt
      have hLZ : ∀ i, i < t.leadZeros * 16 → enc.bytes.get! (pos + i) = 0 := by
        intro i hi; have hsub : t.startPos - t.leadZeros * 16 = pos := by omega
        have := hLZZ i hi; rwa [hsub] at this
      rw [hConsumeZeros t.leadZeros pos tc0 rc0 rl0 fte0 bs0 ps0 (by omega) hLZ, ← hSt]
      unfold validateTaskStreamOuterLoop
      dsimp only
      rw [loop_forIn_eq, Lean.Loop.forIn_eq_of_monadTail]
      have hStartLt : t.startPos < enc.bytes.size := by omega
      obtain ⟨bsMid, hInner⟩ := validateTaskStream_inner_loop enc.bytes t.startPos t.endPos t.recs
        (t.startPos + 4 * t.headerWords) t.sites rc0 bs0 ps0 hRecs
      unfold validateTaskStreamInnerLoop at hInner
      dsimp only at hInner
      simp only [bind, pure, Except.pure, except_bind_ok_val, except_bind_eta4] at hInner
      have hAl16 : taskFrameAlignBytes = 16 := rfl
      simp only [hStartLt, show ¬ (t.startPos + taskFrameAlignBytes > enc.bytes.size) by rw [hAl16]; omega,
        ↓reduceIte, hRdW0, hW0V, show (t.totalWords == 0) = false by simp; omega,
        show ¬ (t.totalWords < 9) by omega, hEndEq, show ¬ (t.endPos > enc.bytes.size) by omega,
        hRdW8, hW8V, show ¬ (t.totalWords < t.headerWords) by omega,
        bind, pure, Except.pure, except_bind_ok_val]
      rw [hInner]
      simp only [except_bind_ok_val, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hStepNext : (if t.endPos < enc.bytes.size then
          if alignUp t.endPos taskFrameAlignBytes > enc.bytes.size then do
            throw s!"task at {toHex t.startPos}: inter-task alignment target {toHex (alignUp t.endPos taskFrameAlignBytes)} exceeds __text size {toHex enc.bytes.size}"
            checkAllZero enc.bytes t.endPos (alignUp t.endPos taskFrameAlignBytes - t.endPos) s!"inter-task zero padding after {toHex t.endPos}"
            pure (ForInStep.yield (alignUp t.endPos taskFrameAlignBytes, tc0 + 1, rc0 + t.recs.length,
              rl0 + (t.endPos - (t.startPos + 4 * t.headerWords)) / 8, t.endPos, bsMid, ps0 ++ t.sites.toArray))
          else do
            checkAllZero enc.bytes t.endPos (alignUp t.endPos taskFrameAlignBytes - t.endPos) s!"inter-task zero padding after {toHex t.endPos}"
            pure (ForInStep.yield (alignUp t.endPos taskFrameAlignBytes, tc0 + 1, rc0 + t.recs.length,
              rl0 + (t.endPos - (t.startPos + 4 * t.headerWords)) / 8, t.endPos, bsMid, ps0 ++ t.sites.toArray))
        else
          pure (ForInStep.yield (t.endPos, tc0 + 1, rc0 + t.recs.length,
            rl0 + (t.endPos - (t.startPos + 4 * t.headerWords)) / 8, t.endPos, bsMid, ps0 ++ t.sites.toArray))) =
        (Except.ok (ForInStep.yield (t.nextPos, tc0 + 1, rc0 + t.recs.length,
          rl0 + (t.endPos - (t.startPos + 4 * t.headerWords)) / 8, t.endPos, bsMid, ps0 ++ t.sites.toArray)) :
          Except String (ForInStep (Nat × Nat × Nat × Nat × Nat × Array UInt8 × Array Nat))) := by
        by_cases hLt : t.endPos < enc.bytes.size
        · simp only [hLt, ↓reduceIte, hAl16]
          have hNextAl : t.nextPos = alignUp t.endPos 16 := by
            cases tl with
            | nil =>
              cases hTr : hasTrailing
              · exfalso
                obtain ⟨hTE, _, _, _⟩ := hTl
                have hTr0 : stream.trailingZeroBlocks = 0 := by simp [hasTrailing] at hTr; omega
                rw [hNextEq] at hTE; simp [hTr] at hTE; omega
              · rw [hNextEq]; simp [hTr, taskFrameAlignBytes]
            | cons _ _ =>
              rw [hNextEq]; simp [taskFrameAlignBytes]
          rw [← hNextAl]
          have hChkP : checkAllZero enc.bytes t.endPos (t.nextPos - t.endPos) s!"inter-task zero padding after {toHex t.endPos}" = .ok () :=
            checkAllZero_of_forall enc.bytes t.endPos (t.nextPos - t.endPos) _ (by omega) hPadZ
          simp only [show ¬ (t.nextPos > enc.bytes.size) by omega, ↓reduceIte, hChkP, bind, except_bind_ok_val, pure, Except.pure]
        · simp only [hLt, ↓reduceIte]
          have hNextEqEnd : t.nextPos = t.endPos := by
            have h1 : t.endPos ≤ t.nextPos := by
              rw [hNextEq]; split
              · exact alignUp_ge_local _ _
              · exact Nat.le_refl _
            omega
          rw [hNextEqEnd]; rfl
      simp only [bind, pure, Except.pure] at hStepNext ⊢
      rw [hStepNext]
      simp only [except_bind_ok_val, except_bind_eta7]
      obtain ⟨fte1, bs1, hRec, hFte1⟩ :=
        ih t.nextPos (tc0 + 1) (rc0 + t.recs.length)
          (rl0 + (t.endPos - (t.startPos + 4 * t.headerWords)) / 8) t.endPos bsMid
          (ps0 ++ t.sites.toArray) tlRecs tlLim tlSites hTl
      unfold validateTaskStreamOuterLoop at hRec
      dsimp only at hRec
      rw [loop_forIn_eq] at hRec
      simp only [bind, pure, Except.pure, except_bind_ok_val, except_bind_eta7] at hRec
      refine ⟨fte1, bs1, ?_, ?_⟩
      · rw [hRec]
        congr 1
        simp only [List.length_cons, Prod.mk.injEq]
        refine ⟨trivial, by omega, by omega, by omega, trivial, trivial, ?_⟩
        rw [hS]; apply Array.toList_inj.mp
        simp only [Array.toList_append, List.append_assoc]
      · intro _ hNoTr
        cases tl with
        | nil =>
          obtain ⟨hNextEnd, _, _, _⟩ := hTl
          have hTr0 : stream.trailingZeroBlocks = 0 := by simp [hasTrailing] at hNoTr; omega
          have hNextEqEnd : t.nextPos = t.endPos := by rw [hNextEq]; simp [hNoTr]
          have hFteEq : fte1 = t.endPos := by
            have hRec' : validateTaskStreamOuterLoop enc.bytes t.nextPos (tc0 + 1) (rc0 + t.recs.length)
                (rl0 + (t.endPos - (t.startPos + 4 * t.headerWords)) / 8) t.endPos bsMid (ps0 ++ t.sites.toArray) =
                .ok (enc.bytes.size, tc0 + 1 + 0, rc0 + t.recs.length + tlRecs,
                  rl0 + (t.endPos - (t.startPos + 4 * t.headerWords)) / 8 + tlLim, fte1, bs1,
                  ps0 ++ t.sites.toArray ++ tlSites.toArray) := by
              unfold validateTaskStreamOuterLoop; dsimp only; rw [loop_forIn_eq]
              simp only [bind, pure, Except.pure, except_bind_ok_val, except_bind_eta7]; exact hRec
            rw [hNextEnd, hConsumeZeros stream.trailingZeroBlocks tasksEnd _ _ _ _ _ _ (by omega) hTrZ, ← hFinSz] at hRec'
            unfold validateTaskStreamOuterLoop at hRec'
            dsimp only at hRec'
            rw [loop_forIn_eq, Lean.Loop.forIn_eq_of_monadTail] at hRec'
            simp [bind, Except.bind, pure, Except.pure, Prod.mk.injEq] at hRec'
            exact hRec'.2.2.1.symm
          omega
        | cons t2 tl2 => exact hFte1 (by simp) hNoTr
  obtain ⟨fte1, bs1, hLoopRes, hFteFin⟩ :=
    hWalkChain ts 16 0 0 0 0 #[] #[] enc.recordCount enc.recordLimit
      ((enc.payloadSites.map (fun (_, _, _, off) => off)).toList) hChain
  unfold validateTaskStreamOuterLoop at hLoopRes
  dsimp only at hLoopRes
  simp only [bind, pure, Except.pure, except_bind_ok_val, except_bind_eta7] at hLoopRes
  have hTsNe : ts ≠ [] := by intro h; rw [h] at hTsLen; simp at hTsLen; omega
  have hTC0 : (enc.taskCount == 0) = false := by simp; omega
  have hTightOk : (target.profile.requireTightEnd && (fte1 != enc.bytes.size)) = false := by
    cases hr : target.profile.requireTightEnd
    · rfl
    · have hTr0 := hTight hr
      have hNoTr : hasTrailing = false := by simp [hasTrailing, hTr0]
      have hEq := hFteFin hTsNe hNoTr
      simp [hEq]
  refine ⟨{ prologue := stream.prologue, taskCount := enc.taskCount, recordCount := enc.recordCount,
            recordLimit := enc.recordLimit, barSlots := bs1,
            payloadSites := enc.payloadSites.map (fun (_, _, _, off) => off) },
          ?_, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · dsimp only
    rw [hProl16, hLoopRes]
    simp only [Nat.zero_add, hTsLen, ← hTC, hTC0, hTightOk, Bool.false_eq_true, ↓reduceIte,
      Array.empty_append, Array.toArray_toList, Except.bind]
  · intro i j hij hj
    have hP := List.pairwise_iff_getElem.mp hSitesPairwise i j (by simpa using (Nat.lt_trans hij hj)) (by simpa using hj) hij
    have hj' : j < (enc.payloadSites.map (fun (_, _, _, off) => off)).size := hj
    have hi' : i < (enc.payloadSites.map (fun (_, _, _, off) => off)).size := Nat.lt_trans hij hj
    rw [getElem!_pos _ i hi', getElem!_pos _ j hj']
    simpa using hP


end Vane.Proofs.C5HwxRoundTrip
