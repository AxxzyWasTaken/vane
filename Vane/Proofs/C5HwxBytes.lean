import Vane.Binary
import Vane.TaskStream
import Vane.Hwx
import Vane.Verify

/-!
# Sub-Milestone C5b — HWX ByteArray, Endianness, Mutation, ASCII/CString & Range Algebra
-/

namespace Vane.Proofs.C5HwxRoundTrip

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify

-- ============================================================================
-- Part A: ByteArray Slice, Endianness, Mutation, ASCII/CString & Range Algebra
-- ============================================================================

theorem ba_get!_eq (bs : ByteArray) (i : Nat) :
    bs.get! i = if h : i < bs.size then bs.data[i] else 0 := by
  cases bs with
  | mk data =>
    unfold ByteArray.get! ByteArray.size
    by_cases h : i < data.size
    · simp [h, getElem!_pos]
    · simp [h, getElem!_neg]; rfl

theorem ba_get!_of_lt (bs : ByteArray) (i : Nat) (h : i < bs.size) :
    bs.get! i = bs.data[i] := by
  rw [ba_get!_eq]; simp [h]

theorem ba_get!_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    (a ++ b).get! i = a.get! i := by
  have hlt : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  rw [ba_get!_of_lt (a ++ b) i hlt, ba_get!_of_lt a i h]
  simp [ByteArray.data_append, Array.getElem_append_left h]

theorem ba_get!_append_right (a b : ByteArray) (i : Nat) (h1 : a.size ≤ i) (h2 : i < a.size + b.size) :
    (a ++ b).get! i = b.get! (i - a.size) := by
  have hlt : i < (a ++ b).size := by rw [ByteArray.size_append]; omega
  have hltb : i - a.size < b.size := by omega
  rw [ba_get!_of_lt (a ++ b) i hlt, ba_get!_of_lt b (i - a.size) hltb]
  simp only [ByteArray.data_append]
  have h1' : a.data.size ≤ i := h1
  rw [Array.getElem_append_right h1']
  rfl

theorem ba_get!_push_lt (a : ByteArray) (v : UInt8) (i : Nat) (h : i < a.size) :
    (a.push v).get! i = a.get! i := by
  have hlt : i < (a.push v).size := by rw [ByteArray.size_push]; omega
  rw [ba_get!_of_lt (a.push v) i hlt, ba_get!_of_lt a i h]
  cases a with | mk data => simp [ByteArray.push, Array.getElem_push_lt h]

theorem ba_get!_push_eq (a : ByteArray) (v : UInt8) :
    (a.push v).get! a.size = v := by
  have hlt : a.size < (a.push v).size := by rw [ByteArray.size_push]; omega
  rw [ba_get!_of_lt (a.push v) a.size hlt]
  cases a with
  | mk data =>
    simp only [ByteArray.push, ByteArray.size]
    exact Array.getElem_push_eq

theorem ba_get!_zeroBytes (n i : Nat) : (zeroBytes n).get! i = 0 := by
  unfold zeroBytes
  rw [ba_get!_eq]
  split
  · simp
  · rfl

theorem ba_size_zeroBytes (n : Nat) : (zeroBytes n).size = n := by
  simp [zeroBytes, ByteArray.size]

theorem ba_size_pushZeros (bs : ByteArray) (n : Nat) : (pushZeros bs n).size = bs.size + n := by
  unfold pushZeros
  by_cases h : n = 0
  · subst h; simp
  · have hne : (n == 0) = false := by simp [h]
    simp [hne, ByteArray.size_append, ba_size_zeroBytes]

theorem ba_get!_pushZeros_left (bs : ByteArray) (n i : Nat) (h : i < bs.size) :
    (pushZeros bs n).get! i = bs.get! i := by
  unfold pushZeros
  by_cases hn : n = 0
  · subst hn; simp
  · have hne : (n == 0) = false := by simp [hn]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ba_get!_append_left bs (zeroBytes n) i h

theorem ba_get!_pushZeros_right (bs : ByteArray) (n i : Nat) (h1 : bs.size ≤ i) (h2 : i < bs.size + n) :
    (pushZeros bs n).get! i = 0 := by
  unfold pushZeros
  by_cases hn : n = 0
  · omega
  · have hne : (n == 0) = false := by simp [hn]
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    rw [ba_get!_append_right bs (zeroBytes n) i h1 (by rw [ba_size_zeroBytes]; exact h2)]
    exact ba_get!_zeroBytes n _

theorem ba_get!_set!_eq (bs : ByteArray) (i : Nat) (v : UInt8) (h : i < bs.size) :
    (bs.set! i v).get! i = v := by
  have hlt : i < (bs.set! i v).size := by rw [ByteArray.size_set!]; exact h
  rw [ba_get!_of_lt (bs.set! i v) i hlt]
  cases bs with
  | mk data =>
    simp [ByteArray.set!, ByteArray.size] at h ⊢

theorem ba_get!_set!_ne (bs : ByteArray) (i j : Nat) (v : UInt8) (hne : j ≠ i) :
    (bs.set! i v).get! j = bs.get! j := by
  rw [ba_get!_eq, ba_get!_eq]
  by_cases hj : j < bs.size
  · have hj' : j < (bs.set! i v).size := by rw [ByteArray.size_set!]; exact hj
    simp only [hj, hj', ↓reduceDIte]
    cases bs with
    | mk data =>
      simp only [ByteArray.set!]
      exact Array.getElem_setIfInBounds_ne (by exact hj) (Ne.symm hne)
  · have hj' : ¬ (j < (bs.set! i v).size) := by rw [ByteArray.size_set!]; exact hj
    simp only [hj, hj', ↓reduceDIte]

theorem ba_ext_get! {a b : ByteArray} (hsz : a.size = b.size)
    (hget : ∀ i, i < a.size → a.get! i = b.get! i) : a = b := by
  cases a with
  | mk da =>
    cases b with
    | mk db =>
      congr 1
      apply Array.ext
      · simpa [ByteArray.size] using hsz
      · intro i h1 h2
        have hg := hget i (by simpa [ByteArray.size] using h1)
        rw [ba_get!_of_lt ⟨da⟩ i (by simpa [ByteArray.size] using h1),
            ba_get!_of_lt ⟨db⟩ i (by simpa [ByteArray.size] using h2)] at hg
        exact hg

theorem ba_get!_extract (bs : ByteArray) (b e i : Nat) (hbe : e ≤ bs.size) (hi : i < e - b) :
    (bs.extract b e).get! i = bs.get! (b + i) := by
  have hsz : (bs.extract b e).size = e - b := by rw [ByteArray.size_extract]; omega
  rw [ba_get!_of_lt (bs.extract b e) i (by omega), ba_get!_of_lt bs (b + i) (by omega)]
  change (bs.extract b e)[i]'(by omega) = bs[b + i]'(by omega)
  exact ByteArray.getElem_extract (by omega)

theorem ba_extract_append_middle (pre chunk post : ByteArray) :
    (pre ++ chunk ++ post).extract pre.size (pre.size + chunk.size) = chunk := by
  apply ba_ext_get!
  · rw [ByteArray.size_extract, ByteArray.size_append, ByteArray.size_append]; omega
  · intro i hi
    have hsz : (pre ++ chunk ++ post).size = pre.size + chunk.size + post.size := by
      simp [ByteArray.size_append]
    have hszE : ((pre ++ chunk ++ post).extract pre.size (pre.size + chunk.size)).size = chunk.size := by
      rw [ByteArray.size_extract, hsz]; omega
    rw [hszE] at hi
    rw [ba_get!_extract (pre ++ chunk ++ post) pre.size (pre.size + chunk.size) i (by omega) (by omega)]
    rw [ba_get!_append_left (pre ++ chunk) post (pre.size + i) (by rw [ByteArray.size_append]; omega)]
    rw [ba_get!_append_right pre chunk (pre.size + i) (by omega) (by omega)]
    simp

theorem ba_extract_sub_append_middle (pre chunk post : ByteArray) (off len : Nat)
    (h : off + len ≤ chunk.size) :
    (pre ++ chunk ++ post).extract (pre.size + off) (pre.size + off + len) = chunk.extract off (off + len) := by
  apply ba_ext_get!
  · rw [ByteArray.size_extract, ByteArray.size_extract, ByteArray.size_append, ByteArray.size_append]; omega
  · intro i hi
    have hszE : ((pre ++ chunk ++ post).extract (pre.size + off) (pre.size + off + len)).size = len := by
      rw [ByteArray.size_extract, ByteArray.size_append, ByteArray.size_append]; omega
    rw [hszE] at hi
    rw [ba_get!_extract (pre ++ chunk ++ post) (pre.size + off) (pre.size + off + len) i
          (by rw [ByteArray.size_append, ByteArray.size_append]; omega) (by omega),
        ba_get!_extract chunk off (off + len) i h (by omega)]
    have hidx : pre.size + off + i = pre.size + (off + i) := by omega
    rw [hidx, ba_get!_append_left (pre ++ chunk) post (pre.size + (off + i)) (by rw [ByteArray.size_append]; omega),
        ba_get!_append_right pre chunk (pre.size + (off + i)) (by omega) (by omega)]
    simp

-- Endianness bit-level roundtrips (pure Nat.testBit, zero bv_decide)

theorem u16_eq_of_testBit {a b : UInt16}
    (h : ∀ i, i < 16 → a.toNat.testBit i = b.toNat.testBit i) : a = b := by
  apply UInt16.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 16
  · exact h i hi
  · have ha : a.toNat < 2 ^ 16 := a.toBitVec.isLt
    have hb : b.toNat < 2 ^ 16 := b.toBitVec.isLt
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))]

theorem u32_eq_of_testBit {a b : UInt32}
    (h : ∀ i, i < 32 → a.toNat.testBit i = b.toNat.testBit i) : a = b := by
  apply UInt32.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 32
  · exact h i hi
  · have ha : a.toNat < 2 ^ 32 := a.toBitVec.isLt
    have hb : b.toNat < 2 ^ 32 := b.toBitVec.isLt
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))]

theorem u64_eq_of_testBit {a b : UInt64}
    (h : ∀ i, i < 64 → a.toNat.testBit i = b.toNat.testBit i) : a = b := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 64
  · exact h i hi
  · have ha : a.toNat < 2 ^ 64 := a.toBitVec.isLt
    have hb : b.toNat < 2 ^ 64 := b.toBitVec.isLt
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))]

theorem u16_le_roundTrip (v : UInt16) :
    (v &&& 0xff).toUInt8.toUInt16 ||| (((v >>> 8) &&& 0xff).toUInt8.toUInt16 <<< 8) = v := by
  apply u16_eq_of_testBit; intro i hi
  have h255 : (0xff : UInt16).toNat = 2 ^ 8 - 1 := rfl
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16, UInt16.toNat_toUInt8,
    UInt16.toNat_and, UInt16.toNat_shiftRight, h255,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  have h8 : (8 : UInt16).toNat % 16 = 8 := rfl
  rw [h8]
  by_cases hlt : i < 8
  · simp [hlt, hi, show ¬ (8 ≤ i) by omega]
  · have hsub : i - 8 < 8 := by omega
    have hidx : 8 + (i - 8) = i := by omega
    simp [hlt, hi, hsub, show 8 ≤ i by omega, hidx]

theorem u32_le_roundTrip (v : UInt32) :
    (v &&& 0xff).toUInt8.toUInt32 |||
      (((v >>> 8) &&& 0xff).toUInt8.toUInt32 <<< 8) |||
      (((v >>> 16) &&& 0xff).toUInt8.toUInt32 <<< 16) |||
      (((v >>> 24) &&& 0xff).toUInt8.toUInt32 <<< 24) = v := by
  apply u32_eq_of_testBit; intro i hi
  have h255 : (0xff : UInt32).toNat = 2 ^ 8 - 1 := rfl
  have h8 : (8 : UInt32).toNat % 32 = 8 := rfl
  have h16 : (16 : UInt32).toNat % 32 = 16 := rfl
  have h24 : (24 : UInt32).toNat % 32 = 24 := rfl
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, UInt32.toNat_toUInt8,
    UInt32.toNat_and, UInt32.toNat_shiftRight, h255, h8, h16, h24,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases h1 : i < 8
  · simp [h1, hi, show ¬ (8 ≤ i) by omega, show ¬ (16 ≤ i) by omega, show ¬ (24 ≤ i) by omega]
  · by_cases h2 : i < 16
    · have hidx : 8 + (i - 8) = i := by omega
      simp [h1, hi, show 8 ≤ i by omega, show i - 8 < 8 by omega, show ¬ (16 ≤ i) by omega,
        show ¬ (24 ≤ i) by omega, hidx]
    · by_cases h3 : i < 24
      · have hidx : 16 + (i - 16) = i := by omega
        simp [h1, hi, show 8 ≤ i by omega, show ¬ (i - 8 < 8) by omega, show 16 ≤ i by omega,
          show i - 16 < 8 by omega, show ¬ (24 ≤ i) by omega, hidx]
      · have hidx : 24 + (i - 24) = i := by omega
        simp [h1, hi, show 8 ≤ i by omega, show ¬ (i - 8 < 8) by omega, show 16 ≤ i by omega,
          show ¬ (i - 16 < 8) by omega, show 24 ≤ i by omega, show i - 24 < 8 by omega, hidx]

theorem u64_le_roundTrip (v : UInt64) :
    (v &&& 0xffffffff).toUInt32.toUInt64 ||| (((v >>> 32) &&& 0xffffffff).toUInt32.toUInt64 <<< 32) = v := by
  apply u64_eq_of_testBit; intro i hi
  have hm : (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 := rfl
  have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
  simp only [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32,
    UInt64.toNat_and, UInt64.toNat_shiftRight, hm, h32,
    Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_and,
    Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases h1 : i < 32
  · simp [h1, hi, show ¬ (32 ≤ i) by omega]
  · have hidx : 32 + (i - 32) = i := by omega
    simp [h1, hi, show 32 ≤ i by omega, show i - 32 < 32 by omega, hidx]

-- Push / Put / Read roundtrips and localization

theorem pushU8_size (bs : ByteArray) (v : UInt8) : (pushU8 bs v).size = bs.size + 1 := by
  simp [pushU8, ByteArray.size_push]

theorem pushU16LE_size (bs : ByteArray) (v : UInt16) : (pushU16LE bs v).size = bs.size + 2 := by
  simp [pushU16LE, ByteArray.size_push]

theorem pushU32LE_size (bs : ByteArray) (v : UInt32) : (pushU32LE bs v).size = bs.size + 4 := by
  simp [pushU32LE, ByteArray.size_push]

theorem pushU64LE_size (bs : ByteArray) (v : UInt64) : (pushU64LE bs v).size = bs.size + 8 := by
  simp [pushU64LE, pushU32LE_size]

theorem pushU32LE_get!_lt (bs : ByteArray) (v : UInt32) (i : Nat) (h : i < bs.size) :
    (pushU32LE bs v).get! i = bs.get! i := by
  unfold pushU32LE
  rw [ba_get!_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
      ba_get!_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
      ba_get!_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
      ba_get!_push_lt _ _ _ h]

theorem pushU64LE_get!_lt (bs : ByteArray) (v : UInt64) (i : Nat) (h : i < bs.size) :
    (pushU64LE bs v).get! i = bs.get! i := by
  unfold pushU64LE
  rw [pushU32LE_get!_lt _ _ _ (by rw [pushU32LE_size]; omega), pushU32LE_get!_lt _ _ _ h]

theorem readU8_localize (bs1 bs2 : ByteArray) (off1 off2 : Nat)
    (h1 : off1 < bs1.size) (h2 : off2 < bs2.size) (hb : bs1.get! off1 = bs2.get! off2) :
    readU8 bs1 off1 = readU8 bs2 off2 := by
  unfold readU8
  simp [show ¬ (off1 ≥ bs1.size) by omega, show ¬ (off2 ≥ bs2.size) by omega, hb]

theorem readU32LE_localize (bs1 bs2 : ByteArray) (off1 off2 : Nat)
    (h1 : off1 + 4 ≤ bs1.size) (h2 : off2 + 4 ≤ bs2.size)
    (hb : ∀ k, k < 4 → bs1.get! (off1 + k) = bs2.get! (off2 + k)) :
    readU32LE bs1 off1 = readU32LE bs2 off2 := by
  unfold readU32LE
  have h0 := hb 0 (by omega); have h1' := hb 1 (by omega); have h2' := hb 2 (by omega); have h3 := hb 3 (by omega)
  simp only [Nat.add_zero] at h0
  simp [show ¬ (off1 + 4 > bs1.size) by omega, show ¬ (off2 + 4 > bs2.size) by omega, h0, h1', h2', h3]

theorem readU64LE_localize (bs1 bs2 : ByteArray) (off1 off2 : Nat)
    (h1 : off1 + 8 ≤ bs1.size) (h2 : off2 + 8 ≤ bs2.size)
    (hb : ∀ k, k < 8 → bs1.get! (off1 + k) = bs2.get! (off2 + k)) :
    readU64LE bs1 off1 = readU64LE bs2 off2 := by
  unfold readU64LE
  have hlo := readU32LE_localize bs1 bs2 off1 off2 (by omega) (by omega) (fun k hk => hb k (by omega))
  have hhi := readU32LE_localize bs1 bs2 (off1 + 4) (off2 + 4) (by omega) (by omega)
    (fun k hk => by have := hb (4 + k) (by omega); simpa [Nat.add_assoc] using this)
  simp [show ¬ (off1 + 8 > bs1.size) by omega, show ¬ (off2 + 8 > bs2.size) by omega, hlo, hhi]

theorem readU8_at_middle (pre chunk post : ByteArray) (off : Nat) (h : off < chunk.size) :
    readU8 (pre ++ chunk ++ post) (pre.size + off) = readU8 chunk off := by
  apply readU8_localize _ _ _ _ (by rw [ByteArray.size_append, ByteArray.size_append]; omega) h
  rw [ba_get!_append_left (pre ++ chunk) post _ (by rw [ByteArray.size_append]; omega),
      ba_get!_append_right pre chunk _ (by omega) (by omega)]
  simp

theorem readU32LE_at_middle (pre chunk post : ByteArray) (off : Nat) (h : off + 4 ≤ chunk.size) :
    readU32LE (pre ++ chunk ++ post) (pre.size + off) = readU32LE chunk off := by
  apply readU32LE_localize _ _ _ _ (by rw [ByteArray.size_append, ByteArray.size_append]; omega) h
  intro k hk
  have hi : pre.size + off + k = pre.size + (off + k) := by omega
  rw [hi, ba_get!_append_left (pre ++ chunk) post _ (by rw [ByteArray.size_append]; omega),
      ba_get!_append_right pre chunk _ (by omega) (by omega)]
  simp

theorem readU64LE_at_middle (pre chunk post : ByteArray) (off : Nat) (h : off + 8 ≤ chunk.size) :
    readU64LE (pre ++ chunk ++ post) (pre.size + off) = readU64LE chunk off := by
  apply readU64LE_localize _ _ _ _ (by rw [ByteArray.size_append, ByteArray.size_append]; omega) h
  intro k hk
  have hi : pre.size + off + k = pre.size + (off + k) := by omega
  rw [hi, ba_get!_append_left (pre ++ chunk) post _ (by rw [ByteArray.size_append]; omega),
      ba_get!_append_right pre chunk _ (by omega) (by omega)]
  simp

theorem readSlice_at_middle (pre chunk post : ByteArray) (off len : Nat) (h : off + len ≤ chunk.size) :
    readSlice (pre ++ chunk ++ post) (pre.size + off) len = .ok (chunk.extract off (off + len)) := by
  unfold readSlice
  have hNot : ¬ (pre.size + off + len > (pre ++ chunk ++ post).size) := by
    rw [ByteArray.size_append, ByteArray.size_append]; omega
  simp only [hNot, ↓reduceIte, pure, Except.pure]
  exact congrArg Except.ok (ba_extract_sub_append_middle pre chunk post off len h)

theorem readSlice_middle_full (pre chunk post : ByteArray) :
    readSlice (pre ++ chunk ++ post) pre.size chunk.size = .ok chunk := by
  unfold readSlice
  have hNot : ¬ (pre.size + chunk.size > (pre ++ chunk ++ post).size) := by
    rw [ByteArray.size_append, ByteArray.size_append]; omega
  simp only [hNot, ↓reduceIte, pure, Except.pure]
  exact congrArg Except.ok (ba_extract_append_middle pre chunk post)

theorem readU32LE_pushU32LE (bs : ByteArray) (v : UInt32) :
    readU32LE (pushU32LE bs v) bs.size = .ok v := by
  unfold readU32LE pushU32LE
  have hsz : ((((bs.push (v &&& 0xff).toUInt8).push ((v >>> 8) &&& 0xff).toUInt8).push
      ((v >>> 16) &&& 0xff).toUInt8).push ((v >>> 24) &&& 0xff).toUInt8).size = bs.size + 4 := by
    simp [ByteArray.size_push]
  simp only [hsz, show ¬ (bs.size + 4 > bs.size + 4) by omega, ↓reduceIte, pure, Except.pure]
  have hb0 : ((((bs.push (v &&& 0xff).toUInt8).push ((v >>> 8) &&& 0xff).toUInt8).push
      ((v >>> 16) &&& 0xff).toUInt8).push ((v >>> 24) &&& 0xff).toUInt8).get! bs.size = (v &&& 0xff).toUInt8 := by
    rw [ba_get!_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        ba_get!_push_lt _ _ _ (by simp [ByteArray.size_push]; omega),
        ba_get!_push_lt _ _ _ (by simp [ByteArray.size_push]),
        ba_get!_push_eq]
  have hb1 : ((((bs.push (v &&& 0xff).toUInt8).push ((v >>> 8) &&& 0xff).toUInt8).push
      ((v >>> 16) &&& 0xff).toUInt8).push ((v >>> 24) &&& 0xff).toUInt8).get! (bs.size + 1) = ((v >>> 8) &&& 0xff).toUInt8 := by
    rw [ba_get!_push_lt _ _ _ (by simp [ByteArray.size_push]),
        ba_get!_push_lt _ _ _ (by simp [ByteArray.size_push])]
    simpa [ByteArray.size_push] using ba_get!_push_eq (bs.push (v &&& 0xff).toUInt8) ((v >>> 8) &&& 0xff).toUInt8
  have hb2 : ((((bs.push (v &&& 0xff).toUInt8).push ((v >>> 8) &&& 0xff).toUInt8).push
      ((v >>> 16) &&& 0xff).toUInt8).push ((v >>> 24) &&& 0xff).toUInt8).get! (bs.size + 2) = ((v >>> 16) &&& 0xff).toUInt8 := by
    rw [ba_get!_push_lt _ _ _ (by simp [ByteArray.size_push])]
    simpa [ByteArray.size_push] using ba_get!_push_eq ((bs.push (v &&& 0xff).toUInt8).push ((v >>> 8) &&& 0xff).toUInt8) ((v >>> 16) &&& 0xff).toUInt8
  have hb3 : ((((bs.push (v &&& 0xff).toUInt8).push ((v >>> 8) &&& 0xff).toUInt8).push
      ((v >>> 16) &&& 0xff).toUInt8).push ((v >>> 24) &&& 0xff).toUInt8).get! (bs.size + 3) = ((v >>> 24) &&& 0xff).toUInt8 := by
    simpa [ByteArray.size_push] using ba_get!_push_eq (((bs.push (v &&& 0xff).toUInt8).push ((v >>> 8) &&& 0xff).toUInt8).push ((v >>> 16) &&& 0xff).toUInt8) ((v >>> 24) &&& 0xff).toUInt8
  rw [hb0, hb1, hb2, hb3, u32_le_roundTrip]

theorem readU64LE_pushU64LE (bs : ByteArray) (v : UInt64) :
    readU64LE (pushU64LE bs v) bs.size = .ok v := by
  unfold readU64LE pushU64LE
  let lo := (v &&& 0xffffffff).toUInt32
  let hi := ((v >>> 32) &&& 0xffffffff).toUInt32
  have hsz : (pushU32LE (pushU32LE bs lo) hi).size = bs.size + 8 := by simp [pushU32LE_size]
  have hlo : readU32LE (pushU32LE (pushU32LE bs lo) hi) bs.size = .ok lo := by
    rw [readU32LE_localize (pushU32LE (pushU32LE bs lo) hi) (pushU32LE bs lo) bs.size bs.size
          (by rw [hsz]; omega) (by rw [pushU32LE_size]; omega)
          (fun k hk => pushU32LE_get!_lt (pushU32LE bs lo) hi (bs.size + k) (by rw [pushU32LE_size]; omega))]
    exact readU32LE_pushU32LE bs lo
  have hhi : readU32LE (pushU32LE (pushU32LE bs lo) hi) (bs.size + 4) = .ok hi := by
    simpa [pushU32LE_size] using readU32LE_pushU32LE (pushU32LE bs lo) hi
  dsimp only [lo, hi] at hsz hlo hhi
  simp only [hsz, show ¬ (bs.size + 8 > bs.size + 8) by omega, ↓reduceIte, hlo, hhi, bind, Except.bind, pure, Except.pure]
  exact congrArg Except.ok (u64_le_roundTrip v)

-- `putU32LE`, `putU64LE`, `putBytes` exact semantics & non-interference

theorem putU32LE_ok (bs : ByteArray) (off : Nat) (v : UInt32) (h : off + 4 ≤ bs.size) :
    ∃ out, putU32LE bs off v = .ok out ∧ out.size = bs.size ∧
      readU32LE out off = .ok v ∧
      (∀ i, (i < off ∨ off + 4 ≤ i) → out.get! i = bs.get! i) := by
  unfold putU32LE
  simp only [show ¬ (off + 4 > bs.size) by omega, ↓reduceIte, pure, Except.pure]
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · simp [ByteArray.size_set!]
  · unfold readU32LE
    have hsz : ((((bs.set! off (v &&& 0xff).toUInt8).set! (off + 1) ((v >>> 8) &&& 0xff).toUInt8).set!
        (off + 2) ((v >>> 16) &&& 0xff).toUInt8).set! (off + 3) ((v >>> 24) &&& 0xff).toUInt8).size = bs.size := by
      simp [ByteArray.size_set!]
    simp only [hsz, show ¬ (off + 4 > bs.size) by omega, ↓reduceIte, pure, Except.pure]
    rw [ba_get!_set!_ne _ _ _ _ (by omega), ba_get!_set!_ne _ _ _ _ (by omega),
        ba_get!_set!_ne _ _ _ _ (by omega), ba_get!_set!_eq _ _ _ (by omega),
        ba_get!_set!_ne _ _ _ _ (by omega), ba_get!_set!_ne _ _ _ _ (by omega),
        ba_get!_set!_eq _ _ _ (by simp [ByteArray.size_set!]; omega),
        ba_get!_set!_ne _ _ _ _ (by omega),
        ba_get!_set!_eq _ _ _ (by simp [ByteArray.size_set!]; omega),
        ba_get!_set!_eq _ _ _ (by simp [ByteArray.size_set!]; omega),
        u32_le_roundTrip]
  · intro i hi
    rw [ba_get!_set!_ne _ _ _ _ (by omega), ba_get!_set!_ne _ _ _ _ (by omega),
        ba_get!_set!_ne _ _ _ _ (by omega), ba_get!_set!_ne _ _ _ _ (by omega)]

theorem putU64LE_ok (bs : ByteArray) (off : Nat) (v : UInt64) (h : off + 8 ≤ bs.size) :
    ∃ out, putU64LE bs off v = .ok out ∧ out.size = bs.size ∧
      readU64LE out off = .ok v ∧
      (∀ i, (i < off ∨ off + 8 ≤ i) → out.get! i = bs.get! i) := by
  unfold putU64LE
  simp only [show ¬ (off + 8 > bs.size) by omega, ↓reduceIte]
  let lo := (v &&& 0xffffffff).toUInt32
  let hi := ((v >>> 32) &&& 0xffffffff).toUInt32
  obtain ⟨bs1, h1, hsz1, hr1, hpres1⟩ := putU32LE_ok bs off lo (by omega)
  obtain ⟨bs2, h2, hsz2, hr2, hpres2⟩ := putU32LE_ok bs1 (off + 4) hi (by omega)
  dsimp only [lo, hi] at h1 h2
  simp only [h1, h2, bind, Except.bind]
  refine ⟨bs2, rfl, by omega, ?_, ?_⟩
  · unfold readU64LE
    have hr1' : readU32LE bs2 off = .ok lo := by
      rw [readU32LE_localize bs2 bs1 off off (by omega) (by omega) (fun k hk => hpres2 (off + k) (by omega))]
      exact hr1
    simp only [show ¬ (off + 8 > bs2.size) by omega, ↓reduceIte, hr1', hr2, bind, Except.bind, pure, Except.pure]
    exact congrArg Except.ok (u64_le_roundTrip v)
  · intro i hi'
    rw [hpres2 i (by omega), hpres1 i (by omega)]

theorem range_size_zero (n : Nat) : [:n].size = n := by
  simp [Std.Legacy.Range.size]

theorem range_size_sub (a b : Nat) : [a:b].size = b - a := by
  simp [Std.Legacy.Range.size]

theorem except_forIn_range_unit_ok (start len : Nat)
    (f : Nat → Except String (ForInStep PUnit))
    (h : ∀ i, start ≤ i → i < start + len → f i = .ok (.yield ())) :
    forIn (m := Except String) (List.range' start len) () (fun i _ => f i) = .ok () := by
  induction len generalizing start with
  | zero => rfl
  | succ l ih =>
    simp only [List.range', List.forIn_cons, h start (by omega) (by omega), bind, Except.bind]
    exact ih (start + 1) (fun i h1 h2 => h i (by omega) (by omega))

theorem except_forIn_range_unit_inv (start len : Nat)
    (f : Nat → Except String (ForInStep PUnit))
    (hYield : ∀ i, start ≤ i → i < start + len → f i = .ok (.yield ()) ∨ ∃ e, f i = .error e)
    (hOk : forIn (m := Except String) (List.range' start len) () (fun i _ => f i) = .ok ()) :
    ∀ i, start ≤ i → i < start + len → f i = .ok (.yield ()) := by
  induction len generalizing start with
  | zero => intro _ h1 h2; omega
  | succ l ih =>
    simp only [List.range', List.forIn_cons] at hOk
    rcases hYield start (by omega) (by omega) with hY | ⟨e, hE⟩
    · simp only [hY, bind, Except.bind] at hOk
      intro i h1 h2
      by_cases hEq : i = start
      · subst i; exact hY
      · exact ih (start + 1) (fun j hj1 hj2 => hYield j (by omega) (by omega)) hOk i (by omega) (by omega)
    · simp [hE, bind, Except.bind] at hOk

theorem putBytes_ok (bs : ByteArray) (off : Nat) (src : ByteArray) (h : off + src.size ≤ bs.size) :
    ∃ out, putBytes bs off src = .ok out ∧ out.size = bs.size ∧
      (∀ k, k < src.size → out.get! (off + k) = src.get! k) ∧
      (∀ i, (i < off ∨ off + src.size ≤ i) → out.get! i = bs.get! i) := by
  unfold putBytes
  simp only [show ¬ (off + src.size > bs.size) by omega, ↓reduceIte,
    Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
  have hLoop : ∀ (len start : Nat) (acc : ByteArray),
      start + len ≤ src.size → acc.size = bs.size →
      ∃ out, forIn (m := Except String) (List.range' start len) acc
          (fun i a => pure (.yield (a.set! (off + i) (src.get! i)))) = .ok out ∧
        out.size = bs.size ∧
        (∀ k, start ≤ k → k < start + len → out.get! (off + k) = src.get! k) ∧
        (∀ i, (i < off + start ∨ off + start + len ≤ i) → out.get! i = acc.get! i) := by
    intro len
    induction len with
    | zero =>
      intro start acc _ hsz
      exact ⟨acc, rfl, hsz, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
    | succ l ih =>
      intro start acc hB hsz
      simp only [List.range', List.forIn_cons, pure, Except.pure, bind, Except.bind]
      obtain ⟨out, hOut, hOutSz, hIn, hPres⟩ := ih (start + 1) (acc.set! (off + start) (src.get! start))
        (by omega) (by rw [ByteArray.size_set!]; exact hsz)
      refine ⟨out, hOut, hOutSz, ?_, ?_⟩
      · intro k hk1 hk2
        by_cases hEq : k = start
        · subst k
          rw [hPres (off + start) (by omega), ba_get!_set!_eq acc (off + start) _ (by omega)]
        · exact hIn k (by omega) (by omega)
      · intro i hi
        rw [hPres i (by omega), ba_get!_set!_ne acc (off + start) i _ (by omega)]
  obtain ⟨out, hOut, hOutSz, hIn, hPres⟩ := hLoop src.size 0 bs (by omega) rfl
  simp only [pure, Except.pure] at hOut
  simp only [hOut, bind, Except.bind, pure, Except.pure]
  exact ⟨out, rfl, hOutSz, fun k hk => hIn k (by omega) (by omega), fun i hi => hPres i (by omega)⟩

-- `checkAllZero` and `checkBytesEqual`

theorem checkAllZero_of_forall (bs : ByteArray) (off len : Nat) (lbl : String)
    (hB : off + len ≤ bs.size) (hZ : ∀ i, i < len → bs.get! (off + i) = 0) :
    checkAllZero bs off len lbl = .ok () := by
  unfold checkAllZero
  simp only [show ¬ (off + len > bs.size) by omega, ↓reduceIte,
    Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
  rw [except_forIn_range_unit_ok 0 len _ (fun i _ hi => by
    have hz := hZ i (by omega)
    simp [hz, pure, Except.pure])]
  rfl

theorem checkBytesEqual_self (bs : ByteArray) (lbl : String) :
    checkBytesEqual bs bs lbl = .ok () := by
  unfold checkBytesEqual
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero, pure, Except.pure]
  rw [except_forIn_range_unit_ok 0 bs.size _ (fun _ _ _ => rfl)]
  rfl

-- ASCII / UTF-8 / `readFixedAscii` / `readCString` roundtrips

theorem string_fromUTF8?_toUTF8 (s : String) : String.fromUTF8? s.toUTF8 = some s := by
  cases s with
  | ofByteArray ba h =>
    simp [String.fromUTF8?, String.toUTF8, h]
    rfl

theorem validateAsciiNonNul_spec (s lbl : String) (bs : ByteArray)
    (h : validateAsciiNonNul s lbl = .ok bs) :
    bs = s.toUTF8 ∧ ∀ i, i < bs.size → bs.get! i ≠ 0 ∧ bs.get! i < 0x80 := by
  unfold validateAsciiNonNul at h
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at h
  let step : Nat → PUnit → Except String (ForInStep PUnit) := fun i _ =>
    if (s.toUTF8.get! i == 0 || decide (s.toUTF8.get! i ≥ 0x80)) = true then do
      throw s!"{lbl}: invalid byte {toHex (s.toUTF8.get! i).toNat} at index {i}"
      pure (ForInStep.yield PUnit.unit)
    else pure (ForInStep.yield PUnit.unit)
  change (do let _ ← forIn (m := Except String) (List.range' 0 s.toUTF8.size) PUnit.unit step; pure s.toUTF8) = .ok bs at h
  cases hLoop : forIn (m := Except String) (List.range' 0 s.toUTF8.size) PUnit.unit step with
  | error e =>
    rw [hLoop] at h
    simp only [bind, Except.bind] at h
    cases h
  | ok u =>
    rw [hLoop] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst bs
    refine ⟨rfl, fun i hi => ?_⟩
    have hInv := except_forIn_range_unit_inv 0 s.toUTF8.size (fun i => step i ()) (fun j _ _ => by
      dsimp only [step]
      by_cases hc : (s.toUTF8.get! j == 0 || decide (s.toUTF8.get! j ≥ 0x80)) = true
      · right; simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
        exact ⟨_, rfl⟩
      · left; simp only [ite_eq_right (fun h => absurd h hc), pure, Except.pure]) hLoop i (by omega) (by omega)
    dsimp only [step] at hInv
    by_cases hc : (s.toUTF8.get! i == 0 || decide (s.toUTF8.get! i ≥ 0x80)) = true
    · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hInv
      cases hInv
    · simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hc
      exact ⟨hc.1, Nat.lt_of_not_ge hc.2⟩

theorem decodeAsciiBytes_of_valid (s lbl : String)
    (hValid : ∀ i, i < s.toUTF8.size → s.toUTF8.get! i ≠ 0 ∧ s.toUTF8.get! i < 0x80) :
    decodeAsciiBytes s.toUTF8 lbl = .ok s := by
  unfold decodeAsciiBytes
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
  rw [except_forIn_range_unit_ok 0 s.toUTF8.size _ (fun i _ hi => by
    have ⟨hNe, hLt⟩ := hValid i (by omega)
    have hCond : (s.toUTF8.get! i == 0 || decide (s.toUTF8.get! i ≥ 0x80)) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
      exact ⟨hNe, Nat.not_le.mpr hLt⟩
    simp only [hCond, Bool.false_eq_true, ↓reduceIte, pure, Except.pure])]
  simp only [bind, Except.bind]
  rw [string_fromUTF8?_toUTF8]
  rfl

theorem readFixedAscii_of_valid (bs : ByteArray) (off width : Nat) (s lbl : String)
    (hFit : off + width ≤ bs.size) (hLen : s.toUTF8.size < width)
    (hValid : ∀ i, i < s.toUTF8.size → s.toUTF8.get! i ≠ 0 ∧ s.toUTF8.get! i < 0x80)
    (hPrefix : ∀ i, i < s.toUTF8.size → bs.get! (off + i) = s.toUTF8.get! i)
    (hPad : ∀ i, s.toUTF8.size ≤ i → i < width → bs.get! (off + i) = 0) :
    readFixedAscii bs off width lbl = .ok s := by
  unfold readFixedAscii
  simp only [show ¬ (off + width > bs.size) by omega, ↓reduceIte,
    Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
  let step : Nat → Option Nat → Except String (ForInStep (Option Nat)) := fun i nulPos =>
    let b := bs.get! (off + i)
    match nulPos with
    | none =>
      if (b == 0) = true then pure (.yield (some i))
      else if b ≥ 0x80 then do
        throw s!"{lbl}: non-ASCII byte {toHex b.toNat} at offset {off + i}"
        pure (.yield nulPos)
      else pure (.yield nulPos)
    | some _ =>
      if (b != 0) = true then do
        throw s!"{lbl}: non-zero padding byte {toHex b.toNat} after NUL at offset {off + i}"
        pure (.yield nulPos)
      else pure (.yield nulPos)
  have hPost : ∀ (l start : Nat), s.toUTF8.size ≤ start → start + l ≤ width →
      forIn (m := Except String) (List.range' start l) (some s.toUTF8.size) step = .ok (some s.toUTF8.size) := by
    intro l
    induction l with
    | zero => intro _ _ _; rfl
    | succ l ih =>
      intro start h1 h2
      have hz := hPad start h1 (by omega)
      simp only [List.range', List.forIn_cons, step, hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
        pure, Except.pure, bind, Except.bind]
      exact ih (start + 1) (by omega) (by omega)
  have hAll : ∀ (l start : Nat), start + l = width → start ≤ s.toUTF8.size →
      forIn (m := Except String) (List.range' start l) none step = .ok (some s.toUTF8.size) := by
    intro l
    induction l with
    | zero => intro start h1 h2; omega
    | succ l ih =>
      intro start h1 h2
      simp only [List.range', List.forIn_cons]
      by_cases hEq : start = s.toUTF8.size
      · subst start
        have hz := hPad s.toUTF8.size (by omega) (by omega)
        simp only [step, hz, beq_self_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind]
        exact hPost l (s.toUTF8.size + 1) (by omega) (by omega)
      · have hb := hPrefix start (by omega)
        have ⟨hNe, hLt⟩ := hValid start (by omega)
        have h0 : (bs.get! (off + start) == 0) = false := by rw [hb, beq_eq_false_iff_ne]; exact hNe
        have h80 : ¬ (bs.get! (off + start) ≥ 0x80) := by rw [hb]; exact Nat.not_le.mpr hLt
        simp only [step, h0, h80, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind]
        exact ih (start + 1) (by omega) (by omega)
  have hLoopRes : forIn (m := Except String) (List.range' 0 width) none step = .ok (some s.toUTF8.size) :=
    hAll width 0 (by omega) (by omega)
  change (do
    let nulPos ← forIn (m := Except String) (List.range' 0 width) none step
    match nulPos with
    | none => throw s!"{lbl}: fixed string at offset {off} is missing NUL terminator"
    | some len =>
      let slice := bs.extract off (off + len)
      decodeAsciiBytes slice lbl) = .ok s
  rw [hLoopRes]
  simp only [bind, Except.bind]
  have hSliceEq : bs.extract off (off + s.toUTF8.size) = s.toUTF8 := by
    apply ba_ext_get!
    · rw [ByteArray.size_extract]; omega
    · intro i hi
      have hszE : (bs.extract off (off + s.toUTF8.size)).size = s.toUTF8.size := by
        rw [ByteArray.size_extract]; omega
      rw [hszE] at hi
      rw [ba_get!_extract bs off (off + s.toUTF8.size) i (by omega) (by omega)]
      exact hPrefix i hi
  rw [hSliceEq]
  exact decodeAsciiBytes_of_valid s lbl hValid

theorem encodeFixedAscii_spec (s : String) (width : Nat) (lbl1 lbl2 : String) (buf : ByteArray)
    (h : encodeFixedAscii s width lbl1 = .ok buf) :
    buf.size = width ∧ s.toUTF8.size < width ∧
    (∀ i, i < s.toUTF8.size → s.toUTF8.get! i ≠ 0 ∧ s.toUTF8.get! i < 0x80) ∧
    (∀ i, i < s.toUTF8.size → buf.get! i = s.toUTF8.get! i) ∧
    (∀ i, s.toUTF8.size ≤ i → i < width → buf.get! i = 0) ∧
    readFixedAscii buf 0 width lbl2 = .ok s := by
  unfold encodeFixedAscii at h
  by_cases hw : width = 0
  · simp [hw, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · have hwn : (width == 0) = false := by simp [hw]
    simp only [hwn, Bool.false_eq_true, ↓reduceIte] at h
    cases hv : validateAsciiNonNul s lbl1 with
    | error e => simp [hv, bind, Except.bind] at h
    | ok bytes =>
      obtain ⟨rfl, hVal⟩ := validateAsciiNonNul_spec s lbl1 bytes hv
      simp only [hv, bind, Except.bind] at h
      by_cases hlen : s.toUTF8.size ≥ width
      · simp only [hlen, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h
        cases h
      · simp only [hlen, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
        subst buf
        have hlt : s.toUTF8.size < width := by omega
        have hsz : (pushZeros s.toUTF8 (width - s.toUTF8.size)).size = width := by
          rw [ba_size_pushZeros]; omega
        have hPre : ∀ i, i < s.toUTF8.size → (pushZeros s.toUTF8 (width - s.toUTF8.size)).get! i = s.toUTF8.get! i :=
          fun i hi => ba_get!_pushZeros_left _ _ i hi
        have hPad : ∀ i, s.toUTF8.size ≤ i → i < width → (pushZeros s.toUTF8 (width - s.toUTF8.size)).get! i = 0 :=
          fun i h1 h2 => ba_get!_pushZeros_right _ _ i h1 (by omega)
        refine ⟨hsz, hlt, hVal, hPre, hPad, ?_⟩
        exact readFixedAscii_of_valid _ 0 width s lbl2 (by omega) hlt hVal
          (fun i hi => by simpa using hPre i hi) (fun i h1 h2 => by simpa using hPad i h1 h2)

theorem readCString_of_valid (bs : ByteArray) (off limit : Nat) (s lbl : String)
    (hLim : limit ≤ bs.size) (hFit : off + s.toUTF8.size < limit)
    (hValid : ∀ i, i < s.toUTF8.size → s.toUTF8.get! i ≠ 0 ∧ s.toUTF8.get! i < 0x80)
    (hBytes : ∀ i, i < s.toUTF8.size → bs.get! (off + i) = s.toUTF8.get! i)
    (hNul : bs.get! (off + s.toUTF8.size) = 0) :
    readCString bs off limit lbl = .ok (s, s.toUTF8.size) := by
  unfold readCString
  simp only [show (decide (limit > bs.size) || decide (off > limit)) = false by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega,
    Bool.false_eq_true, ↓reduceIte]
  let body : Unit → Option Nat × Nat → Except String (ForInStep (Option Nat × Nat)) :=
    fun _ (found, i) =>
      if i < limit && found.isNone then
        let b := bs.get! i
        if b == 0 then pure (.yield (some (i - off), i + 1))
        else if b >= 0x80 then throw s!"{lbl}: non-ASCII byte {toHex b.toNat} at offset {i}"
        else pure (.yield (found, i + 1))
      else pure (.done (found, i))
  have hDone : ∀ (k i : Nat),
      Lean.Loop.forIn Lean.Loop.mk (some k, i) body = .ok (some k, i) := by
    intro k i
    rw [Lean.Loop.forIn_eq_of_monadTail]
    simp [body, bind, Except.bind, pure, Except.pure]
  have hWalk : ∀ (rem : Nat), rem ≤ s.toUTF8.size →
      Lean.Loop.forIn Lean.Loop.mk (none, off + (s.toUTF8.size - rem)) body =
        .ok (some s.toUTF8.size, off + s.toUTF8.size + 1) := by
    intro rem
    induction rem with
    | zero =>
      intro _
      rw [Lean.Loop.forIn_eq_of_monadTail]
      simp only [Nat.sub_zero, body, Option.isNone_none, Bool.and_true, decide_eq_true_eq,
        show off + s.toUTF8.size < limit by omega, ↓reduceIte, hNul, beq_self_eq_true,
        Nat.add_sub_cancel_left, pure, Except.pure, bind, Except.bind]
      exact hDone s.toUTF8.size (off + s.toUTF8.size + 1)
    | succ r ih =>
      intro hle
      rw [Lean.Loop.forIn_eq_of_monadTail]
      let pos := s.toUTF8.size - (r + 1)
      have hposLt : pos < s.toUTF8.size := by omega
      have hb := hBytes pos hposLt
      have ⟨hNe, hLt⟩ := hValid pos hposLt
      have h0 : (bs.get! (off + pos) == 0) = false := by rw [hb, beq_eq_false_iff_ne]; exact hNe
      have h80 : ¬ (bs.get! (off + pos) ≥ 0x80) := by rw [hb]; exact Nat.not_le.mpr hLt
      have hStep : off + pos + 1 = off + (s.toUTF8.size - r) := by omega
      simp only [body, pos, Option.isNone_none, Bool.and_true, decide_eq_true_eq,
        show off + pos < limit by omega, ↓reduceIte, h0, h80, Bool.false_eq_true,
        pure, Except.pure, bind, Except.bind]
      rw [hStep]
      exact ih (by omega)
  have hLoop := hWalk s.toUTF8.size (Nat.le_refl _)
  simp only [Nat.sub_self, Nat.add_zero] at hLoop
  change (do
    let r ← Lean.Loop.forIn Lean.Loop.mk (none, off) body
    match r.1 with
    | none => throw s!"{lbl}: unterminated string starting at offset {off}"
    | some len =>
      let slice := bs.extract off (off + len)
      let s ← decodeAsciiBytes slice lbl
      pure (s, len)) = .ok (s, s.toUTF8.size)
  rw [hLoop]
  simp only [bind, Except.bind]
  have hSliceEq : bs.extract off (off + s.toUTF8.size) = s.toUTF8 := by
    apply ba_ext_get!
    · rw [ByteArray.size_extract]; omega
    · intro i hi
      have hszE : (bs.extract off (off + s.toUTF8.size)).size = s.toUTF8.size := by
        rw [ByteArray.size_extract]; omega
      rw [hszE] at hi
      rw [ba_get!_extract bs off (off + s.toUTF8.size) i (by omega) (by omega)]
      exact hBytes i hi
  rw [hSliceEq, decodeAsciiBytes_of_valid s lbl hValid]
  rfl

-- `checkRangesDisjoint` for strictly ordered non-overlapping ranges

theorem checkRangesDisjoint_of_ordered (ranges : Array ByteRange) (kind : String)
    (minStart : Nat) (maxEnd : Option Nat)
    (hValid : ∀ i, i < ranges.size →
      ranges[i]!.size > 0 ∧ minStart ≤ ranges[i]!.start ∧
      ranges[i]!.start + ranges[i]!.size ≤ maxU64Nat + 1 ∧
      (∀ cap, maxEnd = some cap → ranges[i]!.start + ranges[i]!.size ≤ cap))
    (hOrd : ∀ i j, i < j → j < ranges.size →
      ranges[i]!.start + ranges[i]!.size ≤ ranges[j]!.start) :
    checkRangesDisjoint ranges kind minStart maxEnd = .ok () := by
  unfold checkRangesDisjoint
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size_sub, Nat.sub_zero]
  have hForList : ∀ {α : Type} (xs : List α) (f : α → Except String (ForInStep PUnit)),
      (∀ x ∈ xs, f x = .ok (.yield ())) →
      forIn (m := Except String) xs () (fun x _ => f x) = .ok () := by
    intro α xs f hf
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.forIn_cons, hf a (by simp), bind, Except.bind]
      exact ih (fun x hx => hf x (by simp [hx]))
  have hMem : ∀ r ∈ ranges.toList,
      r.size > 0 ∧ minStart ≤ r.start ∧ r.start + r.size ≤ maxU64Nat + 1 ∧
      (∀ cap, maxEnd = some cap → r.start + r.size ≤ cap) := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    have hi' : i < ranges.size := hi
    have hgi : ranges.toList[i] = ranges[i]! := by simp [getElem!_pos, hi']
    rw [hgi]; exact hValid i hi'
  rw [← Array.forIn_toList]
  rw [hForList ranges.toList _ (fun r hr => by
    have ⟨hs, hmin, hu64, hcap⟩ := hMem r hr
    simp only [show (r.size == 0) = false by simp; omega, show ¬ (r.start < minStart) by omega,
      show ¬ (r.start + r.size > maxU64Nat + 1) by omega, Bool.false_eq_true, ↓reduceIte]
    cases hme : maxEnd with
    | none => rfl
    | some cap =>
      have hle := hcap cap hme
      simp only [show ¬ (r.start + r.size > cap) by omega, ↓reduceIte, pure, Except.pure])]
  simp only [bind, Except.bind]
  rw [except_forIn_range_unit_ok 0 ranges.size _ (fun i _ hi => by
    rw [except_forIn_range_unit_ok (i + 1) (ranges.size - (i + 1)) _ (fun j hj1 hj2 => by
      have hle := hOrd i j (by omega) (by omega)
      have hNoOv : (decide (ranges[i]!.start < ranges[j]!.start + ranges[j]!.size) &&
          decide (ranges[j]!.start < ranges[i]!.start + ranges[i]!.size)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; right; omega
      simp only [hNoOv, Bool.false_eq_true, ↓reduceIte, pure, Except.pure])]
    rfl)]
  rfl


end Vane.Proofs.C5HwxRoundTrip
