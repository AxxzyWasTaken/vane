import Vane.Proofs.C5HwxBytes
import Vane.Proofs.C5HwxTaskStream
import Vane.Proofs.C5HwxDescriptors

/-!
# Sub-Milestone C5b — `HwxLayout` Structure & `emitHwx` Loop Specifications
-/

namespace Vane.Proofs.C5HwxRoundTrip

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify

-- ============================================================================
-- Part D: Full HWX Mach-O Container Roundtrip (`emitHwx` → `validateHwx` + `resolveBarTarget`)
-- ============================================================================

theorem target_cpuSubtype_roundTrip (t : Target) :
    Target.ofCpuSubtype? t.cpuSubtype = some t := by
  cases t <;> rfl

theorem surfaceDirection_roundTrip (d : SurfaceDirection) :
    SurfaceDirection.ofUInt32? d.toUInt32 = some d := by
  cases d <;> rfl

theorem u32_toNat_of_le (n : Nat) (h : n ≤ maxU32Nat) : n.toUInt32.toNat = n := by
  change n % 4294967296 = n
  unfold maxU32Nat at h; exact Nat.mod_eq_of_lt (by omega)

theorem u64_toNat_of_le (n : Nat) (h : n ≤ maxU64Nat) : n.toUInt64.toNat = n := by
  change n % 18446744073709551616 = n
  unfold maxU64Nat at h; exact Nat.mod_eq_of_lt (by omega)

theorem u8_toNat_of_lt (n : Nat) (h : n < 256) : n.toUInt8.toNat = n := by
  change n % 256 = n; exact Nat.mod_eq_of_lt h

theorem addU64_ok_of_le (a b : UInt64) (lbl : String) (h : a.toNat + b.toNat ≤ maxU64Nat) :
    addU64 a b lbl = .ok (a + b) := by
  unfold addU64
  simp only [show ¬ (a.toNat + b.toNat > maxU64Nat) by omega, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, u64_toNat_of_le _ h]
  change (a.toNat + b.toNat) = (a.toNat + b.toNat) % 18446744073709551616
  unfold maxU64Nat at h; exact (Nat.mod_eq_of_lt (by omega)).symm

theorem addU64_eq_ok_elim {a b r : UInt64} {lbl : String} (h : addU64 a b lbl = .ok r) :
    a.toNat + b.toNat ≤ maxU64Nat ∧ r = a + b ∧ r.toNat = a.toNat + b.toNat := by
  unfold addU64 at h
  by_cases hgt : a.toNat + b.toNat > maxU64Nat
  · simp [hgt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simp only [hgt, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    subst h
    have hle : a.toNat + b.toNat ≤ maxU64Nat := by omega
    have hEq : (a.toNat + b.toNat).toUInt64 = a + b := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_add, u64_toNat_of_le _ hle]
      change (a.toNat + b.toNat) = (a.toNat + b.toNat) % 18446744073709551616
      unfold maxU64Nat at hle; exact (Nat.mod_eq_of_lt (by omega)).symm
    exact ⟨hle, hEq, u64_toNat_of_le _ hle⟩

theorem mulU64_label_indep {a b r : UInt64} {l1 l2 : String} (h : mulU64 a b l1 = .ok r) :
    mulU64 a b l2 = .ok r := by
  unfold mulU64 at h ⊢
  by_cases hgt : a.toNat * b.toNat > maxU64Nat
  · simp [hgt, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  · simpa [hgt] using h

theorem relocInfo_decode (kOrd : Nat) (h : kOrd < 16) :
    let info : UInt32 := ((7 : UInt32) <<< 24) ||| (kOrd.toUInt32 &&& 0xffffff)
    info >>> 24 = 7 ∧ (info &&& 0xffffff).toNat = kOrd := by
  dsimp only
  have hkMod : kOrd.toUInt32.toNat = kOrd := by
    change kOrd % 4294967296 = kOrd; exact Nat.mod_eq_of_lt (by omega)
  have hkAnd : (kOrd.toUInt32 &&& 0xffffff).toNat = kOrd := by
    rw [UInt32.toNat_and, hkMod]
    have hm : (0xffffff : UInt32).toNat = 2 ^ 24 - 1 := rfl
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt (by omega)
  have h7sh : ((7 : UInt32) <<< 24).toNat = 7 * 2 ^ 24 := by decide
  constructor
  · apply u32_eq_of_testBit; intro i hi
    simp only [UInt32.toNat_shiftRight, UInt32.toNat_or, h7sh, hkAnd,
      show (24 : UInt32).toNat % 32 = 24 from rfl, Nat.testBit_shiftRight, Nat.testBit_or]
    have h7eq : (7 : UInt32).toNat = 7 := rfl
    rw [h7eq]
    by_cases hlt : i < 8
    · have h0 : kOrd.testBit (24 + i) = false := Nat.testBit_lt_two_pow (by
        calc kOrd < 16 := h
          _ = 2 ^ 4 := rfl
          _ ≤ 2 ^ (24 + i) := Nat.pow_le_pow_right (by omega) (by omega))
      rw [h0, Bool.or_false]
      have hmul : (7 * 2 ^ 24).testBit (24 + i) = (7 : Nat).testBit i := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
        simp [show 24 ≤ 24 + i by omega, Nat.add_sub_cancel_left]
      exact hmul
    · have h0 : kOrd.testBit (24 + i) = false := Nat.testBit_lt_two_pow (by
        calc kOrd < 16 := h
          _ = 2 ^ 4 := rfl
          _ ≤ 2 ^ (24 + i) := Nat.pow_le_pow_right (by omega) (by omega))
      have h1 : (7 * 2 ^ 24).testBit (24 + i) = false := Nat.testBit_lt_two_pow (by
        calc 7 * 2 ^ 24 < 2 ^ 3 * 2 ^ 24 := by omega
          _ = 2 ^ 27 := rfl
          _ ≤ 2 ^ (24 + i) := Nat.pow_le_pow_right (by omega) (by omega))
      have h2 : (7 : Nat).testBit i = false := Nat.testBit_lt_two_pow (by
        calc 7 < 2 ^ 8 := by omega
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega))
      rw [h0, h1, h2]; rfl
  · rw [UInt32.toNat_and, UInt32.toNat_or, h7sh, hkAnd]
    have hm : (0xffffff : UInt32).toNat = 2 ^ 24 - 1 := rfl
    rw [hm, Nat.and_two_pow_sub_one_eq_mod]
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_mod_two_pow, Nat.testBit_or]
    by_cases hi : i < 24
    · have h70 : (7 * 2 ^ 24).testBit i = false := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]; simp [show ¬ (24 ≤ i) by omega]
      simp [hi, h70]
    · have hk0 : kOrd.testBit i = false := Nat.testBit_lt_two_pow (by
        calc kOrd < 16 := h
          _ = 2 ^ 4 := rfl
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega))
      simp [hi, hk0]

/-- Contiguous sub-chunk localization inside an emitted Mach-O binary. -/
def ChunkAt (bs : ByteArray) (off : Nat) (chunk : ByteArray) : Prop :=
  off + chunk.size ≤ bs.size ∧ ∀ k, k < chunk.size → bs.get! (off + k) = chunk.get! k

theorem chunkAt_append_right (pre chunk : ByteArray) :
    ChunkAt (pre ++ chunk) pre.size chunk :=
  ⟨by rw [ByteArray.size_append]; exact Nat.le_refl _,
   fun k hk => by
     rw [ba_get!_append_right pre chunk (pre.size + k) (by omega) (by omega), Nat.add_sub_cancel_left]⟩

theorem chunkAt_mono {a b : ByteArray} (hPre : BytePrefix a b) {off : Nat} {chunk : ByteArray}
    (hC : ChunkAt a off chunk) : ChunkAt b off chunk :=
  ⟨by have := hPre.1; have := hC.1; omega,
   fun k hk => by rw [hPre.2 (off + k) (by have := hC.1; omega)]; exact hC.2 k hk⟩

theorem chunkAt_readU8 {bs chunk : ByteArray} {off p : Nat}
    (hC : ChunkAt bs off chunk) (hp : p < chunk.size) :
    readU8 bs (off + p) = readU8 chunk p :=
  readU8_localize bs chunk (off + p) p (by have := hC.1; omega) hp (hC.2 p hp)

theorem chunkAt_readU32LE {bs chunk : ByteArray} {off p : Nat}
    (hC : ChunkAt bs off chunk) (hp : p + 4 ≤ chunk.size) :
    readU32LE bs (off + p) = readU32LE chunk p :=
  readU32LE_localize bs chunk (off + p) p (by have := hC.1; omega) hp
    (fun k hk => by have := hC.2 (p + k) (by omega); simpa [Nat.add_assoc] using this)

theorem chunkAt_readU64LE {bs chunk : ByteArray} {off p : Nat}
    (hC : ChunkAt bs off chunk) (hp : p + 8 ≤ chunk.size) :
    readU64LE bs (off + p) = readU64LE chunk p :=
  readU64LE_localize bs chunk (off + p) p (by have := hC.1; omega) hp
    (fun k hk => by have := hC.2 (p + k) (by omega); simpa [Nat.add_assoc] using this)

theorem chunkAt_readSlice {bs chunk : ByteArray} {off p len : Nat}
    (hC : ChunkAt bs off chunk) (hp : p + len ≤ chunk.size) :
    readSlice bs (off + p) len = readSlice chunk p len :=
  readSlice_localize bs chunk (off + p) p len (by have := hC.1; omega) hp
    (fun k hk => by have := hC.2 (p + k) (by omega); simpa [Nat.add_assoc] using this)

theorem chunkAt_readSlice_full {bs chunk : ByteArray} {off : Nat}
    (hC : ChunkAt bs off chunk) :
    readSlice bs off chunk.size = .ok chunk := by
  have h1 := chunkAt_readSlice hC (p := 0) (len := chunk.size) (by omega)
  simp only [Nat.add_zero] at h1
  rw [h1]
  unfold readSlice
  simp only [Nat.zero_add, show ¬ (chunk.size > chunk.size) by omega, ↓reduceIte, pure, Except.pure, Except.ok.injEq]
  apply ba_ext_get!
  · rw [ByteArray.size_extract]; omega
  · intro i hi
    rw [ByteArray.size_extract] at hi
    rw [ba_get!_extract chunk 0 chunk.size i (Nat.le_refl _) (by omega), Nat.zero_add]

theorem chunkAt_checkAllZero {bs chunk : ByteArray} {off p len : Nat} {lbl : String}
    (hC : ChunkAt bs off chunk) (hp : p + len ≤ chunk.size)
    (hZ : checkAllZero chunk p len lbl = .ok ()) :
    checkAllZero bs (off + p) len lbl = .ok () := by
  apply checkAllZero_of_forall bs (off + p) len lbl (by have := hC.1; omega)
  intro i hi
  have hget : bs.get! (off + p + i) = chunk.get! (p + i) := by
    have := hC.2 (p + i) (by omega); simpa [Nat.add_assoc] using this
  rw [hget]
  unfold checkAllZero at hZ
  have hNot : ¬ (p + len > chunk.size) := by omega
  simp only [hNot, ↓reduceIte, Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero, bind, Except.bind, pure, Except.pure] at hZ
  have hAll : ∀ (err : Nat → String) (l st : Nat),
      (forIn (m := Except String) (List.range' st l) PUnit.unit
        (fun j _ => if (chunk.get! (p + j) != 0) = true then do throw (err j); pure (.yield PUnit.unit) else pure (.yield PUnit.unit)) >>= fun _ => .ok ()) = .ok () →
      ∀ j, st ≤ j → j < st + l → chunk.get! (p + j) = 0 := by
    intro err l; induction l with
    | zero => intro _ _ _ h1 h2; omega
    | succ l' ih =>
      intro st hf j hj1 hj2
      simp only [List.range', List.forIn_cons] at hf
      by_cases hnz : (chunk.get! (p + st) != 0) = true
      · simp [hnz, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hf
      · have hnzF := Bool.eq_false_iff.mpr hnz
        simp only [hnzF, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hf
        by_cases heq : j = st
        · subst heq; simpa using hnzF
        · exact ih (st + 1) hf j (by omega) (by omega)
  exact hAll _ len 0 hZ i (by omega) (by omega)

theorem chunkAt_readFixedAscii_of_valid {bs chunk : ByteArray} {off p width : Nat} {s lbl : String}
    (hC : ChunkAt bs off chunk) (hp : p + width ≤ chunk.size)
    (hLen : s.toUTF8.size < width)
    (hVal : ∀ i, i < s.toUTF8.size → s.toUTF8.get! i ≠ 0 ∧ s.toUTF8.get! i < 0x80)
    (hPre : ∀ i, i < s.toUTF8.size → chunk.get! (p + i) = s.toUTF8.get! i)
    (hPad : ∀ i, s.toUTF8.size ≤ i → i < width → chunk.get! (p + i) = 0) :
    readFixedAscii bs (off + p) width lbl = .ok s :=
  readFixedAscii_of_valid bs (off + p) width s lbl (by have := hC.1; omega) hLen hVal
    (fun i hi => by have := hC.2 (p + i) (by omega); simpa [Nat.add_assoc, hPre i hi] using this)
    (fun i h1 h2 => by have := hC.2 (p + i) (by omega); simpa [Nat.add_assoc, hPad i h1 h2] using this)

theorem chunkAt_readCString_of_valid {bs chunk : ByteArray} {off p : Nat} {s lbl : String}
    (hC : ChunkAt bs off chunk) (hFit : p + s.toUTF8.size < chunk.size)
    (hVal : ∀ i, i < s.toUTF8.size → s.toUTF8.get! i ≠ 0 ∧ s.toUTF8.get! i < 0x80)
    (hBytes : ∀ i, i < s.toUTF8.size → chunk.get! (p + i) = s.toUTF8.get! i)
    (hNul : chunk.get! (p + s.toUTF8.size) = 0) :
    readCString bs (off + p) (off + chunk.size) lbl = .ok (s, s.toUTF8.size) :=
  readCString_of_valid bs (off + p) (off + chunk.size) s lbl hC.1 (by omega) hVal
    (fun i hi => by have := hC.2 (p + i) (by omega); simpa [Nat.add_assoc, hBytes i hi] using this)
    (by have := hC.2 (p + s.toUTF8.size) (by omega); rw [hNul] at this; simpa [Nat.add_assoc] using this)

theorem forIn_yield_step {α β : Type} (a : α) (tail : List α) (st st' : β)
    (f : α → β → Except String (ForInStep β))
    (hStep : f a st = .ok (.yield st')) :
    forIn (m := Except String) (a :: tail) st f = forIn (m := Except String) tail st' f := by
  simp only [List.forIn_cons, hStep, bind, Except.bind]

theorem forIn_list_append_yield {α β : Type} (xs ys : List α) (st st1 : β)
    (f : α → β → Except String (ForInStep β))
    (hNoDone : ∀ x ∈ xs, ∀ s s', f x s ≠ .ok (.done s'))
    (h1 : forIn (m := Except String) xs st f = .ok st1) :
    forIn (m := Except String) (xs ++ ys) st f = forIn (m := Except String) ys st1 f := by
  induction xs generalizing st with
  | nil =>
    simp only [List.nil_append, List.forIn_nil, pure, Except.pure, Except.ok.injEq] at h1 ⊢
    subst h1; rfl
  | cons a tl ih =>
    simp only [List.cons_append, List.forIn_cons] at h1 ⊢
    cases hfa : f a st with
    | error e => simp [hfa, bind, Except.bind] at h1
    | ok step =>
      cases step with
      | done s' => exact absurd hfa (hNoDone a (List.Mem.head tl) st s')
      | yield s' =>
        simp only [hfa, bind, Except.bind] at h1 ⊢
        exact ih s' (fun x hx => hNoDone x (List.Mem.tail a hx)) h1

theorem range'_append (a m n : Nat) :
    List.range' a (m + n) = List.range' a m ++ List.range' (a + m) n := by
  induction m generalizing a with
  | zero => simp [List.range']
  | succ m' ih =>
    rw [Nat.succ_add]
    simp only [List.range', List.cons_append]
    congr 1
    rw [ih (a + 1)]
    congr 1; simp only [Nat.add_assoc]; congr 1; omega

theorem range'_eq_cons_append (a len : Nat) (h : 0 < len) :
    List.range' a len = a :: List.range' (a + 1) (len - 1) := by
  cases len with
  | zero => omega
  | succ l => rfl

theorem array_contains_eq_false_iff {α : Type} [BEq α] [LawfulBEq α] [Inhabited α] (arr : Array α) (x : α) :
    arr.contains x = false ↔ ∀ i, i < arr.size → arr[i]! ≠ x := by
  constructor
  · intro h i hi heq
    have hct : arr.contains x = true := by
      simp [Array.contains, Array.any_eq_true]
      exact ⟨i, hi, by rw [← getElem!_pos arr i hi, heq]⟩
    rw [h] at hct; cases hct
  · intro hall
    cases hc : arr.contains x with
    | false => rfl
    | true =>
      exfalso
      simp [Array.contains, Array.any_eq_true] at hc
      obtain ⟨i, hi, heq⟩ := hc
      have hget : arr[i]! = arr[i] := getElem!_pos arr i hi
      exact hall i hi (by rw [hget]; exact heq.symm)

theorem array_get!_push_lt {α : Type} [Inhabited α] (arr : Array α) (v : α) (i : Nat) (hi : i < arr.size) :
    (arr.push v)[i]! = arr[i]! := by
  rw [getElem!_pos (arr.push v) i (by rw [Array.size_push]; omega),
      getElem!_pos arr i hi, Array.getElem_push_lt hi]

theorem array_get!_push_eq {α : Type} [Inhabited α] (arr : Array α) (v : α) :
    (arr.push v)[arr.size]! = v := by
  rw [getElem!_pos (arr.push v) arr.size (by rw [Array.size_push]; omega), Array.getElem_push_eq]

theorem foldl_sum_eq_range'_sum (arr : Array ByteArray) :
    arr.foldl (fun acc c => acc + c.size) 0 =
    ((List.range' 0 arr.size).map (fun j => arr[j]!.size)).sum := by
  have hAux : ∀ (len start acc : Nat),
      (List.range' start len).foldl (fun a j => a + arr[j]!.size) acc =
      acc + ((List.range' start len).map (fun j => arr[j]!.size)).sum := by
    intro len; induction len with
    | zero => intro _ acc; simp [List.range']
    | succ l ih =>
      intro start acc
      simp only [List.range', List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (start + 1) (acc + arr[start]!.size), Nat.add_assoc]
  have hMap : arr.toList = (List.range' 0 arr.size).map (fun j => arr[j]!) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, Array.getElem_toList]
      exact (getElem!_pos arr i (by simpa using h1)).symm
  rw [← Array.foldl_toList, hMap, List.foldl_map, hAux arr.size 0 0, Nat.zero_add]

theorem forIn_append_chunks_spec (arr : Array ByteArray) (out0 : ByteArray) :
    let out1 : ByteArray := Id.run do
      let mut out := out0
      for c in arr do
        out := out ++ c
      return out
    BytePrefix out0 out1 ∧
    out1.size = out0.size + ((List.range' 0 arr.size).map (fun j => arr[j]!.size)).sum ∧
    ∀ i, i < arr.size →
      ChunkAt out1 (out0.size + ((List.range' 0 i).map (fun j => arr[j]!.size)).sum) arr[i]! := by
  have hStep : ∀ (len start : Nat) (hB : start + len ≤ arr.size) (cur : ByteArray),
      let res := Id.run (forIn (m := Id) (List.range' start len) cur (fun j out => pure (.yield (out ++ arr[j]!))))
      BytePrefix cur res ∧
      res.size = cur.size + ((List.range' start len).map (fun j => arr[j]!.size)).sum ∧
      ∀ i, start ≤ i → i < start + len →
        ChunkAt res (cur.size + ((List.range' start (i - start)).map (fun j => arr[j]!.size)).sum) arr[i]! := by
    intro len; induction len with
    | zero =>
      intro start _ cur
      exact ⟨bytePrefix_refl cur, by simp [List.range', Id.run, pure], fun i h1 h2 => by omega⟩
    | succ l ih =>
      intro start hB cur
      have hNext := ih (start + 1) (by omega) (cur ++ arr[start]!)
      have hResEq : Id.run (forIn (m := Id) (List.range' start (l + 1)) cur (fun j out => pure (.yield (out ++ arr[j]!)))) =
          Id.run (forIn (m := Id) (List.range' (start + 1) l) (cur ++ arr[start]!) (fun j out => pure (.yield (out ++ arr[j]!)))) := by
        simp only [List.range', List.forIn_cons, Id.run, pure, bind]
      refine ⟨?_, ?_, ?_⟩
      · rw [hResEq]; exact bytePrefix_trans (bytePrefix_append_left cur arr[start]!) hNext.1
      · rw [hResEq, hNext.2.1, ByteArray.size_append]
        simp only [List.range', List.map_cons, List.sum_cons]; omega
      · intro i hi1 hi2
        rw [hResEq]
        by_cases heq : i = start
        · subst heq
          simp only [Nat.sub_self, List.range', List.map_nil, List.sum_nil, Nat.add_zero]
          exact chunkAt_mono hNext.1 (chunkAt_append_right cur arr[i]!)
        · have hC := hNext.2.2 i (by omega) (by omega)
          rw [ByteArray.size_append] at hC
          have hSub : i - start = (i - (start + 1)) + 1 := by omega
          rw [hSub, range'_eq_cons_append start _ (by omega)]
          simp only [List.map_cons, List.sum_cons, Nat.add_sub_cancel]
          simpa [Nat.add_assoc] using hC
  have hEq : (Id.run do
      let mut out := out0
      for c in arr do
        out := out ++ c
      return out) =
      Id.run (forIn (m := Id) (List.range' 0 arr.size) out0 (fun j out => pure (.yield (out ++ arr[j]!)))) := by
    have hMap : arr.toList = (List.range' 0 arr.size).map (fun j => arr[j]!) := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, Array.getElem_toList]
        exact (getElem!_pos arr i (by simpa using h1)).symm
    have hForMap : ∀ (l : List Nat) (init : ByteArray),
        Id.run (forIn (m := Id) (l.map (fun j => arr[j]!)) init (fun c out => pure (.yield (out ++ c)))) =
        Id.run (forIn (m := Id) l init (fun j out => pure (.yield (out ++ arr[j]!)))) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a tl ih =>
        intro init
        simp only [List.map_cons, List.forIn_cons, Id.run, pure, bind]
        exact ih (init ++ arr[a]!)
    simp only [Id.run, pure, bind, ← Array.forIn_toList, hMap]
    exact hForMap (List.range' 0 arr.size) out0
  dsimp only
  rw [hEq]
  have h0 := hStep arr.size 0 (by omega) out0
  refine ⟨h0.1, h0.2.1, fun i hi => by simpa using h0.2.2 i (Nat.zero_le _) (by omega)⟩

private local instance : Inhabited RelocationSpec := ⟨{ patchOffset := 0 }⟩

def OptCmdPost {α : Type} (spec : α → Except String ByteArray) (x? : Option α) (c? : Option ByteArray) : Prop :=
  match x?, c? with
  | none, none => True
  | some x, some c => spec x = .ok c
  | _, _ => False

def OptChunkOffSpec (cmd? : Option ByteArray) (bs : ByteArray) (off nextOff : Nat) : Prop :=
  match cmd? with
  | none => nextOff = off
  | some c => nextOff = off + c.size ∧ ChunkAt bs off c

def DataCmdPlacement (sc? : Option ScratchSpec) (scVm? scAddr? : Option UInt64)
    (bs : ByteArray) (dataOff textCmdOff : Nat) : Prop :=
  match sc?, scVm?, scAddr? with
  | none, none, none => textCmdOff = dataOff
  | some sc, some scVm, some scAddr =>
    textCmdOff = dataOff + 152 ∧
    (∃ cSeg cSec, segHeaderSpec "__DATA" scAddr scVm 0 0 3 1 4 = .ok cSeg ∧
      sectHeaderSpec "__bss" "__DATA" scAddr sc.size 0 14 0 0 0x25 = .ok cSec ∧
      ChunkAt bs dataOff cSeg ∧ ChunkAt bs (dataOff + 72) cSec)
  | _, _, _ => False

def KernCmdPlacement (k? : Option ByteArray) (kAddr? : Option UInt64)
    (kernVmSize kernFileOff kernCmdOff numSurfs : Nat) (surfCmdOffs : Array Nat) (bs : ByteArray) : Prop :=
  match k?, kAddr? with
  | none, none => surfCmdOffs.size = numSurfs ∧ (∀ i, i < numSurfs → surfCmdOffs[i]! = kernCmdOff + 152 * i)
  | some kb, some kAddr =>
    (∃ cSeg cSec,
      segHeaderSpec "__KERN_0" kAddr kernVmSize.toUInt64 kernFileOff.toUInt64 kb.size.toUInt64 1 1 4 = .ok cSeg ∧
      sectHeaderSpec "__kern_0" "__KERN_0" kAddr kb.size.toUInt64 kernFileOff.toUInt32 6 0 0 0x26 = .ok cSec ∧
      ChunkAt bs kernCmdOff cSeg ∧ ChunkAt bs (kernCmdOff + 72) cSec) ∧
    surfCmdOffs.size = numSurfs ∧ (∀ i, i < numSurfs → surfCmdOffs[i]! = kernCmdOff + 152 + 152 * i)
  | _, _ => False

def ScratchLayoutSpec (sc? : Option ScratchSpec) (scVm? scAddr? : Option UInt64) : Prop :=
  match sc?, scVm?, scAddr? with
  | none, none, none => True
  | some sc, some scVm, some scAddr =>
    sc.size ≠ 0 ∧ sc.size.toNat ≤ maxSegmentVmSize ∧
    sc.usable ≠ 0 ∧ sc.usable.toUInt64 ≤ sc.size ∧
    scVm ≠ 0 ∧ scVm.toNat % pageSize = 0 ∧ scVm.toNat ≤ maxSegmentVmSize ∧
    sc.size ≤ scVm ∧ scAddr.toNat = pageSize
  | _, _, _ => False

def KernLayoutSpec (k? : Option ByteArray) (kAddr? : Option UInt64) (kOrd? : Option Nat)
    (textVmAddr : UInt64) (textVmSize kernVmSize : Nat) (hasScratch : Bool) : Prop :=
  match k?, kAddr?, kOrd? with
  | none, none, none => kernVmSize = 0
  | some kb, some kAddr, some kOrd =>
    0 < kb.size ∧ kb.size ≤ maxSegmentVmSize ∧
    kernVmSize = alignUp kb.size pageSize ∧ kernVmSize ≤ maxSegmentVmSize ∧
    kAddr.toNat = textVmAddr.toNat + textVmSize ∧
    kOrd = (if hasScratch then 4 else 3)
  | _, _, _ => False

/-- Complete structural witness extracted from `emitHwx prog = .ok bs`. -/
structure HwxLayout (prog : HwxProgram) (bs : ByteArray) where
  encText : EncodedTaskStream
  hEnc : encodeTaskStream prog.target prog.taskStream = .ok encText
  hRecBounds : 1 ≤ encText.recordCount ∧ encText.recordCount ≤ encText.recordLimit
  barTableOffset : Nat
  hBarSlot : (prog.barTableSlot = 6 ∧ barTableOffset = 0x70) ∨
             (prog.barTableSlot = 5 ∧ barTableOffset = 0x60 ∧ prog.target.profile.allowSlot5BarTable = true)
  hNoteAllow : prog.noteVersion.isSome → prog.target.profile.allowNoteVersion = true
  hConstPos : 0 < prog.constants.size
  hSurfCnt : 2 ≤ prog.surfaces.size ∧ prog.surfaces.size ≤ 4
  spans : Array UInt64
  sectSizes : Array UInt64
  allocSizes : Array UInt64
  surfVmAddrs : Array UInt64
  surfOrdinals : Array Nat
  hArrSz : spans.size = prog.surfaces.size ∧ sectSizes.size = prog.surfaces.size ∧
           allocSizes.size = prog.surfaces.size ∧ surfVmAddrs.size = prog.surfaces.size ∧
           surfOrdinals.size = prog.surfaces.size
  hSurfValid : ∀ i, i < prog.surfaces.size →
    let s := prog.surfaces[i]!
    s.n ≠ 0 ∧ s.channels ≠ 0 ∧ s.height ≠ 0 ∧ s.width ≠ 0 ∧
    (∀ lbl, ∃ mr, mulU64 s.width.toUInt64 2 lbl = .ok mr ∧ mr ≤ s.rowStride) ∧
    (∀ lbl, ∃ mp, mulU64 s.height.toUInt64 s.rowStride lbl = .ok mp ∧ mp ≤ s.planeStride) ∧
    (∀ lbl, ∃ mb, mulU64 s.channels.toUInt64 s.planeStride lbl = .ok mb ∧ mb ≤ s.batchStride) ∧
    (∀ lbl, mulU64 s.n.toUInt64 s.batchStride lbl = .ok spans[i]!) ∧
    spans[i]! ≠ 0 ∧ spans[i]! ≤ sectSizes[i]! ∧ sectSizes[i]! ≤ allocSizes[i]! ∧
    allocSizes[i]! ≠ 0 ∧ allocSizes[i]!.toNat % pageSize = 0 ∧ allocSizes[i]!.toNat ≤ maxSegmentVmSize
  hSurfShortNodup : ∀ i j, i < j → j < prog.surfaces.size → prog.surfaces[i]!.shortName ≠ prog.surfaces[j]!.shortName
  hSurfSymNodup : ∀ i j, i < j → j < prog.surfaces.size → prog.surfaces[i]!.symbolName ≠ prog.surfaces[j]!.symbolName
  hInOutCnt :
    (prog.surfaces.toList.countP (fun s => s.direction == .input)) ≥ 1 ∧
    (prog.surfaces.toList.countP (fun s => s.direction == .output)) = 1
  -- Optional scratch
  scratchVmSize? : Option UInt64
  scratchVmAddr? : Option UInt64
  hScratchSpec : ScratchLayoutSpec prog.scratch scratchVmSize? scratchVmAddr?
  -- __TEXT
  textVmAddr : UInt64
  constRelOff : Nat
  textFileSize : Nat
  textVmSize : Nat
  constVmAddr : UInt64
  hTextVm :
    textVmAddr.toNat = pageSize + Option.getD (scratchVmSize?.map UInt64.toNat) 0 ∧
    constRelOff = alignUp encText.bytes.size 64 ∧
    textFileSize = constRelOff + prog.constants.size ∧
    textVmSize = alignUp textFileSize pageSize ∧
    textVmSize ≤ maxSegmentVmSize ∧
    constVmAddr.toNat = textVmAddr.toNat + constRelOff ∧
    constVmAddr = textVmAddr + constRelOff.toUInt64
  -- Optional __KERN_0
  kernVmAddr? : Option UInt64
  kernOrdinal? : Option Nat
  kernVmSize : Nat
  hKernSpec : KernLayoutSpec prog.kernel kernVmAddr? kernOrdinal? textVmAddr textVmSize kernVmSize prog.scratch.isSome
  -- Surface VM layout & ordinals
  totalSurfVmSize : Nat
  hSurfVmBase : ∀ i, i < prog.surfaces.size →
    surfVmAddrs[i]!.toNat = textVmAddr.toNat + textVmSize + kernVmSize +
      ((List.range' 0 i).map (fun j => allocSizes[j]!.toNat)).sum ∧
    surfOrdinals[i]! = (if prog.scratch.isSome then 4 else 3) + (if prog.kernel.isSome then 1 else 0) + i
  hTotalSurfVm : totalSurfVmSize = ((List.range' 0 prog.surfaces.size).map (fun j => allocSizes[j]!.toNat)).sum
  hNonGuardVm :
    Option.getD (scratchVmSize?.map UInt64.toNat) 0 + textVmSize + kernVmSize + totalSurfVmSize ≤ maxTotalNonGuardVmSize
  -- Relocations validity
  hRelocsValid : !prog.relocations.isEmpty →
    ∃ kb kAddr, prog.kernel = some kb ∧ kernVmAddr? = some kAddr ∧
      prog.relocations.size ≤ encText.bytes.size / 4 ∧
      (∀ i, i < prog.relocations.size →
        let po := prog.relocations[i]!.patchOffset
        po.toNat % 4 = 0 ∧ po.toNat + 4 ≤ encText.bytes.size ∧
        (encText.payloadSites.map (fun (_, _, _, off) => off)).contains po.toNat = true ∧
        ∃ addend, readU32LE encText.bytes po.toNat = .ok addend ∧
          addend.toNat < kb.size ∧ kAddr.toNat + addend.toNat ≤ maxU64Nat) ∧
      (∀ i j, i < j → j < prog.relocations.size →
        prog.relocations[i]!.patchOffset ≠ prog.relocations[j]!.patchOffset)
  -- Load commands & file offsets
  workHint : UInt32
  hWorkHint : workHint.toNat ≤ totalSurfVmSize
  progDesc : ByteArray
  hProgDesc : buildProgramDescriptor textVmAddr constVmAddr scratchVmAddr? surfVmAddrs kernVmAddr?
    barTableOffset (encText.bytes.size / 4).toUInt32 encText.taskCount.toUInt32
    encText.recordCount.toUInt32 workHint (prog.scratch.map (·.usable)) = .ok progDesc
  bufRefCmds : Array ByteArray
  tensorDescCmds : Array ByteArray
  hCmdArrSz : bufRefCmds.size = prog.surfaces.size ∧ tensorDescCmds.size = prog.surfaces.size
  hBufRefCmds : ∀ i, i < prog.surfaces.size →
    bufRefSpec surfVmAddrs[i]! prog.surfaces[i]!.shortName = .ok bufRefCmds[i]!
  hTensorDescCmds : ∀ i, i < prog.surfaces.size →
    let s := prog.surfaces[i]!
    buildTensorDescriptor s.direction s.n s.channels s.height s.width
      s.batchStride s.planeStride s.rowStride s.symbolName s.shortName none = .ok tensorDescCmds[i]!
  identCmd? : Option ByteArray
  hIdentCmd : OptCmdPost identCmdSpec prog.ident identCmd?
  noteCmd? : Option ByteArray
  hNoteCmd : OptCmdPost noteCmdSpec prog.noteVersion noteCmd?
  ncmds : Nat
  sizeofcmds : Nat
  headerEnd : Nat
  textFileOff : Nat
  kernFileOff : Nat
  reloff : Nat
  symoff : Nat
  stroff : Nat
  strtab : ByteArray
  strOffsets : Array Nat
  hOffsets :
    ncmds = (2 + (if prog.scratch.isSome then 1 else 0) + (if prog.kernel.isSome then 1 else 0) + prog.surfaces.size) +
            1 + prog.surfaces.size + prog.surfaces.size + 1 +
            (if prog.ident.isSome then 1 else 0) + (if prog.noteVersion.isSome then 1 else 0) ∧
    ncmds ≤ 64 ∧
    headerEnd = 32 + sizeofcmds ∧
    textFileOff = alignUp headerEnd pageSize ∧
    kernFileOff = (match prog.kernel with | none => 0 | some _ => alignUp (textFileOff + textFileSize) pageSize) ∧
    (let afterKern := match prog.kernel with | none => textFileOff + textFileSize | some kb => kernFileOff + kb.size
     reloff = (if prog.relocations.isEmpty then 0 else alignUp afterKern 8) ∧
     symoff = (if prog.relocations.isEmpty then alignUp afterKern 8 else reloff + prog.relocations.size * 8)) ∧
    stroff = symoff + prog.surfaces.size * 16 ∧
    bs.size = stroff + strtab.size ∧
    bs.size ≤ maxFileSize ∧
    strOffsets.size = prog.surfaces.size ∧
    1 ≤ strtab.size ∧ strtab.size ≤ maxStrtabSize ∧
    strtab.get! 0 = 0 ∧
    (∀ i, i < prog.surfaces.size →
      let sn := prog.surfaces[i]!.shortName
      strOffsets[i]! < strtab.size ∧
      strOffsets[i]! + sn.toUTF8.size < strtab.size ∧
      (∀ k, k < sn.toUTF8.size → strtab.get! (strOffsets[i]! + k) = sn.toUTF8.get! k) ∧
      strtab.get! (strOffsets[i]! + sn.toUTF8.size) = 0)
  -- Exact Mach-O header & load-command placement inside `bs`
  hHeader :
    readU32LE bs 0x00 = .ok hwxMagic ∧
    readU32LE bs 0x04 = .ok hwxCpuType ∧
    readU32LE bs 0x08 = .ok prog.target.cpuSubtype ∧
    readU32LE bs 0x0c = .ok hwxFileType ∧
    readU32LE bs 0x10 = .ok ncmds.toUInt32 ∧
    readU32LE bs 0x14 = .ok sizeofcmds.toUInt32 ∧
    readU32LE bs 0x18 = .ok hwxHeaderFlags ∧
    readU32LE bs 0x1c = .ok 0
  -- Exact sequential load-command chunk offsets in `bs`
  pzOff : Nat
  dataOff : Nat
  textCmdOff : Nat
  kernCmdOff : Nat
  surfCmdOffs : Array Nat
  symtabCmdOff : Nat
  bufRefOffs : Array Nat
  tensorDescOffs : Array Nat
  progDescOff : Nat
  identOff : Nat
  noteOff : Nat
  hCmdPlacement :
    pzOff = 32 ∧
    (∃ c, segHeaderSpec "__PAGEZERO" 0 pageSize.toUInt64 0 0 0 0 4 = .ok c ∧ ChunkAt bs pzOff c) ∧
    dataOff = pzOff + 72 ∧
    DataCmdPlacement prog.scratch scratchVmSize? scratchVmAddr? bs dataOff textCmdOff ∧
    (∃ cSeg cSecT cSecC,
      segHeaderSpec "__TEXT" textVmAddr textVmSize.toUInt64 textFileOff.toUInt64 textFileSize.toUInt64 5 2
        (if prog.scratch.isSome then 4 else 0) = .ok cSeg ∧
      sectHeaderSpec "__text" "__TEXT" textVmAddr encText.bytes.size.toUInt64 textFileOff.toUInt32 4
        reloff.toUInt32 prog.relocations.size.toUInt32 (if prog.relocations.isEmpty then 0x28 else 0x128) = .ok cSecT ∧
      sectHeaderSpec "__const" "__TEXT" constVmAddr prog.constants.size.toUInt64 (textFileOff + constRelOff).toUInt32 6 0 0 0x26 = .ok cSecC ∧
      ChunkAt bs textCmdOff cSeg ∧ ChunkAt bs (textCmdOff + 72) cSecT ∧ ChunkAt bs (textCmdOff + 152) cSecC) ∧
    kernCmdOff = textCmdOff + 232 ∧
    KernCmdPlacement prog.kernel kernVmAddr? kernVmSize kernFileOff kernCmdOff prog.surfaces.size surfCmdOffs bs ∧
    (∀ i, i < prog.surfaces.size →
      let s := prog.surfaces[i]!
      let (sn, sf) := match s.direction with | .input => ("__const", (0x21 : UInt32)) | .output => ("__data", (0x23 : UInt32))
      ∃ cSeg cSec,
        segHeaderSpec "__FVMLIB" surfVmAddrs[i]! allocSizes[i]! 0 0 s.direction.toUInt32 1 6 = .ok cSeg ∧
        sectHeaderSpec sn "__FVMLIB" surfVmAddrs[i]! sectSizes[i]! 0 14 0 0 sf = .ok cSec ∧
        ChunkAt bs surfCmdOffs[i]! cSeg ∧ ChunkAt bs (surfCmdOffs[i]! + 72) cSec) ∧
    symtabCmdOff = kernCmdOff + (if prog.kernel.isSome then 152 else 0) + 152 * prog.surfaces.size ∧
    readU32LE bs symtabCmdOff = .ok lcSymtab ∧
    readU32LE bs (symtabCmdOff + 4) = .ok 24 ∧
    readU32LE bs (symtabCmdOff + 8) = .ok symoff.toUInt32 ∧
    readU32LE bs (symtabCmdOff + 12) = .ok prog.surfaces.size.toUInt32 ∧
    readU32LE bs (symtabCmdOff + 16) = .ok stroff.toUInt32 ∧
    readU32LE bs (symtabCmdOff + 20) = .ok strtab.size.toUInt32 ∧
    bufRefOffs.size = prog.surfaces.size ∧
    (∀ i, i < prog.surfaces.size → bufRefOffs[i]! = symtabCmdOff + 24 + 32 * i ∧ ChunkAt bs bufRefOffs[i]! bufRefCmds[i]!) ∧
    tensorDescOffs.size = prog.surfaces.size ∧
    (∀ i, i < prog.surfaces.size →
      tensorDescOffs[i]! = symtabCmdOff + 24 + 32 * prog.surfaces.size +
        ((List.range' 0 i).map (fun j => tensorDescCmds[j]!.size)).sum ∧
      ChunkAt bs tensorDescOffs[i]! tensorDescCmds[i]!) ∧
    progDescOff = symtabCmdOff + 24 + 32 * prog.surfaces.size +
      ((List.range' 0 prog.surfaces.size).map (fun j => tensorDescCmds[j]!.size)).sum ∧
    ChunkAt bs progDescOff progDesc ∧
    identOff = progDescOff + progDesc.size ∧
    OptChunkOffSpec identCmd? bs identOff noteOff ∧
    OptChunkOffSpec noteCmd? bs noteOff headerEnd
  -- Exact file payload placement in `bs`
  hPayloads :
    ChunkAt bs textFileOff encText.bytes ∧
    ChunkAt bs (textFileOff + constRelOff) prog.constants ∧
    (∀ kb, prog.kernel = some kb → ChunkAt bs kernFileOff kb) ∧
    (∀ kOrd, kernOrdinal? = some kOrd → !prog.relocations.isEmpty →
      ∀ ri, ri < prog.relocations.size →
        readU32LE bs (reloff + ri * 8) = .ok prog.relocations[ri]!.patchOffset ∧
        readU32LE bs (reloff + ri * 8 + 4) = .ok (((7 : UInt32) <<< 24) ||| (kOrd.toUInt32 &&& 0xffffff))) ∧
    (∀ si, si < prog.surfaces.size →
      readU32LE bs (symoff + si * 16) = .ok strOffsets[si]!.toUInt32 ∧
      readU8 bs (symoff + si * 16 + 4) = .ok 0x0f ∧
      readU8 bs (symoff + si * 16 + 5) = .ok surfOrdinals[si]!.toUInt8 ∧
      readU64LE bs (symoff + si * 16 + 8) = .ok surfVmAddrs[si]!) ∧
    ChunkAt bs stroff strtab

theorem forIn_except_append_chunks (arr : Array ByteArray) (out0 : ByteArray) :
    forIn (m := Except String) arr out0 (fun c out => pure (.yield (out ++ c))) =
      .ok (Id.run do
        let mut out := out0
        for c in arr do
          out := out ++ c
        return out) := by
  rw [← Array.forIn_toList]
  change forIn (m := Except String) arr.toList out0 (fun c out => pure (.yield (out ++ c))) =
      .ok (Id.run (forIn (m := Id) arr out0 (fun c out => pure (.yield (out ++ c)))))
  rw [← Array.forIn_toList]
  generalize arr.toList = xs
  induction xs generalizing out0 with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.forIn_cons, pure, Except.pure, bind, Except.bind, Id.run]
    exact ih (out0 ++ a)

theorem forIn_except_relocEmit (rels : Array RelocationSpec) (info : UInt32) (out0 : ByteArray) :
    ∃ out1,
      forIn (m := Except String) rels out0
        (fun rel out => pure (.yield (pushU32LE (pushU32LE out rel.patchOffset) info))) = .ok out1 ∧
      BytePrefix out0 out1 ∧
      out1.size = out0.size + rels.size * 8 ∧
      ∀ ri, ri < rels.size →
        readU32LE out1 (out0.size + ri * 8) = .ok rels[ri]!.patchOffset ∧
        readU32LE out1 (out0.size + ri * 8 + 4) = .ok info := by
  have hList : ∀ (xs : List RelocationSpec) (cur : ByteArray),
      ∃ res,
        forIn (m := Except String) xs cur
          (fun rel out => pure (.yield (pushU32LE (pushU32LE out rel.patchOffset) info))) = .ok res ∧
        BytePrefix cur res ∧
        res.size = cur.size + xs.length * 8 ∧
        ∀ ri (hri : ri < xs.length),
          readU32LE res (cur.size + ri * 8) = .ok xs[ri].patchOffset ∧
          readU32LE res (cur.size + ri * 8 + 4) = .ok info := by
    intro xs; induction xs with
    | nil =>
      intro cur
      exact ⟨cur, rfl, bytePrefix_refl cur, by simp, fun ri hri => by simp at hri⟩
    | cons r tl ih =>
      intro cur
      let cur1 := pushU32LE cur r.patchOffset
      let cur2 := pushU32LE cur1 info
      obtain ⟨res, hFor, hPre, hSz, hRd⟩ := ih cur2
      have hP1 : BytePrefix cur cur1 := bytePrefix_pushU32LE cur r.patchOffset
      have hP2 : BytePrefix cur1 cur2 := bytePrefix_pushU32LE cur1 info
      have hS1 : cur1.size = cur.size + 4 := pushU32LE_size cur r.patchOffset
      have hS2 : cur2.size = cur.size + 8 := by rw [pushU32LE_size, hS1]
      refine ⟨res, ?_, bytePrefix_trans hP1 (bytePrefix_trans hP2 hPre), by rw [hSz, hS2]; simp [List.length_cons]; omega, ?_⟩
      · simp only [List.forIn_cons, pure, Except.pure, bind, Except.bind]; exact hFor
      · intro ri hri
        cases ri with
        | zero =>
          simp only [Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero]
          have h1 : readU32LE cur1 cur.size = .ok r.patchOffset := readU32LE_pushU32LE cur r.patchOffset
          have h2 : readU32LE cur2 (cur.size + 4) = .ok info := by rw [← hS1]; exact readU32LE_pushU32LE cur1 info
          exact ⟨bytePrefix_readU32LE (bytePrefix_trans hP2 hPre) h1, bytePrefix_readU32LE hPre h2⟩
        | succ ri' =>
          have hri' : ri' < tl.length := by simp at hri; omega
          have hr := hRd ri' hri'
          rw [hS2] at hr
          have ha1 : cur.size + (ri' + 1) * 8 = cur.size + 8 + ri' * 8 := by omega
          rw [ha1]; exact hr
  rw [← Array.forIn_toList]
  obtain ⟨out1, hFor, hPre, hSz, hRd⟩ := hList rels.toList out0
  refine ⟨out1, hFor, hPre, by simpa using hSz, fun ri hri => ?_⟩
  have h1 := hRd ri (by simpa using hri)
  have hget : rels[ri]! = rels.toList[ri]'(by simpa using hri) := by
    rw [getElem!_pos rels ri hri]; rfl
  rw [hget]; exact h1

theorem emitHwx_relocCheck_spec (encBytes : ByteArray) (payloadSet : Array Nat)
    (kb : ByteArray) (kAddr : UInt64) (rels : Array RelocationSpec) (seenFinal : Array UInt32)
    (hLoop : forIn (m := Except String) rels (#[] : Array UInt32) (fun rel __s =>
        have seenPatches := __s
        have __do_jp := fun (_ : Unit) =>
          have __do_jp := fun (_ : Unit) =>
            have __do_jp := fun (_ : Unit) => do
              let addend ← readU32LE encBytes rel.patchOffset.toNat
              have __do_jp : Unit → Except String (ForInStep (Array UInt32)) := fun _ => do
                let _ ← addU64 kAddr addend.toUInt64 "relocation target"
                have seenPatches : Array UInt32 := seenPatches.push rel.patchOffset
                pure (ForInStep.yield seenPatches)
              if addend.toNat ≥ kb.size then do
                let __r ← throw s!"relocation addend {toHex addend.toNat} at {toHex rel.patchOffset.toNat} >= kernel size {toHex kb.size}"
                __do_jp __r
              else __do_jp ()
            if !payloadSet.contains rel.patchOffset.toNat then do
              let __r ← throw s!"relocation patch offset {toHex rel.patchOffset.toNat} does not target a register-record payload word"
              __do_jp __r
            else __do_jp ()
          if seenPatches.contains rel.patchOffset then do
            let __r ← throw s!"duplicate relocation patch offset {toHex rel.patchOffset.toNat}"
            __do_jp __r
          else __do_jp ()
        if rel.patchOffset.toNat % 4 != 0 || rel.patchOffset.toNat + 4 > encBytes.size then do
          let __r ← throw s!"relocation patch offset {toHex rel.patchOffset.toNat} misaligned or out of bounds"
          __do_jp __r
        else __do_jp ()) = .ok seenFinal) :
    (∀ i, i < rels.size →
      let po := rels[i]!.patchOffset
      po.toNat % 4 = 0 ∧ po.toNat + 4 ≤ encBytes.size ∧
      payloadSet.contains po.toNat = true ∧
      ∃ addend, readU32LE encBytes po.toNat = .ok addend ∧
        addend.toNat < kb.size ∧ kAddr.toNat + addend.toNat ≤ maxU64Nat) ∧
    (∀ i j, i < j → j < rels.size → rels[i]!.patchOffset ≠ rels[j]!.patchOffset) := by
  have hLoopFor := hLoop
  have hAux : ∀ (xs : List RelocationSpec) (seen : Array UInt32) (res : Array UInt32),
      forIn (m := Except String) xs seen (fun rel __s =>
        have seenPatches := __s
        have __do_jp := fun (_ : Unit) =>
          have __do_jp := fun (_ : Unit) =>
            have __do_jp := fun (_ : Unit) => do
              let addend ← readU32LE encBytes rel.patchOffset.toNat
              have __do_jp : Unit → Except String (ForInStep (Array UInt32)) := fun _ => do
                let _ ← addU64 kAddr addend.toUInt64 "relocation target"
                have seenPatches : Array UInt32 := seenPatches.push rel.patchOffset
                pure (ForInStep.yield seenPatches)
              if addend.toNat ≥ kb.size then do
                let __r ← throw s!"relocation addend {toHex addend.toNat} at {toHex rel.patchOffset.toNat} >= kernel size {toHex kb.size}"
                __do_jp __r
              else __do_jp ()
            if !payloadSet.contains rel.patchOffset.toNat then do
              let __r ← throw s!"relocation patch offset {toHex rel.patchOffset.toNat} does not target a register-record payload word"
              __do_jp __r
            else __do_jp ()
          if seenPatches.contains rel.patchOffset then do
            let __r ← throw s!"duplicate relocation patch offset {toHex rel.patchOffset.toNat}"
            __do_jp __r
          else __do_jp ()
        if rel.patchOffset.toNat % 4 != 0 || rel.patchOffset.toNat + 4 > encBytes.size then do
          let __r ← throw s!"relocation patch offset {toHex rel.patchOffset.toNat} misaligned or out of bounds"
          __do_jp __r
        else __do_jp ()) = .ok res →
      (∀ i (hi : i < xs.length),
        let po := xs[i].patchOffset
        po.toNat % 4 = 0 ∧ po.toNat + 4 ≤ encBytes.size ∧
        payloadSet.contains po.toNat = true ∧
        ∃ addend, readU32LE encBytes po.toNat = .ok addend ∧
          addend.toNat < kb.size ∧ kAddr.toNat + addend.toNat ≤ maxU64Nat) ∧
      (∀ i (hi : i < xs.length), ∀ k, k < seen.size → seen[k]! ≠ xs[i].patchOffset) ∧
      (∀ i j (hi : i < j) (hj : j < xs.length), xs[i].patchOffset ≠ xs[j].patchOffset) := by
    intro xs; induction xs with
    | nil =>
      intro seen res _
      exact ⟨fun i hi => by simp at hi, fun i hi => by simp at hi, fun i j _ hj => by simp at hj⟩
    | cons r tl ih =>
      intro seen res hL
      simp only [List.forIn_cons] at hL
      by_cases hMis : (r.patchOffset.toNat % 4 != 0 || r.patchOffset.toNat + 4 > encBytes.size) = true
      · simp only [hMis, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hL
        cases hL
      · have hMisF := Bool.eq_false_iff.mpr hMis
        simp only [hMisF, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, bind, Except.bind] at hL
        by_cases hDup : seen.contains r.patchOffset = true
        · simp only [hDup, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hL
          cases hL
        · have hDupF := Bool.eq_false_iff.mpr hDup
          simp only [hDupF, Bool.false_eq_true, ↓reduceIte] at hL
          by_cases hPay : (!payloadSet.contains r.patchOffset.toNat) = true
          · simp only [hPay, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hL
            cases hL
          · have hPayF := Bool.eq_false_iff.mpr hPay
            simp only [hPayF, Bool.false_eq_true, ↓reduceIte] at hL
            cases hRd : readU32LE encBytes r.patchOffset.toNat with
            | error e => rw [hRd] at hL; cases hL
            | ok addend =>
              rw [hRd] at hL
              dsimp only at hL
              by_cases hGe : addend.toNat ≥ kb.size
              · simp only [hGe, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hL
                cases hL
              · simp only [hGe, ↓reduceIte] at hL
                cases hAdd : addU64 kAddr addend.toUInt64 "relocation target" with
                | error e => rw [hAdd] at hL; cases hL
                | ok _ =>
                  rw [hAdd] at hL
                  dsimp only at hL
                  have hAddOk := addU64_eq_ok_elim hAdd
                  have hAddU64 : addend.toUInt64.toNat = addend.toNat := by
                    simp only [UInt32.toUInt64, UInt64.toNat, UInt32.toNat]
                    rfl
                  obtain ⟨hTlVal, hTlSeen, hTlNodup⟩ := ih (seen.push r.patchOffset) res hL
                  have hMod : r.patchOffset.toNat % 4 = 0 ∧ r.patchOffset.toNat + 4 ≤ encBytes.size := by
                    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not] at hMisF
                    exact ⟨hMisF.1, by omega⟩
                  have hPayT : payloadSet.contains r.patchOffset.toNat = true := by
                    simpa using hPayF
                  have hNotSeen : ∀ k, k < seen.size → seen[k]! ≠ r.patchOffset :=
                    (array_contains_eq_false_iff seen r.patchOffset).mp hDupF
                  refine ⟨?_, ?_, ?_⟩
                  · intro i hi
                    cases i with
                    | zero =>
                      exact ⟨hMod.1, hMod.2, hPayT, addend, hRd, by omega, by rw [← hAddU64]; exact hAddOk.1⟩
                    | succ i' => exact hTlVal i' (by simp at hi; omega)
                  · intro i hi k hk
                    cases i with
                    | zero => exact hNotSeen k hk
                    | succ i' =>
                      have h1 := hTlSeen i' (by simp at hi; omega) k (by rw [Array.size_push]; omega)
                      rwa [array_get!_push_lt seen r.patchOffset k hk] at h1
                  · intro i j hij hj
                    cases i with
                    | zero =>
                      cases j with
                      | zero => omega
                      | succ j' =>
                        have h1 := hTlSeen j' (by simp at hj; omega) seen.size (by rw [Array.size_push]; omega)
                        rwa [array_get!_push_eq seen r.patchOffset] at h1
                    | succ i' =>
                      cases j with
                      | zero => omega
                      | succ j' => exact hTlNodup i' j' (by omega) (by simp at hj; omega)
  rw [← Array.forIn_toList] at hLoopFor
  obtain ⟨hV, _, hNd⟩ := hAux rels.toList #[] seenFinal hLoopFor
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
  · have hget : rels[i]! = rels.toList[i]'(by simpa using hi) := by rw [getElem!_pos rels i hi]; rfl
    rw [hget]; exact hV i (by simpa using hi)
  · have hgi : rels[i]! = rels.toList[i]'(by simpa using (Nat.lt_trans hij hj)) := by
      rw [getElem!_pos rels i (Nat.lt_trans hij hj)]; rfl
    have hgj : rels[j]! = rels.toList[j]'(by simpa using hj) := by rw [getElem!_pos rels j hj]; rfl
    rw [hgi, hgj]; exact hNd i j hij (by simpa using hj)

theorem list_countP_append_singleton {α : Type} (p : α → Bool) (xs : List α) (a : α) :
    (xs ++ [a]).countP p = xs.countP p + (if p a then 1 else 0) := by
  rw [List.countP_append, List.countP_cons, List.countP_nil]; omega

theorem emitHwx_surfVal_loop_spec (surfs : Array SurfaceSpec)
    (ic oc : Nat) (ss sy : Array String) (plans : Array (SurfaceSpec × UInt64 × UInt64 × UInt64))
    (hLoop : ((do
      let mut inputCount := 0
      let mut outputCount := 0
      let mut seenShort : Array String := #[]
      let mut seenSym : Array String := #[]
      let mut surfacePlans : Array (SurfaceSpec × UInt64 × UInt64 × UInt64) := #[]
      for i in [:surfs.size] do
        let s := surfs[i]!
        match s.direction with
        | .input => inputCount := inputCount + 1
        | .output => outputCount := outputCount + 1
        if seenShort.contains s.shortName then
          throw s!"duplicate surface shortName '{s.shortName}'"
        if seenSym.contains s.symbolName then
          throw s!"duplicate surface symbolName '{s.symbolName}'"
        seenShort := seenShort.push s.shortName
        seenSym := seenSym.push s.symbolName
        if s.n == 0 || s.channels == 0 || s.height == 0 || s.width == 0 then
          throw s!"surface '{s.shortName}': dimensions must all be > 0"
        let minRow ← mulU64 s.width.toUInt64 2 s!"surface '{s.shortName}' minRow"
        if s.rowStride < minRow then
          throw s!"surface '{s.shortName}': rowStride {s.rowStride} < width * 2 ({minRow})"
        let minPlane ← mulU64 s.height.toUInt64 s.rowStride s!"surface '{s.shortName}' minPlane"
        if s.planeStride < minPlane then
          throw s!"surface '{s.shortName}': planeStride {s.planeStride} < height * rowStride ({minPlane})"
        let minBatch ← mulU64 s.channels.toUInt64 s.planeStride s!"surface '{s.shortName}' minBatch"
        if s.batchStride < minBatch then
          throw s!"surface '{s.shortName}': batchStride {s.batchStride} < channels * planeStride ({minBatch})"
        let span ← mulU64 s.n.toUInt64 s.batchStride s!"surface '{s.shortName}' span"
        if span == 0 then
          throw s!"surface '{s.shortName}': span must be > 0"
        let sectSize := s.sectionSize.getD span
        if sectSize < span then
          throw s!"surface '{s.shortName}': sectionSize {sectSize} < span {span}"
        let defaultAlloc ← alignUpU64 sectSize pageSize.toUInt64
        let allocSize := s.allocSize.getD defaultAlloc
        if allocSize == 0 || allocSize.toNat % pageSize != 0 || allocSize.toNat > maxSegmentVmSize then
          throw s!"surface '{s.shortName}': allocSize {allocSize} must be 16 KiB aligned and <= 256 MiB"
        if sectSize > allocSize then
          throw s!"surface '{s.shortName}': sectionSize {sectSize} > allocSize {allocSize}"
        surfacePlans := surfacePlans.push (s, span, sectSize, allocSize)
      pure (inputCount, outputCount, seenShort, seenSym, surfacePlans)) :
      Except String (Nat × Nat × Array String × Array String × Array (SurfaceSpec × UInt64 × UInt64 × UInt64))) =
      .ok (ic, oc, ss, sy, plans)) :
    plans.size = surfs.size ∧
    ic = surfs.toList.countP (fun s => s.direction == .input) ∧
    oc = surfs.toList.countP (fun s => s.direction == .output) ∧
    (∀ i, i < surfs.size →
      let s := surfs[i]!
      let (ps, span, sectSize, allocSize) := plans[i]!
      ps = s ∧
      s.n ≠ 0 ∧ s.channels ≠ 0 ∧ s.height ≠ 0 ∧ s.width ≠ 0 ∧
      (∀ lbl, ∃ mr, mulU64 s.width.toUInt64 2 lbl = .ok mr ∧ mr ≤ s.rowStride) ∧
      (∀ lbl, ∃ mp, mulU64 s.height.toUInt64 s.rowStride lbl = .ok mp ∧ mp ≤ s.planeStride) ∧
      (∀ lbl, ∃ mb, mulU64 s.channels.toUInt64 s.planeStride lbl = .ok mb ∧ mb ≤ s.batchStride) ∧
      (∀ lbl, mulU64 s.n.toUInt64 s.batchStride lbl = .ok span) ∧
      span ≠ 0 ∧ span ≤ sectSize ∧ sectSize ≤ allocSize ∧
      allocSize ≠ 0 ∧ allocSize.toNat % pageSize = 0 ∧ allocSize.toNat ≤ maxSegmentVmSize) ∧
    (∀ i j, i < j → j < surfs.size → surfs[i]!.shortName ≠ surfs[j]!.shortName) ∧
    (∀ i j, i < j → j < surfs.size → surfs[i]!.symbolName ≠ surfs[j]!.symbolName) := by
  let body : Nat → (Nat × Nat × Array String × Array String × Array (SurfaceSpec × UInt64 × UInt64 × UInt64)) →
      Except String (ForInStep (Nat × Nat × Array String × Array String × Array (SurfaceSpec × UInt64 × UInt64 × UInt64))) :=
    fun i __s =>
      let inputCount := __s.1; let outputCount := __s.2.1; let seenShort := __s.2.2.1
      let seenSym := __s.2.2.2.1; let surfacePlans := __s.2.2.2.2
      let s := surfs[i]!
      let jp := fun (_ : Unit) (inputCount outputCount : Nat) => (do
        if seenShort.contains s.shortName then throw s!"duplicate surface shortName '{s.shortName}'"
        if seenSym.contains s.symbolName then throw s!"duplicate surface symbolName '{s.symbolName}'"
        let seenShort := seenShort.push s.shortName
        let seenSym := seenSym.push s.symbolName
        if s.n == 0 || s.channels == 0 || s.height == 0 || s.width == 0 then
          throw s!"surface '{s.shortName}': dimensions must all be > 0"
        let minRow ← mulU64 s.width.toUInt64 2 s!"surface '{s.shortName}' minRow"
        if s.rowStride < minRow then
          throw s!"surface '{s.shortName}': rowStride {s.rowStride} < width * 2 ({minRow})"
        let minPlane ← mulU64 s.height.toUInt64 s.rowStride s!"surface '{s.shortName}' minPlane"
        if s.planeStride < minPlane then
          throw s!"surface '{s.shortName}': planeStride {s.planeStride} < height * rowStride ({minPlane})"
        let minBatch ← mulU64 s.channels.toUInt64 s.planeStride s!"surface '{s.shortName}' minBatch"
        if s.batchStride < minBatch then
          throw s!"surface '{s.shortName}': batchStride {s.batchStride} < channels * planeStride ({minBatch})"
        let span ← mulU64 s.n.toUInt64 s.batchStride s!"surface '{s.shortName}' span"
        if span == 0 then throw s!"surface '{s.shortName}': span must be > 0"
        let sectSize := s.sectionSize.getD span
        if sectSize < span then throw s!"surface '{s.shortName}': sectionSize {sectSize} < span {span}"
        let defaultAlloc ← alignUpU64 sectSize pageSize.toUInt64
        let allocSize := s.allocSize.getD defaultAlloc
        if allocSize == 0 || allocSize.toNat % pageSize != 0 || allocSize.toNat > maxSegmentVmSize then
          throw s!"surface '{s.shortName}': allocSize {allocSize} must be 16 KiB aligned and <= 256 MiB"
        if sectSize > allocSize then throw s!"surface '{s.shortName}': sectionSize {sectSize} > allocSize {allocSize}"
        pure (.yield (inputCount, outputCount, seenShort, seenSym, surfacePlans.push (s, span, sectSize, allocSize))) : Except String _)
      match s.direction with
      | .input => jp () (inputCount + 1) outputCount
      | .output => jp () inputCount (outputCount + 1)
  have hStep : ∀ (len start : Nat) (hB : start + len ≤ surfs.size)
      (ic0 oc0 : Nat) (ss0 sy0 : Array String) (pl0 : Array (SurfaceSpec × UInt64 × UInt64 × UInt64))
      (hSz : ss0.size = start ∧ sy0.size = start ∧ pl0.size = start)
      (hPreSs : ∀ k, k < start → ss0[k]! = surfs[k]!.shortName)
      (hPreSy : ∀ k, k < start → sy0[k]! = surfs[k]!.symbolName)
      (res : Nat × Nat × Array String × Array String × Array (SurfaceSpec × UInt64 × UInt64 × UInt64)),
      forIn (m := Except String) (List.range' start len) (ic0, oc0, ss0, sy0, pl0) body = .ok res →
      res.2.2.2.2.size = start + len ∧
      (∀ k, k < start → res.2.2.2.2[k]! = pl0[k]!) ∧
      res.1 = ic0 + ((List.range' start len).map (fun j => surfs[j]!)).countP (fun s => s.direction == .input) ∧
      res.2.1 = oc0 + ((List.range' start len).map (fun j => surfs[j]!)).countP (fun s => s.direction == .output) ∧
      (∀ i, start ≤ i → i < start + len →
        let s := surfs[i]!
        let (ps, span, sectSize, allocSize) := res.2.2.2.2[i]!
        ps = s ∧
        s.n ≠ 0 ∧ s.channels ≠ 0 ∧ s.height ≠ 0 ∧ s.width ≠ 0 ∧
        (∀ lbl, ∃ mr, mulU64 s.width.toUInt64 2 lbl = .ok mr ∧ mr ≤ s.rowStride) ∧
        (∀ lbl, ∃ mp, mulU64 s.height.toUInt64 s.rowStride lbl = .ok mp ∧ mp ≤ s.planeStride) ∧
        (∀ lbl, ∃ mb, mulU64 s.channels.toUInt64 s.planeStride lbl = .ok mb ∧ mb ≤ s.batchStride) ∧
        (∀ lbl, mulU64 s.n.toUInt64 s.batchStride lbl = .ok span) ∧
        span ≠ 0 ∧ span ≤ sectSize ∧ sectSize ≤ allocSize ∧
        allocSize ≠ 0 ∧ allocSize.toNat % pageSize = 0 ∧ allocSize.toNat ≤ maxSegmentVmSize) ∧
      (∀ i j, i < j → start ≤ j → j < start + len → surfs[i]!.shortName ≠ surfs[j]!.shortName) ∧
      (∀ i j, i < j → start ≤ j → j < start + len → surfs[i]!.symbolName ≠ surfs[j]!.symbolName) := by
    intro len; induction len with
    | zero =>
      intro start _ ic0 oc0 ss0 sy0 pl0 hSz _ _ res hL
      simp only [List.range', List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hL
      subst hL
      exact ⟨by simp [hSz.2.2], fun _ _ => rfl, by simp [List.range'], by simp [List.range'],
        fun _ h1 h2 => by omega, fun _ _ _ h1 h2 => by omega, fun _ _ _ h1 h2 => by omega⟩
    | succ l ih =>
      intro start hB ic0 oc0 ss0 sy0 pl0 hSz hPreSs hPreSy res hL
      simp only [List.range', List.forIn_cons] at hL
      have hBnd : ∀ {α β : Type} {m : Except String α} {f : α → Except String β} {b : β},
          (m >>= f) = .ok b → ∃ a, m = .ok a ∧ f a = .ok b := fun {α β m f b} h => by
        cases m with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩
      obtain ⟨step, hBody, hTail⟩ := hBnd hL
      let s := surfs[start]!
      let ic1 := match s.direction with | .input => ic0 + 1 | .output => ic0
      let oc1 := match s.direction with | .input => oc0 | .output => oc0 + 1
      have hBody1 : (do
          if ss0.contains s.shortName then throw s!"duplicate surface shortName '{s.shortName}'"
          if sy0.contains s.symbolName then throw s!"duplicate surface symbolName '{s.symbolName}'"
          let seenShort := ss0.push s.shortName
          let seenSym := sy0.push s.symbolName
          if s.n == 0 || s.channels == 0 || s.height == 0 || s.width == 0 then
            throw s!"surface '{s.shortName}': dimensions must all be > 0"
          let minRow ← mulU64 s.width.toUInt64 2 s!"surface '{s.shortName}' minRow"
          if s.rowStride < minRow then
            throw s!"surface '{s.shortName}': rowStride {s.rowStride} < width * 2 ({minRow})"
          let minPlane ← mulU64 s.height.toUInt64 s.rowStride s!"surface '{s.shortName}' minPlane"
          if s.planeStride < minPlane then
            throw s!"surface '{s.shortName}': planeStride {s.planeStride} < height * rowStride ({minPlane})"
          let minBatch ← mulU64 s.channels.toUInt64 s.planeStride s!"surface '{s.shortName}' minBatch"
          if s.batchStride < minBatch then
            throw s!"surface '{s.shortName}': batchStride {s.batchStride} < channels * planeStride ({minBatch})"
          let span ← mulU64 s.n.toUInt64 s.batchStride s!"surface '{s.shortName}' span"
          if span == 0 then throw s!"surface '{s.shortName}': span must be > 0"
          let sectSize := s.sectionSize.getD span
          if sectSize < span then throw s!"surface '{s.shortName}': sectionSize {sectSize} < span {span}"
          let defaultAlloc ← alignUpU64 sectSize pageSize.toUInt64
          let allocSize := s.allocSize.getD defaultAlloc
          if allocSize == 0 || allocSize.toNat % pageSize != 0 || allocSize.toNat > maxSegmentVmSize then
            throw s!"surface '{s.shortName}': allocSize {allocSize} must be 16 KiB aligned and <= 256 MiB"
          if sectSize > allocSize then throw s!"surface '{s.shortName}': sectionSize {sectSize} > allocSize {allocSize}"
          pure (ForInStep.yield (ic1, oc1, seenShort, seenSym, pl0.push (s, span, sectSize, allocSize))) : Except String _) = .ok step := by
        dsimp only [body] at hBody
        cases hd : surfs[start]!.direction <;> simp only [hd, s, ic1, oc1] at hBody ⊢ <;> exact hBody
      have hIfE : ∀ {α : Type} {c : Prop} [Decidable c] {msg : String} {e : Except String α} {b : α},
          (if c then (throw msg >>= fun (_ : PUnit) => e) else e) = .ok b → ¬ c ∧ e = .ok b := by
        intro α c _ msg e b h
        by_cases hc : c
        · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h; cases h
        · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩
      obtain ⟨hDupS, hBody1⟩ := hIfE hBody1
      obtain ⟨hDupY, hBody1⟩ := hIfE hBody1
      obtain ⟨hDim0, hBody1⟩ := hIfE hBody1
      obtain ⟨minRow, hMR, hBody1⟩ := hBnd hBody1
      obtain ⟨hRS, hBody1⟩ := hIfE hBody1
      obtain ⟨minPlane, hMP, hBody1⟩ := hBnd hBody1
      obtain ⟨hPS, hBody1⟩ := hIfE hBody1
      obtain ⟨minBatch, hMB, hBody1⟩ := hBnd hBody1
      obtain ⟨hBS, hBody1⟩ := hIfE hBody1
      obtain ⟨span, hSp, hBody1⟩ := hBnd hBody1
      obtain ⟨hSp0, hBody1⟩ := hIfE hBody1
      let sectSize := s.sectionSize.getD span
      obtain ⟨hSSlt, hBody1⟩ := hIfE hBody1
      obtain ⟨defAlloc, hDA, hBody1⟩ := hBnd hBody1
      let allocSize := s.allocSize.getD defAlloc
      obtain ⟨hAlBad, hBody1⟩ := hIfE hBody1
      obtain ⟨hSgtA, hBody1⟩ := hIfE hBody1
      simp only [pure, Except.pure, Except.ok.injEq] at hBody1
      subst hBody1
      dsimp only at hTail
      have hPreSs' : ∀ k, k < start + 1 → (ss0.push s.shortName)[k]! = surfs[k]!.shortName := by
        intro k hk
        by_cases hlt : k < start
        · rw [array_get!_push_lt _ _ _ (by omega)]; exact hPreSs k hlt
        · have heq : k = start := by omega
          subst heq
          simpa [s, hSz.1] using array_get!_push_eq ss0 s.shortName
      have hPreSy' : ∀ k, k < start + 1 → (sy0.push s.symbolName)[k]! = surfs[k]!.symbolName := by
        intro k hk
        by_cases hlt : k < start
        · rw [array_get!_push_lt _ _ _ (by omega)]; exact hPreSy k hlt
        · have heq : k = start := by omega
          subst heq
          simpa [s, hSz.2.1] using array_get!_push_eq sy0 s.symbolName
      have hNext := ih (start + 1) (by omega) ic1 oc1
        (ss0.push s.shortName) (sy0.push s.symbolName)
        (pl0.push (s, span, sectSize, allocSize))
        ⟨by rw [Array.size_push]; omega, by rw [Array.size_push]; omega, by rw [Array.size_push]; omega⟩
        hPreSs' hPreSy' res hTail
      have hNotSs := (array_contains_eq_false_iff ss0 s.shortName).mp (Bool.eq_false_iff.mpr hDupS)
      have hNotSy := (array_contains_eq_false_iff sy0 s.symbolName).mp (Bool.eq_false_iff.mpr hDupY)
      have hDim0F := Bool.eq_false_iff.mpr hDim0
      have hDims : s.n ≠ 0 ∧ s.channels ≠ 0 ∧ s.height ≠ 0 ∧ s.width ≠ 0 := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hDim0F
        exact ⟨hDim0F.1.1.1, hDim0F.1.1.2, hDim0F.1.2, hDim0F.2⟩
      have hAlBadF := Bool.eq_false_iff.mpr hAlBad
      have hAlOk : allocSize ≠ 0 ∧ allocSize.toNat % pageSize = 0 ∧ allocSize.toNat ≤ maxSegmentVmSize := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq,
          decide_eq_false_iff_not] at hAlBadF
        dsimp only [allocSize]
        exact ⟨hAlBadF.1.1, hAlBadF.1.2, by omega⟩
      refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro k hk
        rw [hNext.2.1 k (by omega), array_get!_push_lt _ _ _ (by omega)]
      · rw [hNext.2.2.1]; simp only [List.range', List.map_cons, List.countP_cons]
        dsimp only [ic1, s]
        cases surfs[start]!.direction
        · simp only [show (SurfaceDirection.input == SurfaceDirection.input) = true from rfl, ↓reduceIte]; omega
        · simp only [show (SurfaceDirection.output == SurfaceDirection.input) = false from rfl, Bool.false_eq_true, ↓reduceIte]; omega
      · rw [hNext.2.2.2.1]; simp only [List.range', List.map_cons, List.countP_cons]
        dsimp only [oc1, s]
        cases surfs[start]!.direction
        · simp only [show (SurfaceDirection.input == SurfaceDirection.output) = false from rfl, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [show (SurfaceDirection.output == SurfaceDirection.output) = true from rfl, ↓reduceIte]; omega
      · intro i hi1 hi2
        by_cases heq : i = start
        · subst heq
          have hPlAt : res.2.2.2.2[i]! = (s, span, sectSize, allocSize) := by
            rw [hNext.2.1 i (by omega)]
            simpa [hSz.2.2] using array_get!_push_eq pl0 (s, span, sectSize, allocSize)
          rw [hPlAt]
          exact ⟨rfl, hDims.1, hDims.2.1, hDims.2.2.1, hDims.2.2.2,
            fun lbl => ⟨minRow, mulU64_label_indep hMR, UInt64.not_lt.mp hRS⟩,
            fun lbl => ⟨minPlane, mulU64_label_indep hMP, UInt64.not_lt.mp hPS⟩,
            fun lbl => ⟨minBatch, mulU64_label_indep hMB, UInt64.not_lt.mp hBS⟩,
            fun lbl => mulU64_label_indep hSp,
            beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr hSp0), UInt64.not_lt.mp hSSlt,
            UInt64.not_lt.mp hSgtA, hAlOk.1, hAlOk.2.1, hAlOk.2.2⟩
        · exact hNext.2.2.2.2.1 i (by omega) (by omega)
      · intro i j hij hj1 hj2
        by_cases heq : j = start
        · subst heq
          have hne := hNotSs i (by omega)
          rwa [hPreSs i hij] at hne
        · exact hNext.2.2.2.2.2.1 i j hij (by omega) (by omega)
      · intro i j hij hj1 hj2
        by_cases heq : j = start
        · subst heq
          have hne := hNotSy i (by omega)
          rwa [hPreSy i hij] at hne
        · exact hNext.2.2.2.2.2.2 i j hij (by omega) (by omega)
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at hLoop
  have hMap : surfs.toList = (List.range' 0 surfs.size).map (fun j => surfs[j]!) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, Array.getElem_toList]
      exact (getElem!_pos surfs i (by simpa using h1)).symm
  have hFor : forIn (m := Except String) (List.range' 0 surfs.size)
      (0, 0, (#[] : Array String), (#[] : Array String), (#[] : Array (SurfaceSpec × UInt64 × UInt64 × UInt64)))
      body = .ok (ic, oc, ss, sy, plans) := by
    have hBind : ∀ {α β : Type} {m : Except String α} {f : α → Except String β} {b : β},
        (m >>= f) = .ok b → ∃ a, m = .ok a ∧ f a = .ok b := fun {α β m f b} h => by
      cases m with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩
    obtain ⟨res0, hF0, hPure⟩ := hBind hLoop
    have hResEq : res0 = (ic, oc, ss, sy, plans) := by
      simp only [pure, Except.pure, Except.ok.injEq] at hPure
      rcases res0 with ⟨a, c, e, g, h⟩
      simpa using hPure
    subst hResEq; exact hF0
  have hRes := hStep surfs.size 0 (by omega) 0 0 #[] #[] #[] ⟨rfl, rfl, rfl⟩
    (fun _ hk => by omega) (fun _ hk => by omega) (ic, oc, ss, sy, plans) hFor
  refine ⟨by simpa using hRes.1, ?_, ?_, fun i hi => hRes.2.2.2.2.1 i (Nat.zero_le _) (by omega),
    fun i j hij hj => hRes.2.2.2.2.2.1 i j hij (Nat.zero_le _) (by omega),
    fun i j hij hj => hRes.2.2.2.2.2.2 i j hij (Nat.zero_le _) (by omega)⟩
  · rw [hMap]; simpa using hRes.2.2.1
  · rw [hMap]; simpa using hRes.2.2.2.1

theorem emitHwx_surfVm_loop_spec
    (plans : Array (SurfaceSpec × UInt64 × UInt64 × UInt64))
    (vm0 : UInt64) (ord0 : Nat)
    (vmF : UInt64) (ordF : Nat) (addrs : Array UInt64) (ords : Array Nat) (tot : Nat)
    (hLoop : forIn (m := Except String) plans (vm0, ord0, (#[] : Array UInt64), (#[] : Array Nat), (0 : Nat))
      (fun p r => do
        let vm1 ← addU64 r.1 p.2.2.2 "surface VM"
        pure (.yield (vm1, r.2.1 + 1, r.2.2.1.push r.1, r.2.2.2.1.push r.2.1, r.2.2.2.2 + p.2.2.2.toNat))) =
      .ok (vmF, ordF, addrs, ords, tot)) :
    addrs.size = plans.size ∧ ords.size = plans.size ∧
    tot = ((List.range' 0 plans.size).map (fun j => plans[j]!.2.2.2.toNat)).sum ∧
    ∀ i, i < plans.size →
      addrs[i]!.toNat = vm0.toNat + ((List.range' 0 i).map (fun j => plans[j]!.2.2.2.toNat)).sum ∧
      ords[i]! = ord0 + i := by
  have hAux : ∀ (len start : Nat) (hB : start + len ≤ plans.size)
      (vm : UInt64) (ord : Nat) (as0 : Array UInt64) (os0 : Array Nat) (t0 : Nat)
      (hSz : as0.size = start ∧ os0.size = start)
      (res : UInt64 × Nat × Array UInt64 × Array Nat × Nat),
      forIn (m := Except String) ((List.range' start len).map (fun j => plans[j]!)) (vm, ord, as0, os0, t0)
        (fun p r => do
          let vm1 ← addU64 r.1 p.2.2.2 "surface VM"
          pure (.yield (vm1, r.2.1 + 1, r.2.2.1.push r.1, r.2.2.2.1.push r.2.1, r.2.2.2.2 + p.2.2.2.toNat))) = .ok res →
      res.2.2.1.size = start + len ∧ res.2.2.2.1.size = start + len ∧
      res.2.2.2.2 = t0 + ((List.range' start len).map (fun j => plans[j]!.2.2.2.toNat)).sum ∧
      (∀ k, k < start → res.2.2.1[k]! = as0[k]! ∧ res.2.2.2.1[k]! = os0[k]!) ∧
      (∀ i, start ≤ i → i < start + len →
        res.2.2.1[i]!.toNat = vm.toNat + ((List.range' start (i - start)).map (fun j => plans[j]!.2.2.2.toNat)).sum ∧
        res.2.2.2.1[i]! = ord + (i - start)) := by
    intro len; induction len with
    | zero =>
      intro start _ vm ord as0 os0 t0 hSz res hL
      simp only [List.range', List.map_nil, List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hL
      subst hL
      exact ⟨by simp [hSz.1], by simp [hSz.2], by simp [List.range'], fun _ _ => ⟨rfl, rfl⟩, fun _ h1 h2 => by omega⟩
    | succ l ih =>
      intro start hB vm ord as0 os0 t0 hSz res hL
      simp only [List.range', List.map_cons, List.forIn_cons] at hL
      cases hAdd : addU64 vm plans[start]!.2.2.2 "surface VM" with
      | error e => simp [hAdd, bind, Except.bind] at hL
      | ok vm1 =>
        simp only [hAdd, bind, Except.bind, pure, Except.pure] at hL
        have hAddOk := addU64_eq_ok_elim hAdd
        have hNext := ih (start + 1) (by omega) vm1 (ord + 1)
          (as0.push vm) (os0.push ord) (t0 + plans[start]!.2.2.2.toNat)
          ⟨by rw [Array.size_push]; omega, by rw [Array.size_push]; omega⟩ res hL
        refine ⟨by omega, by omega, ?_, ?_, ?_⟩
        · rw [hNext.2.2.1]; simp only [List.range', List.map_cons, List.sum_cons]; omega
        · intro k hk
          have h1 := hNext.2.2.2.1 k (by omega)
          rw [array_get!_push_lt _ _ _ (by omega), array_get!_push_lt _ _ _ (by omega)] at h1
          exact h1
        · intro i hi1 hi2
          by_cases heq : i = start
          · subst heq
            have h1 := hNext.2.2.2.1 i (by omega)
            have hA : res.2.2.1[i]! = vm := by rw [h1.1]; simpa [hSz.1] using array_get!_push_eq as0 vm
            have hO : res.2.2.2.1[i]! = ord := by rw [h1.2]; simpa [hSz.2] using array_get!_push_eq os0 ord
            simp only [Nat.sub_self, List.range', List.map_nil, List.sum_nil, Nat.add_zero]
            exact ⟨by rw [hA], hO⟩
          · have h1 := hNext.2.2.2.2 i (by omega) (by omega)
            rw [hAddOk.2.2] at h1
            have hSub : i - start = (i - (start + 1)) + 1 := by omega
            rw [hSub, range'_eq_cons_append start _ (by omega)]
            simp only [List.map_cons, List.sum_cons, Nat.add_sub_cancel]
            exact ⟨by omega, by omega⟩
  rw [← Array.forIn_toList] at hLoop
  have hMap : plans.toList = (List.range' 0 plans.size).map (fun j => plans[j]!) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range', Nat.zero_add, Nat.one_mul, Array.getElem_toList]
      exact (getElem!_pos plans i (by simpa using h1)).symm
  rw [hMap] at hLoop
  have h0 := hAux plans.size 0 (by omega) vm0 ord0 #[] #[] 0 ⟨rfl, rfl⟩ (vmF, ordF, addrs, ords, tot) hLoop
  exact ⟨by simpa using h0.1, by simpa using h0.2.1, by simpa using h0.2.2.1,
    fun i hi => by simpa using h0.2.2.2.2 i (Nat.zero_le _) (by omega)⟩

theorem emitHwx_cmdBuild_loop_spec
    (plans : Array (SurfaceSpec × UInt64 × UInt64 × UInt64)) (addrs : Array UInt64)
    (bCmds tCmds : Array ByteArray)
    (hLoop : forIn (m := Except String) (List.range' 0 plans.size) ((#[] : Array ByteArray), (#[] : Array ByteArray))
      (fun i r => do
        let s := plans[i]!.1
        let bcmd ← bufRefSpec addrs[i]! s.shortName
        let tcmd ← buildTensorDescriptor s.direction s.n s.channels s.height s.width
          s.batchStride s.planeStride s.rowStride s.symbolName s.shortName none
        pure (.yield (r.1.push bcmd, r.2.push tcmd))) = .ok (bCmds, tCmds)) :
    bCmds.size = plans.size ∧ tCmds.size = plans.size ∧
    ∀ i, i < plans.size →
      let s := plans[i]!.1
      bufRefSpec addrs[i]! s.shortName = .ok bCmds[i]! ∧
      buildTensorDescriptor s.direction s.n s.channels s.height s.width
        s.batchStride s.planeStride s.rowStride s.symbolName s.shortName none = .ok tCmds[i]! := by
  have hAux : ∀ (len start : Nat) (hB : start + len ≤ plans.size) (b0 t0 : Array ByteArray)
      (hSz : b0.size = start ∧ t0.size = start) (res : Array ByteArray × Array ByteArray),
      forIn (m := Except String) (List.range' start len) (b0, t0)
        (fun i r => do
          let s := plans[i]!.1
          let bcmd ← bufRefSpec addrs[i]! s.shortName
          let tcmd ← buildTensorDescriptor s.direction s.n s.channels s.height s.width
            s.batchStride s.planeStride s.rowStride s.symbolName s.shortName none
          pure (.yield (r.1.push bcmd, r.2.push tcmd))) = .ok res →
      res.1.size = start + len ∧ res.2.size = start + len ∧
      (∀ k, k < start → res.1[k]! = b0[k]! ∧ res.2[k]! = t0[k]!) ∧
      (∀ i, start ≤ i → i < start + len →
        let s := plans[i]!.1
        bufRefSpec addrs[i]! s.shortName = .ok res.1[i]! ∧
        buildTensorDescriptor s.direction s.n s.channels s.height s.width
          s.batchStride s.planeStride s.rowStride s.symbolName s.shortName none = .ok res.2[i]!) := by
    intro len; induction len with
    | zero =>
      intro start _ b0 t0 hSz res hL
      simp only [List.range', List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hL
      subst hL; exact ⟨by simp [hSz.1], by simp [hSz.2], fun _ _ => ⟨rfl, rfl⟩, fun _ h1 h2 => by omega⟩
    | succ l ih =>
      intro start hB b0 t0 hSz res hL
      simp only [List.range', List.forIn_cons] at hL
      let s := plans[start]!.1
      cases hb : bufRefSpec addrs[start]! s.shortName with
      | error e => simp [s, hb, bind, Except.bind] at hL
      | ok bcmd =>
        simp only [s, hb, bind, Except.bind] at hL
        cases ht : buildTensorDescriptor s.direction s.n s.channels s.height s.width
            s.batchStride s.planeStride s.rowStride s.symbolName s.shortName none with
        | error e => simp [s, ht] at hL
        | ok tcmd =>
          simp only [s, ht, pure, Except.pure] at hL
          have hNext := ih (start + 1) (by omega) (b0.push bcmd) (t0.push tcmd)
            ⟨by rw [Array.size_push]; omega, by rw [Array.size_push]; omega⟩ res hL
          refine ⟨by omega, by omega, ?_, ?_⟩
          · intro k hk
            have h1 := hNext.2.2.1 k (by omega)
            rw [array_get!_push_lt _ _ _ (by omega), array_get!_push_lt _ _ _ (by omega)] at h1; exact h1
          · intro i hi1 hi2
            by_cases heq : i = start
            · subst heq
              have h1 := hNext.2.2.1 i (by omega)
              have hA : res.1[i]! = bcmd := by rw [h1.1]; simpa [hSz.1] using array_get!_push_eq b0 bcmd
              have hT : res.2[i]! = tcmd := by rw [h1.2]; simpa [hSz.2] using array_get!_push_eq t0 tcmd
              rw [hA, hT]; exact ⟨hb, ht⟩
            · exact hNext.2.2.2 i (by omega) (by omega)
  have h0 := hAux plans.size 0 (by omega) #[] #[] ⟨rfl, rfl⟩ (bCmds, tCmds) hLoop
  exact ⟨by simpa using h0.1, by simpa using h0.2.1, fun i hi => h0.2.2.2 i (Nat.zero_le _) (by omega)⟩

theorem emitHwx_symtab_loop_spec
    (plans : Array (SurfaceSpec × UInt64 × UInt64 × UInt64))
    (ords : Array Nat) (addrs : Array UInt64) :
    let res : ByteArray × ByteArray := Id.run do
      let mut strtab := ByteArray.empty.push 0
      let mut symEntries := ByteArray.empty
      for i in [:plans.size] do
        let (s, _, _, _) := plans[i]!
        let strx := strtab.size.toUInt32
        strtab := (strtab ++ s.shortName.toUTF8).push 0
        symEntries := pushU32LE symEntries strx
        symEntries := pushU8 symEntries 0x0f
        symEntries := pushU8 symEntries ords[i]!.toUInt8
        symEntries := pushU16LE symEntries 0
        symEntries := pushU64LE symEntries addrs[i]!
      return (strtab, symEntries)
    ∃ (strOffsets : Array Nat),
      strOffsets.size = plans.size ∧
      1 ≤ res.1.size ∧ res.1.get! 0 = 0 ∧
      res.2.size = plans.size * 16 ∧
      (∀ i, i < plans.size →
        let sn := plans[i]!.1.shortName
        strOffsets[i]! < res.1.size ∧
        strOffsets[i]! + sn.toUTF8.size < res.1.size ∧
        (∀ k, k < sn.toUTF8.size → res.1.get! (strOffsets[i]! + k) = sn.toUTF8.get! k) ∧
        res.1.get! (strOffsets[i]! + sn.toUTF8.size) = 0 ∧
        readU32LE res.2 (i * 16) = .ok strOffsets[i]!.toUInt32 ∧
        readU8 res.2 (i * 16 + 4) = .ok 0x0f ∧
        readU8 res.2 (i * 16 + 5) = .ok ords[i]!.toUInt8 ∧
        readU64LE res.2 (i * 16 + 8) = .ok addrs[i]!) := by
  have hAux : ∀ (len start : Nat) (hB : start + len ≤ plans.size) (st0 sym0 : ByteArray)
      (hSymSz : sym0.size = start * 16),
      let r := Id.run (forIn (m := Id) (List.range' start len) (st0, sym0) (fun i p =>
        let s := plans[i]!.1
        let strx := p.1.size.toUInt32
        let st1 := (p.1 ++ s.shortName.toUTF8).push 0
        let sy1 := pushU64LE (pushU16LE (pushU8 (pushU8 (pushU32LE p.2 strx) 0x0f) ords[i]!.toUInt8) 0) addrs[i]!
        pure (.yield (st1, sy1))))
      ∃ (offs : Array Nat),
        offs.size = len ∧
        BytePrefix st0 r.1 ∧ BytePrefix sym0 r.2 ∧
        r.2.size = (start + len) * 16 ∧
        ∀ j, j < len →
          let i := start + j
          let sn := plans[i]!.1.shortName
          offs[j]! + sn.toUTF8.size < r.1.size ∧
          (∀ k, k < sn.toUTF8.size → r.1.get! (offs[j]! + k) = sn.toUTF8.get! k) ∧
          r.1.get! (offs[j]! + sn.toUTF8.size) = 0 ∧
          readU32LE r.2 (i * 16) = .ok offs[j]!.toUInt32 ∧
          readU8 r.2 (i * 16 + 4) = .ok 0x0f ∧
          readU8 r.2 (i * 16 + 5) = .ok ords[i]!.toUInt8 ∧
          readU64LE r.2 (i * 16 + 8) = .ok addrs[i]! := by
    intro len; induction len with
    | zero =>
      intro start _ st0 sym0 hSymSz
      exact ⟨#[], rfl, bytePrefix_refl st0, bytePrefix_refl sym0, by simp [Id.run, List.range', List.forIn_nil, pure, hSymSz], fun j hj => by omega⟩
    | succ l ih =>
      intro start hB st0 sym0 hSymSz
      let s := plans[start]!.1
      let st1 := (st0 ++ s.shortName.toUTF8).push 0
      let syA := pushU32LE sym0 st0.size.toUInt32
      let syB := pushU8 syA 0x0f
      let syC := pushU8 syB ords[start]!.toUInt8
      let syD := pushU16LE syC 0
      let syE := pushU64LE syD addrs[start]!
      have hSzA : syA.size = start * 16 + 4 := by rw [pushU32LE_size, hSymSz]
      have hSzB : syB.size = start * 16 + 5 := by rw [pushU8_size, hSzA]
      have hSzC : syC.size = start * 16 + 6 := by rw [pushU8_size, hSzB]
      have hSzD : syD.size = start * 16 + 8 := by rw [pushU16LE_size, hSzC]
      have hSzE : syE.size = (start + 1) * 16 := by rw [pushU64LE_size, hSzD]; omega
      have hPst : BytePrefix st0 st1 := bytePrefix_trans (bytePrefix_append_left st0 _) (bytePrefix_push _ 0)
      have hPsy : BytePrefix sym0 syE :=
        bytePrefix_trans (bytePrefix_pushU32LE _ _)
          (bytePrefix_trans (bytePrefix_pushU8 _ _)
            (bytePrefix_trans (bytePrefix_pushU8 _ _)
              (bytePrefix_trans (bytePrefix_pushU16LE _ _) (bytePrefix_pushU64LE _ _))))
      have hStepEq : Id.run (forIn (m := Id) (List.range' start (l + 1)) (st0, sym0) (fun i p =>
            let s := plans[i]!.1
            let strx := p.1.size.toUInt32
            let st1 := (p.1 ++ s.shortName.toUTF8).push 0
            let sy1 := pushU64LE (pushU16LE (pushU8 (pushU8 (pushU32LE p.2 strx) 0x0f) ords[i]!.toUInt8) 0) addrs[i]!
            pure (.yield (st1, sy1)))) =
          Id.run (forIn (m := Id) (List.range' (start + 1) l) (st1, syE) (fun i p =>
            let s := plans[i]!.1
            let strx := p.1.size.toUInt32
            let st1 := (p.1 ++ s.shortName.toUTF8).push 0
            let sy1 := pushU64LE (pushU16LE (pushU8 (pushU8 (pushU32LE p.2 strx) 0x0f) ords[i]!.toUInt8) 0) addrs[i]!
            pure (.yield (st1, sy1)))) := by
        simp only [List.range', List.forIn_cons, Id.run, pure, bind]; rfl
      obtain ⟨offsTl, hOffSz, hPreSt, hPreSy, hResSz, hTl⟩ := ih (start + 1) (by omega) st1 syE hSzE
      dsimp only
      rw [hStepEq]
      refine ⟨#[st0.size] ++ offsTl, by rw [Array.size_append]; simp [hOffSz]; omega,
        bytePrefix_trans hPst hPreSt, bytePrefix_trans hPsy hPreSy, by rw [hResSz]; omega, ?_⟩
      intro j hj
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        have hOff0 : (#[st0.size] ++ offsTl)[0]! = st0.size := by
          rw [getElem!_pos _ 0 (by rw [Array.size_append]; simp; omega), Array.getElem_append_left (by simp)]; rfl
        rw [hOff0]
        have hSt1Sz : st1.size = st0.size + plans[start]!.1.shortName.toUTF8.size + 1 := by
          dsimp only [st1, s]; rw [ByteArray.size_push, ByteArray.size_append]
        have hFit : st0.size + plans[start]!.1.shortName.toUTF8.size < st1.size := by omega
        have hRd0 : readU32LE syE (start * 16) = .ok st0.size.toUInt32 := by
          have h1 : readU32LE syA (start * 16) = .ok st0.size.toUInt32 := by
            rw [← hSymSz]; exact readU32LE_pushU32LE sym0 st0.size.toUInt32
          exact bytePrefix_readU32LE (bytePrefix_trans (bytePrefix_pushU8 _ _)
            (bytePrefix_trans (bytePrefix_pushU8 _ _)
              (bytePrefix_trans (bytePrefix_pushU16LE _ _) (bytePrefix_pushU64LE _ _)))) h1
        have hRd4 : readU8 syE (start * 16 + 4) = .ok 0x0f := by
          have h1 : readU8 syB (start * 16 + 4) = .ok 0x0f := by rw [← hSzA]; exact readU8_pushU8 syA 0x0f
          exact bytePrefix_readU8 (bytePrefix_trans (bytePrefix_pushU8 _ _)
            (bytePrefix_trans (bytePrefix_pushU16LE _ _) (bytePrefix_pushU64LE _ _))) h1
        have hRd5 : readU8 syE (start * 16 + 5) = .ok ords[start]!.toUInt8 := by
          have h1 : readU8 syC (start * 16 + 5) = .ok ords[start]!.toUInt8 := by
            rw [← hSzB]; exact readU8_pushU8 syB ords[start]!.toUInt8
          exact bytePrefix_readU8 (bytePrefix_trans (bytePrefix_pushU16LE _ _) (bytePrefix_pushU64LE _ _)) h1
        have hRd8 : readU64LE syE (start * 16 + 8) = .ok addrs[start]! := by
          rw [← hSzD]; exact readU64LE_pushU64LE syD addrs[start]!
        refine ⟨by have hst := hPreSt.1; dsimp only at hst ⊢; omega, ?_, ?_,
          bytePrefix_readU32LE hPreSy hRd0, bytePrefix_readU8 hPreSy hRd4,
          bytePrefix_readU8 hPreSy hRd5, bytePrefix_readU64LE hPreSy hRd8⟩
        · intro k hk
          rw [hPreSt.2 (st0.size + k) (by omega)]
          dsimp only [st1, s]
          rw [ba_get!_push_lt _ 0 _ (by rw [ByteArray.size_append]; omega),
              ba_get!_append_right st0 _ _ (by omega) (by omega), Nat.add_sub_cancel_left]
        · rw [hPreSt.2 (st0.size + plans[start]!.1.shortName.toUTF8.size) hFit]
          dsimp only [st1, s]
          have heqSz : (st0 ++ plans[start]!.1.shortName.toUTF8).size = st0.size + plans[start]!.1.shortName.toUTF8.size :=
            ByteArray.size_append
          rw [← heqSz]; exact ba_get!_push_eq (st0 ++ plans[start]!.1.shortName.toUTF8) 0
      | succ j' =>
        have hOffS : (#[st0.size] ++ offsTl)[j' + 1]! = offsTl[j']! := by
          rw [getElem!_pos _ (j' + 1) (by rw [Array.size_append]; simp; omega),
              Array.getElem_append_right (by simp), getElem!_pos offsTl j' (by omega)]
          simp
        rw [hOffS]
        have h1 := hTl j' (by omega)
        have hIdx : start + (j' + 1) = start + 1 + j' := by omega
        rw [hIdx]; exact h1
  dsimp only
  have hEq : (Id.run do
      let mut strtab := ByteArray.empty.push 0
      let mut symEntries := ByteArray.empty
      for i in [:plans.size] do
        let (s, _, _, _) := plans[i]!
        let strx := strtab.size.toUInt32
        strtab := (strtab ++ s.shortName.toUTF8).push 0
        symEntries := pushU32LE symEntries strx
        symEntries := pushU8 symEntries 0x0f
        symEntries := pushU8 symEntries ords[i]!.toUInt8
        symEntries := pushU16LE symEntries 0
        symEntries := pushU64LE symEntries addrs[i]!
      return (strtab, symEntries)) =
      Id.run (forIn (m := Id) (List.range' 0 plans.size) (ByteArray.empty.push 0, ByteArray.empty) (fun i p =>
        let s := plans[i]!.1
        let strx := p.1.size.toUInt32
        let st1 := (p.1 ++ s.shortName.toUTF8).push 0
        let sy1 := pushU64LE (pushU16LE (pushU8 (pushU8 (pushU32LE p.2 strx) 0x0f) ords[i]!.toUInt8) 0) addrs[i]!
        pure (.yield (st1, sy1)))) := by
    simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]; rfl
  rw [hEq]
  obtain ⟨offs, hOffSz, hPreSt, _, hSymSz, hAll⟩ := hAux plans.size 0 (by omega) (ByteArray.empty.push 0) ByteArray.empty rfl
  have h0Sz : (ByteArray.empty.push 0).size = 1 := rfl
  have h0Get : (ByteArray.empty.push 0).get! 0 = 0 := rfl
  refine ⟨offs, hOffSz, by have := hPreSt.1; omega, by rw [hPreSt.2 0 (by omega)]; exact h0Get,
    by rw [hSymSz]; simp, fun i hi => ?_⟩
  have h1 := hAll i hi
  simp only [Nat.zero_add] at h1
  exact ⟨by have hst := h1.1; dsimp only at hst ⊢; omega, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2⟩

theorem emitHwx_fvmlib_loop_spec
    (plans : Array (SurfaceSpec × UInt64 × UInt64 × UInt64)) (addrs : Array UInt64)
    (out0 outF : ByteArray)
    (hLoop : forIn (m := Except String) (List.range' 0 plans.size) out0 (fun i out => do
        let (s, _, sectSize, allocSize) := plans[i]!
        let addr := addrs[i]!
        let (sectName, sectFlags) := match s.direction with
          | .input => ("__const", (0x21 : UInt32))
          | .output => ("__data", (0x23 : UInt32))
        let cSeg ← segHeaderSpec "__FVMLIB" addr allocSize 0 0 s.direction.toUInt32 1 6
        let cSec ← sectHeaderSpec sectName "__FVMLIB" addr sectSize 0 14 0 0 sectFlags
        pure (.yield ((out ++ cSeg) ++ cSec))) = .ok outF) :
    BytePrefix out0 outF ∧
    outF.size = out0.size + 152 * plans.size ∧
    ∀ i, i < plans.size →
      let (s, _, sectSize, allocSize) := plans[i]!
      let (sn, sf) := match s.direction with | .input => ("__const", (0x21 : UInt32)) | .output => ("__data", (0x23 : UInt32))
      ∃ cSeg cSec,
        segHeaderSpec "__FVMLIB" addrs[i]! allocSize 0 0 s.direction.toUInt32 1 6 = .ok cSeg ∧
        sectHeaderSpec sn "__FVMLIB" addrs[i]! sectSize 0 14 0 0 sf = .ok cSec ∧
        ChunkAt outF (out0.size + 152 * i) cSeg ∧
        ChunkAt outF (out0.size + 152 * i + 72) cSec := by
  have hAux : ∀ (len start : Nat) (hB : start + len ≤ plans.size) (cur res : ByteArray),
      forIn (m := Except String) (List.range' start len) cur (fun i out => do
        let (s, _, sectSize, allocSize) := plans[i]!
        let addr := addrs[i]!
        let (sectName, sectFlags) := match s.direction with
          | .input => ("__const", (0x21 : UInt32))
          | .output => ("__data", (0x23 : UInt32))
        let cSeg ← segHeaderSpec "__FVMLIB" addr allocSize 0 0 s.direction.toUInt32 1 6
        let cSec ← sectHeaderSpec sectName "__FVMLIB" addr sectSize 0 14 0 0 sectFlags
        pure (.yield ((out ++ cSeg) ++ cSec))) = .ok res →
      BytePrefix cur res ∧
      res.size = cur.size + 152 * len ∧
      ∀ j, j < len →
        let i := start + j
        let (s, _, sectSize, allocSize) := plans[i]!
        let (sn, sf) := match s.direction with | .input => ("__const", (0x21 : UInt32)) | .output => ("__data", (0x23 : UInt32))
        ∃ cSeg cSec,
          segHeaderSpec "__FVMLIB" addrs[i]! allocSize 0 0 s.direction.toUInt32 1 6 = .ok cSeg ∧
          sectHeaderSpec sn "__FVMLIB" addrs[i]! sectSize 0 14 0 0 sf = .ok cSec ∧
          ChunkAt res (cur.size + 152 * j) cSeg ∧
          ChunkAt res (cur.size + 152 * j + 72) cSec := by
    intro len; induction len with
    | zero =>
      intro start _ cur res hL
      simp only [List.range', List.forIn_nil, pure, Except.pure, Except.ok.injEq] at hL
      subst hL; exact ⟨bytePrefix_refl cur, by omega, fun j hj => by omega⟩
    | succ l ih =>
      intro start hB cur res hL
      simp only [List.range', List.forIn_cons] at hL
      let s := plans[start]!.1
      let sectSize := plans[start]!.2.2.1
      let allocSize := plans[start]!.2.2.2
      let sn := match s.direction with | .input => "__const" | .output => "__data"
      let sf : UInt32 := match s.direction with | .input => 0x21 | .output => 0x23
      cases hSeg : segHeaderSpec "__FVMLIB" addrs[start]! allocSize 0 0 s.direction.toUInt32 1 6 with
      | error e => simp [s, allocSize, hSeg, bind, Except.bind] at hL
      | ok cSeg =>
        simp only [s, allocSize, hSeg, bind, Except.bind] at hL
        have hPair : (match s.direction with | .input => ("__const", (0x21 : UInt32)) | .output => ("__data", (0x23 : UInt32))) = (sn, sf) := by
          cases hd : s.direction <;> simp [sn, sf, hd]
        rw [hPair] at hL
        cases hSec : sectHeaderSpec sn "__FVMLIB" addrs[start]! sectSize 0 14 0 0 sf with
        | error e => simp [sectSize, hSec] at hL
        | ok cSec =>
          simp only [sectSize, hSec, pure, Except.pure] at hL
          have hSegSz : cSeg.size = 72 := (segHeaderSpec_ok _ _ _ _ _ _ _ _ _ hSeg).1
          have hSecSz : cSec.size = 80 := (sectHeaderSpec_ok _ _ _ _ _ _ _ _ _ _ hSec).1
          have hNext := ih (start + 1) (by omega) ((cur ++ cSeg) ++ cSec) res hL
          have hP1 : BytePrefix cur (cur ++ cSeg) := bytePrefix_append_left cur cSeg
          have hP2 : BytePrefix (cur ++ cSeg) ((cur ++ cSeg) ++ cSec) := bytePrefix_append_left _ cSec
          have hSz2 : ((cur ++ cSeg) ++ cSec).size = cur.size + 152 := by
            rw [ByteArray.size_append, ByteArray.size_append, hSegSz, hSecSz]
          refine ⟨bytePrefix_trans hP1 (bytePrefix_trans hP2 hNext.1), by rw [hNext.2.1, hSz2]; omega, ?_⟩
          intro j hj
          cases j with
          | zero =>
            simp only [Nat.add_zero, Nat.mul_zero]
            have hC1 : ChunkAt res cur.size cSeg := chunkAt_mono (bytePrefix_trans hP2 hNext.1) (chunkAt_append_right cur cSeg)
            have hC2 : ChunkAt res (cur.size + 72) cSec := by
              have := chunkAt_mono hNext.1 (chunkAt_append_right (cur ++ cSeg) cSec)
              rwa [ByteArray.size_append, hSegSz] at this
            rw [hPair]; exact ⟨cSeg, cSec, hSeg, hSec, hC1, hC2⟩
          | succ j' =>
            have h1 := hNext.2.2 j' (by omega)
            rw [hSz2] at h1
            have hIdx : start + (j' + 1) = start + 1 + j' := by omega
            have hOff1 : cur.size + 152 * (j' + 1) = cur.size + 152 + 152 * j' := by omega
            dsimp only; rw [hIdx, hOff1]; exact h1
  have h0 := hAux plans.size 0 (by omega) out0 outF hLoop
  exact ⟨h0.1, h0.2.1, fun i hi => by simpa using h0.2.2 i hi⟩

theorem alignUp_id_of_dvd (n a : Nat) (h : n % a = 0) : alignUp n a = n := by
  unfold alignUp
  by_cases ha : a == 0
  · simp [ha]
  · simp only [ha, Bool.false_eq_true, ↓reduceIte, beq_iff_eq.mpr h, ↓reduceIte]

theorem except_bind_ok_elim {α β : Type} {m : Except String α} {f : α → Except String β} {b : β}
    (h : (m >>= f) = .ok b) : ∃ a, m = .ok a ∧ f a = .ok b := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem except_if_throw_ok_elim {α : Type} {c : Prop} [Decidable c] {msg : String}
    {e : Except String α} {b : α}
    (h : (if c then (throw msg >>= fun (_ : PUnit) => e) else e) = .ok b) : ¬ c ∧ e = .ok b := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h; cases h
  · simp only [hc, ↓reduceIte] at h; exact ⟨hc, h⟩

theorem except_barSlot_step {γ : Type} {slot : UInt8} {allow5 : Bool} {msg5 : String} {msgOther : UInt8 → String}
    {k : Nat → Except String γ} {res : γ}
    (h : (match slot with
      | 6 => pure 0x70 >>= k
      | 5 => if (!allow5) = true then (throw msg5 >>= fun (_ : PUnit) => pure 0x60 >>= k) else pure 0x60 >>= k
      | s => throw (msgOther s) >>= k) = .ok res) :
    ∃ off, ((slot = 6 ∧ off = 0x70) ∨ (slot = 5 ∧ off = 0x60 ∧ allow5 = true)) ∧ k off = .ok res := by
  by_cases h6 : slot = 6
  · subst h6; exact ⟨0x70, Or.inl ⟨rfl, rfl⟩, h⟩
  · by_cases h5 : slot = 5
    · subst h5
      by_cases ha : allow5 = true
      · simp only [ha, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        exact ⟨0x60, Or.inr ⟨rfl, rfl, ha⟩, h⟩
      · have haF := Bool.eq_false_iff.mpr ha
        simp only [haF, Bool.not_false, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
        cases h
    · exfalso
      cases hb : slot with
      | ofBitVec bv =>
        rw [hb] at h
        split at h
        · rename_i hEq6; exact h6 (hb ▸ hEq6)
        · rename_i hEq5; exact h5 (hb ▸ hEq5)
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h

theorem beta_abstract {α β : Type} {v : α} (f : α → β) {rhs : β}
    (h : f v = rhs) {P : α → Prop} (hP : ∀ (k : α), f k = rhs → P k) : P v :=
  hP v h

theorem beta_abstract_let {α β : Type} {v : α} (f : α → β) {rhs : β}
    (h : (have k : α := v; f k) = rhs) {P : α → Prop} (hP : ∀ (k : α), f k = rhs → P k) : P v :=
  hP v h

theorem beta_abstract_let1 {α₁ α β : Type} {a₁ : α₁} {v : α} (f : α₁ → α → β) {rhs : β}
    (h : (have x₁ : α₁ := a₁; have k : α := v; f x₁ k) = rhs)
    {P : α → Prop} (hP : ∀ (k : α), f a₁ k = rhs → P k) : P v :=
  hP v h

theorem beta_abstract_let3 {α₁ α₂ α₃ α β : Type} {a₁ : α₁} {a₂ : α₂} {a₃ : α₃} {v : α}
    (f : α₁ → α₂ → α₃ → α → β) {rhs : β}
    (h : (have x₁ : α₁ := a₁; have x₂ : α₂ := a₂; have x₃ : α₃ := a₃; have k : α := v; f x₁ x₂ x₃ k) = rhs)
    {P : α → Prop} (hP : ∀ (k : α), f a₁ a₂ a₃ k = rhs → P k) : P v :=
  hP v h

theorem beta_abstract_let5 {α₁ α₂ α₃ α₄ α₅ α β : Type}
    {a₁ : α₁} {a₂ : α₂} {a₃ : α₃} {a₄ : α₄} {a₅ : α₅} {v : α}
    (f : α₁ → α₂ → α₃ → α₄ → α₅ → α → β) {rhs : β}
    (h : (have x₁ : α₁ := a₁; have x₂ : α₂ := a₂; have x₃ : α₃ := a₃; have x₄ : α₄ := a₄; have x₅ : α₅ := a₅; have k : α := v; f x₁ x₂ x₃ x₄ x₅ k) = rhs)
    {P : α → Prop} (hP : ∀ (k : α), f a₁ a₂ a₃ a₄ a₅ k = rhs → P k) : P v :=
  hP v h

def ScratchVmPost (sc? : Option ScratchSpec) (sp? : Option (ScratchSpec × UInt64))
    (textVmAddr : UInt64) (scAddr? : Option UInt64) (ord : Nat) : Prop :=
  textVmAddr.toNat = pageSize + (match sp? with | some (_, v) => v.toNat | none => 0) ∧
  ord = (if sc?.isSome then 2 else 1) ∧
  match sc?, sp?, scAddr? with
  | none, none, none => True
  | some sc, some (sc', _), some scAddr => sc' = sc ∧ scAddr.toNat = pageSize
  | _, _, _ => False

def KernVmPost (k? : Option ByteArray) (textVmAddr : UInt64) (textVmSize : Nat) (scSome : Bool)
    (vmAfterKern : UInt64) (ordAfterKern : Nat) (kAddr? : Option UInt64) (kOrd? : Option Nat) (kVmSize : Nat) : Prop :=
  vmAfterKern.toNat = textVmAddr.toNat + textVmSize + kVmSize ∧
  ordAfterKern = (if scSome then 4 else 3) + (if k?.isSome then 1 else 0) ∧
  match k?, kAddr?, kOrd? with
  | none, none, none => kVmSize = 0
  | some kb, some kAddr, some kOrd =>
    0 < kb.size ∧ kb.size ≤ maxSegmentVmSize ∧
    kVmSize = alignUp kb.size pageSize ∧ kVmSize ≤ maxSegmentVmSize ∧
    kAddr.toNat = textVmAddr.toNat + textVmSize ∧
    kOrd = (if scSome then 4 else 3)
  | _, _, _ => False

def DataCmdPost (sc? : Option ScratchSpec) (sp? : Option (ScratchSpec × UInt64))
    (scAddr? : Option UInt64) (outData : ByteArray) : Prop :=
  match sc?, sp?, scAddr? with
  | none, none, none => outData.size = 32 + 72
  | some sc, some (_, scVm), some scAddr =>
    outData.size = 32 + 72 + 152 ∧
    ∃ cSeg cSec, segHeaderSpec "__DATA" scAddr scVm 0 0 3 1 4 = .ok cSeg ∧
      sectHeaderSpec "__bss" "__DATA" scAddr sc.size 0 14 0 0 0x25 = .ok cSec ∧
      ChunkAt outData (32 + 72) cSeg ∧ ChunkAt outData (32 + 72 + 72) cSec
  | _, _, _ => False

def KernCmdPost (k? : Option ByteArray) (kAddr? : Option UInt64)
    (kernVmSize kernFileOff kernCmdOff : Nat) (outKern : ByteArray) : Prop :=
  match k?, kAddr? with
  | none, none => True
  | some kb, some kAddr =>
    ∃ cSeg cSec,
      segHeaderSpec "__KERN_0" kAddr kernVmSize.toUInt64 kernFileOff.toUInt64 kb.size.toUInt64 1 1 4 = .ok cSeg ∧
      sectHeaderSpec "__kern_0" "__KERN_0" kAddr kb.size.toUInt64 kernFileOff.toUInt32 6 0 0 0x26 = .ok cSec ∧
      ChunkAt outKern kernCmdOff cSeg ∧ ChunkAt outKern (kernCmdOff + 72) cSec
  | _, _ => False

theorem segHeaderSpec_cast {n : String} {a1 a2 b1 b2 c1 c2 d1 d2 : UInt64} {p n2 f1 f2 : UInt32} {res : ByteArray}
    (h : segHeaderSpec n a1 b1 c1 d1 p n2 f1 = .ok res)
    (ha : a1 = a2) (hb : b1 = b2) (hc : c1 = c2) (hd : d1 = d2) (hf : f1 = f2) :
    segHeaderSpec n a2 b2 c2 d2 p n2 f2 = .ok res := by
  subst ha hb hc hd hf; exact h

theorem sectHeaderSpec_cast {sn gn : String} {a1 a2 s1 s2 : UInt64} {o1 o2 al r1 r2 nr f1 f2 : UInt32} {res : ByteArray}
    (h : sectHeaderSpec sn gn a1 s1 o1 al r1 nr f1 = .ok res)
    (ha : a1 = a2) (hs : s1 = s2) (ho : o1 = o2) (hr : r1 = r2) (hf : f1 = f2) :
    sectHeaderSpec sn gn a2 s2 o2 al r2 nr f2 = .ok res := by
  subst ha hs ho hr hf; exact h


end Vane.Proofs.C5HwxRoundTrip
