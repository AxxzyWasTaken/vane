import Vane.Proofs.C5HwxBytes
import Vane.Proofs.C5HwxTaskStream

/-!
# Sub-Milestone C5b — Mach-O Descriptor & Load-Command Builder Roundtrip Specifications
-/

namespace Vane.Proofs.C5HwxRoundTrip

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify

-- ============================================================================
-- Part C: Mach-O Descriptor & Load-Command Builder Roundtrip Specifications
-- ============================================================================

theorem readU32LE_zeroBytes (n off : Nat) (h : off + 4 ≤ n) :
    readU32LE (zeroBytes n) off = .ok 0 := by
  unfold readU32LE
  simp only [ba_size_zeroBytes, show ¬ (off + 4 > n) by omega, ↓reduceIte, ba_get!_zeroBytes, pure, Except.pure]
  rfl

theorem readU64LE_zeroBytes (n off : Nat) (h : off + 8 ≤ n) :
    readU64LE (zeroBytes n) off = .ok 0 := by
  unfold readU64LE
  have hlo := readU32LE_zeroBytes n off (by omega)
  have hhi := readU32LE_zeroBytes n (off + 4) (by omega)
  simp only [ba_size_zeroBytes, show ¬ (off + 8 > n) by omega, ↓reduceIte, hlo, hhi, bind, Except.bind, pure, Except.pure]
  rfl

theorem readU8_pushU8 (bs : ByteArray) (v : UInt8) :
    readU8 (pushU8 bs v) bs.size = .ok v := by
  unfold readU8 pushU8
  simp only [ByteArray.size_push, show ¬ (bs.size ≥ bs.size + 1) by omega, ↓reduceIte, ba_get!_push_eq, pure, Except.pure]

theorem readSlice_localize (bs1 bs2 : ByteArray) (off1 off2 len : Nat)
    (h1 : off1 + len ≤ bs1.size) (h2 : off2 + len ≤ bs2.size)
    (hb : ∀ k, k < len → bs1.get! (off1 + k) = bs2.get! (off2 + k)) :
    readSlice bs1 off1 len = readSlice bs2 off2 len := by
  unfold readSlice
  simp only [show ¬ (off1 + len > bs1.size) by omega, show ¬ (off2 + len > bs2.size) by omega,
    ↓reduceIte, pure, Except.pure, Except.ok.injEq]
  apply ba_ext_get!
  · rw [ByteArray.size_extract, ByteArray.size_extract]; omega
  · intro i hi
    rw [ByteArray.size_extract] at hi
    rw [ba_get!_extract bs1 off1 (off1 + len) i h1 (by omega),
        ba_get!_extract bs2 off2 (off2 + len) i h2 (by omega)]
    exact hb i (by omega)

-- Byte-preserving step helpers for `putU32LE` / `putU64LE` / `putBytes`

theorem putU32LE_preserves_readU32LE {bs out : ByteArray} {off p : Nat} {v : UInt32}
    (h : putU32LE bs off v = .ok out) (hsz : out.size = bs.size)
    (hget : ∀ i, (i < off ∨ off + 4 ≤ i) → out.get! i = bs.get! i)
    (hdisj : p + 4 ≤ off ∨ off + 4 ≤ p) (hp : p + 4 ≤ bs.size) :
    readU32LE out p = readU32LE bs p := by
  have _ := h
  exact readU32LE_localize out bs p p (by omega) hp (fun k hk => hget (p + k) (by omega))

theorem putU32LE_preserves_readU64LE {bs out : ByteArray} {off p : Nat} {v : UInt32}
    (h : putU32LE bs off v = .ok out) (hsz : out.size = bs.size)
    (hget : ∀ i, (i < off ∨ off + 4 ≤ i) → out.get! i = bs.get! i)
    (hdisj : p + 8 ≤ off ∨ off + 4 ≤ p) (hp : p + 8 ≤ bs.size) :
    readU64LE out p = readU64LE bs p := by
  have _ := h
  exact readU64LE_localize out bs p p (by omega) hp (fun k hk => hget (p + k) (by omega))

theorem putU64LE_preserves_readU32LE {bs out : ByteArray} {off p : Nat} {v : UInt64}
    (h : putU64LE bs off v = .ok out) (hsz : out.size = bs.size)
    (hget : ∀ i, (i < off ∨ off + 8 ≤ i) → out.get! i = bs.get! i)
    (hdisj : p + 4 ≤ off ∨ off + 8 ≤ p) (hp : p + 4 ≤ bs.size) :
    readU32LE out p = readU32LE bs p := by
  have _ := h
  exact readU32LE_localize out bs p p (by omega) hp (fun k hk => hget (p + k) (by omega))

theorem putU64LE_preserves_readU64LE {bs out : ByteArray} {off p : Nat} {v : UInt64}
    (h : putU64LE bs off v = .ok out) (hsz : out.size = bs.size)
    (hget : ∀ i, (i < off ∨ off + 8 ≤ i) → out.get! i = bs.get! i)
    (hdisj : p + 8 ≤ off ∨ off + 8 ≤ p) (hp : p + 8 ≤ bs.size) :
    readU64LE out p = readU64LE bs p := by
  have _ := h
  exact readU64LE_localize out bs p p (by omega) hp (fun k hk => hget (p + k) (by omega))

theorem putBytes_preserves_readU32LE {bs src out : ByteArray} {off p : Nat}
    (h : putBytes bs off src = .ok out) (hsz : out.size = bs.size)
    (hget : ∀ i, (i < off ∨ off + src.size ≤ i) → out.get! i = bs.get! i)
    (hdisj : p + 4 ≤ off ∨ off + src.size ≤ p) (hp : p + 4 ≤ bs.size) :
    readU32LE out p = readU32LE bs p := by
  have _ := h
  exact readU32LE_localize out bs p p (by omega) hp (fun k hk => hget (p + k) (by omega))

theorem putBytes_preserves_readU64LE {bs src out : ByteArray} {off p : Nat}
    (h : putBytes bs off src = .ok out) (hsz : out.size = bs.size)
    (hget : ∀ i, (i < off ∨ off + src.size ≤ i) → out.get! i = bs.get! i)
    (hdisj : p + 8 ≤ off ∨ off + src.size ≤ p) (hp : p + 8 ≤ bs.size) :
    readU64LE out p = readU64LE bs p := by
  have _ := h
  exact readU64LE_localize out bs p p (by omega) hp (fun k hk => hget (p + k) (by omega))

/-- Exact specification of `buildProgramDescriptor`: always succeeds when `barTableOffset ∈ {0x60, 0x70}`,
    and every metadata word and BAR base table entry read back by `validateHwx` and `resolveBarTarget`
    matches the exact input arguments. -/
theorem buildProgramDescriptor_spec
    (textAddr constAddr : UInt64) (scratchAddr : Option UInt64)
    (surfaceAddrs : Array UInt64) (kernelAddr : Option UInt64)
    (barTableOffset : Nat) (textWords taskCount records workHint : UInt32)
    (scratchUsable : Option UInt32)
    (hBarOff : barTableOffset = 0x60 ∨ barTableOffset = 0x70) :
    ∃ buf : ByteArray,
      buildProgramDescriptor textAddr constAddr scratchAddr surfaceAddrs kernelAddr
        barTableOffset textWords taskCount records workHint scratchUsable = .ok buf ∧
      buf.size = (if scratchAddr.isSome then progDescScratchSize else progDescLinearSize) ∧
      readU32LE buf 0x00 = .ok lcDescriptor ∧
      readU32LE buf 0x04 = .ok buf.size.toUInt32 ∧
      readU32LE buf 0x08 = .ok descSubtypeProgram ∧
      readU64LE buf 0x40 = .ok (scratchAddr.getD 0) ∧
      (∀ i, i < 5 → readU64LE buf (barTableOffset + 16 * i) =
        .ok (if i < surfaceAddrs.size then surfaceAddrs[i]!
             else if i == surfaceAddrs.size then kernelAddr.getD 0 else 0)) ∧
      (barTableOffset = 0x70 → readU64LE buf 0x60 = .ok 0) ∧
      readU64LE buf 0x50 = .ok 0 ∧
      readU32LE buf 0x858 = .ok (if scratchAddr.isSome then scratchUsable.getD 0 else 0) ∧
      readU32LE buf 0x860 = .ok records ∧
      (scratchAddr.isNone → readU32LE buf 0x890 = .ok workHint) ∧
      (scratchAddr.isSome → readU32LE buf 0x8b0 = .ok workHint) := by
  unfold buildProgramDescriptor
  let hasScratch := scratchAddr.isSome
  let cmdsize := if hasScratch then progDescScratchSize else progDescLinearSize
  have hCmdLo : 0x8a0 ≤ cmdsize := by
    dsimp only [cmdsize, progDescScratchSize, progDescLinearSize]; split <;> omega
  have hMainSz : "main".toUTF8.size = 4 := by decide
  have h0Sz : (zeroBytes cmdsize).size = cmdsize := ba_size_zeroBytes cmdsize
  obtain ⟨b1, h1, h1s, h1r, h1o⟩ := putU32LE_ok (zeroBytes cmdsize) 0x00 lcDescriptor (by omega)
  obtain ⟨b2, h2, h2s, h2r, h2o⟩ := putU32LE_ok b1 0x04 cmdsize.toUInt32 (by omega)
  obtain ⟨b3, h3, h3s, h3r, h3o⟩ := putU32LE_ok b2 0x08 descSubtypeProgram (by omega)
  obtain ⟨b4, h4, h4s, _, h4o⟩ := putU32LE_ok b3 0x0c (if hasScratch then 0x22a else 0x222) (by omega)
  obtain ⟨b5, h5, h5s, _, h5o⟩ := putU64LE_ok b4 0x10 textAddr (by omega)
  obtain ⟨b6, h6, h6s, _, h6o⟩ := putU64LE_ok b5 0x20 constAddr (by omega)
  -- Helper: bytes outside written prefix `[0, 0x28)` are 0 in `b6`
  have hb6Zero : ∀ i, 0x28 ≤ i → b6.get! i = 0 := by
    intro i hi
    rw [h6o i (by omega), h5o i (by omega), h4o i (by omega), h3o i (by omega),
        h2o i (by omega), h1o i (by omega), ba_get!_zeroBytes]
  have hb6R00 : readU32LE b6 0x00 = .ok lcDescriptor := by
    rw [putU64LE_preserves_readU32LE h6 h6s h6o (by omega) (by omega),
        putU64LE_preserves_readU32LE h5 h5s h5o (by omega) (by omega),
        putU32LE_preserves_readU32LE h4 h4s h4o (by omega) (by omega),
        putU32LE_preserves_readU32LE h3 h3s h3o (by omega) (by omega),
        putU32LE_preserves_readU32LE h2 h2s h2o (by omega) (by omega), h1r]
  have hb6R04 : readU32LE b6 0x04 = .ok cmdsize.toUInt32 := by
    rw [putU64LE_preserves_readU32LE h6 h6s h6o (by omega) (by omega),
        putU64LE_preserves_readU32LE h5 h5s h5o (by omega) (by omega),
        putU32LE_preserves_readU32LE h4 h4s h4o (by omega) (by omega),
        putU32LE_preserves_readU32LE h3 h3s h3o (by omega) (by omega), h2r]
  have hb6R08 : readU32LE b6 0x08 = .ok descSubtypeProgram := by
    rw [putU64LE_preserves_readU32LE h6 h6s h6o (by omega) (by omega),
        putU64LE_preserves_readU32LE h5 h5s h5o (by omega) (by omega),
        putU32LE_preserves_readU32LE h4 h4s h4o (by omega) (by omega), h3r]
  -- Scratch address at 0x40 (only when `scratchAddr = some sAddr`)
  have hScrStep : ∃ b7 : ByteArray,
      (match scratchAddr with
       | some sAddr => putU64LE b6 0x40 sAddr
       | none => pure b6) = .ok b7 ∧
      b7.size = cmdsize ∧
      readU32LE b7 0x00 = .ok lcDescriptor ∧
      readU32LE b7 0x04 = .ok cmdsize.toUInt32 ∧
      readU32LE b7 0x08 = .ok descSubtypeProgram ∧
      readU64LE b7 0x40 = .ok (scratchAddr.getD 0) ∧
      (∀ i, 0x48 ≤ i → b7.get! i = 0) := by
    cases scratchAddr with
    | none =>
      refine ⟨b6, rfl, by omega, hb6R00, hb6R04, hb6R08, ?_, fun i hi => hb6Zero i (by omega)⟩
      rw [readU64LE_localize b6 (zeroBytes cmdsize) 0x40 0x40 (by omega) (by omega)
            (fun k hk => by rw [hb6Zero (0x40 + k) (by omega), ba_get!_zeroBytes])]
      exact readU64LE_zeroBytes cmdsize 0x40 (by omega)
    | some sAddr =>
      obtain ⟨b7, h7, h7s, h7r, h7o⟩ := putU64LE_ok b6 0x40 sAddr (by omega)
      refine ⟨b7, h7, by omega,
        by rw [putU64LE_preserves_readU32LE h7 h7s h7o (by omega) (by omega), hb6R00],
        by rw [putU64LE_preserves_readU32LE h7 h7s h7o (by omega) (by omega), hb6R04],
        by rw [putU64LE_preserves_readU32LE h7 h7s h7o (by omega) (by omega), hb6R08],
        h7r, fun i hi => by rw [h7o i (by omega), hb6Zero i (by omega)]⟩
  obtain ⟨b7, h7, h7s, h7R00, h7R04, h7R08, h7R40, h7Zero⟩ := hScrStep
  -- BAR base table loop (5 slots at `barTableOffset + 16 * i`, range `[barTableOffset, barTableOffset + 72)`)
  let slotVal : Nat → UInt64 := fun i =>
    if i < surfaceAddrs.size then surfaceAddrs[i]!
    else if i == surfaceAddrs.size then kernelAddr.getD 0 else 0
  have hBarLoop : ∀ (len start : Nat) (acc : ByteArray),
      start + len = 5 → acc.size = cmdsize →
      ∃ out : ByteArray,
        forIn (m := Except String) (List.range' start len) acc
          (fun i b => do
            let b' ← putU64LE b (barTableOffset + 16 * i) (slotVal i)
            pure (.yield b')) = .ok out ∧
        out.size = cmdsize ∧
        (∀ i, start ≤ i → i < 5 → readU64LE out (barTableOffset + 16 * i) = .ok (slotVal i)) ∧
        (∀ p, (p < barTableOffset + 16 * start ∨ barTableOffset + 16 * 5 ≤ p) → out.get! p = acc.get! p) := by
    intro len
    induction len with
    | zero =>
      intro start acc hSum hSz
      exact ⟨acc, rfl, hSz, fun _ h1 h2 => by omega, fun _ _ => rfl⟩
    | succ l ih =>
      intro start acc hSum hSz
      obtain ⟨b', hb', hb's, hb'r, hb'o⟩ := putU64LE_ok acc (barTableOffset + 16 * start) (slotVal start) (by omega)
      obtain ⟨out, hout, houts, houtr, houto⟩ := ih (start + 1) b' (by omega) (by omega)
      refine ⟨out, ?_, houts, ?_, ?_⟩
      · simp only [List.range', List.forIn_cons, hb', bind, Except.bind, pure, Except.pure]
        exact hout
      · intro i hi1 hi2
        by_cases heq : i = start
        · subst heq
          rw [readU64LE_localize out b' (barTableOffset + 16 * i) (barTableOffset + 16 * i) (by omega) (by omega)
                (fun k hk => houto _ (Or.inl (by omega)))]
          exact hb'r
        · exact houtr i (by omega) hi2
      · intro p hp
        rw [houto p (by omega), hb'o p (by omega)]
  obtain ⟨bBar, hBar, hBars, hBarSlots, hBarOther⟩ := hBarLoop 5 0 b7 (by omega) h7s
  -- Common body at +0x810..+0x86c (all writes inside `[0x810, 0x86c)`)
  have hCommonBody : ∀ (acc : ByteArray), acc.size = cmdsize →
      ∃ out : ByteArray,
        (∀ (k : ByteArray → Except String ByteArray),
          (do
            let mut buf := acc
            buf ← putU64LE buf 0x810 textAddr
            buf ← putU32LE buf 0x820 4
            buf ← putU32LE buf 0x824 textWords
            buf ← putU32LE buf 0x830 taskCount
            buf ← putU32LE buf 0x838 0xffffffff
            buf ← putU32LE buf 0x83c 0xffffffff
            buf ← putU32LE buf 0x844 0xffff
            buf ← putU32LE buf 0x848 (if hasScratch then 0x8b8 else 0x898)
            let usableVal := scratchUsable.getD 0
            buf ← putU32LE buf 0x858 (if hasScratch then usableVal else 0)
            buf ← putU32LE buf 0x860 records
            buf ← putU32LE buf 0x868 4
            k buf) = k out) ∧
        out.size = cmdsize ∧
        readU32LE out 0x858 = .ok (if hasScratch then scratchUsable.getD 0 else 0) ∧
        readU32LE out 0x860 = .ok records ∧
        (∀ p, (p < 0x810 ∨ 0x86c ≤ p) → out.get! p = acc.get! p) := by
    intro acc hSz
    obtain ⟨c1, hc1, hc1s, _, hc1o⟩ := putU64LE_ok acc 0x810 textAddr (by omega)
    obtain ⟨c2, hc2, hc2s, _, hc2o⟩ := putU32LE_ok c1 0x820 4 (by omega)
    obtain ⟨c3, hc3, hc3s, _, hc3o⟩ := putU32LE_ok c2 0x824 textWords (by omega)
    obtain ⟨c4, hc4, hc4s, _, hc4o⟩ := putU32LE_ok c3 0x830 taskCount (by omega)
    obtain ⟨c5, hc5, hc5s, _, hc5o⟩ := putU32LE_ok c4 0x838 0xffffffff (by omega)
    obtain ⟨c6, hc6, hc6s, _, hc6o⟩ := putU32LE_ok c5 0x83c 0xffffffff (by omega)
    obtain ⟨c7, hc7, hc7s, _, hc7o⟩ := putU32LE_ok c6 0x844 0xffff (by omega)
    obtain ⟨c8, hc8, hc8s, _, hc8o⟩ := putU32LE_ok c7 0x848 (if hasScratch then 0x8b8 else 0x898) (by omega)
    obtain ⟨c9, hc9, hc9s, hc9r, hc9o⟩ := putU32LE_ok c8 0x858 (if hasScratch then scratchUsable.getD 0 else 0) (by omega)
    obtain ⟨c10, hc10, hc10s, hc10r, hc10o⟩ := putU32LE_ok c9 0x860 records (by omega)
    obtain ⟨c11, hc11, hc11s, _, hc11o⟩ := putU32LE_ok c10 0x868 4 (by omega)
    refine ⟨c11, ?_, by omega, ?_, ?_, ?_⟩
    · intro k; simp only [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, bind, Except.bind]
    · rw [putU32LE_preserves_readU32LE hc11 hc11s hc11o (by omega) (by omega),
          putU32LE_preserves_readU32LE hc10 hc10s hc10o (by omega) (by omega), hc9r]
    · rw [putU32LE_preserves_readU32LE hc11 hc11s hc11o (by omega) (by omega), hc10r]
    · intro p hp
      rw [hc11o p (by omega), hc10o p (by omega), hc9o p (by omega), hc8o p (by omega),
          hc7o p (by omega), hc6o p (by omega), hc5o p (by omega), hc4o p (by omega),
          hc3o p (by omega), hc2o p (by omega), hc1o p (by omega)]
  obtain ⟨bCom, hCom, hComs, hCom858, hCom860, hComOther⟩ := hCommonBody bBar hBars
  -- Tail writes at `>= 0x870`
  have hTail : ∀ (acc : ByteArray), acc.size = cmdsize →
      ∃ out : ByteArray,
        (if !hasScratch then do
            let mut buf := acc
            buf ← putU32LE buf 0x870 2
            buf ← putU32LE buf 0x878 7
            buf ← putU32LE buf 0x87c 8
            buf ← putU32LE buf 0x880 0x461c4000
            buf ← putU32LE buf 0x888 9
            buf ← putU32LE buf 0x88c 8
            buf ← putU32LE buf 0x890 workHint
            buf ← putU32LE buf 0x894 0
            buf ← putBytes buf 0x898 "main".toUTF8
            pure buf
          else do
            let mut buf := acc
            buf ← putU32LE buf 0x870 4
            buf ← putU32LE buf 0x878 2
            buf ← putU32LE buf 0x87c 8
            buf ← putU32LE buf 0x880 (scratchUsable.getD 0)
            buf ← putU32LE buf 0x888 3
            buf ← putU32LE buf 0x88c 8
            buf ← putU32LE buf 0x890 0x08020004
            buf ← putU32LE buf 0x894 8
            buf ← putU32LE buf 0x898 7
            buf ← putU32LE buf 0x89c 8
            buf ← putU32LE buf 0x8a0 0x461c4000
            buf ← putU32LE buf 0x8a8 9
            buf ← putU32LE buf 0x8ac 8
            buf ← putU32LE buf 0x8b0 workHint
            buf ← putBytes buf 0x8b8 "main".toUTF8
            pure buf) = .ok out ∧
        out.size = cmdsize ∧
        (∀ p, p < 0x870 → out.get! p = acc.get! p) ∧
        (scratchAddr.isNone → readU32LE out 0x890 = .ok workHint) ∧
        (scratchAddr.isSome → readU32LE out 0x8b0 = .ok workHint) := by
    intro acc hSz
    cases hSc : scratchAddr with
    | none =>
      have hHs : hasScratch = false := by simp [hasScratch, hSc]
      have hCmdEq : cmdsize = 0x8a0 := by simp [cmdsize, hHs, progDescLinearSize]
      obtain ⟨t1, ht1, ht1s, _, ht1o⟩ := putU32LE_ok acc 0x870 2 (by omega)
      obtain ⟨t2, ht2, ht2s, _, ht2o⟩ := putU32LE_ok t1 0x878 7 (by omega)
      obtain ⟨t3, ht3, ht3s, _, ht3o⟩ := putU32LE_ok t2 0x87c 8 (by omega)
      obtain ⟨t4, ht4, ht4s, _, ht4o⟩ := putU32LE_ok t3 0x880 0x461c4000 (by omega)
      obtain ⟨t5, ht5, ht5s, _, ht5o⟩ := putU32LE_ok t4 0x888 9 (by omega)
      obtain ⟨t6, ht6, ht6s, _, ht6o⟩ := putU32LE_ok t5 0x88c 8 (by omega)
      obtain ⟨t7, ht7, ht7s, ht7r, ht7o⟩ := putU32LE_ok t6 0x890 workHint (by omega)
      obtain ⟨t8, ht8, ht8s, _, ht8o⟩ := putU32LE_ok t7 0x894 0 (by omega)
      obtain ⟨t9, ht9, ht9s, _, ht9o⟩ := putBytes_ok t8 0x898 "main".toUTF8 (by omega)
      refine ⟨t9, ?_, by omega, ?_, ?_, fun h => by simp at h⟩
      · simp only [hHs, Bool.not_false, ↓reduceIte, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9,
          bind, Except.bind, pure, Except.pure]
      · intro p hp
        rw [ht9o p (by omega), ht8o p (by omega), ht7o p (by omega), ht6o p (by omega),
            ht5o p (by omega), ht4o p (by omega), ht3o p (by omega), ht2o p (by omega), ht1o p (by omega)]
      · intro _
        rw [putBytes_preserves_readU32LE ht9 ht9s ht9o (by omega) (by omega),
            putU32LE_preserves_readU32LE ht8 ht8s ht8o (by omega) (by omega), ht7r]
    | some sAddr =>
      have hHs : hasScratch = true := by simp [hasScratch, hSc]
      have hCmdEq : cmdsize = 0x8c0 := by simp [cmdsize, hHs, progDescScratchSize]
      obtain ⟨t1, ht1, ht1s, _, ht1o⟩ := putU32LE_ok acc 0x870 4 (by omega)
      obtain ⟨t2, ht2, ht2s, _, ht2o⟩ := putU32LE_ok t1 0x878 2 (by omega)
      obtain ⟨t3, ht3, ht3s, _, ht3o⟩ := putU32LE_ok t2 0x87c 8 (by omega)
      obtain ⟨t4, ht4, ht4s, _, ht4o⟩ := putU32LE_ok t3 0x880 (scratchUsable.getD 0) (by omega)
      obtain ⟨t5, ht5, ht5s, _, ht5o⟩ := putU32LE_ok t4 0x888 3 (by omega)
      obtain ⟨t6, ht6, ht6s, _, ht6o⟩ := putU32LE_ok t5 0x88c 8 (by omega)
      obtain ⟨t7, ht7, ht7s, _, ht7o⟩ := putU32LE_ok t6 0x890 0x08020004 (by omega)
      obtain ⟨t8, ht8, ht8s, _, ht8o⟩ := putU32LE_ok t7 0x894 8 (by omega)
      obtain ⟨t9, ht9, ht9s, _, ht9o⟩ := putU32LE_ok t8 0x898 7 (by omega)
      obtain ⟨t10, ht10, ht10s, _, ht10o⟩ := putU32LE_ok t9 0x89c 8 (by omega)
      obtain ⟨t11, ht11, ht11s, _, ht11o⟩ := putU32LE_ok t10 0x8a0 0x461c4000 (by omega)
      obtain ⟨t12, ht12, ht12s, _, ht12o⟩ := putU32LE_ok t11 0x8a8 9 (by omega)
      obtain ⟨t13, ht13, ht13s, _, ht13o⟩ := putU32LE_ok t12 0x8ac 8 (by omega)
      obtain ⟨t14, ht14, ht14s, ht14r, ht14o⟩ := putU32LE_ok t13 0x8b0 workHint (by omega)
      obtain ⟨t15, ht15, ht15s, _, ht15o⟩ := putBytes_ok t14 0x8b8 "main".toUTF8 (by omega)
      refine ⟨t15, ?_, by omega, ?_, fun h => by simp at h, ?_⟩
      · simp only [hHs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ht1, ht2, ht3, ht4, ht5, ht6, ht7,
          ht8, ht9, ht10, ht11, ht12, ht13, ht14, ht15, bind, Except.bind, pure, Except.pure]
      · intro p hp
        rw [ht15o p (by omega), ht14o p (by omega), ht13o p (by omega), ht12o p (by omega),
            ht11o p (by omega), ht10o p (by omega), ht9o p (by omega), ht8o p (by omega),
            ht7o p (by omega), ht6o p (by omega), ht5o p (by omega), ht4o p (by omega),
            ht3o p (by omega), ht2o p (by omega), ht1o p (by omega)]
      · intro _
        rw [putBytes_preserves_readU32LE ht15 ht15s ht15o (by omega) (by omega), ht14r]
  obtain ⟨bFin, hFin, hFins, hFinLt, hFinWhLin, hFinWhScr⟩ := hTail bCom hComs
  have hPreLt810 : ∀ p, p < 0x810 → bFin.get! p = bBar.get! p := fun p hp => by
    rw [hFinLt p (by omega), hComOther p (Or.inl hp)]
  have hPreLt60 : ∀ p, p < 0x60 → bFin.get! p = b7.get! p := fun p hp => by
    rw [hPreLt810 p (by omega), hBarOther p (Or.inl (by omega))]
  refine ⟨bFin, ?_, hFins, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hFinWhLin, hFinWhScr⟩
  · dsimp only [hasScratch, cmdsize] at h1 h2 h3 h4 h5 h6 h7 hBar hCom hFin
    simp only [h1, h2, h3, h4, h5, h6, bind, Except.bind]
    dsimp only [slotVal] at hBar
    simp only [bind, Except.bind] at hBar hCom hFin
    cases hSc : scratchAddr with
    | none =>
      simp only [hSc] at h7 hCom hFin ⊢
      simp only [pure, Except.pure, Except.ok.injEq] at h7
      subst h7
      simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
      rw [hBar]; dsimp only
      rw [hCom]; exact hFin
    | some sAddr =>
      simp only [hSc] at h7 hCom hFin ⊢
      simp only [h7, Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
      rw [hBar]; dsimp only
      rw [hCom]; exact hFin
  · rw [readU32LE_localize bFin b7 0x00 0x00 (by omega) (by omega) (fun k hk => hPreLt60 _ (by omega)), h7R00]
  · rw [readU32LE_localize bFin b7 0x04 0x04 (by omega) (by omega) (fun k hk => hPreLt60 _ (by omega)), h7R04, hFins]
  · rw [readU32LE_localize bFin b7 0x08 0x08 (by omega) (by omega) (fun k hk => hPreLt60 _ (by omega)), h7R08]
  · rw [readU64LE_localize bFin b7 0x40 0x40 (by omega) (by omega) (fun k hk => hPreLt60 _ (by omega)), h7R40]
  · intro i hi
    rw [readU64LE_localize bFin bBar (barTableOffset + 16 * i) (barTableOffset + 16 * i) (by omega) (by omega)
          (fun k hk => hPreLt810 _ (by omega))]
    exact hBarSlots i (by omega) hi
  · intro h70
    rw [readU64LE_localize bFin (zeroBytes cmdsize) 0x60 0x60 (by omega) (by omega) (fun k hk => by
      rw [hPreLt810 (0x60 + k) (by omega), hBarOther (0x60 + k) (Or.inl (by omega)), h7Zero (0x60 + k) (by omega), ba_get!_zeroBytes])]
    exact readU64LE_zeroBytes cmdsize 0x60 (by omega)
  · rw [readU64LE_localize bFin (zeroBytes cmdsize) 0x50 0x50 (by omega) (by omega) (fun k hk => by
      rw [hPreLt60 (0x50 + k) (by omega), h7Zero (0x50 + k) (by omega), ba_get!_zeroBytes])]
    exact readU64LE_zeroBytes cmdsize 0x50 (by omega)
  · rw [readU32LE_localize bFin bCom 0x858 0x858 (by omega) (by omega) (fun k hk => hFinLt _ (by omega)), hCom858]
  · rw [readU32LE_localize bFin bCom 0x860 0x860 (by omega) (by omega) (fun k hk => hFinLt _ (by omega)), hCom860]

/-- Exact specification of `buildTensorDescriptor`: when `buildTensorDescriptor ... none = .ok buf`,
    every field read back by `validateHwx` matches the exact input arguments, both C-strings decode
    cleanly, and re-invoking `buildTensorDescriptor ... (some buf.size)` reproduces `.ok buf` byte-for-byte. -/
theorem buildTensorDescriptor_spec
    (dir : SurfaceDirection) (n c h w : UInt32) (bs ps rs : UInt64)
    (symName shortName : String) (buf : ByteArray)
    (hBuild : buildTensorDescriptor dir n c h w bs ps rs symName shortName none = .ok buf) :
    0xd48 ≤ buf.size ∧ buf.size ≤ 0x4000 ∧ buf.size % 8 = 0 ∧
    1 ≤ symName.toUTF8.size ∧ symName.toUTF8.size ≤ 255 ∧
    1 ≤ shortName.toUTF8.size ∧ shortName.toUTF8.size ≤ 7 ∧
    (∀ k, k < shortName.toUTF8.size → shortName.toUTF8.get! k ≠ 0 ∧ shortName.toUTF8.get! k < 0x80) ∧
    readU32LE buf 0x00 = .ok lcDescriptor ∧
    readU32LE buf 0x04 = .ok buf.size.toUInt32 ∧
    readU32LE buf 0x08 = .ok descSubtypeTensor ∧
    readU32LE buf 0x14 = .ok dir.toUInt32 ∧
    readU32LE buf 0x28 = .ok n ∧
    readU32LE buf 0x2c = .ok c ∧
    readU32LE buf 0x30 = .ok h ∧
    readU32LE buf 0x34 = .ok w ∧
    readU64LE buf 0x50 = .ok bs ∧
    readU64LE buf 0x58 = .ok ps ∧
    readU64LE buf 0x60 = .ok rs ∧
    readU32LE buf 0x7c = .ok (0xd3d + symName.toUTF8.size + 1).toUInt32 ∧
    readCString buf 0xd3d buf.size "tensor symbol_name" = .ok (symName, symName.toUTF8.size) ∧
    readCString buf (0xd3d + symName.toUTF8.size + 1) buf.size "tensor short_name" = .ok (shortName, shortName.toUTF8.size) ∧
    buildTensorDescriptor dir n c h w bs ps rs symName shortName (some buf.size) = .ok buf := by
  unfold buildTensorDescriptor at hBuild
  cases hSymV : validateAsciiNonNul symName "tensor symbol_name" with
  | error e => simp [hSymV, bind, Except.bind] at hBuild
  | ok symBytes =>
    obtain ⟨hSymEq, hSymB⟩ := validateAsciiNonNul_spec symName "tensor symbol_name" symBytes hSymV
    subst hSymEq
    simp only [hSymV, bind, Except.bind] at hBuild
    cases hShV : validateAsciiNonNul shortName "tensor short_name" with
    | error e => simp [hShV] at hBuild
    | ok shortBytes =>
      obtain ⟨hShEq, hShB⟩ := validateAsciiNonNul_spec shortName "tensor short_name" shortBytes hShV
      subst hShEq
      simp only [hShV] at hBuild
      by_cases hSymLenBad : (decide (symName.toUTF8.size < 1) || decide (symName.toUTF8.size > 255)) = true
      · simp only [hSymLenBad, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hBuild; cases hBuild
      · have hSymLenBadF := Bool.eq_false_iff.mpr hSymLenBad
        simp only [hSymLenBadF, Bool.false_eq_true, ↓reduceIte] at hBuild
        have hSymLen : 1 ≤ symName.toUTF8.size ∧ symName.toUTF8.size ≤ 255 := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hSymLenBad; omega
        by_cases hShLenBad : (decide (shortName.toUTF8.size < 1) || decide (shortName.toUTF8.size > 7)) = true
        · simp only [hShLenBad, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hBuild; cases hBuild
        · have hShLenBadF := Bool.eq_false_iff.mpr hShLenBad
          simp only [hShLenBadF, Bool.false_eq_true, ↓reduceIte] at hBuild
          have hShLen : 1 ≤ shortName.toUTF8.size ∧ shortName.toUTF8.size ≤ 7 := by
            simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hShLenBad; omega
          let shortOff := 0xd3d + symName.toUTF8.size + 1
          let cmdsize := max 0xd48 (alignUp (shortOff + shortName.toUTF8.size + 1) 8)
          have hAlGe : shortOff + shortName.toUTF8.size + 1 ≤ alignUp (shortOff + shortName.toUTF8.size + 1) 8 :=
            alignUp_ge_local _ 8
          have hAlLe : alignUp (shortOff + shortName.toUTF8.size + 1) 8 ≤ shortOff + shortName.toUTF8.size + 1 + 8 := by
            unfold alignUp; dsimp only; split
            · omega
            · split <;> omega
          have hAlDvd : alignUp (shortOff + shortName.toUTF8.size + 1) 8 % 8 = 0 :=
            alignUp_dvd_local _ 8 (by omega)
          have hCmdGe : 0xd48 ≤ cmdsize := Nat.le_max_left _ _
          have hCmdStr : shortOff + shortName.toUTF8.size + 1 ≤ cmdsize :=
            Nat.le_trans hAlGe (Nat.le_max_right _ _)
          have hCmdLe : cmdsize ≤ 0x4000 := by
            dsimp only [cmdsize]; dsimp only [shortOff] at hAlLe ⊢; omega
          have hCmdMod : cmdsize % 8 = 0 := by
            dsimp only [cmdsize]
            by_cases hm : 0xd48 ≤ alignUp (shortOff + shortName.toUTF8.size + 1) 8
            · rw [Nat.max_eq_right hm]; exact hAlDvd
            · rw [Nat.max_eq_left (by omega)]
          have hCmdBadF : (decide (cmdsize < 0xd48) || decide (cmdsize > 0x4000) || (cmdsize % 8 != 0)) = false := by
            simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq]; omega
          have hStrNotGt : ¬ (shortOff + shortName.toUTF8.size + 1 > cmdsize) := by omega
          have hMainSz : "main".toUTF8.size = 4 := by decide
          have h0s : (zeroBytes cmdsize).size = cmdsize := ba_size_zeroBytes cmdsize
          obtain ⟨t1, ht1, ht1s, ht1r, ht1o⟩ := putU32LE_ok (zeroBytes cmdsize) 0x00 lcDescriptor (by omega)
          obtain ⟨t2, ht2, ht2s, ht2r, ht2o⟩ := putU32LE_ok t1 0x04 cmdsize.toUInt32 (by omega)
          obtain ⟨t3, ht3, ht3s, ht3r, ht3o⟩ := putU32LE_ok t2 0x08 descSubtypeTensor (by omega)
          obtain ⟨t4, ht4, ht4s, _, ht4o⟩ := putU32LE_ok t3 0x0c 0x34a (by omega)
          obtain ⟨t5, ht5, ht5s, _, ht5o⟩ := putU32LE_ok t4 0x10 3 (by omega)
          obtain ⟨t6, ht6, ht6s, ht6r, ht6o⟩ := putU32LE_ok t5 0x14 dir.toUInt32 (by omega)
          obtain ⟨t7, ht7, ht7s, _, ht7o⟩ := putU32LE_ok t6 0x18 0xd38 (by omega)
          obtain ⟨t8, ht8, ht8s, _, ht8o⟩ := putU32LE_ok t7 0x1c 0 (by omega)
          obtain ⟨t9, ht9, ht9s, _, ht9o⟩ := putU32LE_ok t8 0x20 0xd3d (by omega)
          obtain ⟨t10, ht10, ht10s, _, ht10o⟩ := putU32LE_ok t9 0x24 5 (by omega)
          obtain ⟨t11, ht11, ht11s, ht11r, ht11o⟩ := putU32LE_ok t10 0x28 n (by omega)
          obtain ⟨t12, ht12, ht12s, ht12r, ht12o⟩ := putU32LE_ok t11 0x2c c (by omega)
          obtain ⟨t13, ht13, ht13s, ht13r, ht13o⟩ := putU32LE_ok t12 0x30 h (by omega)
          obtain ⟨t14, ht14, ht14s, ht14r, ht14o⟩ := putU32LE_ok t13 0x34 w (by omega)
          obtain ⟨t15, ht15, ht15s, _, ht15o⟩ := putU32LE_ok t14 0x38 1 (by omega)
          obtain ⟨t16, ht16, ht16s, ht16r, ht16o⟩ := putU64LE_ok t15 0x50 bs (by omega)
          obtain ⟨t17, ht17, ht17s, ht17r, ht17o⟩ := putU64LE_ok t16 0x58 ps (by omega)
          obtain ⟨t18, ht18, ht18s, ht18r, ht18o⟩ := putU64LE_ok t17 0x60 rs (by omega)
          obtain ⟨t19, ht19, ht19s, _, ht19o⟩ := putU64LE_ok t18 0x68 2 (by omega)
          obtain ⟨t20, ht20, ht20s, _, ht20o⟩ := putU64LE_ok t19 0x70 bs (by omega)
          obtain ⟨t21, ht21, ht21s, _, ht21o⟩ := putU32LE_ok t20 0x78 1 (by omega)
          obtain ⟨t22, ht22, ht22s, ht22r, ht22o⟩ := putU32LE_ok t21 0x7c shortOff.toUInt32 (by omega)
          obtain ⟨t23, ht23, ht23s, _, ht23o⟩ := putU64LE_ok t22 0x80 bs (by omega)
          obtain ⟨t24, ht24, ht24s, _, ht24o⟩ := putBytes_ok t23 0xd38 "main".toUTF8 (by omega)
          obtain ⟨t25, ht25, ht25s, ht25r, ht25o⟩ := putBytes_ok t24 0xd3d symName.toUTF8 (by omega)
          obtain ⟨t26, ht26, ht26s, ht26r, ht26o⟩ := putBytes_ok t25 shortOff shortName.toUTF8 (by omega)
          have hRunSteps :
              (do
                let mut buf := zeroBytes cmdsize
                buf ← putU32LE buf 0x00 lcDescriptor
                buf ← putU32LE buf 0x04 cmdsize.toUInt32
                buf ← putU32LE buf 0x08 descSubtypeTensor
                buf ← putU32LE buf 0x0c 0x34a
                buf ← putU32LE buf 0x10 3
                buf ← putU32LE buf 0x14 dir.toUInt32
                buf ← putU32LE buf 0x18 0xd38
                buf ← putU32LE buf 0x1c 0
                buf ← putU32LE buf 0x20 0xd3d
                buf ← putU32LE buf 0x24 5
                buf ← putU32LE buf 0x28 n
                buf ← putU32LE buf 0x2c c
                buf ← putU32LE buf 0x30 h
                buf ← putU32LE buf 0x34 w
                buf ← putU32LE buf 0x38 1
                buf ← putU64LE buf 0x50 bs
                buf ← putU64LE buf 0x58 ps
                buf ← putU64LE buf 0x60 rs
                buf ← putU64LE buf 0x68 2
                buf ← putU64LE buf 0x70 bs
                buf ← putU32LE buf 0x78 1
                buf ← putU32LE buf 0x7c shortOff.toUInt32
                buf ← putU64LE buf 0x80 bs
                buf ← putBytes buf 0xd38 "main".toUTF8
                buf ← putBytes buf 0xd3d symName.toUTF8
                buf ← putBytes buf shortOff shortName.toUTF8
                pure buf) = Except.ok t26 := by
            simp only [bind, Except.bind, pure, Except.pure]
            rw [ht1]; dsimp only; rw [ht2]; dsimp only; rw [ht3]; dsimp only; rw [ht4]; dsimp only
            rw [ht5]; dsimp only; rw [ht6]; dsimp only; rw [ht7]; dsimp only; rw [ht8]; dsimp only
            rw [ht9]; dsimp only; rw [ht10]; dsimp only; rw [ht11]; dsimp only; rw [ht12]; dsimp only
            rw [ht13]; dsimp only; rw [ht14]; dsimp only; rw [ht15]; dsimp only; rw [ht16]; dsimp only
            rw [ht17]; dsimp only; rw [ht18]; dsimp only; rw [ht19]; dsimp only; rw [ht20]; dsimp only
            rw [ht21]; dsimp only; rw [ht22]; dsimp only; rw [ht23]; dsimp only; rw [ht24]; dsimp only
            rw [ht25]; dsimp only; rw [ht26]
          have hBufEq : t26 = buf := by
            dsimp only [Option.getD] at hBuild
            dsimp only [cmdsize, shortOff] at hCmdBadF hStrNotGt hRunSteps
            simp only [bind, Except.bind] at hRunSteps
            simp only [hCmdBadF, hStrNotGt, Bool.false_eq_true, ↓reduceIte] at hBuild
            rw [hRunSteps] at hBuild
            injection hBuild
          subst hBufEq
          have hSz : t26.size = cmdsize := by omega
          have hTailPres : ∀ p, p < 0x88 → t26.get! p = t23.get! p := fun p hp => by
            rw [ht26o p (by omega), ht25o p (by omega), ht24o p (by omega)]
          have hHighZero : ∀ p, 0x88 ≤ p → t23.get! p = 0 := fun p hp => by
            rw [ht23o p (by omega), ht22o p (by omega), ht21o p (by omega), ht20o p (by omega),
                ht19o p (by omega), ht18o p (by omega), ht17o p (by omega), ht16o p (by omega),
                ht15o p (by omega), ht14o p (by omega), ht13o p (by omega), ht12o p (by omega),
                ht11o p (by omega), ht10o p (by omega), ht9o p (by omega), ht8o p (by omega),
                ht7o p (by omega), ht6o p (by omega), ht5o p (by omega), ht4o p (by omega),
                ht3o p (by omega), ht2o p (by omega), ht1o p (by omega), ba_get!_zeroBytes]
          have hTailRead32 : ∀ p, p + 4 ≤ 0x88 → readU32LE t26 p = readU32LE t23 p := fun p hp =>
            readU32LE_localize t26 t23 p p (by omega) (by omega) (fun k hk => hTailPres _ (by omega))
          have hTailRead64 : ∀ p, p + 8 ≤ 0x88 → readU64LE t26 p = readU64LE t23 p := fun p hp =>
            readU64LE_localize t26 t23 p p (by omega) (by omega) (fun k hk => hTailPres _ (by omega))
          have h23Lt50 : ∀ p, p < 0x50 → t23.get! p = t15.get! p := fun p hp => by
            rw [ht23o p (by omega), ht22o p (by omega), ht21o p (by omega), ht20o p (by omega),
                ht19o p (by omega), ht18o p (by omega), ht17o p (by omega), ht16o p (by omega)]
          have h15Lt18 : ∀ p, p < 0x18 → t15.get! p = t6.get! p := fun p hp => by
            rw [ht15o p (by omega), ht14o p (by omega), ht13o p (by omega), ht12o p (by omega),
                ht11o p (by omega), ht10o p (by omega), ht9o p (by omega), ht8o p (by omega), ht7o p (by omega)]
          have hSymCStr : readCString t26 0xd3d t26.size "tensor symbol_name" = .ok (symName, symName.toUTF8.size) := by
            apply readCString_of_valid t26 0xd3d t26.size symName "tensor symbol_name" (Nat.le_refl _) (by omega) hSymB
            · intro j hj
              rw [ht26o (0xd3d + j) (Or.inl (by omega)), ht25r j hj]
            · rw [ht26o (0xd3d + symName.toUTF8.size) (Or.inl (by omega)), ht25o _ (Or.inr (by omega)),
                  ht24o _ (Or.inr (by omega)), hHighZero _ (by omega)]
          have hShCStr : readCString t26 shortOff t26.size "tensor short_name" = .ok (shortName, shortName.toUTF8.size) := by
            apply readCString_of_valid t26 shortOff t26.size shortName "tensor short_name" (Nat.le_refl _) (by omega) hShB
            · exact ht26r
            · rw [ht26o (shortOff + shortName.toUTF8.size) (Or.inr (by omega)), ht25o _ (Or.inr (by omega)),
                  ht24o _ (Or.inr (by omega)), hHighZero _ (by omega)]
          have hIdem : buildTensorDescriptor dir n c h w bs ps rs symName shortName (some t26.size) = .ok t26 := by
            rw [hSz]
            unfold buildTensorDescriptor
            simp only [hSymV, hShV, hSymLenBadF, hShLenBadF, Bool.false_eq_true, ↓reduceIte,
              Option.getD, bind, Except.bind]
            dsimp only [cmdsize, shortOff] at hCmdBadF hStrNotGt hRunSteps ⊢
            simp only [bind, Except.bind] at hRunSteps
            simp only [hCmdBadF, hStrNotGt, Bool.false_eq_true, ↓reduceIte]
            exact hRunSteps
          refine ⟨by omega, by omega, by omega, hSymLen.1, hSymLen.2,
            hShLen.1, hShLen.2, hShB,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hSymCStr, hShCStr, hIdem⟩
          · rw [hTailRead32 0x00 (by omega),
                readU32LE_localize t23 t6 0x00 0x00 (by omega) (by omega) (fun k hk => by rw [h23Lt50 _ (by omega), h15Lt18 _ (by omega)]),
                putU32LE_preserves_readU32LE ht6 ht6s ht6o (by omega) (by omega),
                putU32LE_preserves_readU32LE ht5 ht5s ht5o (by omega) (by omega),
                putU32LE_preserves_readU32LE ht4 ht4s ht4o (by omega) (by omega),
                putU32LE_preserves_readU32LE ht3 ht3s ht3o (by omega) (by omega),
                putU32LE_preserves_readU32LE ht2 ht2s ht2o (by omega) (by omega), ht1r]
          · rw [hTailRead32 0x04 (by omega),
                readU32LE_localize t23 t6 0x04 0x04 (by omega) (by omega) (fun k hk => by rw [h23Lt50 _ (by omega), h15Lt18 _ (by omega)]),
                putU32LE_preserves_readU32LE ht6 ht6s ht6o (by omega) (by omega),
                putU32LE_preserves_readU32LE ht5 ht5s ht5o (by omega) (by omega),
                putU32LE_preserves_readU32LE ht4 ht4s ht4o (by omega) (by omega),
                putU32LE_preserves_readU32LE ht3 ht3s ht3o (by omega) (by omega), ht2r, hSz]
          · rw [hTailRead32 0x08 (by omega),
                readU32LE_localize t23 t6 0x08 0x08 (by omega) (by omega) (fun k hk => by rw [h23Lt50 _ (by omega), h15Lt18 _ (by omega)]),
                putU32LE_preserves_readU32LE ht6 ht6s ht6o (by omega) (by omega),
                putU32LE_preserves_readU32LE ht5 ht5s ht5o (by omega) (by omega),
                putU32LE_preserves_readU32LE ht4 ht4s ht4o (by omega) (by omega), ht3r]
          · rw [hTailRead32 0x14 (by omega),
                readU32LE_localize t23 t6 0x14 0x14 (by omega) (by omega) (fun k hk => by rw [h23Lt50 _ (by omega), h15Lt18 _ (by omega)]), ht6r]
          · rw [hTailRead32 0x28 (by omega),
                readU32LE_localize t23 t15 0x28 0x28 (by omega) (by omega) (fun k hk => h23Lt50 _ (by omega)),
                putU32LE_preserves_readU32LE ht15 ht15s ht15o (by omega) (by omega),
                putU32LE_preserves_readU32LE ht14 ht14s ht14o (by omega) (by omega),
                putU32LE_preserves_readU32LE ht13 ht13s ht13o (by omega) (by omega),
                putU32LE_preserves_readU32LE ht12 ht12s ht12o (by omega) (by omega), ht11r]
          · rw [hTailRead32 0x2c (by omega),
                readU32LE_localize t23 t15 0x2c 0x2c (by omega) (by omega) (fun k hk => h23Lt50 _ (by omega)),
                putU32LE_preserves_readU32LE ht15 ht15s ht15o (by omega) (by omega),
                putU32LE_preserves_readU32LE ht14 ht14s ht14o (by omega) (by omega),
                putU32LE_preserves_readU32LE ht13 ht13s ht13o (by omega) (by omega), ht12r]
          · rw [hTailRead32 0x30 (by omega),
                readU32LE_localize t23 t15 0x30 0x30 (by omega) (by omega) (fun k hk => h23Lt50 _ (by omega)),
                putU32LE_preserves_readU32LE ht15 ht15s ht15o (by omega) (by omega),
                putU32LE_preserves_readU32LE ht14 ht14s ht14o (by omega) (by omega), ht13r]
          · rw [hTailRead32 0x34 (by omega),
                readU32LE_localize t23 t15 0x34 0x34 (by omega) (by omega) (fun k hk => h23Lt50 _ (by omega)),
                putU32LE_preserves_readU32LE ht15 ht15s ht15o (by omega) (by omega), ht14r]
          · rw [hTailRead64 0x50 (by omega),
                putU64LE_preserves_readU64LE ht23 ht23s ht23o (by omega) (by omega),
                putU32LE_preserves_readU64LE ht22 ht22s ht22o (by omega) (by omega),
                putU32LE_preserves_readU64LE ht21 ht21s ht21o (by omega) (by omega),
                putU64LE_preserves_readU64LE ht20 ht20s ht20o (by omega) (by omega),
                putU64LE_preserves_readU64LE ht19 ht19s ht19o (by omega) (by omega),
                putU64LE_preserves_readU64LE ht18 ht18s ht18o (by omega) (by omega),
                putU64LE_preserves_readU64LE ht17 ht17s ht17o (by omega) (by omega), ht16r]
          · rw [hTailRead64 0x58 (by omega),
                putU64LE_preserves_readU64LE ht23 ht23s ht23o (by omega) (by omega),
                putU32LE_preserves_readU64LE ht22 ht22s ht22o (by omega) (by omega),
                putU32LE_preserves_readU64LE ht21 ht21s ht21o (by omega) (by omega),
                putU64LE_preserves_readU64LE ht20 ht20s ht20o (by omega) (by omega),
                putU64LE_preserves_readU64LE ht19 ht19s ht19o (by omega) (by omega),
                putU64LE_preserves_readU64LE ht18 ht18s ht18o (by omega) (by omega), ht17r]
          · rw [hTailRead64 0x60 (by omega),
                putU64LE_preserves_readU64LE ht23 ht23s ht23o (by omega) (by omega),
                putU32LE_preserves_readU64LE ht22 ht22s ht22o (by omega) (by omega),
                putU32LE_preserves_readU64LE ht21 ht21s ht21o (by omega) (by omega),
                putU64LE_preserves_readU64LE ht20 ht20s ht20o (by omega) (by omega),
                putU64LE_preserves_readU64LE ht19 ht19s ht19o (by omega) (by omega), ht18r]
          · rw [hTailRead32 0x7c (by omega),
                putU64LE_preserves_readU32LE ht23 ht23s ht23o (by omega) (by omega), ht22r]

-- Proof-internal definitional aliases for the 5 `private def` load-command encoders in `Vane/Hwx.lean`
-- (checked definitionally equal to the real encoders by the Lean kernel via `rfl`).

def segHeaderSpec
    (segName : String) (vmaddr vmsize fileoff filesize : UInt64)
    (prot nsects flags : UInt32) : Except String ByteArray := do
  let nameBytes ← encodeFixedAscii segName 16 "segment name"
  let cmdsize : UInt32 := (72 + nsects.toNat * 80).toUInt32
  let mut buf := ByteArray.empty
  buf := pushU32LE buf lcSegment64
  buf := pushU32LE buf cmdsize
  buf := buf ++ nameBytes
  buf := pushU64LE buf vmaddr
  buf := pushU64LE buf vmsize
  buf := pushU64LE buf fileoff
  buf := pushU64LE buf filesize
  buf := pushU32LE buf prot
  buf := pushU32LE buf prot
  buf := pushU32LE buf nsects
  buf := pushU32LE buf flags
  pure buf

def sectHeaderSpec
    (sectName segName : String) (addr size : UInt64)
    (offset align reloff nreloc flags : UInt32) : Except String ByteArray := do
  let sectBytes ← encodeFixedAscii sectName 16 "section name"
  let segBytes ← encodeFixedAscii segName 16 "section segment name"
  let mut buf := ByteArray.empty
  buf := buf ++ sectBytes
  buf := buf ++ segBytes
  buf := pushU64LE buf addr
  buf := pushU64LE buf size
  buf := pushU32LE buf offset
  buf := pushU32LE buf align
  buf := pushU32LE buf reloff
  buf := pushU32LE buf nreloc
  buf := pushU32LE buf flags
  buf := pushZeros buf 12
  pure buf

def bufRefSpec (addr : UInt64) (shortName : String) : Except String ByteArray := do
  let shortBytes ← validateAsciiNonNul shortName "buffer ref short_name"
  if shortBytes.size < 1 || shortBytes.size > 7 then
    throw s!"buffer ref short_name '{shortName}' length must be 1..7"
  let nameSlot ← encodeFixedAscii shortName 8 "buffer ref short_name"
  let mut buf := ByteArray.empty
  buf := pushU32LE buf lcBufRef
  buf := pushU32LE buf 32
  buf := pushU64LE buf 0x18
  buf := pushU64LE buf addr
  buf := buf ++ nameSlot
  pure buf

def identCmdSpec (ident : String) : Except String ByteArray := do
  let bytes ← validateAsciiNonNul ident "LC_IDENT"
  let cmdsize := alignUp (8 + bytes.size + 1) 8
  if cmdsize <= 8 || cmdsize > 4096 then
    throw s!"LC_IDENT cmdsize {cmdsize} out of range (8, 4096]"
  let mut buf := zeroBytes cmdsize
  buf ← putU32LE buf 0 lcIdent
  buf ← putU32LE buf 4 cmdsize.toUInt32
  buf ← putBytes buf 8 bytes
  pure buf

def noteCmdSpec (version : UInt32) : Except String ByteArray := do
  let nameSlot ← encodeFixedAscii "rt.version" 16 "LC_NOTE name"
  let mut buf := zeroBytes 48
  buf ← putU32LE buf 0 lcNote
  buf ← putU32LE buf 4 48
  buf ← putBytes buf 8 nameSlot
  buf ← putU64LE buf 24 40
  buf ← putU64LE buf 32 4
  buf ← putU32LE buf 40 version
  buf ← putU32LE buf 44 0
  pure buf

theorem segHeaderSpec_ok
    (segName : String) (vmaddr vmsize fileoff filesize : UInt64)
    (prot nsects flags : UInt32) (buf : ByteArray)
    (h : segHeaderSpec segName vmaddr vmsize fileoff filesize prot nsects flags = .ok buf) :
    buf.size = 72 ∧
    readU32LE buf 0x00 = .ok lcSegment64 ∧
    readU32LE buf 0x04 = .ok (72 + nsects.toNat * 80).toUInt32 ∧
    (∀ lbl, readFixedAscii buf 8 16 lbl = .ok segName) ∧
    (∃ nb, encodeFixedAscii segName 16 "segment name" = .ok nb ∧ readSlice buf 8 16 = .ok nb) ∧
    readU64LE buf 0x18 = .ok vmaddr ∧
    readU64LE buf 0x20 = .ok vmsize ∧
    readU64LE buf 0x28 = .ok fileoff ∧
    readU64LE buf 0x30 = .ok filesize ∧
    readU32LE buf 0x38 = .ok prot ∧
    readU32LE buf 0x3c = .ok prot ∧
    readU32LE buf 0x40 = .ok nsects ∧
    readU32LE buf 0x44 = .ok flags := by
  unfold segHeaderSpec at h
  cases hN : encodeFixedAscii segName 16 "segment name" with
  | error e => simp [hN, bind, Except.bind] at h
  | ok nb =>
    obtain ⟨hNbSz, hNbLt, hNbVal, hNbPre, hNbPad, _⟩ := encodeFixedAscii_spec segName 16 "segment name" "segment name" nb hN
    simp only [hN, bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst h
    let b0 := pushU32LE ByteArray.empty lcSegment64
    let b1 := pushU32LE b0 (72 + nsects.toNat * 80).toUInt32
    let b2 := b1 ++ nb
    let b3 := pushU64LE b2 vmaddr
    let b4 := pushU64LE b3 vmsize
    let b5 := pushU64LE b4 fileoff
    let b6 := pushU64LE b5 filesize
    let b7 := pushU32LE b6 prot
    let b8 := pushU32LE b7 prot
    let b9 := pushU32LE b8 nsects
    let b10 := pushU32LE b9 flags
    have hs0 : b0.size = 4 := by simp [b0, pushU32LE_size]
    have hs1 : b1.size = 8 := by simp [b1, pushU32LE_size, hs0]
    have hs2 : b2.size = 24 := by simp [b2, ByteArray.size_append, hs1, hNbSz]
    have hs3 : b3.size = 32 := by simp [b3, pushU64LE_size, hs2]
    have hs4 : b4.size = 40 := by simp [b4, pushU64LE_size, hs3]
    have hs5 : b5.size = 48 := by simp [b5, pushU64LE_size, hs4]
    have hs6 : b6.size = 56 := by simp [b6, pushU64LE_size, hs5]
    have hs7 : b7.size = 60 := by simp [b7, pushU32LE_size, hs6]
    have hs8 : b8.size = 64 := by simp [b8, pushU32LE_size, hs7]
    have hs9 : b9.size = 68 := by simp [b9, pushU32LE_size, hs8]
    have hs10 : b10.size = 72 := by simp [b10, pushU32LE_size, hs9]
    have p9 : BytePrefix b9 b10 := bytePrefix_pushU32LE _ _
    have p8 : BytePrefix b8 b10 := bytePrefix_trans (bytePrefix_pushU32LE _ _) p9
    have p7 : BytePrefix b7 b10 := bytePrefix_trans (bytePrefix_pushU32LE _ _) p8
    have p6 : BytePrefix b6 b10 := bytePrefix_trans (bytePrefix_pushU32LE _ _) p7
    have p5 : BytePrefix b5 b10 := bytePrefix_trans (bytePrefix_pushU64LE _ _) p6
    have p4 : BytePrefix b4 b10 := bytePrefix_trans (bytePrefix_pushU64LE _ _) p5
    have p3 : BytePrefix b3 b10 := bytePrefix_trans (bytePrefix_pushU64LE _ _) p4
    have p2 : BytePrefix b2 b10 := bytePrefix_trans (bytePrefix_pushU64LE _ _) p3
    have p1 : BytePrefix b1 b10 := bytePrefix_trans (bytePrefix_append_left b1 nb) p2
    have p0 : BytePrefix b0 b10 := bytePrefix_trans (bytePrefix_pushU32LE _ _) p1
    have hSl2 : readSlice b2 8 16 = .ok nb := by
      have := readSlice_middle_full b1 nb ByteArray.empty
      simp only [ByteArray.append_empty, hs1, hNbSz] at this
      exact this
    have hSl10 : readSlice b10 8 16 = .ok nb := bytePrefix_readSlice p2 hSl2
    refine ⟨hs10,
      bytePrefix_readU32LE p0 (by simpa using readU32LE_pushU32LE ByteArray.empty lcSegment64),
      bytePrefix_readU32LE p1 (by rw [← hs0]; exact readU32LE_pushU32LE b0 _),
      fun lbl => readFixedAscii_of_valid b10 8 16 segName lbl (by omega) hNbLt hNbVal
        (fun k hk => by
          rw [p2.2 (8 + k) (by omega), ba_get!_append_right b1 nb (8 + k) (by omega) (by omega), hs1, Nat.add_sub_cancel_left]
          exact hNbPre k hk)
        (fun k h1 h2 => by
          rw [p2.2 (8 + k) (by omega), ba_get!_append_right b1 nb (8 + k) (by omega) (by omega), hs1, Nat.add_sub_cancel_left]
          exact hNbPad k h1 h2),
      ⟨nb, rfl, hSl10⟩,
      bytePrefix_readU64LE p3 (by rw [← hs2]; exact readU64LE_pushU64LE b2 vmaddr),
      bytePrefix_readU64LE p4 (by rw [← hs3]; exact readU64LE_pushU64LE b3 vmsize),
      bytePrefix_readU64LE p5 (by rw [← hs4]; exact readU64LE_pushU64LE b4 fileoff),
      bytePrefix_readU64LE p6 (by rw [← hs5]; exact readU64LE_pushU64LE b5 filesize),
      bytePrefix_readU32LE p7 (by rw [← hs6]; exact readU32LE_pushU32LE b6 prot),
      bytePrefix_readU32LE p8 (by rw [← hs7]; exact readU32LE_pushU32LE b7 prot),
      bytePrefix_readU32LE p9 (by rw [← hs8]; exact readU32LE_pushU32LE b8 nsects),
      by rw [← hs9]; exact readU32LE_pushU32LE b9 flags⟩

theorem encodeFixedAscii_label_indep (s : String) (len : Nat) (l1 l2 : String) (bs : ByteArray)
    (h1 : encodeFixedAscii s len l1 = .ok bs) : encodeFixedAscii s len l2 = .ok bs := by
  unfold encodeFixedAscii at h1 ⊢
  by_cases h0 : len = 0
  · simp [h0, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h1
  · have h0F : (len == 0) = false := by simp [h0]
    simp only [h0F, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    cases hv1 : validateAsciiNonNul s l1 with
    | error e => simp [hv1, bind, Except.bind] at h1
    | ok b1 =>
      obtain ⟨rfl, hB⟩ := validateAsciiNonNul_spec s l1 b1 hv1
      have hv2 : validateAsciiNonNul s l2 = .ok s.toUTF8 := by
        unfold validateAsciiNonNul
        simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
        rw [except_forIn_range_unit_ok 0 s.toUTF8.size _ (fun i _ hi => by
          have ⟨hNe, hLt⟩ := hB i (by omega)
          have h0b : (s.toUTF8.get! i == 0) = false := by rw [beq_eq_false_iff_ne]; exact hNe
          have h80b : ¬ (s.toUTF8.get! i ≥ 0x80) := Nat.not_le.mpr hLt
          simp only [h0b, h80b, decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure, Except.pure])]
        simp [bind, Except.bind, pure, Except.pure]
      simp only [hv1, hv2, bind, Except.bind] at h1 ⊢
      by_cases hgt : s.toUTF8.size ≥ len
      · simp only [hgt, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h1; cases h1
      · simp only [hgt, ↓reduceIte] at h1 ⊢; exact h1

theorem sectHeaderSpec_ok
    (sectName segName : String) (addr size : UInt64)
    (offset align reloff nreloc flags : UInt32) (buf : ByteArray)
    (h : sectHeaderSpec sectName segName addr size offset align reloff nreloc flags = .ok buf) :
    buf.size = 80 ∧
    (∀ lbl, readFixedAscii buf 0 16 lbl = .ok sectName) ∧
    (∃ sb, encodeFixedAscii segName 16 "segment name" = .ok sb ∧ readSlice buf 16 16 = .ok sb) ∧
    readU64LE buf 0x20 = .ok addr ∧
    readU64LE buf 0x28 = .ok size ∧
    readU32LE buf 0x30 = .ok offset ∧
    readU32LE buf 0x34 = .ok align ∧
    readU32LE buf 0x38 = .ok reloff ∧
    readU32LE buf 0x3c = .ok nreloc ∧
    readU32LE buf 0x40 = .ok flags ∧
    (∀ lbl, checkAllZero buf 0x44 12 lbl = .ok ()) := by
  unfold sectHeaderSpec at h
  cases hSect : encodeFixedAscii sectName 16 "section name" with
  | error e => simp [hSect, bind, Except.bind] at h
  | ok sectB =>
    obtain ⟨hSectSz, hSectLt, hSectVal, hSectPre, hSectPad, _⟩ := encodeFixedAscii_spec sectName 16 "section name" "section name" sectB hSect
    simp only [hSect, bind, Except.bind] at h
    cases hSeg : encodeFixedAscii segName 16 "section segment name" with
    | error e => simp [hSeg] at h
    | ok segB =>
      obtain ⟨hSegSz, _, _, _, _, _⟩ := encodeFixedAscii_spec segName 16 "section segment name" "section segment name" segB hSeg
      simp only [hSeg, pure, Except.pure, Except.ok.injEq] at h
      subst h
      let b0 := ByteArray.empty ++ sectB
      let b1 := b0 ++ segB
      let b2 := pushU64LE b1 addr
      let b3 := pushU64LE b2 size
      let b4 := pushU32LE b3 offset
      let b5 := pushU32LE b4 align
      let b6 := pushU32LE b5 reloff
      let b7 := pushU32LE b6 nreloc
      let b8 := pushU32LE b7 flags
      let b9 := pushZeros b8 12
      have hs0 : b0.size = 16 := by simp [b0, hSectSz]
      have hs1 : b1.size = 32 := by simp [b1, ByteArray.size_append, hs0, hSegSz]
      have hs2 : b2.size = 40 := by simp [b2, pushU64LE_size, hs1]
      have hs3 : b3.size = 48 := by simp [b3, pushU64LE_size, hs2]
      have hs4 : b4.size = 52 := by simp [b4, pushU32LE_size, hs3]
      have hs5 : b5.size = 56 := by simp [b5, pushU32LE_size, hs4]
      have hs6 : b6.size = 60 := by simp [b6, pushU32LE_size, hs5]
      have hs7 : b7.size = 64 := by simp [b7, pushU32LE_size, hs6]
      have hs8 : b8.size = 68 := by simp [b8, pushU32LE_size, hs7]
      have hs9 : b9.size = 80 := by simp [b9, ba_size_pushZeros, hs8]
      have p8 : BytePrefix b8 b9 := bytePrefix_pushZeros _ 12
      have p7 : BytePrefix b7 b9 := bytePrefix_trans (bytePrefix_pushU32LE _ _) p8
      have p6 : BytePrefix b6 b9 := bytePrefix_trans (bytePrefix_pushU32LE _ _) p7
      have p5 : BytePrefix b5 b9 := bytePrefix_trans (bytePrefix_pushU32LE _ _) p6
      have p4 : BytePrefix b4 b9 := bytePrefix_trans (bytePrefix_pushU32LE _ _) p5
      have p3 : BytePrefix b3 b9 := bytePrefix_trans (bytePrefix_pushU32LE _ _) p4
      have p2 : BytePrefix b2 b9 := bytePrefix_trans (bytePrefix_pushU64LE _ _) p3
      have p1 : BytePrefix b1 b9 := bytePrefix_trans (bytePrefix_pushU64LE _ _) p2
      have p0 : BytePrefix b0 b9 := bytePrefix_trans (bytePrefix_append_left b0 segB) p1
      have hSl1 : readSlice b1 16 16 = .ok segB := by
        have := readSlice_middle_full b0 segB ByteArray.empty
        simp only [ByteArray.append_empty, hs0, hSegSz] at this
        exact this
      refine ⟨hs9,
        fun lbl => readFixedAscii_of_valid b9 0 16 sectName lbl (by omega) hSectLt hSectVal
          (fun k hk => by rw [Nat.zero_add, p0.2 k (by omega)]; simp [b0, hSectPre k hk])
          (fun k h1 h2 => by rw [Nat.zero_add, p0.2 k (by omega)]; simp [b0, hSectPad k h1 h2]),
        ⟨segB, encodeFixedAscii_label_indep segName 16 "section segment name" "segment name" segB hSeg,
         bytePrefix_readSlice p1 hSl1⟩,
        bytePrefix_readU64LE p2 (by rw [← hs1]; exact readU64LE_pushU64LE b1 addr),
        bytePrefix_readU64LE p3 (by rw [← hs2]; exact readU64LE_pushU64LE b2 size),
        bytePrefix_readU32LE p4 (by rw [← hs3]; exact readU32LE_pushU32LE b3 offset),
        bytePrefix_readU32LE p5 (by rw [← hs4]; exact readU32LE_pushU32LE b4 align),
        bytePrefix_readU32LE p6 (by rw [← hs5]; exact readU32LE_pushU32LE b5 reloff),
        bytePrefix_readU32LE p7 (by rw [← hs6]; exact readU32LE_pushU32LE b6 nreloc),
        bytePrefix_readU32LE p8 (by rw [← hs7]; exact readU32LE_pushU32LE b7 flags),
        fun lbl => checkAllZero_of_forall b9 0x44 12 lbl (by omega) (fun i hi =>
          ba_get!_pushZeros_right b8 12 (0x44 + i) (by omega) (by omega))⟩

theorem bufRefSpec_ok (addr : UInt64) (shortName : String) (buf : ByteArray)
    (h : bufRefSpec addr shortName = .ok buf) :
    buf.size = 32 ∧
    1 ≤ shortName.utf8ByteSize ∧ shortName.utf8ByteSize ≤ 7 ∧
    readU32LE buf 0x00 = .ok lcBufRef ∧
    readU32LE buf 0x04 = .ok 32 ∧
    readU64LE buf 0x08 = .ok 0x18 ∧
    readU64LE buf 0x10 = .ok addr ∧
    (∀ lbl, readFixedAscii buf 24 8 lbl = .ok shortName) := by
  unfold bufRefSpec at h
  cases hV : validateAsciiNonNul shortName "buffer ref short_name" with
  | error e => simp [hV, bind, Except.bind] at h
  | ok sb =>
    obtain ⟨rfl, _⟩ := validateAsciiNonNul_spec shortName "buffer ref short_name" sb hV
    simp only [hV, bind, Except.bind] at h
    by_cases hBad : (decide (shortName.toUTF8.size < 1) || decide (shortName.toUTF8.size > 7)) = true
    · simp only [hBad, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h; cases h
    · have hBadF := Bool.eq_false_iff.mpr hBad
      simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at h
      have hLen : 1 ≤ shortName.utf8ByteSize ∧ shortName.utf8ByteSize ≤ 7 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBad
        have hSzEq : shortName.toUTF8.size = shortName.utf8ByteSize := rfl
        omega
      cases hSlot : encodeFixedAscii shortName 8 "buffer ref short_name" with
      | error e => simp [hSlot] at h
      | ok ns =>
        obtain ⟨hNsSz, hNsLt, hNsVal, hNsPre, hNsPad, _⟩ := encodeFixedAscii_spec shortName 8 "buffer ref short_name" "buffer ref short_name" ns hSlot
        simp only [hSlot, pure, Except.pure, Except.ok.injEq] at h
        subst h
        let b0 := pushU32LE ByteArray.empty lcBufRef
        let b1 := pushU32LE b0 32
        let b2 := pushU64LE b1 0x18
        let b3 := pushU64LE b2 addr
        let b4 := b3 ++ ns
        have hs0 : b0.size = 4 := by simp [b0, pushU32LE_size]
        have hs1 : b1.size = 8 := by simp [b1, pushU32LE_size, hs0]
        have hs2 : b2.size = 16 := by simp [b2, pushU64LE_size, hs1]
        have hs3 : b3.size = 24 := by simp [b3, pushU64LE_size, hs2]
        have hs4 : b4.size = 32 := by simp [b4, ByteArray.size_append, hs3, hNsSz]
        have p3 : BytePrefix b3 b4 := bytePrefix_append_left b3 ns
        have p2 : BytePrefix b2 b4 := bytePrefix_trans (bytePrefix_pushU64LE _ _) p3
        have p1 : BytePrefix b1 b4 := bytePrefix_trans (bytePrefix_pushU64LE _ _) p2
        have p0 : BytePrefix b0 b4 := bytePrefix_trans (bytePrefix_pushU32LE _ _) p1
        refine ⟨hs4, hLen.1, hLen.2,
          bytePrefix_readU32LE p0 (by simpa using readU32LE_pushU32LE ByteArray.empty lcBufRef),
          bytePrefix_readU32LE p1 (by rw [← hs0]; exact readU32LE_pushU32LE b0 32),
          bytePrefix_readU64LE p2 (by rw [← hs1]; exact readU64LE_pushU64LE b1 0x18),
          bytePrefix_readU64LE p3 (by rw [← hs2]; exact readU64LE_pushU64LE b2 addr),
          fun lbl => readFixedAscii_of_valid b4 24 8 shortName lbl (by omega) hNsLt hNsVal
            (fun k hk => by rw [ba_get!_append_right b3 ns (24 + k) (by omega) (by omega), hs3, Nat.add_sub_cancel_left]; exact hNsPre k hk)
            (fun k h1 h2 => by rw [ba_get!_append_right b3 ns (24 + k) (by omega) (by omega), hs3, Nat.add_sub_cancel_left]; exact hNsPad k h1 h2)⟩

theorem identCmdSpec_ok (ident : String) (buf : ByteArray)
    (h : identCmdSpec ident = .ok buf) :
    8 < buf.size ∧ buf.size ≤ 4096 ∧ buf.size % 8 = 0 ∧
    readU32LE buf 0x00 = .ok lcIdent ∧
    readU32LE buf 0x04 = .ok buf.size.toUInt32 ∧
    (∀ lbl, readFixedAscii buf 8 (buf.size - 8) lbl = .ok ident) := by
  unfold identCmdSpec at h
  cases hV : validateAsciiNonNul ident "LC_IDENT" with
  | error e => simp [hV, bind, Except.bind] at h
  | ok bs =>
    obtain ⟨rfl, hBsB⟩ := validateAsciiNonNul_spec ident "LC_IDENT" bs hV
    simp only [hV, bind, Except.bind] at h
    let cmdsize := alignUp (8 + ident.toUTF8.size + 1) 8
    by_cases hBad : (decide (alignUp (8 + ident.toUTF8.size + 1) 8 ≤ 8) || decide (alignUp (8 + ident.toUTF8.size + 1) 8 > 4096)) = true
    · simp only [hBad, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at h; cases h
    · have hBadF := Bool.eq_false_iff.mpr hBad
      simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at h
      have hCmdRange : 8 < cmdsize ∧ cmdsize ≤ 4096 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hBad; dsimp only [cmdsize]; omega
      have hCmdAl : 8 + ident.toUTF8.size + 1 ≤ cmdsize := alignUp_ge_local (8 + ident.toUTF8.size + 1) 8
      have hCmdMod : cmdsize % 8 = 0 := alignUp_dvd_local (8 + ident.toUTF8.size + 1) 8 (by omega)
      have h0s : (zeroBytes cmdsize).size = cmdsize := ba_size_zeroBytes cmdsize
      obtain ⟨b1, h1, h1s, h1r, h1o⟩ := putU32LE_ok (zeroBytes cmdsize) 0 lcIdent (by omega)
      obtain ⟨b2, h2, h2s, h2r, h2o⟩ := putU32LE_ok b1 4 cmdsize.toUInt32 (by omega)
      obtain ⟨b3, h3, h3s, h3r, h3o⟩ := putBytes_ok b2 8 ident.toUTF8 (by omega)
      dsimp only [cmdsize] at h1 h2 h3
      simp only [h1, h2, h3, pure, Except.pure, Except.ok.injEq] at h
      subst h
      have hSz : b3.size = cmdsize := by omega
      refine ⟨by omega, by omega, by omega,
        by rw [putBytes_preserves_readU32LE h3 h3s h3o (by omega) (by omega),
               putU32LE_preserves_readU32LE h2 h2s h2o (by omega) (by omega), h1r],
        by rw [putBytes_preserves_readU32LE h3 h3s h3o (by omega) (by omega), h2r, hSz],
        fun lbl => ?_⟩
      exact readFixedAscii_of_valid b3 8 (b3.size - 8) ident lbl (by omega) (by omega) hBsB h3r
        (fun j hj1 hj2 => by
          rw [h3o (8 + j) (Or.inr (by omega)), h2o _ (Or.inr (by omega)), h1o _ (Or.inr (by omega)), ba_get!_zeroBytes])

theorem noteCmdSpec_ok (ver : UInt32) (buf : ByteArray)
    (h : noteCmdSpec ver = .ok buf) :
    buf.size = 48 ∧
    readU32LE buf 0x00 = .ok lcNote ∧
    readU32LE buf 0x04 = .ok 48 ∧
    (∀ lbl, readFixedAscii buf 8 16 lbl = .ok "rt.version") ∧
    readU64LE buf 24 = .ok 40 ∧
    readU64LE buf 32 = .ok 4 ∧
    readU32LE buf 40 = .ok ver ∧
    readU32LE buf 44 = .ok 0 := by
  unfold noteCmdSpec at h
  cases hN : encodeFixedAscii "rt.version" 16 "LC_NOTE name" with
  | error e => simp [hN, bind, Except.bind] at h
  | ok ns =>
    obtain ⟨hNsSz, hNsLt, hNsVal, hNsPre, hNsPad, _⟩ := encodeFixedAscii_spec "rt.version" 16 "LC_NOTE name" "LC_NOTE name" ns hN
    simp only [hN, bind, Except.bind] at h
    have h0s : (zeroBytes 48).size = 48 := ba_size_zeroBytes 48
    obtain ⟨b1, h1, h1s, h1r, h1o⟩ := putU32LE_ok (zeroBytes 48) 0 lcNote (by omega)
    obtain ⟨b2, h2, h2s, h2r, h2o⟩ := putU32LE_ok b1 4 48 (by omega)
    obtain ⟨b3, h3, h3s, h3r, h3o⟩ := putBytes_ok b2 8 ns (by omega)
    obtain ⟨b4, h4, h4s, h4r, h4o⟩ := putU64LE_ok b3 24 40 (by omega)
    obtain ⟨b5, h5, h5s, h5r, h5o⟩ := putU64LE_ok b4 32 4 (by omega)
    obtain ⟨b6, h6, h6s, h6r, h6o⟩ := putU32LE_ok b5 40 ver (by omega)
    obtain ⟨b7, h7, h7s, h7r, h7o⟩ := putU32LE_ok b6 44 0 (by omega)
    simp only [h1, h2, h3, h4, h5, h6, h7, pure, Except.pure, Except.ok.injEq] at h
    subst h
    refine ⟨by omega,
      by rw [putU32LE_preserves_readU32LE h7 h7s h7o (by omega) (by omega),
             putU32LE_preserves_readU32LE h6 h6s h6o (by omega) (by omega),
             putU64LE_preserves_readU32LE h5 h5s h5o (by omega) (by omega),
             putU64LE_preserves_readU32LE h4 h4s h4o (by omega) (by omega),
             putBytes_preserves_readU32LE h3 h3s h3o (by omega) (by omega),
             putU32LE_preserves_readU32LE h2 h2s h2o (by omega) (by omega), h1r],
      by rw [putU32LE_preserves_readU32LE h7 h7s h7o (by omega) (by omega),
             putU32LE_preserves_readU32LE h6 h6s h6o (by omega) (by omega),
             putU64LE_preserves_readU32LE h5 h5s h5o (by omega) (by omega),
             putU64LE_preserves_readU32LE h4 h4s h4o (by omega) (by omega),
             putBytes_preserves_readU32LE h3 h3s h3o (by omega) (by omega), h2r],
      fun lbl => readFixedAscii_of_valid b7 8 16 "rt.version" lbl (by omega) hNsLt hNsVal
        (fun k hk => by
          rw [h7o (8 + k) (by omega), h6o (8 + k) (by omega), h5o (8 + k) (by omega),
              h4o (8 + k) (by omega), h3r k (by omega), hNsPre k hk])
        (fun k h1 h2 => by
          rw [h7o (8 + k) (by omega), h6o (8 + k) (by omega), h5o (8 + k) (by omega),
              h4o (8 + k) (by omega), h3r k (by omega), hNsPad k h1 h2]),
      by rw [putU32LE_preserves_readU64LE h7 h7s h7o (by omega) (by omega),
             putU32LE_preserves_readU64LE h6 h6s h6o (by omega) (by omega),
             putU64LE_preserves_readU64LE h5 h5s h5o (by omega) (by omega), h4r],
      by rw [putU32LE_preserves_readU64LE h7 h7s h7o (by omega) (by omega),
             putU32LE_preserves_readU64LE h6 h6s h6o (by omega) (by omega), h5r],
      by rw [putU32LE_preserves_readU32LE h7 h7s h7o (by omega) (by omega), h6r],
      h7r⟩


end Vane.Proofs.C5HwxRoundTrip
