import Vane.Proofs.C5HwxGenericCopy

/-!
# Sub-Milestone C5b — Single-iteration lemmas for the `validateHwx` load-command loop

Each lemma evaluates one iteration of `cmdBodyG` (the generic copy of the main load-command loop body of
`Vane.Hwx.validateHwx`, see `C5HwxGenericCopy`) for one kind of load command emitted by `emitHwx`.
-/

namespace Vane.Proofs.C5HwxRoundTrip

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx

/-- Named mirror of the 25-component loop state `CmdStateG`. -/
structure CS (BR TD SS : Type) where
  cursor : Nat
  segCount : Nat
  nonGuardCount : Nat
  totalNonGuardVm : Nat
  allSections : Array SectionInfo
  vmRanges : Array ByteRange
  sectVmRanges : Array ByteRange
  fileRanges : Array ByteRange
  pageZeroCount : Nat
  dataCount : Nat
  textCount : Nat
  kernCount : Nat
  textSegFlags : UInt32
  textSection? : Option SectionInfo
  constSection? : Option SectionInfo
  kernSection? : Option SectionInfo
  scratchSection? : Option SectionInfo
  scratchVmSize? : Option UInt64
  surfaceSegs : Array SS
  symtab? : Option (UInt32 × UInt32 × UInt32 × UInt32)
  bufRefs : Array BR
  tensorDescs : Array TD
  progDescLoc? : Option (Nat × Nat)
  ident? : Option String
  noteVer? : Option UInt32

/-- The tuple encoding used by the do-notation elaborator. -/
def CS.tup {BR TD SS : Type} (s : CS BR TD SS) : CmdStateG BR TD SS :=
  (s.cursor, s.segCount, s.nonGuardCount, s.totalNonGuardVm, s.allSections, s.vmRanges, s.sectVmRanges,
   s.fileRanges, s.pageZeroCount, s.dataCount, s.textCount, s.kernCount, s.textSegFlags, s.textSection?,
   s.constSection?, s.kernSection?, s.scratchSection?, s.scratchVmSize?, s.surfaceSegs, s.symtab?, s.bufRefs,
   s.tensorDescs, s.progDescLoc?, s.ident?, s.noteVer?)

/-- All segment-header reads at `off`. -/
def SegReads (bs : ByteArray) (off : Nat) (segName : String) (vmaddr vmsize fileoff filesize : UInt64)
    (prot nsects flags : UInt32) : Prop :=
  readU32LE bs off = .ok lcSegment64 ∧
  readU32LE bs (off + 4) = .ok (72 + nsects.toNat * 80).toUInt32 ∧
  (∀ lbl, readFixedAscii bs (off + 8) 16 lbl = .ok segName) ∧
  readU64LE bs (off + 0x18) = .ok vmaddr ∧
  readU64LE bs (off + 0x20) = .ok vmsize ∧
  readU64LE bs (off + 0x28) = .ok fileoff ∧
  readU64LE bs (off + 0x30) = .ok filesize ∧
  readU32LE bs (off + 0x38) = .ok prot ∧
  readU32LE bs (off + 0x3c) = .ok prot ∧
  readU32LE bs (off + 0x40) = .ok nsects ∧
  readU32LE bs (off + 0x44) = .ok flags

theorem segReads_of_chunk {bs cSeg : ByteArray} {off : Nat}
    {segName : String} {vmaddr vmsize fileoff filesize : UInt64} {prot nsects flags : UInt32}
    (hC : ChunkAt bs off cSeg)
    (hSpec : segHeaderSpec segName vmaddr vmsize fileoff filesize prot nsects flags = .ok cSeg) :
    SegReads bs off segName vmaddr vmsize fileoff filesize prot nsects flags :=
  chunkAt_segHeader_reads hC hSpec

/-- One iteration of the per-segment section loop. -/
theorem sectBody_step
    (bs cSeg cSec : ByteArray) (cursor si ord : Nat)
    (segName sectName : String) (vmaddr vmsize addr size : UInt64)
    (offset align reloff nreloc sFlags : UInt32)
    (allSections : Array SectionInfo) (sectVmRanges : Array ByteRange) (segSects : Array SectionInfo)
    (hCSeg : ChunkAt bs cursor cSeg) (hCSec : ChunkAt bs (cursor + 72 + si * 80) cSec)
    (hSegSpec : ∃ fo fs pr ns fl, segHeaderSpec segName vmaddr vmsize fo fs pr ns fl = .ok cSeg)
    (hSecSpec : sectHeaderSpec sectName segName addr size offset align reloff nreloc sFlags = .ok cSec)
    (hAlignLe : align ≤ 31)
    (hAddrAl : addr.toNat % (1 <<< align.toNat) = 0)
    (hSizeNe : size ≠ 0)
    (hSegSum : vmaddr.toNat + vmsize.toNat ≤ maxU64Nat)
    (hInSeg : vmaddr.toNat ≤ addr.toNat ∧ addr.toNat + size.toNat ≤ vmaddr.toNat + vmsize.toNat)
    (hOrdEq : allSections.size + 1 = ord) (hOrdLe : ord ≤ 8) :
    ∃ lbl, sectBodyG bs cursor segName vmaddr vmsize si (allSections, sectVmRanges, segSects) =
      .ok (.yield (allSections.push (SectionInfo.mk ord sectName segName addr size offset align reloff nreloc sFlags),
        sectVmRanges.push { label := lbl, start := addr.toNat, size := size.toNat },
        segSects.push (SectionInfo.mk ord sectName segName addr size offset align reloff nreloc sFlags))) := by
  subst hOrdEq
  rcases hSegSpec with ⟨fo, fs, pr, ns, fl, hSeg⟩
  obtain ⟨hSegSz, _, _, _, ⟨nb1, hNb1Enc, hNb1Rd⟩, _, _, _, _, _, _, _, _⟩ := segHeaderSpec_ok _ _ _ _ _ _ _ _ _ hSeg
  obtain ⟨hSecSz, hSecNm, ⟨nb2, hNb2Enc, hNb2Rd⟩, hRdAddr, hRdSz, hRdOff, hRdAl, hRdRel, hRdNrel, hRdFl, hZero⟩ :=
    sectHeaderSpec_ok _ _ _ _ _ _ _ _ _ _ hSecSpec
  rw [hNb1Enc, Except.ok.injEq] at hNb2Enc; subst hNb2Enc
  have hNmBs : ∀ lbl, readFixedAscii bs (cursor + 72 + si * 80) 16 lbl = .ok sectName := by
    intro lbl
    have h1 := chunkAt_readFixedAscii hCSec (p := 0) (width := 16) (lbl := lbl) (by omega) (hSecNm _)
    simpa using h1
  have hParBs : readSlice bs (cursor + 8) 16 = .ok nb1 := by
    rw [chunkAt_readSlice hCSeg (p := 8) (len := 16) (by omega)]; exact hNb1Rd
  have hSecSegBs : readSlice bs (cursor + 72 + si * 80 + 16) 16 = .ok nb1 := by
    rw [chunkAt_readSlice hCSec (p := 16) (len := 16) (by omega)]; exact hNb2Rd
  have hAddrBs : readU64LE bs (cursor + 72 + si * 80 + 0x20) = .ok addr := by
    rw [chunkAt_readU64LE hCSec (by omega)]; exact hRdAddr
  have hSzBs : readU64LE bs (cursor + 72 + si * 80 + 0x28) = .ok size := by
    rw [chunkAt_readU64LE hCSec (by omega)]; exact hRdSz
  have hOffBs : readU32LE bs (cursor + 72 + si * 80 + 0x30) = .ok offset := by
    rw [chunkAt_readU32LE hCSec (by omega)]; exact hRdOff
  have hAlBs : readU32LE bs (cursor + 72 + si * 80 + 0x34) = .ok align := by
    rw [chunkAt_readU32LE hCSec (by omega)]; exact hRdAl
  have hRelBs : readU32LE bs (cursor + 72 + si * 80 + 0x38) = .ok reloff := by
    rw [chunkAt_readU32LE hCSec (by omega)]; exact hRdRel
  have hNrelBs : readU32LE bs (cursor + 72 + si * 80 + 0x3c) = .ok nreloc := by
    rw [chunkAt_readU32LE hCSec (by omega)]; exact hRdNrel
  have hFlBs : readU32LE bs (cursor + 72 + si * 80 + 0x40) = .ok sFlags := by
    rw [chunkAt_readU32LE hCSec (by omega)]; exact hRdFl
  have hZeroBs : ∀ lbl, checkAllZero bs (cursor + 72 + si * 80 + 0x44) 12 lbl = .ok () :=
    fun lbl => chunkAt_checkAllZero hCSec (by omega) (hZero lbl)
  have hAddSect : ∀ lbl, addU64 addr size lbl = .ok (addr + size) :=
    fun lbl => addU64_ok_of_le addr size lbl (by omega)
  have hSectEndNat : (addr + size).toNat = addr.toNat + size.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt]; unfold maxU64Nat at *; omega
  have hAddSeg : ∀ lbl, addU64 vmaddr vmsize lbl = .ok (vmaddr + vmsize) :=
    fun lbl => addU64_ok_of_le vmaddr vmsize lbl hSegSum
  have hSegEndNat : (vmaddr + vmsize).toNat = vmaddr.toNat + vmsize.toNat := by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt]; unfold maxU64Nat at *; omega
  have hInSegF : (decide (addr < vmaddr) || decide (addr + size > vmaddr + vmsize)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    constructor
    · intro hLt; exact absurd hLt (Nat.not_lt.mpr hInSeg.1)
    · intro hGt; have : (addr + size).toNat > (vmaddr + vmsize).toNat := hGt; omega
  have hSz0F : (size == 0) = false := by rw [beq_eq_false_iff_ne]; exact hSizeNe
  have hAlGtF : ¬ (align > 31) := Nat.not_lt.mpr hAlignLe
  have hModF : (addr.toNat % (1 <<< align.toNat) != 0) = false := by rw [bne_eq_false_iff_eq]; exact hAddrAl
  have hOrdGtF : ¬ (allSections.size + 1 > 8) := by omega
  apply Exists.intro
  simp only [sectBodyG, hNmBs, hParBs, hSecSegBs, checkBytesEqual_self, hAddrBs, hSzBs, hOffBs, hAlBs,
    hRelBs, hNrelBs, hFlBs, hZeroBs, hAlGtF, hModF, hSz0F, hAddSect, hAddSeg, hInSegF, hOrdGtF,
    Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
  rfl

theorem forIn_range_zero {σ : Type} (f : Nat → σ → Except String (ForInStep σ)) (init : σ) :
    forIn (m := Except String) [:0] init f = .ok init := by
  simp [Std.Legacy.Range.forIn_eq_forIn_range']; rfl

theorem forIn_range_one {σ : Type} (f : Nat → σ → Except String (ForInStep σ)) (init a : σ)
    (h : f 0 init = .ok (.yield a)) :
    forIn (m := Except String) [:1] init f = .ok a := by
  simp [Std.Legacy.Range.forIn_eq_forIn_range', h]; rfl

theorem forIn_range_two {σ : Type} (f : Nat → σ → Except String (ForInStep σ)) (init a b : σ)
    (h0 : f 0 init = .ok (.yield a)) (h1 : f 1 a = .ok (.yield b)) :
    forIn (m := Except String) [:2] init f = .ok b := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', show [:2].size = 2 from rfl]
  simp only [List.range', List.forIn_cons, List.forIn_nil, h0, h1, bind, Except.bind, pure, Except.pure]

/-- The `__TEXT` section-check loop over `#[sText, sConst]` (generic-copy form). -/
theorem textSecLoop_ok (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)
    (fileRanges : Array ByteRange) (sText sConst : SectionInfo)
    (hText : sText.sectName = "__text" ∧ sText.addr = L.textVmAddr ∧
      sText.size = L.encText.bytes.size.toUInt64 ∧ sText.offset = L.textFileOff.toUInt32 ∧
      sText.align = 4 ∧ sText.reloff = L.reloff.toUInt32 ∧
      sText.nreloc = prog.relocations.size.toUInt32 ∧
      sText.flags = (if prog.relocations.isEmpty then 0x28 else 0x128))
    (hConst : sConst.sectName = "__const" ∧ sConst.addr = L.constVmAddr ∧
      sConst.size = prog.constants.size.toUInt64 ∧
      sConst.offset = (L.textFileOff + L.constRelOff).toUInt32 ∧
      sConst.align = 6 ∧ sConst.reloff = 0 ∧ sConst.nreloc = 0 ∧ sConst.flags = 0x26) :
    forIn (m := Except String) ((#[].push sText).push sConst)
      (fileRanges, (none : Option SectionInfo), (none : Option SectionInfo))
      (textSecBodyG bs L.textFileOff.toUInt64 L.textFileSize.toUInt64 L.textVmAddr) =
      .ok ((if prog.relocations.isEmpty then fileRanges
            else fileRanges.push { label := "relocations", start := L.reloff, size := prog.relocations.size * 8 }),
           some sText, some sConst) := by
  have hB := hwxLayout_basic_bounds prog bs L
  have hTVm := L.hTextVm
  have hTFOU32 : L.textFileOff.toUInt32.toNat = L.textFileOff :=
    u32_toNat_of_le _ (by unfold maxFileSize maxU32Nat at *; omega)
  have hTFOU64 : L.textFileOff.toUInt64.toNat = L.textFileOff :=
    u64_toNat_of_le _ (by unfold maxFileSize maxU64Nat at *; omega)
  have hTFSU64 : L.textFileSize.toUInt64.toNat = L.textFileSize :=
    u64_toNat_of_le _ (by unfold maxFileSize maxU64Nat at *; omega)
  have hEncU64 : L.encText.bytes.size.toUInt64.toNat = L.encText.bytes.size :=
    u64_toNat_of_le _ (by unfold maxTextSize maxU64Nat at *; omega)
  have hConstU64 : prog.constants.size.toUInt64.toNat = prog.constants.size :=
    u64_toNat_of_le _ (by unfold maxFileSize maxU64Nat at *; omega)
  have hConstOffU32 : (L.textFileOff + L.constRelOff).toUInt32.toNat = L.textFileOff + L.constRelOff :=
    u32_toNat_of_le _ (by unfold maxFileSize maxU32Nat at *; omega)
  have hRelOffLe : L.reloff ≤ bs.size := by
    have hRS := L.hOffsets.2.2.2.2.2.1; dsimp only at hRS
    cases hR : prog.relocations.isEmpty <;> simp [hR] at hRS <;> omega
  have hRelOffU32 : L.reloff.toUInt32.toNat = L.reloff :=
    u32_toNat_of_le _ (by unfold maxFileSize maxU32Nat at *; omega)
  have hRelCntLe : prog.relocations.size ≤ maxTextSize / 4 := by
    cases hR : prog.relocations.isEmpty with
    | true =>
      have : prog.relocations.size = 0 := by simpa [Array.isEmpty] using hR
      omega
    | false =>
      have hV := L.hRelocsValid (by simp [hR])
      rcases hV with ⟨_, _, _, _, hCnt, _, _⟩
      omega
  have hRelCntU32 : prog.relocations.size.toUInt32.toNat = prog.relocations.size :=
    u32_toNat_of_le _ (by unfold maxTextSize maxU32Nat at *; omega)
  have hTAl : L.textFileOff % (1 <<< (4 : UInt32).toNat) = 0 := by
    have h1 : (1 <<< (4 : UInt32).toNat) = 16 := rfl
    rw [h1]; have := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold pageSize at this; omega
  have hCAl : (L.textFileOff + L.constRelOff) % (1 <<< (6 : UInt32).toNat) = 0 := by
    have h1 : (1 <<< (6 : UInt32).toNat) = 64 := rfl
    rw [h1]
    have h2 : L.constRelOff % 64 = 0 := by rw [hTVm.2.1]; exact alignUp_dvd_local _ 64 (by omega)
    have h3 := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; unfold pageSize at h3; omega
  have hTNotLt : ¬ (L.textFileOff.toUInt32.toUInt64 < L.textFileOff.toUInt64) := by
    intro hLt; have : L.textFileOff.toUInt32.toUInt64.toNat < L.textFileOff.toUInt64.toNat := hLt
    rw [UInt32.toNat_toUInt64, hTFOU32, hTFOU64] at this; omega
  have hCNotLt : ¬ ((L.textFileOff + L.constRelOff).toUInt32.toUInt64 < L.textFileOff.toUInt64) := by
    intro hLt; have : (L.textFileOff + L.constRelOff).toUInt32.toUInt64.toNat < L.textFileOff.toUInt64.toNat := hLt
    rw [UInt32.toNat_toUInt64, hConstOffU32, hTFOU64] at this; omega
  have hRelGtIff : (prog.relocations.size.toUInt32 > 0) ↔ prog.relocations.isEmpty = false := by
    constructor
    · intro hGt
      have : prog.relocations.size.toUInt32.toNat > 0 := hGt
      rw [hRelCntU32] at this
      unfold Array.isEmpty; rw [decide_eq_false_iff_not]; omega
    · intro hF
      have hPos : 0 < prog.relocations.size := by
        unfold Array.isEmpty at hF; rw [decide_eq_false_iff_not] at hF; omega
      show (0 : UInt32).toNat < prog.relocations.size.toUInt32.toNat
      rw [hRelCntU32]; exact hPos
  have hFlagEq : (if prog.relocations.isEmpty = true then (0x28 : UInt32) else 0x128) =
      (if prog.relocations.size.toUInt32 > 0 then (0x128 : UInt32) else 0x28) := by
    cases hR : prog.relocations.isEmpty with
    | true =>
      have hN : ¬ (prog.relocations.size.toUInt32 > 0) := fun h => by have := hRelGtIff.mp h; simp [hR] at this
      simp [hN]
    | false =>
      have hY : prog.relocations.size.toUInt32 > 0 := hRelGtIff.mpr hR
      simp [hY]
  have hFrEq : (if prog.relocations.size.toUInt32 > 0 then
        fileRanges.push { label := "relocations", start := L.reloff, size := prog.relocations.size * 8 }
      else fileRanges) =
      (if prog.relocations.isEmpty = true then fileRanges
       else fileRanges.push { label := "relocations", start := L.reloff, size := prog.relocations.size * 8 }) := by
    cases hR : prog.relocations.isEmpty with
    | true =>
      have hN : ¬ (prog.relocations.size.toUInt32 > 0) := fun h => by have := hRelGtIff.mp h; simp [hR] at this
      simp [hN]
    | false =>
      have hY : prog.relocations.size.toUInt32 > 0 := hRelGtIff.mpr hR
      simp [hY]
  have hStep1 : textSecBodyG bs L.textFileOff.toUInt64 L.textFileSize.toUInt64 L.textVmAddr sText
      (fileRanges, none, none) =
      .ok (.yield ((if prog.relocations.isEmpty then fileRanges
                    else fileRanges.push { label := "relocations", start := L.reloff, size := prog.relocations.size * 8 }),
                   some sText, none)) := by
    simp only [textSecBodyG, hText.1, hText.2.1, hText.2.2.1, hText.2.2.2.1, hText.2.2.2.2.1, hText.2.2.2.2.2.1,
      hText.2.2.2.2.2.2.1, hText.2.2.2.2.2.2.2, hTFOU32, hTFOU64, hTFSU64, hEncU64, hRelOffU32, hRelCntU32,
      hTAl, hTNotLt, hFlagEq, 
      show ¬ (L.textFileOff + L.encText.bytes.size > L.textFileOff + L.textFileSize) by omega,
      show ¬ (prog.relocations.size > maxTextSize / 4) by omega,
      show ¬ (L.reloff > bs.size) by omega,
      Nat.sub_self, bne_self_eq_false, beq_self_eq_true, Option.isSome_none,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
    rw [← hFrEq]; split <;> rfl
  have hStep2 : ∀ (fr1 : Array ByteRange),
      textSecBodyG bs L.textFileOff.toUInt64 L.textFileSize.toUInt64 L.textVmAddr sConst
        (fr1, some sText, none) = .ok (.yield (fr1, some sText, some sConst)) := by
    intro fr1
    have hDiff : (L.textFileOff + L.constRelOff) - L.textFileOff = L.constVmAddr.toNat - L.textVmAddr.toNat := by
      have := hTVm.2.2.2.2.2.1; omega
    have hEndLe : ¬ (L.textFileOff + L.constRelOff + prog.constants.size > L.textFileOff + L.textFileSize) := by
      have := hTVm.2.2.1; omega
    simp only [textSecBodyG, hConst.1, hConst.2.1, hConst.2.2.1, hConst.2.2.2.1, hConst.2.2.2.2.1, hConst.2.2.2.2.2.1,
      hConst.2.2.2.2.2.2.1, hConst.2.2.2.2.2.2.2, hConstOffU32, hTFOU64, hTFSU64, hConstU64,
      hCAl, hCNotLt, hDiff, hEndLe,
      show ("__const" == "__text") = false from rfl,
      bne_self_eq_false, beq_self_eq_true, Option.isSome_none,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
  rw [← Array.forIn_toList]
  simp only [Array.toList_push, List.nil_append, List.cons_append, List.forIn_cons, List.forIn_nil,
    hStep1, hStep2, bind, Except.bind, pure, Except.pure]

section Steps
variable {BR TD SS : Type} (mkBR : UInt64 → String → BR)
  (mkTD : Nat → Nat → SurfaceDirection → UInt32 → UInt32 → UInt32 → UInt32 → UInt64 → UInt64 → UInt64 →
    String → String → TD)
  (mkSS : UInt32 → UInt64 → SectionInfo → SS)
  (bs : ByteArray) (cmdEnd : Nat) (prof : TargetProfile) (ci : Nat)

theorem cmdBody_pageZero (s : CS BR TD SS)
    (hR : SegReads bs s.cursor "__PAGEZERO" 0 pageSize.toUInt64 0 0 0 0 4)
    (hEnd : s.cursor + 72 ≤ cmdEnd) (hSeg : s.segCount < 8) (hPZ : s.pageZeroCount = 0) :
    ∃ lbl, cmdBodyG mkBR mkTD mkSS bs cmdEnd prof ci s.tup = .ok (.yield
      { s with cursor := s.cursor + 72, segCount := s.segCount + 1,
               vmRanges := s.vmRanges.push { label := lbl, start := 0, size := pageSize },
               pageZeroCount := 1 }.tup) := by
  obtain ⟨r0, r4, rN, r18, r20, r28, r30, r38, r3c, r40, r44⟩ := hR
  have h8 : ¬ (s.cursor + 8 > cmdEnd) := by omega
  have h72 : ¬ (s.cursor + 72 > cmdEnd) := by omega
  have hsg : ¬ (s.segCount + 1 > 8) := by omega
  apply Exists.intro
  simp [cmdBodyG, CS.tup, r0, r4, rN, r18, r20, r28, r30, r38, r3c, r40, r44, hPZ, h8, h72, hsg,
    bind, Except.bind, pure, Except.pure, addU64, maxU64Nat, pageSize]
  rfl

theorem cmdBody_data (s : CS BR TD SS) (cSeg cSec : ByteArray) (scAddr scVm scSize : UInt64)
    (hCSeg : ChunkAt bs s.cursor cSeg) (hCSec : ChunkAt bs (s.cursor + 72) cSec)
    (hSeg : segHeaderSpec "__DATA" scAddr scVm 0 0 3 1 4 = .ok cSeg)
    (hSec : sectHeaderSpec "__bss" "__DATA" scAddr scSize 0 14 0 0 0x25 = .ok cSec)
    (hEnd : s.cursor + 152 ≤ cmdEnd) (hSegC : s.segCount < 8) (hNg : s.nonGuardCount < 7)
    (hDc : s.dataCount = 0) (hOrd : s.allSections.size + 1 ≤ 8)
    (hAddrPg : scAddr.toNat % pageSize = 0) (hVmPg : scVm.toNat % pageSize = 0)
    (hVmMax : scVm.toNat ≤ maxSegmentVmSize) (hVmNe : scVm ≠ 0) (hSum : scAddr.toNat + scVm.toNat ≤ maxU64Nat)
    (hSzNe : scSize ≠ 0) (hSzLe : scSize.toNat ≤ scVm.toNat) :
    let sec : SectionInfo := SectionInfo.mk (s.allSections.size + 1) "__bss" "__DATA" scAddr scSize 0 14 0 0 0x25
    ∃ lbl1 lbl2, cmdBodyG mkBR mkTD mkSS bs cmdEnd prof ci s.tup = .ok (.yield
      { s with cursor := s.cursor + 152, segCount := s.segCount + 1, nonGuardCount := s.nonGuardCount + 1,
               totalNonGuardVm := s.totalNonGuardVm + alignUp scVm.toNat pageSize,
               allSections := s.allSections.push sec,
               vmRanges := s.vmRanges.push { label := lbl1, start := scAddr.toNat, size := scVm.toNat },
               sectVmRanges := s.sectVmRanges.push { label := lbl2, start := scAddr.toNat, size := scSize.toNat },
               dataCount := 1, scratchSection? := some sec, scratchVmSize? := some scVm }.tup) := by
  intro sec
  obtain ⟨r0, r4, rN, r18, r20, r28, r30, r38, r3c, r40, r44⟩ := segReads_of_chunk hCSeg hSeg
  have hAl14 : scAddr.toNat % (1 <<< (14 : UInt32).toNat) = 0 := by
    have : (1 <<< (14 : UInt32).toNat) = pageSize := rfl
    rw [this]; exact hAddrPg
  obtain ⟨lbl2, hStep⟩ := sectBody_step bs cSeg cSec s.cursor 0 (s.allSections.size + 1) "__DATA" "__bss"
    scAddr scVm scAddr scSize
    0 14 0 0 0x25 s.allSections s.sectVmRanges #[] hCSeg (by simpa using hCSec) ⟨_, _, _, _, _, hSeg⟩ hSec
    (by decide) hAl14 hSzNe hSum ⟨Nat.le_refl _, by omega⟩ rfl hOrd
  have hLoop := forIn_range_one _ _ _ hStep
  have h8 : ¬ (s.cursor + 8 > cmdEnd) := by omega
  have h152 : ¬ (s.cursor + 152 > cmdEnd) := by omega
  have hsg : ¬ (s.segCount + 1 > 8) := by omega
  have hng : ¬ (s.nonGuardCount + 1 > 7) := by omega
  have hVmMax' : ¬ (scVm.toNat > maxSegmentVmSize) := by omega
  apply Exists.intro; refine ⟨lbl2, ?_⟩
  simp [cmdBodyG, CS.tup, r0, r4, rN, r18, r20, r28, r30, r38, r3c, r40, r44, hDc, h8, h152, hsg, hng,
    bind, Except.bind, pure, Except.pure, addU64_ok_of_le _ _ _ hSum, hLoop, hAddrPg, hVmPg, hVmMax', hVmNe, sec]
  rfl

theorem cmdBody_text (s : CS BR TD SS) (va vs fo fs : UInt64) (flags : UInt32) (sT sC : SectionInfo)
    (A : Array SectionInfo) (S0 : Array SectionInfo) (B : Array ByteRange) (g : Array ByteRange → Array ByteRange)
    (hR : SegReads bs s.cursor "__TEXT" va vs fo fs 5 2 flags)
    (hEnd : s.cursor + 232 ≤ cmdEnd) (hSegC : s.segCount < 8)
    (hNg : s.nonGuardCount < 7) (hTc : s.textCount = 0) (hTs : s.textSection? = none)
    (hCs : s.constSection? = none)
    (hVsNe : vs ≠ 0) (hSum : va.toNat + vs.toNat ≤ maxU64Nat) (hVaPg : va.toNat % pageSize = 0)
    (hVsMax : vs.toNat ≤ maxSegmentVmSize) (hFoPg : fo.toNat % pageSize = 0) (hFsPos : 0 < fs) (hFsLe : fs ≤ vs)
    (hFoSum : fo.toNat + fs.toNat ≤ maxU64Nat)
    (hFl : flags = 0 ∨ flags = 4) (hFlD : flags = 4 → s.dataCount ≠ 0)
    (hLoop : forIn (m := Except String) [:2] (s.allSections, s.sectVmRanges, (#[] : Array SectionInfo))
      (sectBodyG bs s.cursor "__TEXT" va vs) = .ok (A, B, S0))
    (hTxt : ∀ fr, forIn (m := Except String) S0 (fr, (none : Option SectionInfo), (none : Option SectionInfo))
      (textSecBodyG bs fo fs va) = .ok (g fr, some sT, some sC)) :
    ∃ lbl1 lbl4, cmdBodyG mkBR mkTD mkSS bs cmdEnd prof ci s.tup = .ok (.yield
      { s with cursor := s.cursor + 232, segCount := s.segCount + 1, nonGuardCount := s.nonGuardCount + 1,
               totalNonGuardVm := s.totalNonGuardVm + alignUp vs.toNat pageSize,
               allSections := A,
               vmRanges := s.vmRanges.push { label := lbl1, start := va.toNat, size := vs.toNat },
               sectVmRanges := B,
               fileRanges := g (s.fileRanges.push { label := lbl4, start := fo.toNat, size := fs.toNat }),
               textCount := 1, textSegFlags := flags,
               textSection? := some sT, constSection? := some sC }.tup) := by
  obtain ⟨r0, r4, rN, r18, r20, r28, r30, r38, r3c, r40, r44⟩ := hR
  have h8 : ¬ (s.cursor + 8 > cmdEnd) := by omega
  have h232 : ¬ (s.cursor + 232 > cmdEnd) := by omega
  have hsg : ¬ (s.segCount + 1 > 8) := by omega
  have hng : ¬ (s.nonGuardCount + 1 > 7) := by omega
  have hVsMax' : ¬ (vs.toNat > maxSegmentVmSize) := by omega
  have hFsLe' : ¬ (fs > vs) := fun h => absurd hFsLe (UInt64.not_le.mpr h)
  have hFsNe : fs ≠ 0 := fun h => by subst h; exact absurd hFsPos (by decide)
  rcases hFl with hF | hF <;> subst hF
  · apply Exists.intro; apply Exists.intro
    simp [cmdBodyG, CS.tup, r0, r4, rN, r18, r20, r28, r30, r38, r3c, r40, r44, hTc, hTs, hCs, h8, h232, hsg, hng,
      bind, Except.bind, pure, Except.pure, addU64_ok_of_le _ _ _ hSum, addU64_ok_of_le _ _ _ hFoSum, hLoop, hTxt,
      hVaPg, hVsMax', hFoPg, hFsNe, hFsLe', hVsNe, hFsPos]
    exact ⟨rfl, rfl⟩
  · apply Exists.intro; apply Exists.intro
    simp [cmdBodyG, CS.tup, r0, r4, rN, r18, r20, r28, r30, r38, r3c, r40, r44, hTc, hTs, hCs, h8, h232, hsg, hng,
      bind, Except.bind, pure, Except.pure, addU64_ok_of_le _ _ _ hSum, addU64_ok_of_le _ _ _ hFoSum, hLoop, hTxt,
      hVaPg, hVsMax', hFoPg, hFsNe, hFsLe', hVsNe, hFsPos, hFlD rfl]
    exact ⟨rfl, rfl⟩

theorem cmdBody_kern (s : CS BR TD SS) (ka kvs kfo kfs : UInt64) (sK : SectionInfo)
    (A : Array SectionInfo) (S0 : Array SectionInfo) (B : Array ByteRange)
    (hR : SegReads bs s.cursor "__KERN_0" ka kvs kfo kfs 1 1 4)
    (hEnd : s.cursor + 152 ≤ cmdEnd) (hSegC : s.segCount < 8)
    (hNg : s.nonGuardCount < 7) (hKc : s.kernCount = 0)
    (hVsNe : kvs ≠ 0) (hSum : ka.toNat + kvs.toNat ≤ maxU64Nat) (hVaPg : ka.toNat % pageSize = 0)
    (hVsMax : kvs.toNat ≤ maxSegmentVmSize) (hFoPg : kfo.toNat % pageSize = 0) (hFsPos : 0 < kfs) (hFsLe : kfs ≤ kvs)
    (hFoSum : kfo.toNat + kfs.toNat ≤ maxU64Nat)
    (hLoop : forIn (m := Except String) [:1] (s.allSections, s.sectVmRanges, (#[] : Array SectionInfo))
      (sectBodyG bs s.cursor "__KERN_0" ka kvs) = .ok (A, B, S0))
    (hS0 : S0[0]! = sK)
    (hKn : sK.sectName = "__kern_0") (hKf : sK.flags = 0x26) (hKa : sK.addr.toNat % 64 = 0)
    (hKs : sK.size.toNat ≤ maxSegmentVmSize) (hKr : sK.reloff = 0) (hKnr : sK.nreloc = 0)
    (hKo1 : sK.offset.toNat % (1 <<< sK.align.toNat) = 0) (hKo2 : kfo ≤ sK.offset.toUInt64)
    (hKo3 : sK.offset.toNat - kfo.toNat = sK.addr.toNat - ka.toNat)
    (hKo4 : sK.offset.toNat + sK.size.toNat ≤ kfo.toNat + kfs.toNat) :
    ∃ lbl1 lbl4, cmdBodyG mkBR mkTD mkSS bs cmdEnd prof ci s.tup = .ok (.yield
      { s with cursor := s.cursor + 152, segCount := s.segCount + 1, nonGuardCount := s.nonGuardCount + 1,
               totalNonGuardVm := s.totalNonGuardVm + alignUp kvs.toNat pageSize,
               allSections := A,
               vmRanges := s.vmRanges.push { label := lbl1, start := ka.toNat, size := kvs.toNat },
               sectVmRanges := B,
               fileRanges := s.fileRanges.push { label := lbl4, start := kfo.toNat, size := kfs.toNat },
               kernCount := 1, kernSection? := some sK }.tup) := by
  obtain ⟨r0, r4, rN, r18, r20, r28, r30, r38, r3c, r40, r44⟩ := hR
  have h8 : ¬ (s.cursor + 8 > cmdEnd) := by omega
  have h152 : ¬ (s.cursor + 152 > cmdEnd) := by omega
  have hsg : ¬ (s.segCount + 1 > 8) := by omega
  have hng : ¬ (s.nonGuardCount + 1 > 7) := by omega
  have hVsMax' : ¬ (kvs.toNat > maxSegmentVmSize) := by omega
  have hFsLe' : ¬ (kfs > kvs) := fun h => absurd hFsLe (UInt64.not_le.mpr h)
  have hFsNe : kfs ≠ 0 := fun h => by subst h; exact absurd hFsPos (by decide)
  have hKs' : ¬ (sK.size.toNat > maxSegmentVmSize) := by omega
  have hKo2' : ¬ (sK.offset.toUInt64 < kfo) := fun h => absurd hKo2 (UInt64.not_le.mpr h)
  have hKo4' : ¬ (sK.offset.toNat + sK.size.toNat > kfo.toNat + kfs.toNat) := by omega
  apply Exists.intro; apply Exists.intro
  simp [cmdBodyG, CS.tup, r0, r4, rN, r18, r20, r28, r30, r38, r3c, r40, r44, hKc, h8, h152, hsg, hng,
    bind, Except.bind, pure, Except.pure, addU64_ok_of_le _ _ _ hSum, addU64_ok_of_le _ _ _ hFoSum, hLoop,
    hVaPg, hVsMax', hFoPg, hFsNe, hFsLe', hVsNe, hFsPos, hS0, hKn, hKf, hKa, hKs', hKr, hKnr, hKo1, hKo2', hKo3, hKo4']
  exact ⟨rfl, rfl⟩

theorem cmdBody_fvmlib (s : CS BR TD SS) (fa fvs : UInt64) (dir : SurfaceDirection) (sF : SectionInfo)
    (A : Array SectionInfo) (S0 : Array SectionInfo) (B : Array ByteRange)
    (hR : SegReads bs s.cursor "__FVMLIB" fa fvs 0 0 dir.toUInt32 1 6)
    (hEnd : s.cursor + 152 ≤ cmdEnd) (hSegC : s.segCount < 8) (hNg : s.nonGuardCount < 7)
    (hVsNe : fvs ≠ 0) (hSum : fa.toNat + fvs.toNat ≤ maxU64Nat) (hVaPg : fa.toNat % pageSize = 0)
    (hVsPg : fvs.toNat % pageSize = 0) (hVsMax : fvs.toNat ≤ maxSegmentVmSize)
    (hLoop : forIn (m := Except String) [:1] (s.allSections, s.sectVmRanges, (#[] : Array SectionInfo))
      (sectBodyG bs s.cursor "__FVMLIB" fa fvs) = .ok (A, B, S0))
    (hS0 : S0[0]! = sF)
    (hFa : sF.addr = fa) (hFo : sF.offset = 0) (hFr : sF.reloff = 0) (hFnr : sF.nreloc = 0)
    (hFn : sF.sectName = (match dir with | .input => "__const" | .output => "__data"))
    (hFf : sF.flags = (match dir with | .input => 0x21 | .output => 0x23)) :
    ∃ lbl1, cmdBodyG mkBR mkTD mkSS bs cmdEnd prof ci s.tup = .ok (.yield
      { s with cursor := s.cursor + 152, segCount := s.segCount + 1, nonGuardCount := s.nonGuardCount + 1,
               totalNonGuardVm := s.totalNonGuardVm + alignUp fvs.toNat pageSize,
               allSections := A,
               vmRanges := s.vmRanges.push { label := lbl1, start := fa.toNat, size := fvs.toNat },
               sectVmRanges := B,
               surfaceSegs := s.surfaceSegs.push (mkSS dir.toUInt32 fvs sF) }.tup) := by
  obtain ⟨r0, r4, rN, r18, r20, r28, r30, r38, r3c, r40, r44⟩ := hR
  have h8 : ¬ (s.cursor + 8 > cmdEnd) := by omega
  have h152 : ¬ (s.cursor + 152 > cmdEnd) := by omega
  have hsg : ¬ (s.segCount + 1 > 8) := by omega
  have hng : ¬ (s.nonGuardCount + 1 > 7) := by omega
  have hVsMax' : ¬ (fvs.toNat > maxSegmentVmSize) := by omega
  apply Exists.intro
  cases dir with
  | input =>
    simp [SurfaceDirection.toUInt32] at r38 r3c hFn hFf ⊢
    simp [cmdBodyG, CS.tup, r0, r4, rN, r18, r20, r28, r30, r38, r3c, r40, r44, h8, h152, hsg, hng,
      bind, Except.bind, pure, Except.pure, addU64_ok_of_le _ _ _ hSum, hLoop,
      hVaPg, hVsPg, hVsMax', hVsNe, hS0, hFa, hFo, hFr, hFnr, hFn, hFf]
    rfl
  | output =>
    simp [SurfaceDirection.toUInt32] at r38 r3c hFn hFf ⊢
    simp [cmdBodyG, CS.tup, r0, r4, rN, r18, r20, r28, r30, r38, r3c, r40, r44, h8, h152, hsg, hng,
      bind, Except.bind, pure, Except.pure, addU64_ok_of_le _ _ _ hSum, hLoop,
      hVaPg, hVsPg, hVsMax', hVsNe, hS0, hFa, hFo, hFr, hFnr, hFn, hFf]

theorem cmdBody_symtab (s : CS BR TD SS) (symoff nsyms stroff strsize : UInt32)
    (r0 : readU32LE bs s.cursor = .ok lcSymtab) (r4 : readU32LE bs (s.cursor + 4) = .ok 24)
    (r8 : readU32LE bs (s.cursor + 8) = .ok symoff) (r12 : readU32LE bs (s.cursor + 12) = .ok nsyms)
    (r16 : readU32LE bs (s.cursor + 16) = .ok stroff) (r20 : readU32LE bs (s.cursor + 20) = .ok strsize)
    (hEnd : s.cursor + 24 ≤ cmdEnd) (hSt : s.symtab? = none) :
    cmdBodyG mkBR mkTD mkSS bs cmdEnd prof ci s.tup = .ok (.yield
      { s with cursor := s.cursor + 24, symtab? := some (symoff, nsyms, stroff, strsize) }.tup) := by
  have h8 : ¬ (s.cursor + 8 > cmdEnd) := by omega
  have h24 : ¬ (s.cursor + 24 > cmdEnd) := by omega
  simp [cmdBodyG, CS.tup, r0, r4, r8, r12, r16, r20, h8, h24, hSt, lcSymtab, lcSegment64,
    bind, Except.bind, pure, Except.pure]

theorem cmdBody_bufRef (s : CS BR TD SS) (addr : UInt64) (name : String)
    (r0 : readU32LE bs s.cursor = .ok lcBufRef) (r4 : readU32LE bs (s.cursor + 4) = .ok 32)
    (r8 : readU64LE bs (s.cursor + 8) = .ok 0x18) (r16 : readU64LE bs (s.cursor + 16) = .ok addr)
    (rN : ∀ lbl, readFixedAscii bs (s.cursor + 24) 8 lbl = .ok name)
    (hN1 : 1 ≤ name.utf8ByteSize) (hN2 : name.utf8ByteSize ≤ 7)
    (hEnd : s.cursor + 32 ≤ cmdEnd) :
    cmdBodyG mkBR mkTD mkSS bs cmdEnd prof ci s.tup = .ok (.yield
      { s with cursor := s.cursor + 32, bufRefs := s.bufRefs.push (mkBR addr name) }.tup) := by
  have h8 : ¬ (s.cursor + 8 > cmdEnd) := by omega
  have h32 : ¬ (s.cursor + 32 > cmdEnd) := by omega
  have hN1' : ¬ (name.utf8ByteSize < 1) := by omega
  have hN2' : ¬ (name.utf8ByteSize > 7) := by omega
  simp [cmdBodyG, CS.tup, r0, r4, r8, r16, rN, h8, h32, hN1', hN2', lcBufRef, lcSegment64, lcSymtab,
    bind, Except.bind, pure, Except.pure]

theorem cmdBody_tensor (s : CS BR TD SS) (csz : UInt32) (cs : Nat) (dir : SurfaceDirection)
    (n c h w : UInt32) (bS pS rS : UInt64) (so : UInt32) (sym short : String) (symLen shortLen : Nat)
    (cmd : ByteArray)
    (r0 : readU32LE bs s.cursor = .ok lcDescriptor) (r4 : readU32LE bs (s.cursor + 4) = .ok csz)
    (hcs : csz.toNat = cs) (hcs1 : 0xd48 ≤ cs) (hcs2 : cs ≤ 0x4000) (hcs3 : cs % 8 = 0)
    (hEnd : s.cursor + cs ≤ cmdEnd)
    (r8 : readU32LE bs (s.cursor + 8) = .ok descSubtypeTensor)
    (r14 : readU32LE bs (s.cursor + 0x14) = .ok dir.toUInt32)
    (r28 : readU32LE bs (s.cursor + 0x28) = .ok n) (r2c : readU32LE bs (s.cursor + 0x2c) = .ok c)
    (r30 : readU32LE bs (s.cursor + 0x30) = .ok h) (r34 : readU32LE bs (s.cursor + 0x34) = .ok w)
    (r50 : readU64LE bs (s.cursor + 0x50) = .ok bS) (r58 : readU64LE bs (s.cursor + 0x58) = .ok pS)
    (r60 : readU64LE bs (s.cursor + 0x60) = .ok rS) (r7c : readU32LE bs (s.cursor + 0x7c) = .ok so)
    (rSym : readCString bs (s.cursor + 0xd3d) (s.cursor + cs) "tensor symbol_name" = .ok (sym, symLen))
    (hSym1 : 1 ≤ symLen) (hSym2 : symLen ≤ 255) (hso : 0xd3d + symLen + 1 = so.toNat)
    (rShort : readCString bs (s.cursor + so.toNat) (s.cursor + cs) "tensor short_name" = .ok (short, shortLen))
    (hSh1 : 1 ≤ shortLen) (hSh2 : shortLen ≤ 7)
    (hBuild : buildTensorDescriptor dir n c h w bS pS rS sym short (some cs) = .ok cmd)
    (hSlice : readSlice bs s.cursor cs = .ok cmd) :
    cmdBodyG mkBR mkTD mkSS bs cmdEnd prof ci s.tup = .ok (.yield
      { s with cursor := s.cursor + cs,
               tensorDescs := s.tensorDescs.push (mkTD s.cursor cs dir n c h w bS pS rS sym short) }.tup) := by
  subst hcs
  have h8 : ¬ (s.cursor + 8 > cmdEnd) := by omega
  have hE : ¬ (s.cursor + csz.toNat > cmdEnd) := by omega
  have hc8 : ¬ (csz.toNat < 8) := by omega
  have hc12 : ¬ (csz.toNat < 12) := by omega
  have hc1 : ¬ (csz.toNat < 0xd48) := by omega
  have hc2 : ¬ (csz.toNat > 0x4000) := by omega
  have hsy1 : ¬ (symLen < 1) := by omega
  have hsy2 : ¬ (symLen > 255) := by omega
  have hsh1 : ¬ (shortLen < 1) := by omega
  have hsh2 : ¬ (shortLen > 7) := by omega
  simp [cmdBodyG, CS.tup, r0, r4, r8, r14, r28, r2c, r30, r34, r50, r58, r60, r7c, rSym, rShort, hBuild, hSlice,
    h8, hE, hc8, hc12, hc1, hc2, hcs3, hsy1, hsy2, hsh1, hsh2, hso, surfaceDirection_roundTrip, checkBytesEqual_self,
    lcDescriptor, lcSegment64, lcSymtab, lcBufRef, descSubtypeTensor, bind, Except.bind, pure, Except.pure]

theorem cmdBody_progDesc (s : CS BR TD SS) (csz : UInt32) (cs : Nat)
    (r0 : readU32LE bs s.cursor = .ok lcDescriptor) (r4 : readU32LE bs (s.cursor + 4) = .ok csz)
    (hcs : csz.toNat = cs) (hcs1 : cs = progDescLinearSize ∨ cs = progDescScratchSize)
    (hEnd : s.cursor + cs ≤ cmdEnd)
    (r8 : readU32LE bs (s.cursor + 8) = .ok descSubtypeProgram) (hPd : s.progDescLoc? = none) :
    cmdBodyG mkBR mkTD mkSS bs cmdEnd prof ci s.tup = .ok (.yield
      { s with cursor := s.cursor + cs, progDescLoc? := some (s.cursor, cs) }.tup) := by
  rcases hcs1 with hc | hc <;> subst hc
  · unfold progDescLinearSize at *
    have h8 : ¬ (s.cursor + 8 > cmdEnd) := by omega
    have hE' : ¬ (cmdEnd < s.cursor + _) := Nat.not_lt.mpr hEnd
    simp [cmdBodyG, CS.tup, r0, r4, r8, hcs, h8, hE', hPd, progDescLinearSize, progDescScratchSize,
      lcDescriptor, lcSegment64, lcSymtab, lcBufRef, descSubtypeTensor, descSubtypeProgram,
      bind, Except.bind, pure, Except.pure]
  · unfold progDescScratchSize at *
    have h8 : ¬ (s.cursor + 8 > cmdEnd) := by omega
    have hE' : ¬ (cmdEnd < s.cursor + _) := Nat.not_lt.mpr hEnd
    simp [cmdBodyG, CS.tup, r0, r4, r8, hcs, h8, hE', hPd, progDescLinearSize, progDescScratchSize,
      lcDescriptor, lcSegment64, lcSymtab, lcBufRef, descSubtypeTensor, descSubtypeProgram,
      bind, Except.bind, pure, Except.pure]

theorem cmdBody_ident (s : CS BR TD SS) (csz : UInt32) (cs : Nat) (ident : String)
    (r0 : readU32LE bs s.cursor = .ok lcIdent) (r4 : readU32LE bs (s.cursor + 4) = .ok csz)
    (hcs : csz.toNat = cs) (hcs1 : 8 < cs) (hcs2 : cs ≤ 4096) (hcs3 : cs % 8 = 0)
    (hEnd : s.cursor + cs ≤ cmdEnd)
    (rI : ∀ lbl, readFixedAscii bs (s.cursor + 8) (cs - 8) lbl = .ok ident) (hId : s.ident? = none) :
    cmdBodyG mkBR mkTD mkSS bs cmdEnd prof ci s.tup = .ok (.yield
      { s with cursor := s.cursor + cs, ident? := some ident }.tup) := by
  subst hcs
  have h8 : ¬ (s.cursor + 8 > cmdEnd) := by omega
  have hE : ¬ (s.cursor + csz.toNat > cmdEnd) := by omega
  have hc8 : ¬ (csz.toNat < 8) := by omega
  have hc1 : ¬ (csz.toNat ≤ 8) := by omega
  have hc2 : ¬ (csz.toNat > 4096) := by omega
  simp [cmdBodyG, CS.tup, r0, r4, rI, h8, hE, hc8, hc1, hc2, hcs3, hId,
    lcDescriptor, lcSegment64, lcSymtab, lcBufRef, lcIdent, bind, Except.bind, pure, Except.pure]

theorem cmdBody_note (s : CS BR TD SS) (ver : UInt32)
    (r0 : readU32LE bs s.cursor = .ok lcNote) (r4 : readU32LE bs (s.cursor + 4) = .ok 48)
    (rN : ∀ lbl, readFixedAscii bs (s.cursor + 8) 16 lbl = .ok "rt.version")
    (r24 : readU64LE bs (s.cursor + 24) = .ok 40) (r32 : readU64LE bs (s.cursor + 32) = .ok 4)
    (r40 : readU32LE bs (s.cursor + 40) = .ok ver) (r44 : readU32LE bs (s.cursor + 44) = .ok 0)
    (hEnd : s.cursor + 48 ≤ cmdEnd) (hAllow : prof.allowNoteVersion = true) (hNv : s.noteVer? = none) :
    cmdBodyG mkBR mkTD mkSS bs cmdEnd prof ci s.tup = .ok (.yield
      { s with cursor := s.cursor + 48, noteVer? := some ver }.tup) := by
  have h8 : ¬ (s.cursor + 8 > cmdEnd) := by omega
  have hE : ¬ (s.cursor + 48 > cmdEnd) := by omega
  simp [cmdBodyG, CS.tup, r0, r4, rN, r24, r32, r40, r44, h8, hE, hAllow, hNv,
    lcDescriptor, lcSegment64, lcSymtab, lcBufRef, lcIdent, lcNote, bind, Except.bind, pure, Except.pure]

end Steps

end Vane.Proofs.C5HwxRoundTrip
