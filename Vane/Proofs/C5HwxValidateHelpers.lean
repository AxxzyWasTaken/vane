import Vane.Proofs.C5HwxHelpers

/-!
# Sub-Milestone C5b — Modular `validateHwx` Phase Helpers

Zero-private-type helper theorems factoring every self-contained validation phase of
`Vane.Hwx.validateHwx` (§1 header, `__TEXT` section loop, `LC_BUFREF`/`LC_DESCRIPTOR`/
`LC_IDENT`/`LC_NOTE` decoding, and global VM/section/file range disjointness) so the
top-level `emitHwx_validateHwx_roundTrip` proof stays concise and fast to elaborate.
-/

namespace Vane.Proofs.C5HwxRoundTrip

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify

private local instance : Inhabited RelocationSpec := ⟨{ patchOffset := 0 }⟩

/-- Arithmetic bounds extracted cleanly from `HwxLayout prog bs`. -/
theorem hwxLayout_basic_bounds (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) :
    32 ≤ L.headerEnd ∧ L.headerEnd ≤ L.textFileOff ∧
    L.textFileOff + L.textFileSize ≤ L.symoff ∧
    L.symoff + prog.surfaces.size * 16 = L.stroff ∧
    L.stroff + L.strtab.size = bs.size ∧
    32 ≤ bs.size ∧ bs.size ≤ maxFileSize ∧
    1 ≤ L.ncmds ∧ L.ncmds ≤ 64 ∧
    L.ncmds.toUInt32.toNat = L.ncmds ∧
    L.sizeofcmds.toUInt32.toNat = L.sizeofcmds ∧
    0 < L.encText.bytes.size ∧ L.encText.bytes.size ≤ maxTextSize ∧
    L.encText.bytes.size ≤ L.constRelOff ∧
    0 < L.textFileSize ∧ L.textFileSize ≤ L.textVmSize ∧
    0 < L.textVmSize ∧ L.textVmSize % pageSize = 0 ∧
    L.textVmAddr.toNat % pageSize = 0 ∧
    L.textFileOff % pageSize = 0 ∧
    L.textVmAddr.toNat + L.textVmSize ≤ maxTotalNonGuardVmSize + pageSize := by
  have hOff := L.hOffsets
  have hTVm := L.hTextVm
  have hEncCh := encodeTaskStream_produces_chain prog.target prog.taskStream L.encText L.hEnc
  have hEncPos : 0 < L.encText.bytes.size := by have := hEncCh.1; omega
  have hEncMax : L.encText.bytes.size ≤ maxTextSize := hEncCh.2.1
  have hConstAl : L.encText.bytes.size ≤ L.constRelOff := by
    rw [hTVm.2.1]; exact alignUp_ge_local _ _
  have hTFPos : 0 < L.textFileSize := by have := L.hConstPos; omega
  have hTFLeVm : L.textFileSize ≤ L.textVmSize := by
    rw [hTVm.2.2.2.1]; exact alignUp_ge_local _ _
  have hTVmDvd : L.textVmSize % pageSize = 0 := by
    rw [hTVm.2.2.2.1]; exact alignUp_dvd_local _ _ (by unfold pageSize; omega)
  have hTextFOffGe : L.headerEnd ≤ L.textFileOff := by
    rw [hOff.2.2.2.1]; exact alignUp_ge_local _ _
  have hTextFOffDvd : L.textFileOff % pageSize = 0 := by
    rw [hOff.2.2.2.1]; exact alignUp_dvd_local _ _ (by unfold pageSize; omega)
  have hAfterKernGe : L.textFileOff + L.textFileSize ≤
      (match prog.kernel with | none => L.textFileOff + L.textFileSize | some kb => L.kernFileOff + kb.size) := by
    cases hK : prog.kernel with
    | none => exact Nat.le_refl _
    | some kb =>
      have hKF : L.kernFileOff = alignUp (L.textFileOff + L.textFileSize) pageSize := by
        have h := hOff.2.2.2.2.1; rw [hK] at h; exact h
      dsimp only; rw [hKF]
      have := alignUp_ge_local (L.textFileOff + L.textFileSize) pageSize
      omega
  have hSymGe : L.textFileOff + L.textFileSize ≤ L.symoff := by
    have hRS := hOff.2.2.2.2.2.1
    dsimp only at hRS
    cases hR : prog.relocations.isEmpty with
    | true =>
      have hS := hRS.2; simp [hR] at hS; rw [hS]
      exact Nat.le_trans hAfterKernGe (alignUp_ge_local _ _)
    | false =>
      have hRel := hRS.1; have hS := hRS.2; simp [hR] at hRel hS
      rw [hS, hRel]
      have hAl := alignUp_ge_local (match prog.kernel with | none => L.textFileOff + L.textFileSize | some kb => L.kernFileOff + kb.size) 8
      exact Nat.le_trans hAfterKernGe (Nat.le_trans hAl (Nat.le_add_right _ _))
  have hNcmdsPos : 1 ≤ L.ncmds := by have := hOff.1; omega
  have hNcmdsU32 : L.ncmds.toUInt32.toNat = L.ncmds :=
    u32_toNat_of_le _ (by have := hOff.2.1; unfold maxU32Nat; omega)
  have hSzCmdsU32 : L.sizeofcmds.toUInt32.toNat = L.sizeofcmds :=
    u32_toNat_of_le _ (by have := hOff.2.2.1; have := hOff.2.2.2.2.2.2.2.2.1; unfold maxFileSize maxU32Nat at *; omega)
  have hTVmAddrMod : L.textVmAddr.toNat % pageSize = 0 := by
    rw [hTVm.1]
    have hScSp := L.hScratchSpec; unfold ScratchLayoutSpec at hScSp
    cases hS : prog.scratch <;> cases hSV : L.scratchVmSize? <;> cases hSA : L.scratchVmAddr? <;>
      simp [hS, hSV, hSA] at hScSp ⊢
    exact hScSp.2.2.2.2.2.1
  have hTVmEnd : L.textVmAddr.toNat + L.textVmSize ≤ maxTotalNonGuardVmSize + pageSize := by
    have hNG := L.hNonGuardVm
    rw [hTVm.1]; omega
  refine ⟨by omega, hTextFOffGe, hSymGe, hOff.2.2.2.2.2.2.1.symm, hOff.2.2.2.2.2.2.2.1.symm,
    by have := hOff.2.2.2.2.2.2.2.2.2.2.1; omega, hOff.2.2.2.2.2.2.2.2.1,
    hNcmdsPos, hOff.2.1, hNcmdsU32, hSzCmdsU32, hEncPos, hEncMax, hConstAl,
    hTFPos, hTFLeVm, by omega, hTVmDvd, hTVmAddrMod, hTextFOffDvd, hTVmEnd⟩

/-- §1 File Header checks of `validateHwx` succeed under `HwxLayout`. -/
theorem validateHwx_header_ok (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) :
    (do
      if bs.size < 32 || bs.size > maxFileSize then
        throw s!"HWX file size {bs.size} out of range [32, {maxFileSize}]"
      let magic ← readU32LE bs 0x00
      if magic != hwxMagic then
        throw s!"bad HWX magic: got {toHex magic.toNat}, expected {toHex hwxMagic.toNat}"
      let cpuType ← readU32LE bs 0x04
      if cpuType != hwxCpuType then
        throw s!"bad CPU type: got {toHex cpuType.toNat}, expected {toHex hwxCpuType.toNat}"
      let cpuSubtype ← readU32LE bs 0x08
      let target ← match Target.ofCpuSubtype? cpuSubtype with
        | some t => pure t
        | none => throw s!"unsupported CPU subtype {cpuSubtype} (expected 7 for H16 or 9 for H17)"
      let fileType ← readU32LE bs 0x0c
      if fileType != hwxFileType then
        throw s!"bad file type: got {fileType}, expected {hwxFileType}"
      let ncmds ← readU32LE bs 0x10
      if ncmds < 1 || ncmds > 64 then
        throw s!"ncmds {ncmds} out of range 1..64"
      let sizeofcmds ← readU32LE bs 0x14
      let cmdEnd := 32 + sizeofcmds.toNat
      if cmdEnd > bs.size then
        throw s!"load command stream end {cmdEnd} exceeds file size {bs.size}"
      let headerFlags ← readU32LE bs 0x18
      if headerFlags != hwxHeaderFlags then
        throw s!"bad header flags: got {toHex headerFlags.toNat}, expected {toHex hwxHeaderFlags.toNat}"
      let reserved ← readU32LE bs 0x1c
      if reserved != 0 then
        throw s!"non-zero header reserved word {toHex reserved.toNat}"
      pure (target, ncmds, sizeofcmds, cmdEnd) : Except String (Target × UInt32 × UInt32 × Nat)) =
      .ok (prog.target, L.ncmds.toUInt32, L.sizeofcmds.toUInt32, L.headerEnd) := by
  have hB := hwxLayout_basic_bounds prog bs L
  have hH := L.hHeader
  have hSzOk : (decide (bs.size < 32) || decide (bs.size > maxFileSize)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hNcOk : (decide (L.ncmds.toUInt32 < 1) || decide (L.ncmds.toUInt32 > 64)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    constructor
    · intro hLt; have : L.ncmds.toUInt32.toNat < 1 := hLt; omega
    · intro hGt; have : L.ncmds.toUInt32.toNat > 64 := hGt; omega
  have hCmdEndEq : 32 + L.sizeofcmds.toUInt32.toNat = L.headerEnd := by
    rw [hB.2.2.2.2.2.2.2.2.2.2.1]; exact L.hOffsets.2.2.1.symm
  have hCmdEndLe : ¬ (L.headerEnd > bs.size) := by omega
  simp only [hSzOk, hH.1, hH.2.1, hH.2.2.1, target_cpuSubtype_roundTrip, hH.2.2.2.1,
    hH.2.2.2.2.1, hNcOk, hH.2.2.2.2.2.1, hCmdEndEq, hCmdEndLe, hH.2.2.2.2.2.2.1, hH.2.2.2.2.2.2.2,
    bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]

/-- Inner `for sec in #[sText, sConst]` validation loop for `__TEXT` in `validateHwx`. -/
theorem validateHwx_textSectionsLoop_ok (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)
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
    let vmaddr := L.textVmAddr
    let fileoff := L.textFileOff.toUInt64
    let filesize := L.textFileSize.toUInt64
    forIn (m := Except String) #[sText, sConst] (fileRanges, (none : Option SectionInfo), (none : Option SectionInfo))
      (fun sec (fr, tSec?, cSec?) => do
        let alignBytes := 1 <<< sec.align.toNat
        if sec.offset.toNat % alignBytes != 0 then
          throw s!"__TEXT,{sec.sectName}: offset {toHex sec.offset.toNat} not aligned to 2^{sec.align}"
        if sec.offset.toUInt64 < fileoff ||
            sec.offset.toNat - fileoff.toNat != sec.addr.toNat - vmaddr.toNat ||
            sec.offset.toNat + sec.size.toNat > fileoff.toNat + filesize.toNat then
          throw s!"__TEXT,{sec.sectName}: file offset mismatch with parent __TEXT segment"
        if sec.sectName == "__text" then
          if tSec?.isSome then throw "duplicate __TEXT,__text section"
          let expectedFlags : UInt32 := if sec.nreloc > 0 then 0x128 else 0x28
          if sec.flags != expectedFlags then
            throw s!"__TEXT,__text flags {toHex sec.flags.toNat} != expected {toHex expectedFlags.toNat}"
          if sec.nreloc.toNat > maxTextSize / 4 then
            throw s!"__TEXT,__text nreloc {sec.nreloc} exceeds maximum"
          if sec.reloff.toNat > bs.size then
            throw s!"__TEXT,__text reloff {sec.reloff} exceeds file size"
          let fr' := if sec.nreloc > 0 then
            fr.push { label := "relocations", start := sec.reloff.toNat, size := sec.nreloc.toNat * 8 }
          else fr
          pure (.yield (fr', some sec, cSec?))
        else if sec.sectName == "__const" then
          if cSec?.isSome then throw "duplicate __TEXT,__const section"
          if sec.flags != 0x26 || sec.reloff != 0 || sec.nreloc != 0 then
            throw "__TEXT,__const must have flags=0x26 and reloff=nreloc=0"
          pure (.yield (fr, tSec?, some sec))
        else
          throw s!"unexpected section '{sec.sectName}' in __TEXT") =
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
  dsimp only
  rw [← Array.forIn_toList]
  simp only [List.forIn_cons, List.forIn_nil]
  -- Step 1: sText
  have hStep1 :
      (do
        let alignBytes := 1 <<< sText.align.toNat
        if sText.offset.toNat % alignBytes != 0 then
          throw s!"__TEXT,{sText.sectName}: offset {toHex sText.offset.toNat} not aligned to 2^{sText.align}"
        if sText.offset.toUInt64 < L.textFileOff.toUInt64 ||
            sText.offset.toNat - L.textFileOff.toUInt64.toNat != sText.addr.toNat - L.textVmAddr.toNat ||
            sText.offset.toNat + sText.size.toNat > L.textFileOff.toUInt64.toNat + L.textFileSize.toUInt64.toNat then
          throw s!"__TEXT,{sText.sectName}: file offset mismatch with parent __TEXT segment"
        if sText.sectName == "__text" then
          if (none : Option SectionInfo).isSome then throw "duplicate __TEXT,__text section"
          let expectedFlags : UInt32 := if sText.nreloc > 0 then 0x128 else 0x28
          if sText.flags != expectedFlags then
            throw s!"__TEXT,__text flags {toHex sText.flags.toNat} != expected {toHex expectedFlags.toNat}"
          if sText.nreloc.toNat > maxTextSize / 4 then
            throw s!"__TEXT,__text nreloc {sText.nreloc} exceeds maximum"
          if sText.reloff.toNat > bs.size then
            throw s!"__TEXT,__text reloff {sText.reloff} exceeds file size"
          let fr' := if sText.nreloc > 0 then
            fileRanges.push { label := "relocations", start := sText.reloff.toNat, size := sText.nreloc.toNat * 8 }
          else fileRanges
          pure (.yield (fr', some sText, (none : Option SectionInfo)))
        else if sText.sectName == "__const" then
          if (none : Option SectionInfo).isSome then throw "duplicate __TEXT,__const section"
          if sText.flags != 0x26 || sText.reloff != 0 || sText.nreloc != 0 then
            throw "__TEXT,__const must have flags=0x26 and reloff=nreloc=0"
          pure (.yield (fileRanges, (none : Option SectionInfo), some sText))
        else
          throw s!"unexpected section '{sText.sectName}' in __TEXT" :
        Except String (ForInStep (Array ByteRange × Option SectionInfo × Option SectionInfo))) =
      .ok (.yield ((if prog.relocations.isEmpty then fileRanges
                    else fileRanges.push { label := "relocations", start := L.reloff, size := prog.relocations.size * 8 }),
                   some sText, none)) := by
    simp only [hText.1, hText.2.1, hText.2.2.1, hText.2.2.2.1, hText.2.2.2.2.1, hText.2.2.2.2.2.1,
      hText.2.2.2.2.2.2.1, hText.2.2.2.2.2.2.2, hTFOU32, hTFOU64, hTFSU64, hEncU64, hRelOffU32, hRelCntU32,
      hTAl, hTNotLt, hFlagEq, hFrEq,
      show ¬ (L.textFileOff + L.encText.bytes.size > L.textFileOff + L.textFileSize) by omega,
      show ¬ (prog.relocations.size > maxTextSize / 4) by omega,
      show ¬ (L.reloff > bs.size) by omega,
      Nat.sub_self, bne_self_eq_false, beq_self_eq_true, Option.isSome_none,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
  -- Step 2: sConst
  have hStep2 :
      ∀ (fr1 : Array ByteRange),
      (do
        let alignBytes := 1 <<< sConst.align.toNat
        if sConst.offset.toNat % alignBytes != 0 then
          throw s!"__TEXT,{sConst.sectName}: offset {toHex sConst.offset.toNat} not aligned to 2^{sConst.align}"
        if sConst.offset.toUInt64 < L.textFileOff.toUInt64 ||
            sConst.offset.toNat - L.textFileOff.toUInt64.toNat != sConst.addr.toNat - L.textVmAddr.toNat ||
            sConst.offset.toNat + sConst.size.toNat > L.textFileOff.toUInt64.toNat + L.textFileSize.toUInt64.toNat then
          throw s!"__TEXT,{sConst.sectName}: file offset mismatch with parent __TEXT segment"
        if sConst.sectName == "__text" then
          if (some sText).isSome then throw "duplicate __TEXT,__text section"
          let expectedFlags : UInt32 := if sConst.nreloc > 0 then 0x128 else 0x28
          if sConst.flags != expectedFlags then
            throw s!"__TEXT,__text flags {toHex sConst.flags.toNat} != expected {toHex expectedFlags.toNat}"
          if sConst.nreloc.toNat > maxTextSize / 4 then
            throw s!"__TEXT,__text nreloc {sConst.nreloc} exceeds maximum"
          if sConst.reloff.toNat > bs.size then
            throw s!"__TEXT,__text reloff {sConst.reloff} exceeds file size"
          let fr' := if sConst.nreloc > 0 then
            fr1.push { label := "relocations", start := sConst.reloff.toNat, size := sConst.nreloc.toNat * 8 }
          else fr1
          pure (.yield (fr', some sConst, (none : Option SectionInfo)))
        else if sConst.sectName == "__const" then
          if (none : Option SectionInfo).isSome then throw "duplicate __TEXT,__const section"
          if sConst.flags != 0x26 || sConst.reloff != 0 || sConst.nreloc != 0 then
            throw "__TEXT,__const must have flags=0x26 and reloff=nreloc=0"
          pure (.yield (fr1, some sText, some sConst))
        else
          throw s!"unexpected section '{sConst.sectName}' in __TEXT" :
        Except String (ForInStep (Array ByteRange × Option SectionInfo × Option SectionInfo))) =
      .ok (.yield (fr1, some sText, some sConst)) := by
    intro fr1
    have hDiff : (L.textFileOff + L.constRelOff) - L.textFileOff = L.constVmAddr.toNat - L.textVmAddr.toNat := by
      have := hTVm.2.2.2.2.2.1; omega
    have hEndLe : ¬ (L.textFileOff + L.constRelOff + prog.constants.size > L.textFileOff + L.textFileSize) := by
      have := hTVm.2.2.1; omega
    simp only [hConst.1, hConst.2.1, hConst.2.2.1, hConst.2.2.2.1, hConst.2.2.2.2.1, hConst.2.2.2.2.2.1,
      hConst.2.2.2.2.2.2.1, hConst.2.2.2.2.2.2.2, hConstOffU32, hTFOU64, hTFSU64, hConstU64,
      hCAl, hCNotLt, hDiff, hEndLe,
      show ("__const" == "__text") = false from rfl,
      bne_self_eq_false, beq_self_eq_true, Option.isSome_none,
      decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
  rw [hStep1]; simp only [bind, Except.bind]; exact except_bind_ok_intro (hStep2 _) rfl

/-- Global `checkRangesDisjoint` for `vmRanges`, `sectVmRanges`, and `fileRanges` built by `validateHwx`. -/
theorem validateHwx_disjointRanges_ok (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)
    (vmRanges sectVmRanges fileRanges : Array ByteRange)
    -- `vmRanges` entries are ordered non-overlapping segments
    (hVm : ∀ i, i < vmRanges.size →
      vmRanges[i]!.size > 0 ∧ vmRanges[i]!.start + vmRanges[i]!.size ≤ maxU64Nat + 1)
    (hVmOrd : ∀ i j, i < j → j < vmRanges.size →
      vmRanges[i]!.start + vmRanges[i]!.size ≤ vmRanges[j]!.start)
    -- `sectVmRanges` entries are ordered non-overlapping sections
    (hSec : ∀ i, i < sectVmRanges.size →
      sectVmRanges[i]!.size > 0 ∧ sectVmRanges[i]!.start + sectVmRanges[i]!.size ≤ maxU64Nat + 1)
    (hSecOrd : ∀ i j, i < j → j < sectVmRanges.size →
      sectVmRanges[i]!.start + sectVmRanges[i]!.size ≤ sectVmRanges[j]!.start)
    -- `fileRanges` entries lie inside `[L.headerEnd, bs.size]` and are pairwise disjoint
    (hFile : ∀ i, i < fileRanges.size →
      fileRanges[i]!.size > 0 ∧ L.headerEnd ≤ fileRanges[i]!.start ∧
      fileRanges[i]!.start + fileRanges[i]!.size ≤ bs.size)
    (hFilePair : ∀ i j, i < j → j < fileRanges.size →
      fileRanges[i]!.start + fileRanges[i]!.size ≤ fileRanges[j]!.start ∨
      fileRanges[j]!.start + fileRanges[j]!.size ≤ fileRanges[i]!.start) :
    checkRangesDisjoint vmRanges "segment VM" = .ok () ∧
    checkRangesDisjoint sectVmRanges "section VM" = .ok () ∧
    checkRangesDisjoint fileRanges "file range" (minStart := L.headerEnd) (maxEnd := some bs.size) = .ok () := by
  have hB := hwxLayout_basic_bounds prog bs L
  refine ⟨?_, ?_, ?_⟩
  · exact checkRangesDisjoint_of_pairwise vmRanges "segment VM" 0 none
      (fun i hi => ⟨(hVm i hi).1, Nat.zero_le _, (hVm i hi).2, fun _ h => by cases h⟩)
      (fun i j hij hj => Or.inl (hVmOrd i j hij hj))
  · exact checkRangesDisjoint_of_pairwise sectVmRanges "section VM" 0 none
      (fun i hi => ⟨(hSec i hi).1, Nat.zero_le _, (hSec i hi).2, fun _ h => by cases h⟩)
      (fun i j hij hj => Or.inl (hSecOrd i j hij hj))
  · exact checkRangesDisjoint_of_pairwise fileRanges "file range" L.headerEnd (some bs.size)
      (fun i hi =>
        have hf := hFile i hi
        ⟨hf.1, hf.2.1, by unfold maxFileSize maxU64Nat at *; omega, fun cap hcap => by cases hcap; exact hf.2.2⟩)
      hFilePair

/-- Lift all `segHeaderSpec_ok` reads through `ChunkAt bs off cSeg`. -/
theorem chunkAt_segHeader_reads {bs cSeg : ByteArray} {off : Nat}
    {segName : String} {vmaddr vmsize fileoff filesize : UInt64} {prot nsects flags : UInt32}
    (hC : ChunkAt bs off cSeg)
    (hSpec : segHeaderSpec segName vmaddr vmsize fileoff filesize prot nsects flags = .ok cSeg) :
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
    readU32LE bs (off + 0x44) = .ok flags := by
  obtain ⟨hSz, r0, r4, rNm, _, r18, r20, r28, r30, r38, r3c, r40, r44⟩ :=
    segHeaderSpec_ok segName vmaddr vmsize fileoff filesize prot nsects flags cSeg hSpec
  refine ⟨by simpa using (chunkAt_readU32LE hC (p := 0) (by omega)).trans r0,
    (chunkAt_readU32LE hC (p := 4) (by omega)).trans r4,
    fun lbl => chunkAt_readFixedAscii hC (p := 8) (width := 16) (by omega) (rNm lbl),
    (chunkAt_readU64LE hC (p := 0x18) (by omega)).trans r18,
    (chunkAt_readU64LE hC (p := 0x20) (by omega)).trans r20,
    (chunkAt_readU64LE hC (p := 0x28) (by omega)).trans r28,
    (chunkAt_readU64LE hC (p := 0x30) (by omega)).trans r30,
    (chunkAt_readU32LE hC (p := 0x38) (by omega)).trans r38,
    (chunkAt_readU32LE hC (p := 0x3c) (by omega)).trans r3c,
    (chunkAt_readU32LE hC (p := 0x40) (by omega)).trans r40,
    (chunkAt_readU32LE hC (p := 0x44) (by omega)).trans r44⟩

/-- Per-surface VM, alignment, ordering, and command-offset bounds from `HwxLayout`. -/
theorem hwxLayout_surf_bounds (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)
    (i : Nat) (hi : i < prog.surfaces.size) :
    0 < L.spans[i]!.toNat ∧ L.spans[i]!.toNat ≤ L.sectSizes[i]!.toNat ∧
    L.sectSizes[i]!.toNat ≤ L.allocSizes[i]!.toNat ∧
    0 < L.allocSizes[i]!.toNat ∧ L.allocSizes[i]!.toNat % pageSize = 0 ∧
    L.allocSizes[i]!.toNat ≤ maxSegmentVmSize ∧
    L.surfVmAddrs[i]!.toNat % pageSize = 0 ∧
    L.surfVmAddrs[i]!.toNat + L.allocSizes[i]!.toNat ≤ pageSize + maxTotalNonGuardVmSize ∧
    L.surfOrdinals[i]! = (if prog.scratch.isSome then 4 else 3) + (if prog.kernel.isSome then 1 else 0) + i ∧
    L.surfOrdinals[i]! ≤ 8 ∧
    (∀ j, i < j → j < prog.surfaces.size →
      L.surfVmAddrs[i]!.toNat + L.allocSizes[i]!.toNat ≤ L.surfVmAddrs[j]!.toNat) := by
  have hB := hwxLayout_basic_bounds prog bs L
  have hV := L.hSurfValid i hi
  have hSpNe : L.spans[i]! ≠ 0 := hV.2.2.2.2.2.2.2.2.1
  have hSpPos : 0 < L.spans[i]!.toNat := by
    by_cases h0 : L.spans[i]!.toNat = 0
    · exact absurd (UInt64.toNat_inj.mp h0) hSpNe
    · omega
  have hSpLeSec : L.spans[i]!.toNat ≤ L.sectSizes[i]!.toNat := hV.2.2.2.2.2.2.2.2.2.1
  have hSecLeAl : L.sectSizes[i]!.toNat ≤ L.allocSizes[i]!.toNat := hV.2.2.2.2.2.2.2.2.2.2.1
  have hAlDvd : L.allocSizes[i]!.toNat % pageSize = 0 := hV.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hAlMax : L.allocSizes[i]!.toNat ≤ maxSegmentVmSize := hV.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hBase := L.hSurfVmBase i hi
  have hSumDvd : ∀ (k : Nat), k ≤ prog.surfaces.size →
      ((List.range' 0 k).map (fun j => L.allocSizes[j]!.toNat)).sum % pageSize = 0 := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k' ih =>
      intro hk
      have hApp : List.range' 0 (k' + 1) = List.range' 0 k' ++ [k'] := by
        have := List.range'_append (s := 0) (m := k') (n := 1) (step := 1)
        simpa using this.symm
      rw [hApp, List.map_append, List.sum_append]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      have h1 := ih (by omega)
      have h2 := (L.hSurfValid k' (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.1
      unfold pageSize at *; omega
  have hKVmDvd : L.kernVmSize % pageSize = 0 := by
    have hK := L.hKernSpec; unfold KernLayoutSpec at hK
    cases hk1 : prog.kernel <;> cases hk2 : L.kernVmAddr? <;> cases hk3 : L.kernOrdinal? <;>
      simp [hk1, hk2, hk3] at hK
    · rw [hK]; rfl
    · rw [hK.2.2.1]; exact alignUp_dvd_local _ _ (by unfold pageSize; omega)
  have hAddrMod : L.surfVmAddrs[i]!.toNat % pageSize = 0 := by
    rw [hBase.1]
    have h1 := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h2 := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have h3 := hSumDvd i (by omega)
    unfold pageSize at *; omega
  have hSumSplit : ∀ (a b : Nat), a < b → b ≤ prog.surfaces.size →
      ((List.range' 0 a).map (fun j => L.allocSizes[j]!.toNat)).sum + L.allocSizes[a]!.toNat ≤
      ((List.range' 0 b).map (fun j => L.allocSizes[j]!.toNat)).sum := by
    intro a b hab hb
    have hSp : List.range' 0 b = List.range' 0 a ++ [a] ++ List.range' (a + 1) (b - (a + 1)) := by
      have h1 := List.range'_append (s := 0) (m := a) (n := 1 + (b - (a + 1))) (step := 1)
      have h2 := List.range'_append (s := a) (m := 1) (n := b - (a + 1)) (step := 1)
      have heq : a + (1 + (b - (a + 1))) = b := by omega
      simp only [Nat.one_mul, Nat.zero_add, heq] at h1 h2
      rw [← h1, ← h2, List.append_assoc]; rfl
    rw [hSp, List.map_append, List.map_append, List.sum_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  have hEndBound : L.surfVmAddrs[i]!.toNat + L.allocSizes[i]!.toNat ≤ pageSize + maxTotalNonGuardVmSize := by
    have h1 := hSumSplit i prog.surfaces.size hi (Nat.le_refl _)
    have h2 := L.hTotalSurfVm
    have h3 := L.hNonGuardVm
    have h4 := L.hTextVm.1
    omega
  have hOrdLe : L.surfOrdinals[i]! ≤ 8 := by
    have hCnt := L.hSurfCnt
    rw [hBase.2]; cases prog.scratch.isSome <;> cases prog.kernel.isSome <;> simp <;> omega
  refine ⟨hSpPos, hSpLeSec, hSecLeAl, by omega, hAlDvd, hAlMax, hAddrMod, hEndBound, hBase.2, hOrdLe, ?_⟩
  intro j hij hj
  rw [hBase.1, (L.hSurfVmBase j hj).1]
  have := hSumSplit i j hij (by omega)
  omega

/-- All byte reads for `LC_BUFREF` command `i` from `HwxLayout`. -/
theorem hwxLayout_bufRef_reads (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)
    (i : Nat) (hi : i < prog.surfaces.size) :
    let off := L.bufRefOffs[i]!
    let s := prog.surfaces[i]!
    off + 32 ≤ L.headerEnd ∧
    readU32LE bs off = .ok lcBufRef ∧
    readU32LE bs (off + 4) = .ok 32 ∧
    readU64LE bs (off + 8) = .ok 0x18 ∧
    readU64LE bs (off + 16) = .ok L.surfVmAddrs[i]! ∧
    (∀ lbl, readFixedAscii bs (off + 24) 8 lbl = .ok s.shortName) ∧
    1 ≤ s.shortName.utf8ByteSize ∧ s.shortName.utf8ByteSize ≤ 7 := by
  have hP := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi
  have hSpec := L.hBufRefCmds i hi
  obtain ⟨hSz, hLen1, hLen2, r0, r4, r8, r10, rNm⟩ := bufRefSpec_ok _ _ _ hSpec
  have hOffLe : L.bufRefOffs[i]! + 32 ≤ L.headerEnd := by
    have h1 := hP.1
    have hPd := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hIdOff := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hIdPl := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hNtPl := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hIdLe : L.identOff ≤ L.noteOff := by
      unfold OptChunkOffSpec at hIdPl
      cases hI : L.identCmd? <;> simp [hI] at hIdPl <;> omega
    have hNtLe : L.noteOff ≤ L.headerEnd := by
      unfold OptChunkOffSpec at hNtPl
      cases hN : L.noteCmd? <;> simp [hN] at hNtPl <;> omega
    omega
  refine ⟨hOffLe,
    by simpa using (chunkAt_readU32LE hP.2 (p := 0) (by omega)).trans r0,
    (chunkAt_readU32LE hP.2 (p := 4) (by omega)).trans r4,
    (chunkAt_readU64LE hP.2 (p := 8) (by omega)).trans r8,
    (chunkAt_readU64LE hP.2 (p := 16) (by omega)).trans r10,
    fun lbl => chunkAt_readFixedAscii hP.2 (p := 24) (width := 8) (by omega) (rNm lbl),
    hLen1, hLen2⟩

/-- All byte reads and exact byte-for-byte match for tensor descriptor command `i` from `HwxLayout`. -/
theorem hwxLayout_tensorDesc_reads (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)
    (i : Nat) (hi : i < prog.surfaces.size) :
    let off := L.tensorDescOffs[i]!
    let cmd := L.tensorDescCmds[i]!
    let s := prog.surfaces[i]!
    let shortOff := 0xd3d + s.symbolName.toUTF8.size + 1
    0xd48 ≤ cmd.size ∧ cmd.size ≤ 0x4000 ∧ cmd.size % 8 = 0 ∧
    cmd.size.toUInt32.toNat = cmd.size ∧
    off + cmd.size ≤ L.headerEnd ∧
    readU32LE bs off = .ok lcDescriptor ∧
    readU32LE bs (off + 4) = .ok cmd.size.toUInt32 ∧
    readU32LE bs (off + 8) = .ok descSubtypeTensor ∧
    readU32LE bs (off + 0x14) = .ok s.direction.toUInt32 ∧
    readU32LE bs (off + 0x28) = .ok s.n ∧
    readU32LE bs (off + 0x2c) = .ok s.channels ∧
    readU32LE bs (off + 0x30) = .ok s.height ∧
    readU32LE bs (off + 0x34) = .ok s.width ∧
    readU64LE bs (off + 0x50) = .ok s.batchStride ∧
    readU64LE bs (off + 0x58) = .ok s.planeStride ∧
    readU64LE bs (off + 0x60) = .ok s.rowStride ∧
    readU32LE bs (off + 0x7c) = .ok shortOff.toUInt32 ∧
    shortOff.toUInt32.toNat = shortOff ∧
    1 ≤ s.symbolName.toUTF8.size ∧ s.symbolName.toUTF8.size ≤ 255 ∧
    1 ≤ s.shortName.toUTF8.size ∧ s.shortName.toUTF8.size ≤ 7 ∧
    readCString bs (off + 0xd3d) (off + cmd.size) "tensor symbol_name" = .ok (s.symbolName, s.symbolName.toUTF8.size) ∧
    readCString bs (off + shortOff) (off + cmd.size) "tensor short_name" = .ok (s.shortName, s.shortName.toUTF8.size) ∧
    buildTensorDescriptor s.direction s.n s.channels s.height s.width s.batchStride s.planeStride s.rowStride
      s.symbolName s.shortName (some cmd.size) = .ok cmd ∧
    readSlice bs off cmd.size = .ok cmd := by
  have hP := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi
  have hSpec := L.hTensorDescCmds i hi
  obtain ⟨hGe, hLe, hMod, hSym1, hSym2, hSh1, hSh2, _, r0, r4, r8, r14, r28, r2c, r30, r34, r50, r58, r60, r7c, hSymCS, hShCS, hReb⟩ :=
    buildTensorDescriptor_spec _ _ _ _ _ _ _ _ _ _ _ hSpec
  have hOffLe : L.tensorDescOffs[i]! + L.tensorDescCmds[i]!.size ≤ L.headerEnd := by
    have hSp : List.range' 0 prog.surfaces.size =
        List.range' 0 i ++ [i] ++ List.range' (i + 1) (prog.surfaces.size - (i + 1)) := by
      have h1 := List.range'_append (s := 0) (m := i) (n := 1 + (prog.surfaces.size - (i + 1))) (step := 1)
      have h2 := List.range'_append (s := i) (m := 1) (n := prog.surfaces.size - (i + 1)) (step := 1)
      have heq : i + (1 + (prog.surfaces.size - (i + 1))) = prog.surfaces.size := by omega
      simp only [Nat.one_mul, Nat.zero_add, heq] at h1 h2
      rw [← h1, ← h2, List.append_assoc]; rfl
    have hPd := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [hSp, List.map_append, List.map_append, List.sum_append, List.sum_append] at hPd
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hPd
    have hIdOff := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hIdPl := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hNtPl := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hIdLe : L.identOff ≤ L.noteOff := by
      unfold OptChunkOffSpec at hIdPl
      cases hI : L.identCmd? <;> simp [hI] at hIdPl <;> omega
    have hNtLe : L.noteOff ≤ L.headerEnd := by
      unfold OptChunkOffSpec at hNtPl
      cases hN : L.noteCmd? <;> simp [hN] at hNtPl <;> omega
    have := hP.1; omega
  have hSzU32 : L.tensorDescCmds[i]!.size.toUInt32.toNat = L.tensorDescCmds[i]!.size :=
    u32_toNat_of_le _ (by unfold maxU32Nat; omega)
  have hShOffU32 : (0xd3d + prog.surfaces[i]!.symbolName.toUTF8.size + 1).toUInt32.toNat =
      0xd3d + prog.surfaces[i]!.symbolName.toUTF8.size + 1 :=
    u32_toNat_of_le _ (by unfold maxU32Nat; omega)
  have hShOffLeUtf : 0xd3d + prog.surfaces[i]!.symbolName.toUTF8.size + 1 ≤ L.tensorDescCmds[i]!.size := by
    refine Nat.le_of_not_lt (fun hc => ?_)
    unfold readCString at hShCS
    have hBad : (decide (L.tensorDescCmds[i]!.size > L.tensorDescCmds[i]!.size) ||
        decide (0xd3d + prog.surfaces[i]!.symbolName.toUTF8.size + 1 > L.tensorDescCmds[i]!.size)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hc
    simp only [hBad, ↓reduceIte] at hShCS
    cases hShCS
  refine ⟨hGe, hLe, hMod, hSzU32, hOffLe,
    by simpa using (chunkAt_readU32LE hP.2 (p := 0) (by omega)).trans r0,
    (chunkAt_readU32LE hP.2 (p := 4) (by omega)).trans r4,
    (chunkAt_readU32LE hP.2 (p := 8) (by omega)).trans r8,
    (chunkAt_readU32LE hP.2 (p := 0x14) (by omega)).trans r14,
    (chunkAt_readU32LE hP.2 (p := 0x28) (by omega)).trans r28,
    (chunkAt_readU32LE hP.2 (p := 0x2c) (by omega)).trans r2c,
    (chunkAt_readU32LE hP.2 (p := 0x30) (by omega)).trans r30,
    (chunkAt_readU32LE hP.2 (p := 0x34) (by omega)).trans r34,
    (chunkAt_readU64LE hP.2 (p := 0x50) (by omega)).trans r50,
    (chunkAt_readU64LE hP.2 (p := 0x58) (by omega)).trans r58,
    (chunkAt_readU64LE hP.2 (p := 0x60) (by omega)).trans r60,
    (chunkAt_readU32LE hP.2 (p := 0x7c) (by omega)).trans r7c,
    hShOffU32, hSym1, hSym2, hSh1, hSh2,
    chunkAt_readCString_of_ok hP.2 (by omega) hSymCS,
    chunkAt_readCString_of_ok hP.2 hShOffLeUtf hShCS,
    hReb, chunkAt_readSlice_full hP.2⟩

/-- All header reads for the program descriptor load command from `HwxLayout`. -/
theorem hwxLayout_progDesc_reads (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs) :
    L.progDesc.size = (if prog.scratch.isSome then progDescScratchSize else progDescLinearSize) ∧
    L.progDesc.size.toUInt32.toNat = L.progDesc.size ∧
    L.progDescOff + L.progDesc.size ≤ L.headerEnd ∧
    readU32LE bs L.progDescOff = .ok lcDescriptor ∧
    readU32LE bs (L.progDescOff + 4) = .ok L.progDesc.size.toUInt32 ∧
    readU32LE bs (L.progDescOff + 8) = .ok descSubtypeProgram := by
  have hBarOff : L.barTableOffset = 0x60 ∨ L.barTableOffset = 0x70 := by
    rcases L.hBarSlot with ⟨_, h⟩ | ⟨_, h, _⟩
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨pdB, hPdEq, hPdSz, r0, r4, r8, _, _, _, _, _, _, _, _⟩ :=
    buildProgramDescriptor_spec L.textVmAddr L.constVmAddr L.scratchVmAddr? L.surfVmAddrs L.kernVmAddr?
      L.barTableOffset (L.encText.bytes.size / 4).toUInt32 L.encText.taskCount.toUInt32
      L.encText.recordCount.toUInt32 L.workHint (prog.scratch.map (·.usable)) hBarOff
  rw [L.hProgDesc, Except.ok.injEq] at hPdEq
  subst hPdEq
  have hScSame : L.scratchVmAddr?.isSome = prog.scratch.isSome := by
    have hS := L.hScratchSpec; unfold ScratchLayoutSpec at hS
    cases h1 : prog.scratch <;> cases h2 : L.scratchVmSize? <;> cases h3 : L.scratchVmAddr? <;> simp [h1, h2, h3] at hS ⊢
  rw [hScSame] at hPdSz
  have hPdC := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hIdOff := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hIdPl := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hNtPl := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hIdLe : L.identOff ≤ L.noteOff := by
    unfold OptChunkOffSpec at hIdPl
    cases hI : L.identCmd? <;> simp [hI] at hIdPl <;> omega
  have hNtLe : L.noteOff ≤ L.headerEnd := by
    unfold OptChunkOffSpec at hNtPl
    cases hN : L.noteCmd? <;> simp [hN] at hNtPl <;> omega
  have hSzU32 : L.progDesc.size.toUInt32.toNat = L.progDesc.size := by
    rw [hPdSz]; cases prog.scratch.isSome <;> decide
  have hSzGe : 12 ≤ L.progDesc.size := by
    rw [hPdSz]; cases prog.scratch.isSome <;> decide
  refine ⟨hPdSz, hSzU32, by omega,
    by simpa using (chunkAt_readU32LE hPdC (p := 0) (by omega)).trans r0,
    (chunkAt_readU32LE hPdC (p := 4) (by omega)).trans r4,
    (chunkAt_readU32LE hPdC (p := 8) (by omega)).trans r8⟩

theorem hwx_if_neg_ok {α : Type} {c : Prop} [Decidable c] {t e : Except String α} {y : α}
    (hc : ¬ c) (he : e = .ok y) : (if c then t else e) = .ok y := by
  simp only [hc, ↓reduceIte]; exact he

theorem hwx_if_pos_ok {α : Type} {c : Prop} [Decidable c] {t e : Except String α} {y : α}
    (hc : c) (ht : t = .ok y) : (if c then t else e) = .ok y := by
  simp only [hc, ↓reduceIte]; exact ht

theorem hwx_ok_bind {α β : Type} (a : α) (f : α → Except String β) :
    ((Except.ok a : Except String α) >>= f) = f a := rfl

theorem hwx_pure_bind_ok {α β : Type} {a : α} {f : α → Except String β} {b : β}
    (h : f a = .ok b) : ((pure a : Except String α) >>= f) = .ok b := h

theorem hwx_bind_pure_unit {α : Type} (m : Except String α) (g : α → Except String PUnit) :
    (m >>= fun a => g a >>= fun _ => pure ()) = (m >>= g) := by
  cases m with
  | error e => rfl
  | ok a =>
    show (g a >>= fun _ => pure ()) = g a
    cases g a <;> rfl

theorem hwx_bind_assoc {α β γ : Type} (m : Except String α) (f : α → Except String β) (g : β → Except String γ) :
    ((m >>= f) >>= g) = (m >>= fun a => f a >>= g) := by
  cases m <;> rfl

theorem hwx_bind_bind_ok {α β γ : Type} {m1 : Except String α} {f : α → Except String β}
    {b : β} {k : β → Except String γ} {c : γ}
    (h1 : (m1 >>= f) = .ok b) (h2 : k b = .ok c) :
    (m1 >>= fun a => f a >>= k) = .ok c := by
  rw [← hwx_bind_assoc, h1]; exact h2

/-- Do-notation join-point form of an `if`-valued bind: the continuation `K` is pushed into both branches. -/
theorem hwx_ite_bind_join {β : Type} {c : Bool} {m : Except String UInt64} {g : UInt64 → Nat} {e : Nat}
    {K : Nat → Except String β} {v : Nat} {b : β}
    (hv : (if c = true then (m >>= fun s => pure (g s)) else pure e : Except String Nat) = .ok v)
    (hK : K v = .ok b) :
    (if c = true then (m >>= fun s => (pure (g s) >>= K)) else (pure e >>= K)) = .ok b := by
  cases c with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢
    cases hv; exact hK
  | true =>
    simp only [↓reduceIte] at hv ⊢
    cases hm : m with
    | error err => rw [hm] at hv; cases hv
    | ok s => rw [hm] at hv; cases hv; exact hK

/-- Complete tail of `validateHwx` (lines 1248–1398: §6 symtab, §8 task stream, §4 program descriptor,
    §9 relocations, `HwxInfo` assembly, and `Vane.Verify.resolveBarTarget` preservation). -/
theorem validateHwx_tail_ok (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)
    (allSections : Array SectionInfo)
    (textSec constSec : SectionInfo)
    (kernSection? scratchSection? : Option SectionInfo)
    (scratchVmSize? : Option UInt64)
    (validatedSurfaces : Array ValidatedSurface)
    (ident? : Option String) (noteVer? : Option UInt32)
    (hIdent : ident? = prog.ident)
    (hNote : noteVer? = prog.noteVersion)
    (hText : textSec.addr = L.textVmAddr ∧ textSec.size = L.encText.bytes.size.toUInt64 ∧
      textSec.offset = L.textFileOff.toUInt32 ∧ textSec.reloff = L.reloff.toUInt32 ∧
      textSec.nreloc = prog.relocations.size.toUInt32)
    (hConst : constSec.addr = L.constVmAddr)
    (hKern : kernSection?.map (·.addr) = L.kernVmAddr?)
    (hKernFull : ∀ kb kAddr kOrd, prog.kernel = some kb → L.kernVmAddr? = some kAddr →
      L.kernOrdinal? = some kOrd →
      ∃ kSec, kernSection? = some kSec ∧ kSec.addr = kAddr ∧ kSec.size = kb.size.toUInt64 ∧ kSec.ordinal = kOrd)
    (hKernAddr : ∀ kSec, kernSection? = some kSec → ∃ kAddr, L.kernVmAddr? = some kAddr ∧ kSec.addr = kAddr)
    (hScIsSome : scratchSection?.isSome = prog.scratch.isSome)
    (hScAddr : scratchSection?.map (·.addr) = L.scratchVmAddr?)
    (hScAddrEach : ∀ sSec, scratchSection? = some sSec → ∃ scAddr, L.scratchVmAddr? = some scAddr ∧ sSec.addr = scAddr)
    (hScSize : ∀ sc sSec, prog.scratch = some sc → scratchSection? = some sSec → sSec.size = sc.size)
    (hAllSecSz : allSections.size = (if prog.scratch.isSome then 1 else 0) + 2 +
      (if prog.kernel.isSome then 1 else 0) + prog.surfaces.size)
    (hAllSecSurf : ∀ i, i < prog.surfaces.size →
      allSections[L.surfOrdinals[i]! - 1]!.addr = L.surfVmAddrs[i]! ∧
      allSections[L.surfOrdinals[i]! - 1]!.size = L.sectSizes[i]!)
    (hValSurfSz : validatedSurfaces.size = prog.surfaces.size)
    (hValSurfAt : ∀ i, i < prog.surfaces.size →
      validatedSurfaces[i]!.shortName = prog.surfaces[i]!.shortName ∧
      validatedSurfaces[i]!.sect.ordinal = L.surfOrdinals[i]! ∧
      validatedSurfaces[i]!.sect.addr = L.surfVmAddrs[i]!)
    (hSurfAddrs : validatedSurfaces.map (·.sect.addr) = L.surfVmAddrs)
    (hSurfVmSum : validatedSurfaces.foldl (fun acc s => acc + s.vmSize.toNat) 0 = L.totalSurfVmSize) :
    let prof := prog.target.profile
    let hasScratch := scratchSection?.isSome
    let symoff := L.symoff.toUInt32
    let nsyms := prog.surfaces.size.toUInt32
    let stroff := L.stroff.toUInt32
    let strsize := L.strtab.size.toUInt32
    let pdOff := L.progDescOff
    let pdSize := L.progDesc.size
    ∃ info : HwxInfo,
      (do
        -- §6 Validate symbol table & string table
        let firstStrByte ← readU8 bs stroff.toNat
        if firstStrByte != 0 then
          throw s!"string table byte at stroff ({toHex stroff.toNat}) must be 0x00"
        let strEnd := stroff.toNat + strsize.toNat
        let mut symMap : Array (String × UInt8 × UInt8 × UInt64) := #[]
        let mut seenSymNames : Array String := #[]
        for si in [:nsyms.toNat] do
          let eOff := symoff.toNat + si * 16
          let nStrx ← readU32LE bs eOff
          let nType ← readU8 bs (eOff + 4)
          let nSect ← readU8 bs (eOff + 5)
          let nValue ← readU64LE bs (eOff + 8)
          if nStrx >= strsize then
            throw s!"symbol {si}: n_strx {nStrx} >= strsize {strsize}"
          let (name, len) ← readCString bs (stroff.toNat + nStrx.toNat) strEnd s!"symbol {si}"
          if len < 1 || len > 255 then
            throw s!"symbol {si}: string length {len} not in 1..255"
          if seenSymNames.contains name then
            throw s!"duplicate symbol name '{name}'"
          seenSymNames := seenSymNames.push name
          if (nType &&& 0xfe) == 0x0e then
            if nSect == 0 || nSect.toNat > allSections.size then
              throw s!"symbol '{name}': n_sect {nSect} out of range 1..{allSections.size}"
            let sec := allSections[nSect.toNat - 1]!
            let secEnd ← addU64 sec.addr sec.size s!"symbol '{name}' section end"
            let inRange :=
              if prof.allowEndSymbolValue then
                sec.addr <= nValue && nValue <= secEnd
              else
                sec.addr <= nValue && nValue < secEnd
            if !inRange then
              throw s!"symbol '{name}': n_value {toHex nValue.toNat} outside section {nSect}"
          else if prof.allowStabSymbols && (nType == 0x20 || nType == 0x80) then
            if nSect != 0 || nValue != 0 then
              throw s!"{prof.name} stab symbol '{name}' must have n_sect=0 and n_value=0"
          else
            throw s!"symbol '{name}': invalid n_type {toHex nType.toNat}"
          symMap := symMap.push (name, nType, nSect, nValue)
        for surf in validatedSurfaces do
          match symMap.find? (fun (nm, _, _, _) => nm == surf.shortName) with
          | none => throw s!"surface short_name '{surf.shortName}' missing from symbol table"
          | some (_, nType, nSect, nVal) =>
            if (nType &&& 0xfe) != 0x0e || nSect.toNat != surf.sect.ordinal || nVal != surf.sect.addr then
              throw s!"surface symbol '{surf.shortName}' does not match section ordinal {surf.sect.ordinal} and addr {toHex surf.sect.addr.toNat}"
        -- §8 Validate task stream
        let textBytes ← readSlice bs textSec.offset.toNat textSec.size.toNat
        let tsInfo ← validateTaskStream prog.target textBytes
        -- §4 Validate program descriptor exact byte-for-byte
        if hasScratch && pdSize != progDescScratchSize then
          throw s!"scratch-backed HWX must use 0x8c0 program descriptor, got {toHex pdSize}"
        if !hasScratch && pdSize != progDescLinearSize then
          throw s!"linear HWX must use 0x8a0 program descriptor, got {toHex pdSize}"
        let pdActual ← readSlice bs pdOff pdSize
        let barTableOff ←
          if prof.allowSlot5BarTable then
            let slot5 ← readU64LE pdActual 0x60
            pure (if slot5 != 0 then 0x60 else 0x70)
          else
            pure 0x70
        let records ← readU32LE pdActual 0x860
        if records.toNat < 1 || records.toNat > tsInfo.recordLimit then
          throw s!"program descriptor records {records} out of range 1..{tsInfo.recordLimit}"
        let totalSurfVm := validatedSurfaces.foldl (fun acc s => acc + s.vmSize.toNat) 0
        let (usable?, workHint) ←
          if hasScratch then
            let u ← readU32LE pdActual 0x858
            let scSec := scratchSection?.get!
            if u == 0 || u.toUInt64 > scSec.size then
              throw s!"program descriptor scratch usable {u} out of range 1..{scSec.size}"
            let wh ← readU32LE pdActual 0x8b0
            pure (some u, wh)
          else
            let wh ← readU32LE pdActual 0x890
            pure (none, wh)
        if workHint.toNat > totalSurfVm then
          throw s!"program descriptor work_hint {workHint} exceeds sum of surface vmsizes {totalSurfVm}"
        let pdExpected ← buildProgramDescriptor
          textSec.addr constSec.addr
          (scratchSection?.map (·.addr))
          (validatedSurfaces.map (·.sect.addr))
          (kernSection?.map (·.addr))
          barTableOff
          (textSec.size / 4).toUInt32
          tsInfo.taskCount.toUInt32
          records
          workHint
          usable?
        checkBytesEqual pdActual pdExpected "program descriptor"
        -- §9 Validate relocations
        let mut relocPatches : Array UInt32 := #[]
        if textSec.nreloc > 0 then
          let kSec ← match kernSection? with
            | some k => pure k
            | none => throw "__TEXT,__text has relocations but __KERN_0,__kern_0 is missing"
          if kSec.size == 0 then
            throw "__KERN_0,__kern_0 size must be > 0 for relocations"
          if textSec.nreloc.toNat > textSec.size.toNat / 4 then
            throw s!"relocation count {textSec.nreloc} exceeds text.size / 4"
          for ri in [:textSec.nreloc.toNat] do
            let rOff := textSec.reloff.toNat + ri * 8
            let patch ← readU32LE bs rOff
            let info ← readU32LE bs (rOff + 4)
            if patch.toNat % 4 != 0 || patch.toNat + 4 > textSec.size.toNat then
              throw s!"relocation {ri}: patch offset {toHex patch.toNat} misaligned or out of bounds"
            if relocPatches.contains patch then
              throw s!"relocation {ri}: duplicate patch offset {toHex patch.toNat}"
            if !tsInfo.isPayloadSite patch.toNat then
              throw s!"relocation {ri}: patch offset {toHex patch.toNat} does not target a register-record payload word"
            let rType := info >>> 24
            let rOrd := (info &&& 0xffffff).toNat
            if rType != 7 || rOrd != kSec.ordinal then
              throw s!"relocation {ri}: info {toHex info.toNat} does not match type=7, ordinal={kSec.ordinal}"
            let addend ← readU32LE textBytes patch.toNat
            if addend.toUInt64 >= kSec.size then
              throw s!"relocation {ri}: addend {toHex addend.toNat} >= kernel size {toHex kSec.size.toNat}"
            let _ ← addU64 kSec.addr addend.toUInt64 s!"relocation {ri} target"
            relocPatches := relocPatches.push patch
        pure {
          target := prog.target
          textSection := textSec
          constSection := constSec
          kernelSection := kernSection?
          scratchSection := scratchSection?
          scratchVmSize := scratchVmSize?
          scratchUsable := usable?
          surfaces := validatedSurfaces
          programDescOffset := pdOff
          programDescSize := pdSize
          programDescBytes := pdActual
          barTableOffset := barTableOff
          taskStream := tsInfo
          records := records
          workHint := workHint
          relocCount := textSec.nreloc.toNat
          relocPatchOffsets := relocPatches
          ident := ident?
          noteVersion := noteVer?
        } : Except String HwxInfo) = .ok info ∧
      info.target = prog.target ∧
      info.ident = prog.ident ∧
      info.noteVersion = prog.noteVersion ∧
      info.surfaces.size = prog.surfaces.size ∧
      info.relocPatchOffsets = prog.relocations.map (·.patchOffset) ∧
      Vane.Verify.resolveBarTarget info Vane.Register.barSlotConfigZero = .ok .configZero ∧
      (∀ i, i < prog.surfaces.size →
        Vane.Verify.resolveBarTarget info (prog.barTableSlot + i.toUInt8) = .ok (.surface info.surfaces[i]!)) ∧
      (∀ kSec, info.kernelSection = some kSec →
        Vane.Verify.resolveBarTarget info (prog.barTableSlot + prog.surfaces.size.toUInt8) = .ok (.kernel kSec)) ∧
      (∀ sSec, info.scratchSection = some sSec →
        Vane.Verify.resolveBarTarget info 3 = .ok (.scratch sSec)) := by
  have hB := hwxLayout_basic_bounds prog bs L
  obtain ⟨tsInfo, hTsVal, _, hTsCnt, _, hTsLim, hTsPayEq, hTsSorted⟩ :=
    encodeTaskStream_validateTaskStream_roundTrip prog.target prog.taskStream L.encText L.hEnc
  have hTsPay : ∀ off, (L.encText.payloadSites.map (fun (_, _, _, o) => o)).contains off = true →
      tsInfo.isPayloadSite off = true := by
    intro off hMem
    rw [← hTsPayEq] at hMem
    have hIn : off ∈ tsInfo.payloadSites.toList := Array.mem_toList_iff.mpr (Array.contains_iff_mem.mp hMem)
    rw [List.mem_iff_getElem] at hIn
    rcases hIn with ⟨idx, hIdx, hAt⟩
    have hIdxSz : idx < tsInfo.payloadSites.size := by simpa using hIdx
    have hGet : tsInfo.payloadSites[idx]! = off := by rw [getElem!_pos tsInfo.payloadSites idx hIdxSz]; exact hAt
    rw [← hGet]
    exact isPayloadSite_of_mem_sorted tsInfo idx hTsSorted hIdxSz
  have hSym := validateHwx_symtab_ok prog bs L allSections validatedSurfaces hAllSecSz hAllSecSurf hValSurfSz
    (fun i hi => hValSurfAt i hi)
  have hTFOU32 : L.textFileOff.toUInt32.toNat = L.textFileOff :=
    u32_toNat_of_le _ (by unfold maxFileSize maxU32Nat at *; omega)
  have hEncU64 : L.encText.bytes.size.toUInt64.toNat = L.encText.bytes.size :=
    u64_toNat_of_le _ (by unfold maxTextSize maxU64Nat at *; omega)
  have hTextSlice : readSlice bs textSec.offset.toNat textSec.size.toNat = .ok L.encText.bytes := by
    rw [hText.2.2.1, hText.2.1, hTFOU32, hEncU64]
    exact chunkAt_readSlice_full L.hPayloads.1
  have hPd := validateHwx_progDesc_ok prog bs L textSec constSec kernSection? scratchSection?
    validatedSurfaces tsInfo ⟨hText.1, hText.2.1⟩ hConst hKern hScIsSome hScAddr hScSize hSurfAddrs hSurfVmSum
    ⟨hTsCnt, hTsLim⟩
  have hRelOffLe : L.reloff ≤ bs.size := by
    have hRS := L.hOffsets.2.2.2.2.2.1; dsimp only at hRS
    cases hR : prog.relocations.isEmpty <;> simp [hR] at hRS <;> omega
  have hRelOffU32 : L.reloff.toUInt32.toNat = L.reloff :=
    u32_toNat_of_le _ (by unfold maxFileSize maxU32Nat at *; omega)
  have hRelCntLe : prog.relocations.size ≤ maxTextSize / 4 := by
    cases hR : prog.relocations.isEmpty with
    | true =>
      have : prog.relocations.size = 0 := by
        simp only [Array.isEmpty, decide_eq_true_eq] at hR; exact hR
      omega
    | false => rcases L.hRelocsValid (by simp [hR]) with ⟨_, _, _, _, hCnt, _, _⟩; omega
  have hRelCntU32 : prog.relocations.size.toUInt32.toNat = prog.relocations.size :=
    u32_toNat_of_le _ (by unfold maxTextSize maxU32Nat at *; omega)
  have hRelOk : ∀ {γ : Type} (K : Array UInt32 → Except String γ) (y : γ),
      K (prog.relocations.map (·.patchOffset)) = .ok y →
      (do
        let mut relocPatches : Array UInt32 := #[]
        if textSec.nreloc > 0 then
          let kSec ← match kernSection? with
            | some k => pure k
            | none => throw "__TEXT,__text has relocations but __KERN_0,__kern_0 is missing"
          if kSec.size == 0 then
            throw "__KERN_0,__kern_0 size must be > 0 for relocations"
          if textSec.nreloc.toNat > textSec.size.toNat / 4 then
            throw s!"relocation count {textSec.nreloc} exceeds text.size / 4"
          for ri in [:textSec.nreloc.toNat] do
            let rOff := textSec.reloff.toNat + ri * 8
            let patch ← readU32LE bs rOff
            let info ← readU32LE bs (rOff + 4)
            if patch.toNat % 4 != 0 || patch.toNat + 4 > textSec.size.toNat then
              throw s!"relocation {ri}: patch offset {toHex patch.toNat} misaligned or out of bounds"
            if relocPatches.contains patch then
              throw s!"relocation {ri}: duplicate patch offset {toHex patch.toNat}"
            if !tsInfo.isPayloadSite patch.toNat then
              throw s!"relocation {ri}: patch offset {toHex patch.toNat} does not target a register-record payload word"
            let rType := info >>> 24
            let rOrd := (info &&& 0xffffff).toNat
            if rType != 7 || rOrd != kSec.ordinal then
              throw s!"relocation {ri}: info {toHex info.toNat} does not match type=7, ordinal={kSec.ordinal}"
            let addend ← readU32LE L.encText.bytes patch.toNat
            if addend.toUInt64 >= kSec.size then
              throw s!"relocation {ri}: addend {toHex addend.toNat} >= kernel size {toHex kSec.size.toNat}"
            let _ ← addU64 kSec.addr addend.toUInt64 s!"relocation {ri} target"
            relocPatches := relocPatches.push patch
        K relocPatches : Except String γ) = .ok y := by
    intro γ K y hKy
    dsimp only
    cases hRE : prog.relocations.isEmpty with
    | true =>
      have hSz0 : prog.relocations.size = 0 := by
        simp only [Array.isEmpty, decide_eq_true_eq] at hRE; exact hRE
      have hNR0 : textSec.nreloc = 0 := by rw [hText.2.2.2.2, hSz0]; rfl
      have hMap0 : prog.relocations.map (·.patchOffset) = #[] := by
        apply Array.ext
        · simp [hSz0]
        · intro i h1 _; simp [hSz0] at h1
      rw [hMap0] at hKy
      rw [hNR0]; exact hKy
    | false =>
      have hNE : (!prog.relocations.isEmpty) = true := by simp [hRE]
      have hSzPos : 0 < prog.relocations.size := by
        unfold Array.isEmpty at hRE; rw [decide_eq_false_iff_not] at hRE; omega
      have hGt0 : textSec.nreloc > 0 := by
        show (0 : UInt32).toNat < textSec.nreloc.toNat
        rw [hText.2.2.2.2, hRelCntU32]; exact hSzPos
      rcases L.hRelocsValid hNE with ⟨kb, kAddr, hKb, hKAddr, hRCnt, _, _⟩
      have hKSp := L.hKernSpec; unfold KernLayoutSpec at hKSp
      cases hKO : L.kernOrdinal? with
      | none => simp [hKb, hKAddr, hKO] at hKSp
      | some kOrd =>
        simp only [hKb, hKAddr, hKO] at hKSp
        obtain ⟨kSec, hKSecEq, hKSecA, hKSecSz, hKSecOrd⟩ := hKernFull kb kAddr kOrd hKb hKAddr hKO
        have hKbU64 : kb.size.toUInt64.toNat = kb.size :=
          u64_toNat_of_le _ (by have := hKSp.2.1; unfold maxSegmentVmSize maxU64Nat at *; omega)
        have hKNe0 : (kSec.size == 0) = false := by
          rw [beq_eq_false_iff_ne]; intro h0
          have := congrArg UInt64.toNat h0; rw [hKSecSz, hKbU64, UInt64.toNat_zero] at this
          have := hKSp.1; omega
        have hRelLoop := validateHwx_relocs_ok prog bs L tsInfo hTsPay kSec kb kAddr kOrd hKb hKAddr hKO
          ⟨hKSecA, hKSecSz, hKSecOrd⟩ hNE
        refine hwx_if_pos_ok hGt0 ?_
        rw [hKSecEq]
        refine except_bind_ok_intro (a := kSec) rfl ?_
        refine hwx_if_neg_ok (by simp [hKNe0]) ?_
        refine hwx_if_neg_ok (by rw [hText.2.2.2.2, hText.2.1, hRelCntU32, hEncU64]; omega) ?_
        rw [hText.2.2.2.2, hText.2.1, hText.2.2.2.1, hRelCntU32, hEncU64, hRelOffU32,
          Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
        refine except_bind_ok_intro hRelLoop ?_
        exact hKy
  let infoOut : HwxInfo := {
    target := prog.target
    textSection := textSec
    constSection := constSec
    kernelSection := kernSection?
    scratchSection := scratchSection?
    scratchVmSize := scratchVmSize?
    scratchUsable := prog.scratch.map (·.usable)
    surfaces := validatedSurfaces
    programDescOffset := L.progDescOff
    programDescSize := L.progDesc.size
    programDescBytes := L.progDesc
    barTableOffset := L.barTableOffset
    taskStream := tsInfo
    records := L.encText.recordCount.toUInt32
    workHint := L.workHint
    relocCount := textSec.nreloc.toNat
    relocPatchOffsets := prog.relocations.map (·.patchOffset)
    ident := ident?
    noteVersion := noteVer?
  }
  have hBar := resolveBarTarget_of_hwxLayout prog bs L infoOut rfl hValSurfSz
    (fun i hi => (hValSurfAt i hi).2.2) hKernAddr hScAddrEach
  refine ⟨infoOut, ?_, rfl, hIdent, hNote, hValSurfSz, rfl, hBar.1, hBar.2.1, hBar.2.2.1, hBar.2.2.2⟩
  -- Step §6 directly using `hSym` + `hwx_bind_bind_ok` (zero continuation rewriting!)
  have hStrOffU32 : L.stroff.toUInt32.toNat = L.stroff :=
    u32_toNat_of_le _ (by unfold maxFileSize maxU32Nat at *; omega)
  have hFirstByte : readU8 bs L.stroff.toUInt32.toNat = .ok 0 := by
    rw [hStrOffU32]
    have hStrPos : 1 ≤ L.strtab.size := L.hOffsets.2.2.2.2.2.2.2.2.2.2.1
    have hStr0 : L.strtab.get! 0 = 0 := L.hOffsets.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hCStr := L.hPayloads.2.2.2.2.2
    have hRd := chunkAt_readU8 hCStr (p := 0) (by omega)
    rw [Nat.add_zero] at hRd
    rw [hRd]
    unfold readU8
    simp [show ¬ (0 ≥ L.strtab.size) by omega, hStr0]; rfl
  dsimp only
  dsimp only at hSym
  rw [hFirstByte] at hSym
  simp only [hwx_ok_bind, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hSym
  rw [hwx_bind_pure_unit] at hSym
  refine except_bind_ok_intro hFirstByte ?_
  refine hwx_if_neg_ok (by decide) ?_
  refine hwx_bind_bind_ok hSym ?_
  -- Step §8
  refine except_bind_ok_intro hTextSlice ?_
  refine except_bind_ok_intro hTsVal ?_
  -- Step §4 directly using `buildProgramDescriptor_spec` (fast head-stepping!)
  have hBarOff : L.barTableOffset = 0x60 ∨ L.barTableOffset = 0x70 := by
    rcases L.hBarSlot with ⟨_, h⟩ | ⟨_, h, _⟩
    · exact Or.inr h
    · exact Or.inl h
  obtain ⟨pdB, hPdEq, hPdSz, _, _, _, _, hPdBar, hPd60Zero, _, hPd858, hPd860, hPd890, hPd8b0⟩ :=
    buildProgramDescriptor_spec L.textVmAddr L.constVmAddr L.scratchVmAddr? L.surfVmAddrs L.kernVmAddr?
      L.barTableOffset (L.encText.bytes.size / 4).toUInt32 L.encText.taskCount.toUInt32
      L.encText.recordCount.toUInt32 L.workHint (prog.scratch.map (·.usable)) hBarOff
  rw [L.hProgDesc, Except.ok.injEq] at hPdEq
  subst hPdEq
  have hScSame : L.scratchVmAddr?.isSome = prog.scratch.isSome := by
    have hS := L.hScratchSpec; unfold ScratchLayoutSpec at hS
    cases h1 : prog.scratch <;> cases h2 : L.scratchVmSize? <;> cases h3 : L.scratchVmAddr? <;> simp [h1, h2, h3] at hS ⊢
  have hPdSlice : readSlice bs L.progDescOff L.progDesc.size = .ok L.progDesc :=
    chunkAt_readSlice_full L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hRecU32 : L.encText.recordCount.toUInt32.toNat = L.encText.recordCount := by
    have hR := L.hRecBounds
    have hCh := encodeTaskStream_produces_chain prog.target prog.taskStream L.encText L.hEnc
    rcases hCh.2.2.2.2.2.2.2.2.2 with ⟨ts, tasksEnd, _, hChain, hFinSz, _⟩
    have hLimLe := taskLayoutsChain_recordLimit_le hChain
    have hTasksLe : tasksEnd ≤ L.encText.bytes.size := by rw [hFinSz]; exact Nat.le_add_right _ _
    have hLimBound : L.encText.recordLimit ≤ maxU32Nat := by unfold maxTextSize maxU32Nat at *; omega
    exact u32_toNat_of_le _ (by omega)
  have hTextDiv : (textSec.size / 4).toUInt32 = (L.encText.bytes.size / 4).toUInt32 := by
    rw [hText.2.1]
    apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    show (L.encText.bytes.size.toUInt64 / 4).toUInt32.toNat = (L.encText.bytes.size / 4).toUInt32.toNat
    simp [UInt64.toUInt32, UInt64.toNat_div, hEncU64]
  refine hwx_if_neg_ok (by rw [hScIsSome, hPdSz, hScSame]; cases prog.scratch.isSome <;> decide) ?_
  refine hwx_if_neg_ok (by rw [hScIsSome, hPdSz, hScSame]; cases prog.scratch.isSome <;> decide) ?_
  refine except_bind_ok_intro hPdSlice ?_
  have hBarEval :
      (if prog.target.profile.allowSlot5BarTable then do
          let slot5 ← readU64LE L.progDesc 0x60
          pure (if slot5 != 0 then 0x60 else 0x70)
        else pure 0x70 : Except String Nat) = .ok L.barTableOffset := by
    rcases L.hBarSlot with ⟨_, h70⟩ | ⟨_, h60, hAllow5⟩
    · cases prog.target.profile.allowSlot5BarTable
      · simp [h70]; rfl
      · simp only [↓reduceIte]
        refine except_bind_ok_intro (hPd60Zero h70) ?_
        simp [h70]; rfl
    · simp only [hAllow5, ↓reduceIte]
      have hSurf0 := hPdBar 0 (by omega)
      have h0Lt : 0 < L.surfVmAddrs.size := by have := L.hArrSz; have := L.hSurfCnt; omega
      simp only [h60, Nat.mul_zero, Nat.add_zero, h0Lt, ↓reduceIte] at hSurf0
      have hNe0 : (L.surfVmAddrs[0]! != 0) = true := by
        rw [bne_iff_ne]; intro h0
        have h1 : L.surfVmAddrs[0]!.toNat = 0 := congrArg UInt64.toNat h0
        have h2 := (L.hSurfVmBase 0 (by have := L.hSurfCnt; omega)).1
        have h3 := L.hTextVm.1
        have hSum0 : ((List.range' 0 0).map (fun j => L.allocSizes[j]!.toNat)).sum = 0 := rfl
        rw [hSum0, h3] at h2; unfold pageSize at h2; omega
      refine except_bind_ok_intro hSurf0 ?_
      simp [hNe0, h60]; rfl
  refine hwx_ite_bind_join hBarEval ?_
  refine except_bind_ok_intro hPd860 ?_
  refine hwx_if_neg_ok (by
    rw [hRecU32, hTsLim]; simp only [Bool.or_eq_true, decide_eq_true_eq]
    have := L.hRecBounds; omega) ?_
  have hBuildPd : buildProgramDescriptor textSec.addr constSec.addr
      (scratchSection?.map (·.addr)) (validatedSurfaces.map (·.sect.addr)) (kernSection?.map (·.addr))
      L.barTableOffset (textSec.size / 4).toUInt32 tsInfo.taskCount.toUInt32
      L.encText.recordCount.toUInt32 L.workHint (prog.scratch.map (·.usable)) = .ok L.progDesc := by
    rw [hText.1, hConst, hScAddr, hSurfAddrs, hKern, hTextDiv, hTsCnt]; exact L.hProgDesc
  have hWh : ¬ (L.workHint.toNat > validatedSurfaces.foldl (fun acc s => acc + s.vmSize.toNat) 0) := by
    rw [hSurfVmSum]; have := L.hWorkHint; omega
  cases hS : prog.scratch with
  | none =>
    have hScN : scratchSection?.isSome = false := by rw [hScIsSome, hS]; rfl
    have hVaN : L.scratchVmAddr?.isNone = true := by
      have hSp := L.hScratchSpec; unfold ScratchLayoutSpec at hSp
      cases h1 : L.scratchVmSize? <;> cases h2 : L.scratchVmAddr? <;> simp [hS, h1, h2] at hSp ⊢
    rw [hS] at hBuildPd
    simp only [hScN, Bool.false_eq_true, ↓reduceIte]
    refine except_bind_ok_intro (hPd890 hVaN) ?_
    refine hwx_pure_bind_ok ?_
    refine hwx_if_neg_ok hWh ?_
    refine except_bind_ok_intro hBuildPd ?_
    refine except_bind_ok_intro (checkBytesEqual_self L.progDesc "program descriptor") ?_
    exact hRelOk (fun r => pure { infoOut with relocPatchOffsets := r, scratchUsable := none }) infoOut
      (by simp only [infoOut, hS]; rfl)
  | some sc =>
    have hScT : scratchSection?.isSome = true := by rw [hScIsSome, hS]; rfl
    have hVaT : L.scratchVmAddr?.isSome = true := by rw [hScSame, hS]; rfl
    cases hSSec : scratchSection? with
    | none => simp [hSSec] at hScT
    | some sSec =>
      have hSzEq := hScSize sc sSec hS hSSec
      have hScSp := L.hScratchSpec; unfold ScratchLayoutSpec at hScSp
      cases h1 : L.scratchVmSize? <;> cases h2 : L.scratchVmAddr? <;> simp [hS, h1, h2] at hScSp
      have h858' : readU32LE L.progDesc 0x858 = .ok sc.usable := by simpa [hVaT, hS] using hPd858
      rw [hS] at hBuildPd
      simp only [Option.isSome_some, ↓reduceIte]
      refine except_bind_ok_intro h858' ?_
      refine hwx_if_neg_ok (by
        simp only [Option.get!_some, hSzEq, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or]
        exact ⟨hScSp.2.2.1, Nat.not_lt.mpr hScSp.2.2.2.1⟩) ?_
      refine except_bind_ok_intro (hPd8b0 hVaT) ?_
      refine hwx_pure_bind_ok ?_
      refine hwx_if_neg_ok hWh ?_
      rw [hSSec] at hBuildPd
      refine except_bind_ok_intro hBuildPd ?_
      refine except_bind_ok_intro (checkBytesEqual_self L.progDesc "program descriptor") ?_
      exact hRelOk (fun r => pure { infoOut with relocPatchOffsets := r, scratchUsable := some sc.usable, scratchSection := some sSec })
          infoOut
        (by simp only [infoOut, hS, hSSec]; rfl)

end Vane.Proofs.C5HwxRoundTrip
