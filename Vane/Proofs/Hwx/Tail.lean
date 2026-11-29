import Vane.Proofs.Hwx.GenericCopy

/-!
# Tail of `validateHwx` (generic-copy form)

Adaptation of `validateHwx_tail_ok` to `tailG` (the exact tail of `Vane.Hwx.validateHwx`, including the
program-descriptor location match), with additional agreement conjuncts.
-/

namespace Vane.Proofs.HwxRoundTrip

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify

private local instance : Inhabited RelocationSpec := ⟨{ patchOffset := 0 }⟩

/-- The `__TEXT,__text` section of an emitted container holds exactly the encoded task stream. -/
theorem hwxLayout_text_slice (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)
    (textSec : SectionInfo) (hSize : textSec.size = L.encText.bytes.size.toUInt64)
    (hOff : textSec.offset = L.textFileOff.toUInt32) :
    readSlice bs textSec.offset.toNat textSec.size.toNat = .ok L.encText.bytes := by
  have hB := hwxLayout_basic_bounds prog bs L
  have hTFOU32 : L.textFileOff.toUInt32.toNat = L.textFileOff :=
    u32_toNat_of_le _ (by unfold maxFileSize maxU32Nat at *; omega)
  have hEncU64 : L.encText.bytes.size.toUInt64.toNat = L.encText.bytes.size :=
    u64_toNat_of_le _ (by unfold maxTextSize maxU64Nat at *; omega)
  rw [hOff, hSize, hTFOU32, hEncU64]
  exact chunkAt_readSlice_full L.hPayloads.1

/-- Complete tail of `validateHwx` (generic-copy form `tailG`) (lines 1248–1398: §6 symtab, §8 task stream, §4 program descriptor,
    §9 relocations, `HwxInfo` assembly, and `Vane.Verify.resolveBarTarget` preservation). -/
theorem tailG_ok (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)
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
      tailG bs prog.target prof symoff nsyms stroff strsize allSections validatedSurfaces textSec constSec
        kernSection? scratchSection? scratchVmSize? (some (pdOff, pdSize)) hasScratch ident? noteVer? = .ok info ∧
      info.surfaces = validatedSurfaces ∧ info.kernelSection = kernSection? ∧ info.scratchSection = scratchSection? ∧
      info.scratchUsable = prog.scratch.map (·.usable) ∧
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
        Vane.Verify.resolveBarTarget info 3 = .ok (.scratch sSec)) ∧
      info.textSection = textSec := by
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
  have hEncU64 : L.encText.bytes.size.toUInt64.toNat = L.encText.bytes.size :=
    u64_toNat_of_le _ (by unfold maxTextSize maxU64Nat at *; omega)
  have hTextSlice := hwxLayout_text_slice prog bs L textSec hText.2.1 hText.2.2.1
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
  refine ⟨infoOut, ?_, rfl, rfl, rfl, rfl, rfl, hIdent, hNote, hValSurfSz, rfl, hBar.1, hBar.2.1, hBar.2.2.1, hBar.2.2.2, rfl⟩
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
  unfold tailG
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
  refine hwx_pure_bind_ok ?_
  dsimp only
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

end Vane.Proofs.HwxRoundTrip
