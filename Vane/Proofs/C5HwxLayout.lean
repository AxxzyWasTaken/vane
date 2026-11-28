import Vane.Proofs.C5HwxLayoutLoops

/-!
# Sub-Milestone C5b — `emitHwx_produces_layout`
-/

namespace Vane.Proofs.C5HwxRoundTrip

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify

private local instance : Inhabited RelocationSpec := ⟨{ patchOffset := 0 }⟩

set_option maxHeartbeats 800000 in
theorem emitHwx_produces_layout (prog : HwxProgram) (bs : ByteArray)
    (hEmit : emitHwx prog = .ok bs) : Nonempty (HwxLayout prog bs) := by
  unfold emitHwx at hEmit
  -- Step 1: basic checks (noteVersion, barTableSlot, constants, surfaces.size)
  obtain ⟨hNoteBad, hEmit⟩ := except_if_throw_ok_elim hEmit
  have hNoteBadF := Bool.eq_false_iff.mpr hNoteBad
  have hNoteAllow : prog.noteVersion.isSome → prog.target.profile.allowNoteVersion = true := by
    intro hSome
    simp only [hSome, Bool.true_and, Bool.not_eq_false'] at hNoteBadF
    exact hNoteBadF
  obtain ⟨barTableOffset, hBarSlot, hEmit⟩ := except_barSlot_step hEmit
  obtain ⟨hConstEmpty, hEmit⟩ := except_if_throw_ok_elim hEmit
  have hConstPos : 0 < prog.constants.size := by
    have hF := Bool.eq_false_iff.mpr hConstEmpty
    cases hC : prog.constants with
    | mk d =>
      rw [hC] at hF
      simp only [ByteArray.isEmpty, ByteArray.size, beq_eq_false_iff_ne] at hF ⊢
      omega
  obtain ⟨hSurfBad, hEmit⟩ := except_if_throw_ok_elim hEmit
  have hSurfCnt : 2 ≤ prog.surfaces.size ∧ prog.surfaces.size ≤ 4 := by
    have hF := Bool.eq_false_iff.mpr hSurfBad
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hF; omega
  -- Step 2: Surface validation loop
  obtain ⟨⟨inputCount, outputCount, seenShort, seenSym, surfacePlans⟩, hSurfFor, hEmit⟩ := except_bind_ok_elim hEmit
  have hSurfLoop : ((do
      let mut inputCount := 0
      let mut outputCount := 0
      let mut seenShort : Array String := #[]
      let mut seenSym : Array String := #[]
      let mut surfacePlans : Array (SurfaceSpec × UInt64 × UInt64 × UInt64) := #[]
      for i in [:prog.surfaces.size] do
        let s := prog.surfaces[i]!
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
      .ok (inputCount, outputCount, seenShort, seenSym, surfacePlans) := by
    exact congrArg (fun x => x >>= fun v => pure v) hSurfFor |>.trans rfl
  obtain ⟨hPlansSz, hInEq, hOutEq, hPlansSpec, hShortNd, hSymNd⟩ :=
    emitHwx_surfVal_loop_spec prog.surfaces inputCount outputCount seenShort seenSym surfacePlans hSurfLoop
  obtain ⟨hInBad, hEmit⟩ := except_if_throw_ok_elim hEmit
  obtain ⟨hOutBad, hEmit⟩ := except_if_throw_ok_elim hEmit
  have hInOutCnt : (prog.surfaces.toList.countP (fun s => s.direction == .input)) ≥ 1 ∧
      (prog.surfaces.toList.countP (fun s => s.direction == .output)) = 1 := by
    have ho : outputCount = 1 := by simpa using Bool.eq_false_iff.mpr hOutBad
    omega
  -- Step 3: encodeTaskStream
  obtain ⟨encText, hEnc, hEmit⟩ := except_bind_ok_elim hEmit
  obtain ⟨hRecBad, hEmit⟩ := except_if_throw_ok_elim hEmit
  have hRecBounds : 1 ≤ encText.recordCount ∧ encText.recordCount ≤ encText.recordLimit := by
    have hF := Bool.eq_false_iff.mpr hRecBad
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at hF; omega
  -- Step 4: kernel & scratch validation
  obtain ⟨hKernEq, hEmit⟩ := beta_abstract
    (f := fun (__do_jp : Option ByteArray → Except String ByteArray) =>
      match prog.kernel with
      | none => do let kernelBytes? ← pure none; __do_jp kernelBytes?
      | some kb => do
        if kb.isEmpty || kb.size > maxSegmentVmSize then
          throw s!"kernel size {kb.size} must be in 1..{maxSegmentVmSize}"
        let kernelBytes? ← pure (some kb)
        __do_jp kernelBytes?)
    hEmit
    (P := fun k => (∀ kb, prog.kernel = some kb → 0 < kb.size ∧ kb.size ≤ maxSegmentVmSize) ∧ k prog.kernel = .ok bs)
    (fun k hk => by
      clear hEmit
      cases hK : prog.kernel with
      | none => exact ⟨(fun _ h => by cases h), by simpa [hK, pure, Except.pure, bind, Except.bind] using hk⟩
      | some kb =>
        rw [hK] at hk
        obtain ⟨hBad, hk⟩ := except_if_throw_ok_elim hk
        have hF := Bool.eq_false_iff.mpr hBad
        simp only [Bool.or_eq_false_iff, ByteArray.isEmpty, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hF
        exact ⟨(fun kb' h => by cases h; omega), by simpa [pure, Except.pure, bind, Except.bind] using hk⟩)
  obtain ⟨scratchPlan?, hScratchOk, hEmit⟩ := beta_abstract
    (f := fun (__do_jp : Option (ScratchSpec × UInt64) → Except String ByteArray) =>
      match prog.scratch with
      | none => do let scratchPlan? ← pure none; __do_jp scratchPlan?
      | some sc => do
        if sc.size == 0 || sc.size.toNat > maxSegmentVmSize then
          throw s!"scratch size {sc.size} must be in 1..{maxSegmentVmSize}"
        if sc.usable == 0 || sc.usable.toUInt64 > sc.size then
          throw s!"scratch usable {sc.usable} must satisfy 0 < usable <= {sc.size}"
        let defaultVm ← alignUpU64 sc.size pageSize.toUInt64
        let vmSize := sc.vmSize.getD defaultVm
        if vmSize == 0 || vmSize.toNat % pageSize != 0 || vmSize.toNat > maxSegmentVmSize || sc.size > vmSize then
          throw s!"scratch vmSize {vmSize} must be 16 KiB aligned, >= size, and <= 256 MiB"
        let scratchPlan? ← pure (some (sc, vmSize))
        __do_jp scratchPlan?)
    hEmit
    (P := fun k =>
      ∃ sp, (match prog.scratch, sp with
        | none, none => True
        | some sc, some (sc', scVm) =>
          sc' = sc ∧ sc.size ≠ 0 ∧ sc.size.toNat ≤ maxSegmentVmSize ∧
          sc.usable ≠ 0 ∧ sc.usable.toUInt64 ≤ sc.size ∧
          scVm ≠ 0 ∧ scVm.toNat % pageSize = 0 ∧ scVm.toNat ≤ maxSegmentVmSize ∧ sc.size ≤ scVm
        | _, _ => False) ∧ k sp = .ok bs)
    (fun k hk => by
      clear hEmit
      cases hS : prog.scratch with
      | none => exact ⟨none, trivial, by simpa [hS, pure, Except.pure, bind, Except.bind] using hk⟩
      | some sc =>
        rw [hS] at hk
        obtain ⟨h1, hk⟩ := except_if_throw_ok_elim hk
        obtain ⟨h2, hk⟩ := except_if_throw_ok_elim hk
        obtain ⟨defVm, _, hk⟩ := except_bind_ok_elim hk
        let scVm := sc.vmSize.getD defVm
        obtain ⟨h3, hk⟩ := except_if_throw_ok_elim hk
        have h1F := Bool.eq_false_iff.mpr h1
        have h2F := Bool.eq_false_iff.mpr h2
        have h3F := Bool.eq_false_iff.mpr h3
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq, decide_eq_false_iff_not] at h1F h2F h3F
        exact ⟨some (sc, scVm),
          ⟨rfl, h1F.1, by omega, h2F.1, UInt64.not_lt.mp h2F.2,
           h3F.1.1.1, h3F.1.1.2, by dsimp only [scVm]; omega, UInt64.not_lt.mp h3F.2⟩,
          by simpa [scVm, pure, Except.pure, bind, Except.bind] using hk⟩)
  have hScratchIsSome : scratchPlan?.isSome = prog.scratch.isSome := by
    cases hS : prog.scratch <;> cases hP : scratchPlan? <;> simp [hS, hP] at hScratchOk ⊢
  -- Segment/section limits
  obtain ⟨hSegGt, hEmit⟩ := except_if_throw_ok_elim hEmit
  obtain ⟨_, hEmit⟩ := except_if_throw_ok_elim hEmit
  -- Step 5: VM cursor for scratch, __TEXT, __KERN_0
  extract_lets -underBinder +onlyGivenNames vmC5 scA5 nO5 jp5 at hEmit
  obtain ⟨textVmAddr, scratchVmAddr?, ordAfterSc, hScAddrOk, hEmit'⟩ :
      ∃ (textVmAddr : UInt64) (scratchVmAddr? : Option UInt64) (ordAfterSc : Nat),
        ScratchVmPost prog.scratch scratchPlan? textVmAddr scratchVmAddr? ordAfterSc ∧
        jp5 () textVmAddr scratchVmAddr? ordAfterSc = .ok bs := by
    clear_value jp5
    rcases Option.eq_none_or_eq_some prog.scratch with hS | ⟨sc, hS⟩ <;>
      rcases Option.eq_none_or_eq_some scratchPlan? with hP | ⟨⟨sc', scVm⟩, hP⟩
    · rw [hS] at hScratchOk ⊢; rw [hP] at hScratchOk hEmit ⊢
      exact ⟨pageSize.toUInt64, none, 1, ⟨rfl, rfl, trivial⟩, hEmit⟩
    · rw [hS, hP] at hScratchOk; cases hScratchOk
    · rw [hS, hP] at hScratchOk; cases hScratchOk
    · rw [hS] at hScratchOk ⊢; rw [hP] at hScratchOk hEmit ⊢
      obtain ⟨vm1, hAdd, hEmit⟩ := except_bind_ok_elim hEmit
      have hEl := addU64_eq_ok_elim hAdd
      exact ⟨vm1, some pageSize.toUInt64, 2, ⟨by rw [hEl.2.2]; rfl, rfl, hScratchOk.1, rfl⟩, hEmit⟩
  dsimp -zeta -zetaHave only [jp5] at hEmit'; clear jp5 vmC5 scA5 nO5 hEmit; have hEmit := hEmit'; clear hEmit'
  let constRelOff := alignUp encText.bytes.size 64
  let textFileSize := constRelOff + prog.constants.size
  let textVmSize := alignUp textFileSize pageSize
  obtain ⟨hTxtGt, hEmit⟩ := except_if_throw_ok_elim hEmit
  obtain ⟨constVmAddr, hConstAdd, hEmit⟩ := except_bind_ok_elim hEmit
  obtain ⟨vmAfterText, hTxtAdd, hEmit⟩ := except_bind_ok_elim hEmit
  have hConstAddEl := addU64_eq_ok_elim hConstAdd
  have hTxtAddEl := addU64_eq_ok_elim hTxtAdd
  have hConstRelLe : constRelOff ≤ maxU64Nat := by
    have := alignUp_ge_local textFileSize pageSize
    dsimp only [constRelOff, textFileSize, textVmSize] at this hTxtGt ⊢
    unfold maxSegmentVmSize maxU64Nat at *; omega
  have hTxtVmLe : textVmSize ≤ maxU64Nat := by
    dsimp only [textVmSize, textFileSize, constRelOff] at hTxtGt ⊢
    unfold maxSegmentVmSize maxU64Nat at *; omega
  have hConstVmNat : constVmAddr.toNat = textVmAddr.toNat + constRelOff := by
    rw [hConstAddEl.2.2, u64_toNat_of_le _ hConstRelLe]
  have hVmAfterTextNat : vmAfterText.toNat = textVmAddr.toNat + textVmSize := by
    rw [hTxtAddEl.2.2, u64_toNat_of_le _ hTxtVmLe]
  -- Optional __KERN_0 layout
  extract_lets -underBinder +onlyGivenNames vmC5b nO5b kA5b kO5b kS5b jp5b at hEmit
  obtain ⟨vmAfterKern, ordAfterKern, kernVmAddr?, kernOrdinal?, kernVmSize, hKernSpecAll, hEmit'⟩ :
      ∃ (vmAfterKern : UInt64) (ordAfterKern : Nat) (kernVmAddr? : Option UInt64) (kernOrdinal? : Option Nat) (kernVmSize : Nat),
        KernVmPost prog.kernel textVmAddr textVmSize prog.scratch.isSome vmAfterKern ordAfterKern kernVmAddr? kernOrdinal? kernVmSize ∧
        jp5b () vmAfterKern ordAfterKern kernVmAddr? kernOrdinal? kernVmSize = .ok bs := by
    clear_value jp5b
    rcases Option.eq_none_or_eq_some prog.kernel with hK | ⟨kb, hK⟩
    · rw [hK] at hEmit ⊢
      refine ⟨vmAfterText, ordAfterSc + 2, none, none, 0, ⟨by omega, ?_, rfl⟩, hEmit⟩
      unfold ScratchVmPost at hScAddrOk
      cases hS : prog.scratch <;> cases hP : scratchPlan? <;> simp [hS, hP] at hScratchOk hScAddrOk ⊢ <;> omega
    · rw [hK] at hEmit ⊢
      obtain ⟨hKgt, hEmit⟩ := except_if_throw_ok_elim hEmit
      obtain ⟨vm1, hAdd, hEmit⟩ := except_bind_ok_elim hEmit
      have hKAddEl := addU64_eq_ok_elim hAdd
      have hKszLe : alignUp kb.size pageSize ≤ maxU64Nat := by unfold maxSegmentVmSize maxU64Nat at *; omega
      have hKbB := hKernEq kb hK
      have hOrdSc : ordAfterSc = if prog.scratch.isSome then 2 else 1 := by
        unfold ScratchVmPost at hScAddrOk
        cases hS : prog.scratch <;> cases hP : scratchPlan? <;> simp [hS, hP] at hScratchOk hScAddrOk ⊢
        · exact hScAddrOk.2.1
        · exact hScAddrOk.2.1
      exact ⟨vm1, ordAfterSc + 2 + 1, some vmAfterText, some (ordAfterSc + 2), alignUp kb.size pageSize,
        ⟨by rw [hKAddEl.2.2, u64_toNat_of_le _ hKszLe, hVmAfterTextNat],
         by rw [hOrdSc]; cases prog.scratch <;> rfl,
         hKbB.1, hKbB.2, rfl, by omega, hVmAfterTextNat, by rw [hOrdSc]; cases prog.scratch <;> rfl⟩, hEmit⟩
  dsimp -zeta -zetaHave only [jp5b] at hEmit'; clear jp5b vmC5b nO5b kA5b kO5b kS5b hEmit; have hEmit := hEmit'; clear hEmit'
  have hVmAfterKernNat := hKernSpecAll.1
  have hOrdAfterKern := hKernSpecAll.2.1
  have hKernSpec := hKernSpecAll.2.2
  -- Step 6: Surface VM assignment loop
  obtain ⟨⟨vmFinal, ordFinal, surfVmAddrs, surfOrdinals, totalSurfVmSize⟩, hVmLoop, hEmit⟩ := except_bind_ok_elim hEmit
  obtain ⟨hAddrSz, hOrdSz, hTotSurfEq, hSurfVmAll⟩ :=
    emitHwx_surfVm_loop_spec surfacePlans vmAfterKern ordAfterKern vmFinal ordFinal surfVmAddrs surfOrdinals totalSurfVmSize hVmLoop
  obtain ⟨hNgGt, hEmit⟩ := except_if_throw_ok_elim hEmit
  have hNonGuardVm : (match scratchPlan?.map (·.2) with | some v => v.toNat | none => 0) +
      textVmSize + kernVmSize + totalSurfVmSize ≤ maxTotalNonGuardVmSize := by
    have hA1 : (match scratchPlan? with | some (_, v) => alignUp v.toNat pageSize | none => 0) =
        (match scratchPlan?.map (·.2) with | some v => v.toNat | none => 0) := by
      cases hS : prog.scratch <;> cases hP : scratchPlan? <;> simp [hS, hP] at hScratchOk ⊢
      exact alignUp_id_of_dvd _ pageSize hScratchOk.2.2.2.2.2.2.1
    have hA2 : alignUp textVmSize pageSize = textVmSize :=
      alignUp_id_of_dvd textVmSize pageSize (alignUp_dvd_local _ pageSize (by unfold pageSize; omega))
    have hA3 : (if prog.kernel.isSome then alignUp kernVmSize pageSize else 0) = kernVmSize := by
      cases hK : prog.kernel <;> cases hKA : kernVmAddr? <;> cases hKO : kernOrdinal? <;> simp [hK, hKA, hKO] at hKernSpec ⊢
      · exact hKernSpec.symm
      · rw [hKernSpec.2.2.1]; exact alignUp_id_of_dvd _ pageSize (alignUp_dvd_local _ pageSize (by unfold pageSize; omega))
    rw [← hA1, ← hA2, ← hA3]
    dsimp only [textVmSize, textFileSize, constRelOff]
    exact Nat.not_lt.mp hNgGt
  -- Step 7: Relocations check
  try dsimp -zeta -zetaDelta only at hEmit
  extract_lets -underBinder +onlyGivenNames jp7 at hEmit
  obtain ⟨hRelocsValid, hEmit'⟩ :
      ((!prog.relocations.isEmpty) →
        ∃ kb kAddr, prog.kernel = some kb ∧ kernVmAddr? = some kAddr ∧
          prog.relocations.size ≤ encText.bytes.size / 4 ∧
          (∀ i, i < prog.relocations.size →
            let po := prog.relocations[i]!.patchOffset
            po.toNat % 4 = 0 ∧ po.toNat + 4 ≤ encText.bytes.size ∧
            (encText.payloadSites.map (fun (_, _, _, off) => off)).contains po.toNat = true ∧
            ∃ addend, readU32LE encText.bytes po.toNat = .ok addend ∧
              addend.toNat < kb.size ∧ kAddr.toNat + addend.toNat ≤ maxU64Nat) ∧
          (∀ i j, i < j → j < prog.relocations.size →
            prog.relocations[i]!.patchOffset ≠ prog.relocations[j]!.patchOffset)) ∧
      jp7 () = .ok bs := by
    clear_value jp7
    by_cases hRelNE : (!prog.relocations.isEmpty) = true
    · simp only [hRelNE, ↓reduceIte] at hEmit
      obtain ⟨hKNone, hEmit⟩ := except_if_throw_ok_elim hEmit
      rcases Option.eq_none_or_eq_some prog.kernel with hK | ⟨kb, hK⟩
      · simp [hK] at hKNone
      · rcases Option.eq_none_or_eq_some kernVmAddr? with hKA | ⟨kAddr, hKA⟩ <;>
          rcases Option.eq_none_or_eq_some kernOrdinal? with hKO | ⟨kOrd, hKO⟩ <;>
          simp [hK, hKA, hKO] at hKernSpec
        rw [hK, hKA] at hEmit
        obtain ⟨hRsz, hEmit⟩ := except_if_throw_ok_elim hEmit
        obtain ⟨seenF, hRL, hEmit⟩ := except_bind_ok_elim hEmit
        simp -zeta -zetaHave only [Option.get!_some] at hRL
        obtain ⟨hRV, hRNd⟩ := emitHwx_relocCheck_spec encText.bytes
          (encText.payloadSites.map (fun x => x.2.2.snd)) kb kAddr prog.relocations seenF hRL
        exact ⟨fun _ => ⟨kb, kAddr, hK, hKA, by omega, hRV, hRNd⟩, hEmit⟩
    · have hF := Bool.eq_false_iff.mpr hRelNE
      simp only [hF, Bool.false_eq_true, ↓reduceIte] at hEmit
      exact ⟨fun h => absurd h hRelNE, hEmit⟩
  dsimp -zeta -zetaHave only [jp7] at hEmit'; clear jp7 hEmit; have hEmit := hEmit'; clear hEmit'
  -- Step 8: workHint, progDesc, bufRefCmds, tensorDescCmds, identCmd?, noteCmd?
  let workHint := prog.workHint.getD (min totalSurfVmSize maxU32Nat).toUInt32
  obtain ⟨hWhGt, hEmit⟩ := except_if_throw_ok_elim hEmit
  have hUsableMap : (scratchPlan?.map fun (sc, _) => sc.usable) = prog.scratch.map (·.usable) := by
    cases hS : prog.scratch <;> cases hP : scratchPlan? <;> simp [hS, hP] at hScratchOk ⊢
    rw [hScratchOk.1]
  obtain ⟨progDesc, hPD, hEmit⟩ := except_bind_ok_elim hEmit
  obtain ⟨⟨bufRefCmds, tensorDescCmds⟩, hCmdLoopRaw, hEmit⟩ := except_bind_ok_elim hEmit
  have hCmdLoop : forIn (m := Except String) (List.range' 0 surfacePlans.size)
      ((#[] : Array ByteArray), (#[] : Array ByteArray))
      (fun i r => do
        let s := surfacePlans[i]!.1
        let bcmd ← bufRefSpec surfVmAddrs[i]! s.shortName
        let tcmd ← buildTensorDescriptor s.direction s.n s.channels s.height s.width
          s.batchStride s.planeStride s.rowStride s.symbolName s.shortName none
        pure (.yield (r.1.push bcmd, r.2.push tcmd))) = .ok (bufRefCmds, tensorDescCmds) := by
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at hCmdLoopRaw
    exact hCmdLoopRaw
  obtain ⟨hBufSz, hTensSz, hCmdsAll⟩ :=
    emitHwx_cmdBuild_loop_spec surfacePlans surfVmAddrs bufRefCmds tensorDescCmds hCmdLoop
  obtain ⟨identCmd?, hIdentCmd, hEmit⟩ := beta_abstract
    (f := fun (__do_jp : Option ByteArray → Except String ByteArray) =>
      match prog.ident with
      | none => do let identCmd? ← pure none; __do_jp identCmd?
      | some idStr => do let c ← identCmdSpec idStr; let identCmd? ← pure (some c); __do_jp identCmd?)
    hEmit
    (P := fun k =>
      ∃ ic, OptCmdPost identCmdSpec prog.ident ic ∧ k ic = .ok bs)
    (fun k hk => by
      rcases Option.eq_none_or_eq_some prog.ident with hI | ⟨idStr, hI⟩
      · exact ⟨none, by rw [hI]; trivial, by simpa [hI, pure, Except.pure, bind, Except.bind] using hk⟩
      · rw [hI] at hk ⊢
        obtain ⟨c, hc, hk⟩ := except_bind_ok_elim hk
        exact ⟨some c, hc, by simpa [pure, Except.pure, bind, Except.bind] using hk⟩)
  have hIdentIsSome : identCmd?.isSome = prog.ident.isSome := by
    cases hI : prog.ident <;> cases hC : identCmd? <;> simp [OptCmdPost, hI, hC] at hIdentCmd ⊢
  obtain ⟨noteCmd?, hNoteCmd, hEmit⟩ := beta_abstract
    (f := fun (__do_jp : Option ByteArray → Except String ByteArray) =>
      match prog.noteVersion with
      | none => do let noteCmd? ← pure none; __do_jp noteCmd?
      | some ver => do let c ← noteCmdSpec ver; let noteCmd? ← pure (some c); __do_jp noteCmd?)
    hEmit
    (P := fun k =>
      ∃ nc, OptCmdPost noteCmdSpec prog.noteVersion nc ∧ k nc = .ok bs)
    (fun k hk => by
      rcases Option.eq_none_or_eq_some prog.noteVersion with hN | ⟨ver, hN⟩
      · exact ⟨none, by rw [hN]; trivial, by simpa [hN, pure, Except.pure, bind, Except.bind] using hk⟩
      · rw [hN] at hk ⊢
        obtain ⟨c, hc, hk⟩ := except_bind_ok_elim hk
        exact ⟨some c, hc, by simpa [pure, Except.pure, bind, Except.bind] using hk⟩)
  have hNoteIsSome : noteCmd?.isSome = prog.noteVersion.isSome := by
    cases hN : prog.noteVersion <;> cases hC : noteCmd? <;> simp [OptCmdPost, hN, hC] at hNoteCmd ⊢
  -- Step 9: sizeofcmds, ncmds, file offsets, symtab/strtab
  let segCount := 2 + (if scratchPlan?.isSome then 1 else 0) + (if prog.kernel.isSome then 1 else 0) + prog.surfaces.size
  let segCmdBytes := 72 + (if scratchPlan?.isSome then 72 + 80 else 0) + (72 + 2 * 80) +
    (if prog.kernel.isSome then 72 + 80 else 0) + surfacePlans.size * (72 + 80)
  let bufRefBytes := bufRefCmds.foldl (fun acc c => acc + c.size) 0
  let tensorDescBytes := tensorDescCmds.foldl (fun acc c => acc + c.size) 0
  let identBytes := identCmd?.map (·.size) |>.getD 0
  let noteBytes := noteCmd?.map (·.size) |>.getD 0
  let sizeofcmds := segCmdBytes + 24 + bufRefBytes + tensorDescBytes + progDesc.size + identBytes + noteBytes
  let ncmds := segCount + 1 + bufRefCmds.size + tensorDescCmds.size + 1 +
    (if identCmd?.isSome then 1 else 0) + (if noteCmd?.isSome then 1 else 0)
  obtain ⟨hNcmdsGt, hEmit⟩ := except_if_throw_ok_elim hEmit
  let headerEnd := 32 + sizeofcmds
  let textFileOff := alignUp headerEnd pageSize
  let textFileEnd := textFileOff + textFileSize
  let kernFileOff := match prog.kernel with | none => 0 | some _ => alignUp textFileEnd pageSize
  let afterKern := match prog.kernel with | none => textFileEnd | some kb => kernFileOff + kb.size
  let relBase := alignUp afterKern 8
  let reloff := if prog.relocations.isEmpty then 0 else relBase
  let symoff := if prog.relocations.isEmpty then relBase else relBase + prog.relocations.size * 8
  obtain ⟨⟨strtab, symEntries⟩, hSymLoopRaw, hEmit⟩ := except_bind_ok_elim hEmit
  have hSymPairEq : (strtab, symEntries) = (Id.run do
      let mut strtab := ByteArray.empty.push 0
      let mut symEntries := ByteArray.empty
      for i in [:surfacePlans.size] do
        let (s, _, _, _) := surfacePlans[i]!
        let strx := strtab.size.toUInt32
        strtab := (strtab ++ s.shortName.toUTF8).push 0
        symEntries := pushU32LE symEntries strx
        symEntries := pushU8 symEntries 0x0f
        symEntries := pushU8 symEntries surfOrdinals[i]!.toUInt8
        symEntries := pushU16LE symEntries 0
        symEntries := pushU64LE symEntries surfVmAddrs[i]!
      return (strtab, symEntries)) := by
    have hGen : ∀ (l : List Nat) (init : ByteArray × ByteArray),
        forIn (m := Except String) l init (fun i p =>
          let (s, _, _, _) := surfacePlans[i]!
          let strx := p.1.size.toUInt32
          let st1 := (p.1 ++ s.shortName.toUTF8).push 0
          let sy1 := pushU64LE (pushU16LE (pushU8 (pushU8 (pushU32LE p.2 strx) 0x0f) surfOrdinals[i]!.toUInt8) 0) surfVmAddrs[i]!
          pure (.yield (st1, sy1))) =
        .ok (forIn (m := Id) l init (fun i p =>
          let (s, _, _, _) := surfacePlans[i]!
          let strx := p.1.size.toUInt32
          let st1 := (p.1 ++ s.shortName.toUTF8).push 0
          let sy1 := pushU64LE (pushU16LE (pushU8 (pushU8 (pushU32LE p.2 strx) 0x0f) surfOrdinals[i]!.toUInt8) 0) surfVmAddrs[i]!
          pure (.yield (st1, sy1)))) := by
      intro l; induction l with
      | nil => intro _; rfl
      | cons a tl ih => intro init; simp only [List.forIn_cons, pure, Except.pure, bind, Except.bind]; exact ih _
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at hSymLoopRaw
    rw [hGen] at hSymLoopRaw
    simp only [Except.ok.injEq] at hSymLoopRaw
    rw [← hSymLoopRaw]; simp only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]; rfl
  have hSymSpec := emitHwx_symtab_loop_spec surfacePlans surfOrdinals surfVmAddrs
  rw [← hSymPairEq] at hSymSpec
  obtain ⟨strOffsets, hStrOffSz, hStrtabPos, hStrtab0, hSymEntSz, hSymEntAll⟩ := hSymSpec
  let stroff := symoff + symEntries.size
  let totalFileSize := stroff + strtab.size
  obtain ⟨hTotGt, hEmit⟩ := except_if_throw_ok_elim hEmit
  -- Step 10: Assemble header + load commands + payloads with monotonic BytePrefix tracking!
  let hdr0 := pushU32LE ByteArray.empty hwxMagic
  let hdr1 := pushU32LE hdr0 hwxCpuType
  let hdr2 := pushU32LE hdr1 prog.target.cpuSubtype
  let hdr3 := pushU32LE hdr2 hwxFileType
  let hdr4 := pushU32LE hdr3 ncmds.toUInt32
  let hdr5 := pushU32LE hdr4 sizeofcmds.toUInt32
  let hdr6 := pushU32LE hdr5 hwxHeaderFlags
  let outHdr := pushU32LE hdr6 0
  have hHdrSz : outHdr.size = 32 := by
    simp [outHdr, hdr6, hdr5, hdr4, hdr3, hdr2, hdr1, hdr0, pushU32LE_size]
  have hHdrReads :
      readU32LE outHdr 0x00 = .ok hwxMagic ∧ readU32LE outHdr 0x04 = .ok hwxCpuType ∧
      readU32LE outHdr 0x08 = .ok prog.target.cpuSubtype ∧ readU32LE outHdr 0x0c = .ok hwxFileType ∧
      readU32LE outHdr 0x10 = .ok ncmds.toUInt32 ∧ readU32LE outHdr 0x14 = .ok sizeofcmds.toUInt32 ∧
      readU32LE outHdr 0x18 = .ok hwxHeaderFlags ∧ readU32LE outHdr 0x1c = .ok 0 := by
    have p01 := bytePrefix_pushU32LE hdr0 hwxCpuType
    have p12 := bytePrefix_pushU32LE hdr1 prog.target.cpuSubtype
    have p23 := bytePrefix_pushU32LE hdr2 hwxFileType
    have p34 := bytePrefix_pushU32LE hdr3 ncmds.toUInt32
    have p45 := bytePrefix_pushU32LE hdr4 sizeofcmds.toUInt32
    have p56 := bytePrefix_pushU32LE hdr5 hwxHeaderFlags
    have p67 := bytePrefix_pushU32LE hdr6 0
    have s0 : hdr0.size = 4 := by simp [hdr0, pushU32LE_size]
    have s1 : hdr1.size = 8 := by simp [hdr1, s0, pushU32LE_size]
    have s2 : hdr2.size = 12 := by simp [hdr2, s1, pushU32LE_size]
    have s3 : hdr3.size = 16 := by simp [hdr3, s2, pushU32LE_size]
    have s4 : hdr4.size = 20 := by simp [hdr4, s3, pushU32LE_size]
    have s5 : hdr5.size = 24 := by simp [hdr5, s4, pushU32LE_size]
    have s6 : hdr6.size = 28 := by simp [hdr6, s5, pushU32LE_size]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact bytePrefix_readU32LE (bytePrefix_trans p01 (bytePrefix_trans p12 (bytePrefix_trans p23
        (bytePrefix_trans p34 (bytePrefix_trans p45 (bytePrefix_trans p56 p67))))))
        (readU32LE_pushU32LE ByteArray.empty hwxMagic)
    · exact bytePrefix_readU32LE (bytePrefix_trans p12 (bytePrefix_trans p23
        (bytePrefix_trans p34 (bytePrefix_trans p45 (bytePrefix_trans p56 p67)))))
        (by rw [← s0]; exact readU32LE_pushU32LE hdr0 hwxCpuType)
    · exact bytePrefix_readU32LE (bytePrefix_trans p23
        (bytePrefix_trans p34 (bytePrefix_trans p45 (bytePrefix_trans p56 p67))))
        (by rw [← s1]; exact readU32LE_pushU32LE hdr1 prog.target.cpuSubtype)
    · exact bytePrefix_readU32LE (bytePrefix_trans p34 (bytePrefix_trans p45 (bytePrefix_trans p56 p67)))
        (by rw [← s2]; exact readU32LE_pushU32LE hdr2 hwxFileType)
    · exact bytePrefix_readU32LE (bytePrefix_trans p45 (bytePrefix_trans p56 p67))
        (by rw [← s3]; exact readU32LE_pushU32LE hdr3 ncmds.toUInt32)
    · exact bytePrefix_readU32LE (bytePrefix_trans p56 p67)
        (by rw [← s4]; exact readU32LE_pushU32LE hdr4 sizeofcmds.toUInt32)
    · exact bytePrefix_readU32LE p67 (by rw [← s5]; exact readU32LE_pushU32LE hdr5 hwxHeaderFlags)
    · rw [← s6]; exact readU32LE_pushU32LE hdr6 0
  -- 1. __PAGEZERO
  obtain ⟨cPZ, hPZ, hEmit⟩ := except_bind_ok_elim hEmit
  have hPZSz : cPZ.size = 72 := (segHeaderSpec_ok _ _ _ _ _ _ _ _ _ hPZ).1
  let outPZ := outHdr ++ cPZ
  have hPreHdrPZ : BytePrefix outHdr outPZ := bytePrefix_append_left outHdr cPZ
  have hOutPZSz : outPZ.size = 32 + 72 := by rw [ByteArray.size_append, hHdrSz, hPZSz]
  have hCPZ : ChunkAt outPZ 32 cPZ := by rw [← hHdrSz]; exact chunkAt_append_right outHdr cPZ
  -- 2. optional __DATA
  try dsimp -zeta -zetaDelta only at hEmit
  extract_lets -underBinder +onlyGivenNames outD2 jpD2 at hEmit
  obtain ⟨outData, hDataAll, hEmit'⟩ :
      ∃ outData,
        (BytePrefix outPZ outData ∧
         DataCmdPost prog.scratch scratchPlan? scratchVmAddr? outData) ∧ jpD2 () outData = .ok bs := by
    clear_value jpD2
    rcases Option.eq_none_or_eq_some prog.scratch with hS | ⟨sc, hS⟩ <;>
      rcases Option.eq_none_or_eq_some scratchPlan? with hP | ⟨⟨sc', scVm⟩, hP⟩ <;>
      rcases Option.eq_none_or_eq_some scratchVmAddr? with hA | ⟨scAddr, hA⟩
    · rw [hS, hP] at hScratchOk; rw [hS, hP, hA] at hScAddrOk ⊢; rw [hP] at hEmit
      exact ⟨outPZ, ⟨bytePrefix_refl outPZ, hOutPZSz⟩, hEmit⟩
    · rw [hS, hP, hA] at hScAddrOk; exact hScAddrOk.2.2.elim
    · rw [hS, hP] at hScratchOk; cases hScratchOk
    · rw [hS, hP] at hScratchOk; cases hScratchOk
    · rw [hS, hP] at hScratchOk; cases hScratchOk
    · rw [hS, hP] at hScratchOk; cases hScratchOk
    · rw [hS, hP, hA] at hScAddrOk; exact hScAddrOk.2.2.elim
    · rw [hS, hP] at hScratchOk; rw [hS, hP, hA] at hScAddrOk ⊢; rw [hP, hA] at hEmit
      rcases hScAddrOk with ⟨_, _, rfl, _⟩
      obtain ⟨cSeg, hDSeg, hEmit⟩ := except_bind_ok_elim hEmit
      obtain ⟨cSec, hDSec, hEmit⟩ := except_bind_ok_elim hEmit
      have h1Sz : cSeg.size = 72 := (segHeaderSpec_ok _ _ _ _ _ _ _ _ _ hDSeg).1
      have h2Sz : cSec.size = 80 := (sectHeaderSpec_ok _ _ _ _ _ _ _ _ _ _ hDSec).1
      exact ⟨(outPZ ++ cSeg) ++ cSec,
        ⟨bytePrefix_trans (bytePrefix_append_left outPZ cSeg) (bytePrefix_append_left _ cSec),
         by rw [ByteArray.size_append, ByteArray.size_append, hOutPZSz, h1Sz, h2Sz],
         cSeg, cSec, hDSeg, hDSec,
         chunkAt_mono (bytePrefix_append_left _ cSec) (by rw [← hOutPZSz]; exact chunkAt_append_right outPZ cSeg),
         by have h := chunkAt_append_right (outPZ ++ cSeg) cSec; rwa [ByteArray.size_append, hOutPZSz, h1Sz] at h⟩,
        hEmit⟩
  dsimp -zeta -zetaHave only [jpD2] at hEmit'; clear jpD2 outD2 hEmit; have hEmit := hEmit'; clear hEmit'
  have hPrePZData := hDataAll.1
  have hDataSpec := hDataAll.2
  -- 3. __TEXT
  let textCmdOff := outData.size
  obtain ⟨cTSeg, hTSeg, hEmit⟩ := except_bind_ok_elim hEmit
  obtain ⟨cTSecT, hTSecT, hEmit⟩ := except_bind_ok_elim hEmit
  obtain ⟨cTSecC, hTSecC, hEmit⟩ := except_bind_ok_elim hEmit
  have hTSeg' : segHeaderSpec "__TEXT" textVmAddr textVmSize.toUInt64 textFileOff.toUInt64 textFileSize.toUInt64 5 2
      (if prog.scratch.isSome then 4 else 0) = .ok cTSeg :=
    segHeaderSpec_cast hTSeg rfl rfl rfl rfl (by rw [hScratchIsSome])
  have hTSecT' : sectHeaderSpec "__text" "__TEXT" textVmAddr encText.bytes.size.toUInt64 textFileOff.toUInt32 4
      reloff.toUInt32 prog.relocations.size.toUInt32 (if prog.relocations.isEmpty then 0x28 else 0x128) = .ok cTSecT :=
    sectHeaderSpec_cast hTSecT rfl rfl rfl (by
      apply congrArg Nat.toUInt32
      cases hR : prog.relocations.isEmpty <;> cases hK : prog.kernel <;>
        simp only [reloff, relBase, afterKern, kernFileOff, textFileEnd, textFileSize, constRelOff,
          textFileOff, headerEnd, sizeofcmds, segCmdBytes, bufRefBytes, tensorDescBytes, identBytes,
          noteBytes, hR, hK, ↓reduceIte, Bool.false_eq_true]) rfl
  have hTSecC' : sectHeaderSpec "__const" "__TEXT" constVmAddr prog.constants.size.toUInt64 (textFileOff + constRelOff).toUInt32 6 0 0 0x26 = .ok cTSecC :=
    sectHeaderSpec_cast hTSecC rfl rfl rfl rfl rfl
  have hTSegSz : cTSeg.size = 72 := (segHeaderSpec_ok _ _ _ _ _ _ _ _ _ hTSeg').1
  have hTSecTSz : cTSecT.size = 80 := (sectHeaderSpec_ok _ _ _ _ _ _ _ _ _ _ hTSecT').1
  have hTSecCSz : cTSecC.size = 80 := (sectHeaderSpec_ok _ _ _ _ _ _ _ _ _ _ hTSecC').1
  let outText := ((outData ++ cTSeg) ++ cTSecT) ++ cTSecC
  have hPreDataText : BytePrefix outData outText :=
    bytePrefix_trans (bytePrefix_append_left _ _) (bytePrefix_trans (bytePrefix_append_left _ _) (bytePrefix_append_left _ _))
  have hOutTextSz : outText.size = textCmdOff + 232 := by
    dsimp only [outText, textCmdOff]; rw [ByteArray.size_append, ByteArray.size_append, ByteArray.size_append, hTSegSz, hTSecTSz, hTSecCSz]
  have hCTSeg : ChunkAt outText textCmdOff cTSeg :=
    chunkAt_mono (bytePrefix_trans (bytePrefix_append_left _ _) (bytePrefix_append_left _ _)) (chunkAt_append_right outData cTSeg)
  have hCTSecT : ChunkAt outText (textCmdOff + 72) cTSecT :=
    chunkAt_mono (bytePrefix_append_left _ _) (by have h := chunkAt_append_right (outData ++ cTSeg) cTSecT; rwa [ByteArray.size_append, hTSegSz] at h)
  have hCTSecC : ChunkAt outText (textCmdOff + 152) cTSecC := by
    have h := chunkAt_append_right ((outData ++ cTSeg) ++ cTSecT) cTSecC
    rwa [ByteArray.size_append, ByteArray.size_append, hTSegSz, hTSecTSz, Nat.add_assoc] at h
  -- 4. optional __KERN_0
  let kernCmdOff := outText.size
  try dsimp -zeta -zetaDelta only at hEmit
  extract_lets -underBinder +onlyGivenNames jpK4 at hEmit
  obtain ⟨outKern, hKernCmdAll, hEmit'⟩ :
      ∃ outKern,
        (BytePrefix outText outKern ∧
         outKern.size = kernCmdOff + (if prog.kernel.isSome then 152 else 0) ∧
         KernCmdPost prog.kernel kernVmAddr? kernVmSize kernFileOff kernCmdOff outKern) ∧ jpK4 () outKern = .ok bs := by
    clear_value jpK4
    rcases Option.eq_none_or_eq_some prog.kernel with hK | ⟨kb, hK⟩ <;>
      rcases Option.eq_none_or_eq_some kernVmAddr? with hKA | ⟨kAddr, hKA⟩ <;>
      rcases Option.eq_none_or_eq_some kernOrdinal? with hKO | ⟨kOrd, hKO⟩
    · rw [hK, hKA, hKO] at hKernSpec; rw [hK] at hEmit; rw [hK, hKA] at ⊢
      exact ⟨outText, ⟨bytePrefix_refl outText, by simp [kernCmdOff], trivial⟩, hEmit⟩
    · rw [hK, hKA, hKO] at hKernSpec; cases hKernSpec
    · rw [hK, hKA, hKO] at hKernSpec; cases hKernSpec
    · rw [hK, hKA, hKO] at hKernSpec; cases hKernSpec
    · rw [hK, hKA, hKO] at hKernSpec; cases hKernSpec
    · rw [hK, hKA, hKO] at hKernSpec; cases hKernSpec
    · rw [hK, hKA, hKO] at hKernSpec; cases hKernSpec
    · rw [hK, hKA, hKO] at hKernSpec; rw [hK, hKA] at hEmit ⊢
      obtain ⟨cSeg, hKSeg, hEmit⟩ := except_bind_ok_elim hEmit
      obtain ⟨cSec, hKSec, hEmit⟩ := except_bind_ok_elim hEmit
      have hKSeg' : segHeaderSpec "__KERN_0" kAddr kernVmSize.toUInt64 kernFileOff.toUInt64 kb.size.toUInt64 1 1 4 = .ok cSeg := by
        dsimp only [kernFileOff, textFileEnd, textFileSize, constRelOff, textFileOff, headerEnd, sizeofcmds, segCmdBytes, bufRefBytes, tensorDescBytes, identBytes, noteBytes]
        rw [hK]
        simp only [Option.get!_some] at hKSeg
        exact hKSeg
      have hKSec' : sectHeaderSpec "__kern_0" "__KERN_0" kAddr kb.size.toUInt64 kernFileOff.toUInt32 6 0 0 0x26 = .ok cSec := by
        dsimp only [kernFileOff, textFileEnd, textFileSize, constRelOff, textFileOff, headerEnd, sizeofcmds, segCmdBytes, bufRefBytes, tensorDescBytes, identBytes, noteBytes]
        rw [hK]
        simp only [Option.get!_some] at hKSec
        exact hKSec
      have h1Sz : cSeg.size = 72 := (segHeaderSpec_ok _ _ _ _ _ _ _ _ _ hKSeg').1
      have h2Sz : cSec.size = 80 := (sectHeaderSpec_ok _ _ _ _ _ _ _ _ _ _ hKSec').1
      exact ⟨(outText ++ cSeg) ++ cSec,
        ⟨bytePrefix_trans (bytePrefix_append_left outText cSeg) (bytePrefix_append_left _ cSec),
         by dsimp only [kernCmdOff]; rw [ByteArray.size_append, ByteArray.size_append, h1Sz, h2Sz]; rfl,
         cSeg, cSec, hKSeg', hKSec',
         chunkAt_mono (bytePrefix_append_left _ cSec) (chunkAt_append_right outText cSeg),
         by have h := chunkAt_append_right (outText ++ cSeg) cSec; dsimp only [kernCmdOff] at h ⊢; rwa [ByteArray.size_append, h1Sz] at h⟩,
        hEmit⟩
  dsimp -zeta -zetaHave only [jpK4] at hEmit'; clear jpK4 hEmit; have hEmit := hEmit'; clear hEmit'
  have hPreTextKern := hKernCmdAll.1
  have hOutKernSz := hKernCmdAll.2.1
  have hKernCmdSpec := hKernCmdAll.2.2
  -- 5. __FVMLIB surfaces loop
  obtain ⟨outFvm, hFvmLoopRaw, hEmit⟩ := except_bind_ok_elim hEmit
  have hFvmLoop : forIn (m := Except String) (List.range' 0 surfacePlans.size) outKern (fun i out => do
      let (s, _, sectSize, allocSize) := surfacePlans[i]!
      let addr := surfVmAddrs[i]!
      let (sectName, sectFlags) := match s.direction with
        | .input => ("__const", (0x21 : UInt32))
        | .output => ("__data", (0x23 : UInt32))
      let cSeg ← segHeaderSpec "__FVMLIB" addr allocSize 0 0 s.direction.toUInt32 1 6
      let cSec ← sectHeaderSpec sectName "__FVMLIB" addr sectSize 0 14 0 0 sectFlags
      pure (.yield ((out ++ cSeg) ++ cSec))) = .ok outFvm := by
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at hFvmLoopRaw
    exact hFvmLoopRaw
  obtain ⟨hPreKernFvm, hOutFvmSz, hFvmAll⟩ :=
    emitHwx_fvmlib_loop_spec surfacePlans surfVmAddrs outKern outFvm hFvmLoop
  -- 6. LC_SYMTAB
  let symtabCmdOff := outFvm.size
  let sy0 := pushU32LE outFvm lcSymtab
  let sy1 := pushU32LE sy0 24
  let sy2 := pushU32LE sy1 symoff.toUInt32
  let sy3 := pushU32LE sy2 surfacePlans.size.toUInt32
  let sy4 := pushU32LE sy3 stroff.toUInt32
  let outSym := pushU32LE sy4 strtab.size.toUInt32
  have hPreFvmSym : BytePrefix outFvm outSym :=
    bytePrefix_trans (bytePrefix_pushU32LE _ _)
      (bytePrefix_trans (bytePrefix_pushU32LE _ _)
        (bytePrefix_trans (bytePrefix_pushU32LE _ _)
          (bytePrefix_trans (bytePrefix_pushU32LE _ _)
            (bytePrefix_trans (bytePrefix_pushU32LE _ _) (bytePrefix_pushU32LE _ _)))))
  have hOutSymSz : outSym.size = symtabCmdOff + 24 := by
    simp [outSym, sy4, sy3, sy2, sy1, sy0, symtabCmdOff, pushU32LE_size]
  have hSymCmdReads :
      readU32LE outSym symtabCmdOff = .ok lcSymtab ∧
      readU32LE outSym (symtabCmdOff + 4) = .ok 24 ∧
      readU32LE outSym (symtabCmdOff + 8) = .ok symoff.toUInt32 ∧
      readU32LE outSym (symtabCmdOff + 12) = .ok prog.surfaces.size.toUInt32 ∧
      readU32LE outSym (symtabCmdOff + 16) = .ok stroff.toUInt32 ∧
      readU32LE outSym (symtabCmdOff + 20) = .ok strtab.size.toUInt32 := by
    have ps0 := bytePrefix_pushU32LE sy0 24
    have ps1 := bytePrefix_pushU32LE sy1 symoff.toUInt32
    have ps2 := bytePrefix_pushU32LE sy2 surfacePlans.size.toUInt32
    have ps3 := bytePrefix_pushU32LE sy3 stroff.toUInt32
    have ps4 := bytePrefix_pushU32LE sy4 strtab.size.toUInt32
    have ss0 : sy0.size = symtabCmdOff + 4 := pushU32LE_size _ _
    have ss1 : sy1.size = symtabCmdOff + 8 := by rw [pushU32LE_size, ss0]
    have ss2 : sy2.size = symtabCmdOff + 12 := by rw [pushU32LE_size, ss1]
    have ss3 : sy3.size = symtabCmdOff + 16 := by rw [pushU32LE_size, ss2]
    have ss4 : sy4.size = symtabCmdOff + 20 := by rw [pushU32LE_size, ss3]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact bytePrefix_readU32LE (bytePrefix_trans ps0 (bytePrefix_trans ps1 (bytePrefix_trans ps2 (bytePrefix_trans ps3 ps4))))
        (readU32LE_pushU32LE outFvm lcSymtab)
    · exact bytePrefix_readU32LE (bytePrefix_trans ps1 (bytePrefix_trans ps2 (bytePrefix_trans ps3 ps4)))
        (by rw [← ss0]; exact readU32LE_pushU32LE sy0 24)
    · exact bytePrefix_readU32LE (bytePrefix_trans ps2 (bytePrefix_trans ps3 ps4))
        (by rw [← ss1]; exact readU32LE_pushU32LE sy1 symoff.toUInt32)
    · rw [← hPlansSz]
      exact bytePrefix_readU32LE (bytePrefix_trans ps3 ps4)
        (by rw [← ss2]; exact readU32LE_pushU32LE sy2 surfacePlans.size.toUInt32)
    · exact bytePrefix_readU32LE ps4 (by rw [← ss3]; exact readU32LE_pushU32LE sy3 stroff.toUInt32)
    · rw [← ss4]; exact readU32LE_pushU32LE sy4 strtab.size.toUInt32
  -- 7. bufRefCmds loop
  obtain ⟨outBuf, hBufLoop, hEmit⟩ := except_bind_ok_elim hEmit
  have hBufLoop' : forIn (m := Except String) bufRefCmds outSym (fun c out => pure (.yield (out ++ c))) = .ok outBuf := by
    have hK2 : (match prog.kernel with | none => (0, textFileEnd) | some kb => let off := alignUp textFileEnd pageSize; (off, off + kb.size)).2 = afterKern := by
      cases hK : prog.kernel <;> simp [afterKern, kernFileOff, hK]
    have hR2 : (if prog.relocations.isEmpty then (0, relBase) else (relBase, relBase + prog.relocations.size * 8)).2 = symoff := by
      cases hR : prog.relocations.isEmpty <;> simp [symoff, hR]
    have hSymEq : (pushU32LE (pushU32LE (pushU32LE (pushU32LE (pushU32LE (pushU32LE outFvm lcSymtab) 24)
        (if prog.relocations.isEmpty then (0, alignUp (match prog.kernel with | none => (0, textFileEnd) | some kb => let off := alignUp textFileEnd pageSize; (off, off + kb.size)).2 8)
         else (alignUp (match prog.kernel with | none => (0, textFileEnd) | some kb => let off := alignUp textFileEnd pageSize; (off, off + kb.size)).2 8,
               alignUp (match prog.kernel with | none => (0, textFileEnd) | some kb => let off := alignUp textFileEnd pageSize; (off, off + kb.size)).2 8 + prog.relocations.size * 8)).2.toUInt32)
        surfacePlans.size.toUInt32)
        ((if prog.relocations.isEmpty then (0, alignUp (match prog.kernel with | none => (0, textFileEnd) | some kb => let off := alignUp textFileEnd pageSize; (off, off + kb.size)).2 8)
         else (alignUp (match prog.kernel with | none => (0, textFileEnd) | some kb => let off := alignUp textFileEnd pageSize; (off, off + kb.size)).2 8,
               alignUp (match prog.kernel with | none => (0, textFileEnd) | some kb => let off := alignUp textFileEnd pageSize; (off, off + kb.size)).2 8 + prog.relocations.size * 8)).2 + symEntries.size).toUInt32)
        strtab.size.toUInt32) = outSym := by
      rw [hK2]; dsimp only [outSym, sy4, sy3, sy2, sy1, sy0, stroff]; change pushU32LE (pushU32LE (pushU32LE (pushU32LE (pushU32LE (pushU32LE outFvm lcSymtab) 24) (if prog.relocations.isEmpty then (0, relBase) else (relBase, relBase + prog.relocations.size * 8)).2.toUInt32) surfacePlans.size.toUInt32) ((if prog.relocations.isEmpty then (0, relBase) else (relBase, relBase + prog.relocations.size * 8)).2 + symEntries.size).toUInt32) strtab.size.toUInt32 = _; rw [hR2]
    rw [← hSymEq]; exact hBufLoop
  have hOutBufEq : outBuf = (Id.run do
      let mut out := outSym
      for c in bufRefCmds do
        out := out ++ c
      return out) := by
    rw [forIn_except_append_chunks bufRefCmds outSym] at hBufLoop'
    exact (Except.ok.inj hBufLoop').symm
  have hBufSpec := forIn_append_chunks_spec bufRefCmds outSym
  rw [← hOutBufEq] at hBufSpec
  have hPreSymBuf : BytePrefix outSym outBuf := hBufSpec.1
  have hBufCmdSz32 : ∀ j, j < bufRefCmds.size → bufRefCmds[j]!.size = 32 := by
    intro j hj
    have h1 := (hCmdsAll j (by omega)).1
    exact (bufRefSpec_ok _ _ _ h1).1
  have hBufSum32 : ∀ k, k ≤ bufRefCmds.size →
      ((List.range' 0 k).map (fun j => bufRefCmds[j]!.size)).sum = 32 * k := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k' ih =>
      intro hk
      rw [range'_append 0 k' 1, List.map_append, List.sum_append]
      simp only [Nat.zero_add, List.range', List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [ih (by omega), hBufCmdSz32 k' (by omega)]; omega
  have hOutBufSz : outBuf.size = symtabCmdOff + 24 + 32 * prog.surfaces.size := by
    rw [hBufSpec.2.1, hOutSymSz, hBufSum32 bufRefCmds.size (Nat.le_refl _), hBufSz, hPlansSz]
  -- 8. tensorDescCmds loop
  obtain ⟨outTens, hTensLoop, hEmit⟩ := except_bind_ok_elim hEmit
  have hOutTensEq : outTens = (Id.run do
      let mut out := outBuf
      for c in tensorDescCmds do
        out := out ++ c
      return out) := by
    rw [forIn_except_append_chunks tensorDescCmds outBuf] at hTensLoop
    exact (Except.ok.inj hTensLoop).symm
  have hTensSpec := forIn_append_chunks_spec tensorDescCmds outBuf
  rw [← hOutTensEq] at hTensSpec
  have hPreBufTens : BytePrefix outBuf outTens := hTensSpec.1
  -- 9. progDesc
  let progDescOff := outTens.size
  let outPD := outTens ++ progDesc
  have hPreTensPD : BytePrefix outTens outPD := bytePrefix_append_left outTens progDesc
  have hCPD : ChunkAt outPD progDescOff progDesc := chunkAt_append_right outTens progDesc
  -- 10. identCmd? & noteCmd?
  let identOff := outPD.size
  let outIdent := match identCmd? with | none => outPD | some c => outPD ++ c
  have hPrePDId : BytePrefix outPD outIdent := by
    cases identCmd? with
    | none => exact bytePrefix_refl outPD
    | some c => exact bytePrefix_append_left outPD c
  let noteOff := outIdent.size
  let outCmds := match noteCmd? with | none => outIdent | some c => outIdent ++ c
  have hPreIdCmds : BytePrefix outIdent outCmds := by
    cases noteCmd? with
    | none => exact bytePrefix_refl outIdent
    | some c => exact bytePrefix_append_left outIdent c
  try dsimp -zeta -zetaDelta only at hEmit
  extract_lets -underBinder +onlyGivenNames outT10 outI10 jpI10 at hEmit
  have hEmit' : jpI10 () outIdent = .ok bs := by
    clear_value jpI10
    rcases Option.eq_none_or_eq_some identCmd? with hI | ⟨c, hI⟩ <;>
      (dsimp only [outIdent]; rw [hI] at hEmit ⊢; exact hEmit)
  dsimp -zeta -zetaHave only [jpI10] at hEmit'; clear jpI10 outI10 outT10 hEmit; have hEmit := hEmit'; clear hEmit'
  try dsimp -zeta -zetaDelta only at hEmit
  extract_lets -underBinder +onlyGivenNames jpN10 at hEmit
  have hEmit' : jpN10 () outCmds = .ok bs := by
    clear_value jpN10
    rcases Option.eq_none_or_eq_some noteCmd? with hN | ⟨c, hN⟩ <;>
      (dsimp only [outCmds]; rw [hN] at hEmit ⊢; exact hEmit)
  dsimp -zeta -zetaHave only [jpN10] at hEmit'; clear jpN10 hEmit; have hEmit := hEmit'; clear hEmit'
  obtain ⟨hHdrMismatch, hEmit⟩ := except_if_throw_ok_elim hEmit
  have hOutCmdsSz : outCmds.size = headerEnd := by
    have hF := Bool.eq_false_iff.mpr hHdrMismatch; simpa using hF
  -- 11. File payloads!
  let outPadText := pushZeros outCmds (textFileOff - outCmds.size)
  let outWithText := outPadText ++ encText.bytes
  let outPadConst := pushZeros outWithText (constRelOff - encText.bytes.size)
  let outWithConst := outPadConst ++ prog.constants
  have hPreCmdsConst : BytePrefix outCmds outWithConst :=
    bytePrefix_trans (bytePrefix_pushZeros _ _)
      (bytePrefix_trans (bytePrefix_append_left _ _)
        (bytePrefix_trans (bytePrefix_pushZeros _ _) (bytePrefix_append_left _ _)))
  have hHeaderLeText : headerEnd ≤ textFileOff := alignUp_ge_local headerEnd pageSize
  have hOutPadTextSz : outPadText.size = textFileOff := by
    dsimp only [outPadText]; rw [ba_size_pushZeros, hOutCmdsSz]; omega
  have hOutWithTextSz : outWithText.size = textFileOff + encText.bytes.size := by
    dsimp only [outWithText]; rw [ByteArray.size_append, hOutPadTextSz]
  have hEncLeConst : encText.bytes.size ≤ constRelOff := alignUp_ge_local _ 64
  have hOutPadConstSz : outPadConst.size = textFileOff + constRelOff := by
    dsimp only [outPadConst]; rw [ba_size_pushZeros, hOutWithTextSz]; omega
  have hOutWithConstSz : outWithConst.size = textFileEnd := by
    dsimp only [outWithConst, textFileEnd, textFileSize]
    rw [ByteArray.size_append, hOutPadConstSz]; omega
  have hCTextPay : ChunkAt outWithConst textFileOff encText.bytes :=
    chunkAt_mono (bytePrefix_trans (bytePrefix_pushZeros _ _) (bytePrefix_append_left _ _))
      (by rw [← hOutPadTextSz]; exact chunkAt_append_right outPadText encText.bytes)
  have hCConstPay : ChunkAt outWithConst (textFileOff + constRelOff) prog.constants := by
    rw [← hOutPadConstSz]; exact chunkAt_append_right outPadConst prog.constants
  -- Optional kernel payload
  let outAfterKern := match prog.kernel with
    | none => outWithConst
    | some kb => pushZeros outWithConst (kernFileOff - outWithConst.size) ++ kb
  have hPreConstKern : BytePrefix outWithConst outAfterKern := by
    cases hK : prog.kernel with
    | none => dsimp only [outAfterKern]; rw [hK]; exact bytePrefix_refl _
    | some kb =>
      dsimp only [outAfterKern]; rw [hK]
      exact bytePrefix_trans (bytePrefix_pushZeros _ _) (bytePrefix_append_left _ _)
  have hOutAfterKernSz : outAfterKern.size = afterKern := by
    cases hK : prog.kernel with
    | none => dsimp only [outAfterKern, afterKern]; rw [hK]; exact hOutWithConstSz
    | some kb =>
      simp only [outAfterKern, afterKern, kernFileOff, hK]
      have hLe : textFileEnd ≤ alignUp textFileEnd pageSize := alignUp_ge_local _ pageSize
      rw [ByteArray.size_append, ba_size_pushZeros, hOutWithConstSz]; omega
  have hCKernPay : ∀ kb, prog.kernel = some kb → ChunkAt outAfterKern kernFileOff kb := by
    intro kb hK
    simp only [outAfterKern, kernFileOff, hK]
    have hLe : textFileEnd ≤ alignUp textFileEnd pageSize := alignUp_ge_local _ pageSize
    have hPadSz : (pushZeros outWithConst (alignUp textFileEnd pageSize - outWithConst.size)).size =
        alignUp textFileEnd pageSize := by rw [ba_size_pushZeros, hOutWithConstSz]; omega
    have hCA := chunkAt_append_right (pushZeros outWithConst (alignUp textFileEnd pageSize - outWithConst.size)) kb
    rwa [hPadSz] at hCA
  try dsimp -zeta -zetaDelta only at hEmit
  extract_lets -underBinder +onlyGivenNames o11a o11b o11c o11d jpK11 at hEmit
  have hEmit' : jpK11 () outAfterKern = .ok bs := by
    clear_value jpK11
    rcases Option.eq_none_or_eq_some prog.kernel with hK | ⟨kb, hK⟩
    · dsimp only [outAfterKern]; rw [hK] at hEmit ⊢; exact hEmit
    · dsimp only [outAfterKern, kernFileOff, textFileEnd, textFileSize, constRelOff, textFileOff,
        headerEnd, sizeofcmds, segCmdBytes, bufRefBytes, tensorDescBytes, identBytes, noteBytes]
      rw [hK] at hEmit ⊢; exact hEmit
  dsimp -zeta -zetaHave only [jpK11] at hEmit'; clear jpK11 o11a o11b o11c o11d hEmit; have hEmit := hEmit'; clear hEmit'
  -- Optional relocations payload
  try dsimp -zeta -zetaDelta only at hEmit
  extract_lets -underBinder +onlyGivenNames jpR11 at hEmit
  obtain ⟨outAfterRel, hRelPayAll, hEmit'⟩ :
      ∃ outAfterRel,
        (BytePrefix outAfterKern outAfterRel ∧
         outAfterRel.size ≤ symoff ∧
         (∀ kOrd, kernOrdinal? = some kOrd → !prog.relocations.isEmpty →
           ∀ ri, ri < prog.relocations.size →
             readU32LE outAfterRel (reloff + ri * 8) = .ok prog.relocations[ri]!.patchOffset ∧
             readU32LE outAfterRel (reloff + ri * 8 + 4) = .ok (((7 : UInt32) <<< 24) ||| (kOrd.toUInt32 &&& 0xffffff)))) ∧
        jpR11 () outAfterRel = .ok bs := by
    clear_value jpR11
    by_cases hRelNE : (!prog.relocations.isEmpty) = true
    · have hRelE : prog.relocations.isEmpty = false := by simpa using hRelNE
      simp only [hRelNE, ↓reduceIte] at hEmit
      obtain ⟨o2, hFor, hEmit⟩ := except_bind_ok_elim hEmit
      let o1 := pushZeros outAfterKern (reloff - outAfterKern.size)
      let kOrd := kernOrdinal?.get!.toUInt32
      let info : UInt32 := ((7 : UInt32) <<< 24) ||| (kOrd &&& 0xffffff)
      obtain ⟨o2', hFor', hP12, hSz2, hRd2⟩ := forIn_except_relocEmit prog.relocations info o1
      have hK2 : (match prog.kernel with | none => (0, textFileEnd) | some kb => let off := alignUp textFileEnd pageSize; (off, off + kb.size)).2 = afterKern := by
        cases hK : prog.kernel <;> simp [afterKern, kernFileOff, hK]
      have hRelOffEq : (if prog.relocations.isEmpty then (0, relBase) else (relBase, relBase + prog.relocations.size * 8)).1 = reloff := by
        cases hR : prog.relocations.isEmpty <;> simp [reloff, hR]
      have hForNorm : forIn (m := Except String) prog.relocations o1 (fun rel out =>
          let out := pushU32LE out rel.patchOffset
          let out := pushU32LE out info
          pure (.yield out)) = .ok o2 := by
        have hO1Eq : pushZeros outAfterKern
            ((if prog.relocations.isEmpty then
                (0, alignUp (match prog.kernel with | none => (0, textFileEnd) | some kb => let off := alignUp textFileEnd pageSize; (off, off + kb.size)).2 8)
              else
                (alignUp (match prog.kernel with | none => (0, textFileEnd) | some kb => let off := alignUp textFileEnd pageSize; (off, off + kb.size)).2 8,
                 alignUp (match prog.kernel with | none => (0, textFileEnd) | some kb => let off := alignUp textFileEnd pageSize; (off, off + kb.size)).2 8 + prog.relocations.size * 8)).1 - outAfterKern.size) = o1 := by
          rw [hK2]; change pushZeros outAfterKern ((if prog.relocations.isEmpty then (0, relBase) else (relBase, relBase + prog.relocations.size * 8)).1 - outAfterKern.size) = o1; rw [hRelOffEq]
        rw [← hO1Eq]; exact hFor
      have hO2Eq : o2 = o2' := Except.ok.inj (hForNorm.symm.trans hFor')
      subst hO2Eq
      have hLe : afterKern ≤ relBase := alignUp_ge_local afterKern 8
      have hO1Sz : o1.size = reloff := by
        dsimp only [o1, reloff]; rw [hRelE, ba_size_pushZeros, hOutAfterKernSz]; simp; omega
      refine ⟨o2, ⟨bytePrefix_trans (bytePrefix_pushZeros _ _) hP12,
        by rw [hSz2, hO1Sz]; dsimp only [reloff, symoff]; rw [hRelE]; simp, ?_⟩, hEmit⟩
      intro kO hKO _ ri hri
      have hr := hRd2 ri hri
      rw [hO1Sz] at hr
      simp only [info, kOrd, hKO, Option.get!_some] at hr
      exact hr
    · have hF := Bool.eq_false_iff.mpr hRelNE
      have hLe : afterKern ≤ relBase := alignUp_ge_local afterKern 8
      have hRelE : prog.relocations.isEmpty = true := by simpa using hF
      simp only [hF, Bool.false_eq_true, ↓reduceIte] at hEmit
      exact ⟨outAfterKern, ⟨bytePrefix_refl _, by rw [hOutAfterKernSz]; dsimp only [symoff]; rw [hRelE]; simpa using hLe,
        fun _ _ hContra => by rw [hF] at hContra; cases hContra⟩, hEmit⟩
  dsimp -zeta -zetaHave only [jpR11] at hEmit'; clear jpR11 hEmit; have hEmit := hEmit'; clear hEmit'
  have hPreKernRel := hRelPayAll.1
  have hOutRelLeSym := hRelPayAll.2.1
  have hRelReads := hRelPayAll.2.2
  -- Final symtab + strtab!
  let outPadSym := pushZeros outAfterRel (symoff - outAfterRel.size)
  let outWithSym := outPadSym ++ symEntries
  have hBsEq : bs = outWithSym ++ strtab := by
    have hK2 : (match prog.kernel with | none => (0, textFileEnd) | some kb => let off := alignUp textFileEnd pageSize; (off, off + kb.size)).2 = afterKern := by
      cases hK : prog.kernel <;> simp [afterKern, kernFileOff, hK]
    have hR2 : (if prog.relocations.isEmpty then (0, relBase) else (relBase, relBase + prog.relocations.size * 8)).2 = symoff := by
      cases hR : prog.relocations.isEmpty <;> simp [symoff, hR]
    have hPadEq : pushZeros outAfterRel
        ((if prog.relocations.isEmpty then
            (0, alignUp (match prog.kernel with | none => (0, textFileEnd) | some kb => let off := alignUp textFileEnd pageSize; (off, off + kb.size)).2 8)
          else
            (alignUp (match prog.kernel with | none => (0, textFileEnd) | some kb => let off := alignUp textFileEnd pageSize; (off, off + kb.size)).2 8,
             alignUp (match prog.kernel with | none => (0, textFileEnd) | some kb => let off := alignUp textFileEnd pageSize; (off, off + kb.size)).2 8 + prog.relocations.size * 8)).2 - outAfterRel.size) = outPadSym := by
      rw [hK2]; change pushZeros outAfterRel ((if prog.relocations.isEmpty then (0, relBase) else (relBase, relBase + prog.relocations.size * 8)).2 - outAfterRel.size) = outPadSym; rw [hR2]
    have hEmit' : (outWithSym ++ strtab) = bs := by
      have hE := Except.ok.inj hEmit
      dsimp only [outWithSym]
      rw [← hPadEq]; exact hE
    exact hEmit'.symm
  have hPreRelBs : BytePrefix outAfterRel bs := by
    rw [hBsEq]
    exact bytePrefix_trans (bytePrefix_pushZeros _ _)
      (bytePrefix_trans (bytePrefix_append_left _ _) (bytePrefix_append_left _ _))
  have hOutPadSymSz : outPadSym.size = symoff := by
    dsimp only [outPadSym]; rw [ba_size_pushZeros]; omega
  have hOutWithSymSz : outWithSym.size = stroff := by
    dsimp only [outWithSym, stroff]; rw [ByteArray.size_append, hOutPadSymSz]
  have hBsSz : bs.size = stroff + strtab.size := by
    rw [hBsEq, ByteArray.size_append, hOutWithSymSz]
  have hCSymEnt : ChunkAt bs symoff symEntries := by
    rw [hBsEq]
    exact chunkAt_mono (bytePrefix_append_left outWithSym strtab)
      (by rw [← hOutPadSymSz]; exact chunkAt_append_right outPadSym symEntries)
  have hCStrtab : ChunkAt bs stroff strtab := by
    rw [hBsEq, ← hOutWithSymSz]; exact chunkAt_append_right outWithSym strtab
  -- Chain all BytePrefix hops to final `bs`!
  have hPreConstBs : BytePrefix outWithConst bs :=
    bytePrefix_trans hPreConstKern (bytePrefix_trans hPreKernRel hPreRelBs)
  have hPreCmdsBs : BytePrefix outCmds bs := bytePrefix_trans hPreCmdsConst hPreConstBs
  have hPreIdBs : BytePrefix outIdent bs := bytePrefix_trans hPreIdCmds hPreCmdsBs
  have hPrePDBs : BytePrefix outPD bs := bytePrefix_trans hPrePDId hPreIdBs
  have hPreTensBs : BytePrefix outTens bs := bytePrefix_trans hPreTensPD hPrePDBs
  have hPreBufBs : BytePrefix outBuf bs := bytePrefix_trans hPreBufTens hPreTensBs
  have hPreSymBs : BytePrefix outSym bs := bytePrefix_trans hPreSymBuf hPreBufBs
  have hPreFvmBs : BytePrefix outFvm bs := bytePrefix_trans hPreFvmSym hPreSymBs
  have hPreKernBs : BytePrefix outKern bs := bytePrefix_trans hPreKernFvm hPreFvmBs
  have hPreTextBs : BytePrefix outText bs := bytePrefix_trans hPreTextKern hPreKernBs
  have hPreDataBs : BytePrefix outData bs := bytePrefix_trans hPreDataText hPreTextBs
  have hPrePZBs : BytePrefix outPZ bs := bytePrefix_trans hPrePZData hPreDataBs
  have hPreHdrBs : BytePrefix outHdr bs := bytePrefix_trans hPreHdrPZ hPrePZBs
  have hIdentOffSz : identOff = progDescOff + progDesc.size := by
    dsimp only [identOff, outPD, progDescOff]; rw [ByteArray.size_append]
  have hNoteOffSpec : OptChunkOffSpec identCmd? bs identOff noteOff := by
    unfold OptChunkOffSpec
    cases hIC : identCmd? with
    | none => dsimp only [noteOff, outIdent]; rw [hIC]
    | some c =>
      have hPre1 : BytePrefix (outPD ++ c) bs := by
        dsimp only [outIdent] at hPreIdBs; rw [hIC] at hPreIdBs; exact hPreIdBs
      refine ⟨?_, ?_⟩
      · dsimp only [noteOff, outIdent, identOff]; rw [hIC, ByteArray.size_append]
      · dsimp only [identOff]; exact chunkAt_mono hPre1 (chunkAt_append_right outPD c)
  have hCmdsEndSpec : OptChunkOffSpec noteCmd? bs noteOff headerEnd := by
    unfold OptChunkOffSpec
    cases hNC : noteCmd? with
    | none => rw [← hOutCmdsSz]; dsimp only [outCmds]; rw [hNC]
    | some c =>
      have hPre1 : BytePrefix (outIdent ++ c) bs := by
        dsimp only [outCmds] at hPreCmdsBs; rw [hNC] at hPreCmdsBs; exact hPreCmdsBs
      refine ⟨?_, ?_⟩
      · rw [← hOutCmdsSz]; dsimp only [outCmds, noteOff]; rw [hNC, ByteArray.size_append]
      · dsimp only [noteOff]; exact chunkAt_mono hPre1 (chunkAt_append_right outIdent c)
  clear_value outHdr outPZ outText outSym outPD outIdent outCmds outPadText outWithText outPadConst outWithConst outAfterKern outPadSym outWithSym
  -- Assemble `HwxLayout prog bs`!
  refine ⟨{
    encText := encText
    hEnc := hEnc
    hRecBounds := hRecBounds
    barTableOffset := barTableOffset
    hBarSlot := hBarSlot
    hNoteAllow := hNoteAllow
    hConstPos := hConstPos
    hSurfCnt := hSurfCnt
    spans := surfacePlans.map (fun p => p.2.1)
    sectSizes := surfacePlans.map (fun p => p.2.2.1)
    allocSizes := surfacePlans.map (fun p => p.2.2.2)
    surfVmAddrs := surfVmAddrs
    surfOrdinals := surfOrdinals
    hArrSz := ⟨by simp [hPlansSz], by simp [hPlansSz], by simp [hPlansSz],
      by rw [hAddrSz, hPlansSz], by rw [hOrdSz, hPlansSz]⟩
    hSurfValid := fun i hi => by
      have hP := hPlansSpec i hi
      have hPl1 : (surfacePlans.map (fun p => p.2.1))[i]! = surfacePlans[i]!.2.1 := by
        rw [getElem!_pos _ i (by simp [hPlansSz, hi]), Array.getElem_map, getElem!_pos _ i (by omega)]
      have hPl2 : (surfacePlans.map (fun p => p.2.2.1))[i]! = surfacePlans[i]!.2.2.1 := by
        rw [getElem!_pos _ i (by simp [hPlansSz, hi]), Array.getElem_map, getElem!_pos _ i (by omega)]
      have hPl3 : (surfacePlans.map (fun p => p.2.2.2))[i]! = surfacePlans[i]!.2.2.2 := by
        rw [getElem!_pos _ i (by simp [hPlansSz, hi]), Array.getElem_map, getElem!_pos _ i (by omega)]
      rw [hPl1, hPl2, hPl3]; exact hP.2
    hSurfShortNodup := hShortNd
    hSurfSymNodup := hSymNd
    hInOutCnt := hInOutCnt
    scratchVmSize? := Option.map (fun x => x.snd) scratchPlan?
    scratchVmAddr? := scratchVmAddr?
    hScratchSpec := by
      unfold ScratchLayoutSpec
      unfold ScratchVmPost at hScAddrOk
      cases hS : prog.scratch <;> cases hP : scratchPlan? <;> cases hA : scratchVmAddr? <;>
        simp [hS, hP, hA] at hScratchOk hScAddrOk ⊢
      exact ⟨hScratchOk.2.1, hScratchOk.2.2.1, hScratchOk.2.2.2.1, hScratchOk.2.2.2.2.1,
        hScratchOk.2.2.2.2.2.1, hScratchOk.2.2.2.2.2.2.1, hScratchOk.2.2.2.2.2.2.2.1,
        hScratchOk.2.2.2.2.2.2.2.2, hScAddrOk.2.2.2⟩
    textVmAddr := textVmAddr
    constRelOff := constRelOff
    textFileSize := textFileSize
    textVmSize := textVmSize
    constVmAddr := constVmAddr
    hTextVm := ⟨by rw [hScAddrOk.1]; cases scratchPlan? <;> rfl, rfl, rfl, rfl,
      by dsimp only [textVmSize, textFileSize, constRelOff] at hTxtGt ⊢; omega,
      hConstVmNat, hConstAddEl.2.1⟩
    kernVmAddr? := kernVmAddr?
    kernOrdinal? := kernOrdinal?
    kernVmSize := kernVmSize
    hKernSpec := by unfold KernLayoutSpec; exact hKernSpec
    totalSurfVmSize := totalSurfVmSize
    hSurfVmBase := fun i hi => by
      have h1 := hSurfVmAll i (by omega)
      rw [hVmAfterKernNat, hOrdAfterKern] at h1
      have hMapEq : ((List.range' 0 i).map (fun j => surfacePlans[j]!.2.2.2.toNat)) =
          ((List.range' 0 i).map (fun j => (surfacePlans.map (fun (p : SurfaceSpec × UInt64 × UInt64 × UInt64) => p.2.2.2))[j]!.toNat)) := by
        apply List.map_congr_left
        intro j hj
        rw [List.mem_range'] at hj
        rw [getElem!_pos (surfacePlans.map (fun (p : SurfaceSpec × UInt64 × UInt64 × UInt64) => p.2.2.2)) j (by simp [hPlansSz]; omega),
            Array.getElem_map, getElem!_pos surfacePlans j (by omega)]
      rw [hMapEq] at h1; exact h1
    hTotalSurfVm := by
      rw [hTotSurfEq, hPlansSz]
      congr 1; apply List.map_congr_left
      intro j hj; rw [List.mem_range'] at hj
      rw [getElem!_pos surfacePlans j (by omega), getElem!_pos (surfacePlans.map _) j (by simp [hPlansSz]; omega),
          Array.getElem_map]
    hNonGuardVm := by cases scratchPlan? <;> simpa using hNonGuardVm
    hRelocsValid := hRelocsValid
    workHint := workHint
    hWorkHint := by dsimp only [workHint] at hWhGt ⊢; exact Nat.not_lt.mp hWhGt
    progDesc := progDesc
    hProgDesc := by rwa [← hUsableMap]
    bufRefCmds := bufRefCmds
    tensorDescCmds := tensorDescCmds
    hCmdArrSz := ⟨by rw [hBufSz, hPlansSz], by rw [hTensSz, hPlansSz]⟩
    hBufRefCmds := fun i hi => by
      have h1 := (hCmdsAll i (by omega)).1
      have hEq : surfacePlans[i]!.1 = prog.surfaces[i]! := (hPlansSpec i hi).1
      rwa [hEq] at h1
    hTensorDescCmds := fun i hi => by
      have h1 := (hCmdsAll i (by omega)).2
      have hEq : surfacePlans[i]!.1 = prog.surfaces[i]! := (hPlansSpec i hi).1
      rwa [hEq] at h1
    identCmd? := identCmd?
    hIdentCmd := hIdentCmd
    noteCmd? := noteCmd?
    hNoteCmd := hNoteCmd
    ncmds := ncmds
    sizeofcmds := sizeofcmds
    headerEnd := headerEnd
    textFileOff := textFileOff
    kernFileOff := kernFileOff
    reloff := reloff
    symoff := symoff
    stroff := stroff
    strtab := strtab
    strOffsets := strOffsets
    hOffsets := ⟨by dsimp only [ncmds, segCount]; rw [hScratchIsSome, hBufSz, hTensSz, hPlansSz, hIdentIsSome, hNoteIsSome],
      by
        dsimp only [ncmds, segCount]; rw [hBufSz, hTensSz, hPlansSz]
        cases scratchPlan?.isSome <;> cases prog.kernel.isSome <;> cases identCmd?.isSome <;> cases noteCmd?.isSome <;>
          simp only [↓reduceIte, Bool.false_eq_true] <;> omega,
      rfl, rfl, rfl, ⟨rfl, by cases hR : prog.relocations.isEmpty <;> (simp [symoff, reloff, relBase, afterKern, textFileEnd, hR]; try rfl)⟩,
      by dsimp only [stroff]; rw [hSymEntSz, hPlansSz],
      hBsSz,
      by
        rw [hBsSz]
        have hLe := Nat.not_lt.mp hTotGt
        cases hR : prog.relocations.isEmpty <;> cases hK : prog.kernel <;>
          simp only [stroff, symoff, relBase, afterKern, kernFileOff, textFileEnd, textFileSize,
            constRelOff, textFileOff, headerEnd, sizeofcmds, segCmdBytes, bufRefBytes, tensorDescBytes,
            identBytes, noteBytes, hR, hK, ↓reduceIte, Bool.false_eq_true] at hLe ⊢ <;> omega,
      by rw [hStrOffSz, hPlansSz], hStrtabPos,
      by
        have hSn : ∀ i, i < prog.surfaces.size → prog.surfaces[i]!.shortName.toUTF8.size ≤ 7 := by
          intro i hi
          have hb := (hCmdsAll i (by omega)).1
          have hEq : surfacePlans[i]!.1 = prog.surfaces[i]! := (hPlansSpec i hi).1
          rw [hEq] at hb
          exact (bufRefSpec_ok _ _ _ hb).2.2.1
        have hStBound : ∀ (len start : Nat) (hB : start + len ≤ surfacePlans.size) (st0 sym0 : ByteArray),
            (forIn (m := Id) (List.range' start len) (st0, sym0) (fun i p =>
              let s := surfacePlans[i]!.1
              pure (.yield ((p.1 ++ s.shortName.toUTF8).push 0,
                pushU64LE (pushU16LE (pushU8 (pushU8 (pushU32LE p.2 p.1.size.toUInt32) 0x0f) surfOrdinals[i]!.toUInt8) 0) surfVmAddrs[i]!)))).1.size ≤
            st0.size + 8 * len := by
          intro len; induction len with
          | zero => intro _ _ st0 _; exact Nat.le_refl _
          | succ l ih =>
            intro start hB st0 sym0
            have h1 := ih (start + 1) (by omega) ((st0 ++ surfacePlans[start]!.1.shortName.toUTF8).push 0)
              (pushU64LE (pushU16LE (pushU8 (pushU8 (pushU32LE sym0 st0.size.toUInt32) 0x0f) surfOrdinals[start]!.toUInt8) 0) surfVmAddrs[start]!)
            have hSz1 : ((st0 ++ surfacePlans[start]!.1.shortName.toUTF8).push 0).size =
                st0.size + surfacePlans[start]!.1.shortName.toUTF8.size + 1 := by
              rw [ByteArray.size_push, ByteArray.size_append]
            have hLe7 : surfacePlans[start]!.1.shortName.toUTF8.size ≤ 7 := by
              have hEq : surfacePlans[start]!.1 = prog.surfaces[start]! := (hPlansSpec start (by omega)).1
              rw [hEq]; exact hSn start (by omega)
            have hStep :
                (forIn (m := Id) (List.range' start (l + 1)) (st0, sym0) (fun i p =>
                  let s := surfacePlans[i]!.1
                  pure (.yield ((p.1 ++ s.shortName.toUTF8).push 0,
                    pushU64LE (pushU16LE (pushU8 (pushU8 (pushU32LE p.2 p.1.size.toUInt32) 0x0f) surfOrdinals[i]!.toUInt8) 0) surfVmAddrs[i]!)))).1.size =
                (forIn (m := Id) (List.range' (start + 1) l)
                  ((st0 ++ surfacePlans[start]!.1.shortName.toUTF8).push 0,
                    pushU64LE (pushU16LE (pushU8 (pushU8 (pushU32LE sym0 st0.size.toUInt32) 0x0f) surfOrdinals[start]!.toUInt8) 0) surfVmAddrs[start]!)
                  (fun i p =>
                    let s := surfacePlans[i]!.1
                    pure (.yield ((p.1 ++ s.shortName.toUTF8).push 0,
                      pushU64LE (pushU16LE (pushU8 (pushU8 (pushU32LE p.2 p.1.size.toUInt32) 0x0f) surfOrdinals[i]!.toUInt8) 0) surfVmAddrs[i]!)))).1.size := by
              simp only [List.range', List.forIn_cons, pure, bind]
            rw [hStep]
            omega
        have hSt := hStBound surfacePlans.size 0 (by omega) (ByteArray.empty.push 0) ByteArray.empty
        have hStEq : strtab.size = (forIn (m := Id) (List.range' 0 surfacePlans.size)
            (ByteArray.empty.push 0, ByteArray.empty) (fun i p =>
              let s := surfacePlans[i]!.1
              pure (.yield ((p.1 ++ s.shortName.toUTF8).push 0,
                pushU64LE (pushU16LE (pushU8 (pushU8 (pushU32LE p.2 p.1.size.toUInt32) 0x0f) surfOrdinals[i]!.toUInt8) 0) surfVmAddrs[i]!)))).1.size := by
          have h1 := congrArg (fun p => p.1.size) hSymPairEq
          simpa only [Id.run, Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero, bind, pure] using h1
        rw [hStEq]; unfold maxStrtabSize; have hE1 : (ByteArray.empty.push 0).size = 1 := rfl; omega,
      hStrtab0,
      fun i hi => by
        have h1 := hSymEntAll i (by omega)
        have hEq : surfacePlans[i]!.1 = prog.surfaces[i]! := (hPlansSpec i hi).1
        rw [hEq] at h1
        exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1⟩⟩
    hHeader := ⟨bytePrefix_readU32LE hPreHdrBs hHdrReads.1,
      bytePrefix_readU32LE hPreHdrBs hHdrReads.2.1,
      bytePrefix_readU32LE hPreHdrBs hHdrReads.2.2.1,
      bytePrefix_readU32LE hPreHdrBs hHdrReads.2.2.2.1,
      bytePrefix_readU32LE hPreHdrBs hHdrReads.2.2.2.2.1,
      bytePrefix_readU32LE hPreHdrBs hHdrReads.2.2.2.2.2.1,
      bytePrefix_readU32LE hPreHdrBs hHdrReads.2.2.2.2.2.2.1,
      bytePrefix_readU32LE hPreHdrBs hHdrReads.2.2.2.2.2.2.2⟩
    pzOff := 32
    dataOff := 32 + 72
    textCmdOff := textCmdOff
    kernCmdOff := kernCmdOff
    surfCmdOffs := Array.ofFn (fun (i : Fin prog.surfaces.size) => outKern.size + 152 * i.val)
    symtabCmdOff := symtabCmdOff
    bufRefOffs := Array.ofFn (fun (i : Fin prog.surfaces.size) => symtabCmdOff + 24 + 32 * i.val)
    tensorDescOffs := Array.ofFn (fun (i : Fin prog.surfaces.size) =>
      symtabCmdOff + 24 + 32 * prog.surfaces.size +
        ((List.range' 0 i.val).map (fun j => tensorDescCmds[j]!.size)).sum)
    progDescOff := progDescOff
    identOff := identOff
    noteOff := noteOff
    hCmdPlacement := ⟨rfl, ⟨cPZ, hPZ, chunkAt_mono hPrePZBs hCPZ⟩, rfl,
      by
        unfold DataCmdPlacement
        unfold DataCmdPost at hDataSpec
        unfold ScratchVmPost at hScAddrOk
        cases hS : prog.scratch <;> cases hP : scratchPlan? <;> cases hA : scratchVmAddr? <;>
          simp [hS, hP, hA] at hDataSpec hScratchOk hScAddrOk ⊢
        · exact hDataSpec
        · rcases hDataSpec with ⟨hSz, cSeg, cSec, h1, h2, hC1, hC2⟩
          exact ⟨hSz, cSeg, cSec, h1, h2, chunkAt_mono hPreDataBs hC1, chunkAt_mono hPreDataBs hC2⟩,
      ⟨cTSeg, cTSecT, cTSecC, hTSeg', hTSecT', hTSecC',
        chunkAt_mono hPreTextBs hCTSeg, chunkAt_mono hPreTextBs hCTSecT, chunkAt_mono hPreTextBs hCTSecC⟩,
      hOutTextSz,
      by
        unfold KernCmdPlacement
        unfold KernCmdPost at hKernCmdSpec
        cases hK : prog.kernel <;> cases hKA : kernVmAddr? <;> simp [hK, hKA] at hKernCmdSpec hOutKernSz ⊢
        · intro i hi
          rw [getElem!_pos _ i (by simp [hi]), Array.getElem_ofFn]; dsimp only; omega
        · rcases hKernCmdSpec with ⟨cSeg, cSec, h1, h2, hC1, hC2⟩
          exact ⟨⟨cSeg, cSec, h1, h2, chunkAt_mono hPreKernBs hC1, chunkAt_mono hPreKernBs hC2⟩,
            fun i hi => by rw [getElem!_pos _ i (by simp [hi]), Array.getElem_ofFn]; dsimp only; omega⟩,
      fun i hi => by
        have h1 := hFvmAll i (by omega)
        have hEq : surfacePlans[i]!.1 = prog.surfaces[i]! := (hPlansSpec i hi).1
        have hPl2 : (surfacePlans.map (fun p => p.2.2.1))[i]! = surfacePlans[i]!.2.2.1 := by
          rw [getElem!_pos _ i (by simp [hPlansSz, hi]), Array.getElem_map, getElem!_pos _ i (by omega)]
        have hPl3 : (surfacePlans.map (fun p => p.2.2.2))[i]! = surfacePlans[i]!.2.2.2 := by
          rw [getElem!_pos _ i (by simp [hPlansSz, hi]), Array.getElem_map, getElem!_pos _ i (by omega)]
        have hOff : (Array.ofFn (fun (j : Fin prog.surfaces.size) => outKern.size + 152 * j.val))[i]! =
            outKern.size + 152 * i := by
          rw [getElem!_pos _ i (by simp [hi]), Array.getElem_ofFn]
        rw [hPl2, hPl3, hOff]
        rcases hSP : surfacePlans[i]! with ⟨s0, sp0, ss0, al0⟩
        rw [hSP] at h1 hEq; dsimp only at h1 hEq ⊢; rw [hEq] at h1
        rcases h1 with ⟨cSeg, cSec, hs1, hs2, hc1, hc2⟩
        exact ⟨cSeg, cSec, hs1, hs2, chunkAt_mono hPreFvmBs hc1, chunkAt_mono hPreFvmBs hc2⟩,
      by dsimp only [symtabCmdOff]; rw [hOutFvmSz, hOutKernSz, hPlansSz],
      bytePrefix_readU32LE hPreSymBs hSymCmdReads.1,
      bytePrefix_readU32LE hPreSymBs hSymCmdReads.2.1,
      bytePrefix_readU32LE hPreSymBs hSymCmdReads.2.2.1,
      bytePrefix_readU32LE hPreSymBs hSymCmdReads.2.2.2.1,
      bytePrefix_readU32LE hPreSymBs hSymCmdReads.2.2.2.2.1,
      bytePrefix_readU32LE hPreSymBs hSymCmdReads.2.2.2.2.2,
      by simp,
      fun i hi => by
        have hOff : (Array.ofFn (fun (j : Fin prog.surfaces.size) => symtabCmdOff + 24 + 32 * j.val))[i]! =
            symtabCmdOff + 24 + 32 * i := by
          rw [getElem!_pos _ i (by simp [hi]), Array.getElem_ofFn]
        rw [hOff]
        refine ⟨rfl, ?_⟩
        have hC := hBufSpec.2.2 i (by omega)
        rw [hOutSymSz, hBufSum32 i (by omega)] at hC
        exact chunkAt_mono hPreBufBs hC,
      by simp,
      fun i hi => by
        have hOff : (Array.ofFn (fun (j : Fin prog.surfaces.size) =>
            symtabCmdOff + 24 + 32 * prog.surfaces.size +
              ((List.range' 0 j.val).map (fun k => tensorDescCmds[k]!.size)).sum))[i]! =
            symtabCmdOff + 24 + 32 * prog.surfaces.size +
              ((List.range' 0 i).map (fun k => tensorDescCmds[k]!.size)).sum := by
          rw [getElem!_pos _ i (by simp [hi]), Array.getElem_ofFn]
        rw [hOff]
        refine ⟨rfl, ?_⟩
        have hC := hTensSpec.2.2 i (by omega)
        rw [hOutBufSz] at hC
        exact chunkAt_mono hPreTensBs hC,
      by dsimp only [progDescOff]; rw [hTensSpec.2.1, hOutBufSz, hTensSz, hPlansSz],
      chunkAt_mono hPrePDBs hCPD,
      hIdentOffSz,
      hNoteOffSpec,
      hCmdsEndSpec⟩
    hPayloads := ⟨chunkAt_mono hPreConstBs hCTextPay,
      chunkAt_mono hPreConstBs hCConstPay,
      fun kb hK => chunkAt_mono (bytePrefix_trans hPreKernRel hPreRelBs) (hCKernPay kb hK),
      fun kOrd hKO hRelNE ri hri =>
        ⟨bytePrefix_readU32LE hPreRelBs (hRelReads kOrd hKO hRelNE ri hri).1,
         bytePrefix_readU32LE hPreRelBs (hRelReads kOrd hKO hRelNE ri hri).2⟩,
      fun si hsi => by
        have h1 := hSymEntAll si (by omega)
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [chunkAt_readU32LE hCSymEnt (by rw [hSymEntSz]; omega)]; exact h1.2.2.2.2.1
        · rw [Nat.add_assoc, chunkAt_readU8 hCSymEnt (by rw [hSymEntSz]; omega)]; exact h1.2.2.2.2.2.1
        · rw [Nat.add_assoc, chunkAt_readU8 hCSymEnt (by rw [hSymEntSz]; omega)]; exact h1.2.2.2.2.2.2.1
        · rw [Nat.add_assoc, chunkAt_readU64LE hCSymEnt (by rw [hSymEntSz]; omega)]; exact h1.2.2.2.2.2.2.2,
      hCStrtab⟩
  }⟩


end Vane.Proofs.C5HwxRoundTrip
