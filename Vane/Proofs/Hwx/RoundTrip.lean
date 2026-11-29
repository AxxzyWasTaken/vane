import Vane.Proofs.Hwx.FinalGlue

/-!
# HWX container round trip: `emitHwx` → `validateHwx`

`emitHwx_validateHwx_roundTrip`: the real TCB container parser `Vane.Hwx.validateHwx` accepts every
container produced by `Vane.Hwx.emitHwx`, and the decoded `HwxInfo` agrees with the source
`HwxProgram` on target, ident, note version, every surface's name/symbol/direction/shape/strides,
scratch usable size, relocation patch offsets, kernel/scratch section presence, and the BAR slot
resolution used by `Vane.Verify`.

The proof runs on `validateHwxG`, a copy of `validateHwx` that is generic over its three private
record types; `validateHwx` is a definitional instance of it (see the final theorem).
-/

namespace Vane.Proofs.HwxRoundTrip

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx

/-- Everything the round trip establishes about the decoded `HwxInfo`. -/
def RoundTripProps (prog : HwxProgram) (info : HwxInfo) : Prop :=
  info.target = prog.target ∧
  info.ident = prog.ident ∧
  info.noteVersion = prog.noteVersion ∧
  info.surfaces.size = prog.surfaces.size ∧
  (∀ i, i < prog.surfaces.size →
    info.surfaces[i]!.shortName = prog.surfaces[i]!.shortName ∧
    info.surfaces[i]!.symbolName = prog.surfaces[i]!.symbolName ∧
    info.surfaces[i]!.direction = prog.surfaces[i]!.direction ∧
    info.surfaces[i]!.n = prog.surfaces[i]!.n ∧
    info.surfaces[i]!.channels = prog.surfaces[i]!.channels ∧
    info.surfaces[i]!.height = prog.surfaces[i]!.height ∧
    info.surfaces[i]!.width = prog.surfaces[i]!.width ∧
    info.surfaces[i]!.rowStride = prog.surfaces[i]!.rowStride ∧
    info.surfaces[i]!.planeStride = prog.surfaces[i]!.planeStride ∧
    info.surfaces[i]!.batchStride = prog.surfaces[i]!.batchStride) ∧
  info.scratchUsable = prog.scratch.map (·.usable) ∧
  info.relocPatchOffsets = prog.relocations.map (·.patchOffset) ∧
  info.kernelSection.isSome = prog.kernel.isSome ∧
  info.scratchSection.isSome = prog.scratch.isSome ∧
  Vane.Verify.resolveBarTarget info Vane.Register.barSlotConfigZero = .ok .configZero ∧
  (∀ i, i < prog.surfaces.size →
    Vane.Verify.resolveBarTarget info (prog.barTableSlot + i.toUInt8) = .ok (.surface info.surfaces[i]!)) ∧
  (∀ kSec, info.kernelSection = some kSec →
    Vane.Verify.resolveBarTarget info (prog.barTableSlot + prog.surfaces.size.toUInt8) = .ok (.kernel kSec)) ∧
  (∀ sSec, info.scratchSection = some sSec →
    Vane.Verify.resolveBarTarget info 3 = .ok (.scratch sSec))

/-- What the round trip establishes beyond `RoundTripProps`: the `__TEXT,__text` section of the
    container is the encoded task stream, and every surface's span is `n * batchStride` and fits
    its section. -/
def RoundTripExt (prog : HwxProgram) (bs : ByteArray) (info : HwxInfo) : Prop :=
  (∃ enc, encodeTaskStream prog.target prog.taskStream = .ok enc ∧
    readSlice bs info.textSection.offset.toNat info.textSection.size.toNat = .ok enc.bytes) ∧
  (∀ i, i < prog.surfaces.size →
    info.surfaces[i]!.span.toNat = prog.surfaces[i]!.n.toNat * prog.surfaces[i]!.batchStride.toNat ∧
    info.surfaces[i]!.span ≤ info.surfaces[i]!.sect.size)

theorem mulU64_ok_toNat {a b r : UInt64} {lbl : String} (h : mulU64 a b lbl = .ok r) :
    r.toNat = a.toNat * b.toNat := by
  unfold mulU64 at h
  by_cases hp : a.toNat * b.toNat > maxU64Nat
  · simp [hp, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · simp only [hp, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
    rw [← h]
    exact u64_toNat_of_le _ (by omega)

section Main
variable {BR TD SS : Type} (iBR : Inhabited BR) (iSS : Inhabited SS)
  (mkBR : UInt64 → String → BR) (brAddr : BR → UInt64) (brShort : BR → String)
  (mkTD : Nat → Nat → SurfaceDirection → UInt32 → UInt32 → UInt32 → UInt32 → UInt64 → UInt64 → UInt64 →
    String → String → TD)
  (tdDir : TD → SurfaceDirection) (tdN tdC tdH tdW : TD → UInt32) (tdBS tdPS tdRS : TD → UInt64)
  (tdSym tdShort : TD → String)
  (mkSS : UInt32 → UInt64 → SectionInfo → SS) (ssProt : SS → UInt32) (ssVm : SS → UInt64) (ssSect : SS → SectionInfo)
  (m9 : (motive : Option TD → Type) → (x : Option TD) → ((t : TD) → motive (some t)) → (Unit → motive none) → motive x)

theorem validateHwxG_ok (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)
    (hBR : ∀ a s, brAddr (mkBR a s) = a ∧ brShort (mkBR a s) = s)
    (hSS : ∀ p v s, ssProt (mkSS p v s) = p ∧ ssVm (mkSS p v s) = v ∧ ssSect (mkSS p v s) = s)
    (hTD : ∀ o c d n ch h w bS pS rS sy sh,
      let t := mkTD o c d n ch h w bS pS rS sy sh
      tdDir t = d ∧ tdN t = n ∧ tdC t = ch ∧ tdH t = h ∧ tdW t = w ∧ tdBS t = bS ∧ tdPS t = pS ∧
      tdRS t = rS ∧ tdSym t = sy ∧ tdShort t = sh)
    (hm9 : ∀ (motive : Option TD → Type) (t : TD) a c, m9 motive (some t) a c = a t) :
    ∃ info, validateHwxG iBR iSS mkBR brAddr brShort mkTD tdDir tdN tdC tdH tdW tdBS tdPS tdRS tdSym tdShort
      mkSS ssProt ssVm ssSect m9 bs = .ok info ∧ RoundTripProps prog info ∧ RoundTripExt prog bs info := by
  have hB := hwxLayout_basic_bounds prog bs L
  have hH := L.hHeader
  have hOff := L.hOffsets
  have hSC := L.hSurfCnt
  have hCE : 32 + L.sizeofcmds.toUInt32.toNat = L.headerEnd := by rw [hB.2.2.2.2.2.2.2.2.2.2.1]; exact hOff.2.2.1.symm
  obtain ⟨sF, hLoop, hE⟩ := cmdLoop_ok mkBR mkTD mkSS prog bs L
  rw [← hCE] at hLoop
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := final_early mkBR mkTD mkSS prog bs L sF hE
  obtain ⟨l1, l2, l3, l4, _, _, _⟩ := final_late mkBR mkTD mkSS prog bs L sF hE
  obtain ⟨_, _, _, hkS⟩ := kernSecOpt_facts prog bs L
  obtain ⟨hsS, _, _, _⟩ := scratchSecOf_facts prog bs L
  obtain ⟨info, hTail, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14⟩ :=
    final_tail_ok mkBR mkTD mkSS prog bs L sF hE
  have hSegSz : sF.surfaceSegs.size = prog.surfaces.size := by rw [e2]; simp [ssArr, pushN_size]
  obtain ⟨ic, oc, hProt, hic, hoc⟩ := protLoop_ok (mkSS := mkSS) (ssProt := ssProt) (prog := prog) (bs := bs) (L := L)
    (nSec0 prog) (fun p v s => (hSS p v s).1)
  have hBuf := bufLoop_ok iBR iSS mkBR brAddr brShort mkSS ssProt ssVm ssSect prog bs L (nSec0 prog) hBR hSS
  obtain ⟨Y, hTd⟩ := tdLoop_ok (mkTD := mkTD) (tdSym := tdSym) (tdShort := tdShort) (prog := prog) (bs := bs) (L := L)
    (fun o c d n ch h w bS pS rS sy sh => (hTD o c d n ch h w bS pS rS sy sh).2.2.2.2.2.2.2.2)
  have hVal := valLoop_ok iBR iSS mkBR brAddr brShort mkTD tdDir tdN tdC tdH tdW tdBS tdPS tdRS tdSym tdShort
    mkSS ssProt ssVm ssSect m9 prog bs L (nSec0 prog) hBR hSS hTD hm9
  obtain ⟨hD1, hD2, hD3⟩ := final_ranges_ok mkBR mkTD mkSS prog bs L sF hE
  have hSymU : L.symoff.toUInt32.toNat = L.symoff :=
    u32_toNat_of_le _ (by unfold maxFileSize maxU32Nat at *; omega)
  have hStrU : L.stroff.toUInt32.toNat = L.stroff :=
    u32_toNat_of_le _ (by unfold maxFileSize maxU32Nat at *; omega)
  have hStrSzU : L.strtab.size.toUInt32.toNat = L.strtab.size :=
    u32_toNat_of_le _ (by unfold maxFileSize maxU32Nat at *; omega)
  have hNsU : prog.surfaces.size.toUInt32.toNat = prog.surfaces.size :=
    u32_toNat_of_le _ (by unfold maxU32Nat; omega)
  have hNG : sF.totalNonGuardVm ≤ maxTotalNonGuardVmSize := by
    have h1 := L.hNonGuardVm
    have h2 := L.hTotalSurfVm
    have hAl : ((List.range prog.surfaces.size).map (fun i => alignUp L.allocSizes[i]!.toNat pageSize)).sum =
        ((List.range' 0 prog.surfaces.size).map (fun j => L.allocSizes[j]!.toNat)).sum := by
      rw [List.range_eq_range']
      congr 1
      refine List.map_congr_left (fun i hi => ?_)
      rw [List.mem_range'_1] at hi
      exact alignUp_id_of_dvd _ _ (L.hSurfValid i (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.1
    rw [e3, hAl, ← h2]; omega
  have hPost := postLoopG_eval iBR iSS brAddr brShort tdDir tdN tdC tdH tdW tdBS tdPS tdRS tdSym tdShort ssProt ssVm
    ssSect m9 bs prog.target prog.target.profile (32 + L.sizeofcmds.toUInt32.toNat) sF
    (textSecOf prog bs L (if prog.scratch.isSome then 1 else 0))
    (constSecOf prog bs L (if prog.scratch.isSome then 1 else 0))
    L.symoff.toUInt32 prog.surfaces.size.toUInt32 L.stroff.toUInt32 L.strtab.size.toUInt32 ic oc _ Y _ info
    (by rw [l1, hCE]) e4 e5 e7 e8 (by rw [e6, e10, hsS]) (by omega) (by omega) (by rw [e2]; exact hProt) hic hoc hNG l2
    (by omega) (by rw [hNsU]; unfold maxSymtabSyms; omega)
    (by rw [hStrSzU]; exact hOff.2.2.2.2.2.2.2.2.2.2.1)
    (by rw [hStrSzU]; exact hOff.2.2.2.2.2.2.2.2.2.2.2.1)
    hD1 hD2 (by rw [hSymU, hStrU, hStrSzU, hNsU, hCE]; exact hD3)
    (by rw [l3, hSegSz]; simp [brArr, pushN_size]) (by rw [l4, hSegSz]; simp [tdArr, pushN_size])
    (by rw [hSegSz, l3, e2]; exact hBuf) (by rw [l4]; exact hTd) (by rw [hSegSz, l3, e2, l4]; exact hVal) hTail
  refine ⟨info, ?_, ⟨t5, t6, t7, t8, fun i hi => ?_, t4, t9, ?_, ?_, t10, t11, t12, t13⟩, ⟨L.encText, L.hEnc, ?_⟩, fun i hi => ?_⟩
  · unfold validateHwxG
    refine hwx_if_neg_ok (by simp only [Bool.or_eq_true, decide_eq_true_eq, not_or]; omega) ?_
    refine except_bind_ok_intro hH.1 ?_
    refine hwx_if_neg_ok (by simp) ?_
    refine except_bind_ok_intro hH.2.1 ?_
    refine hwx_if_neg_ok (by simp) ?_
    refine except_bind_ok_intro hH.2.2.1 ?_
    rw [target_cpuSubtype_roundTrip]
    refine except_bind_ok_intro rfl ?_
    refine except_bind_ok_intro hH.2.2.2.1 ?_
    refine hwx_if_neg_ok (by simp) ?_
    refine except_bind_ok_intro hH.2.2.2.2.1 ?_
    refine hwx_if_neg_ok (by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt32.lt_iff_toNat_lt, hB.2.2.2.2.2.2.2.2.2.1]
      simp only [UInt32.toNat_ofNat]; omega) ?_
    refine except_bind_ok_intro hH.2.2.2.2.2.1 ?_
    refine hwx_if_neg_ok (by rw [hCE]; omega) ?_
    refine except_bind_ok_intro hH.2.2.2.2.2.2.1 ?_
    refine hwx_if_neg_ok (by simp) ?_
    refine except_bind_ok_intro hH.2.2.2.2.2.2.2 ?_
    refine hwx_if_neg_ok (by simp) ?_
    refine except_bind_ok_intro hLoop ?_
    exact hPost
  · rw [t1, pushN_get0 _ _ i hi]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [t2]; exact hkS
  · rw [t3]; exact hsS
  · rw [t14]; exact hwxLayout_text_slice prog bs L _ rfl rfl
  · rw [t1, pushN_get0 _ _ i hi]
    obtain ⟨_, _, _, _, _, _, _, hSpan, _, hLe, _⟩ := L.hSurfValid i hi
    exact ⟨mulU64_ok_toNat (hSpan ""), hLe⟩

end Main

/-- Container round trip with the text-section and surface-span facts: `validateHwx` accepts every
    container `emitHwx prog` produces, with `RoundTripProps` and `RoundTripExt`. -/
theorem emitHwx_validateHwx_roundTrip_ext (prog : HwxProgram) (bs : ByteArray)
    (h : emitHwx prog = .ok bs) :
    ∃ info : HwxInfo, validateHwx bs = .ok info ∧ RoundTripProps prog info ∧ RoundTripExt prog bs info := by
  obtain ⟨L⟩ := emitHwx_produces_layout prog bs h
  refine (validateHwxG_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ prog bs L ?_ ?_ ?_ ?_ :
    ∃ info, validateHwx bs = .ok info ∧ RoundTripProps prog info ∧ RoundTripExt prog bs info)
  · intro a s; exact ⟨rfl, rfl⟩
  · intro p v s; exact ⟨rfl, rfl, rfl⟩
  · intro o c d n ch hh w bS pS rS sy sh
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro motive t a c; rfl

/-- **Container round trip**: the real TCB parser `Vane.Hwx.validateHwx` accepts
    every container produced by `Vane.Hwx.emitHwx prog`, and the decoded `HwxInfo` agrees with `prog`
    on target, ident, note version, every surface's short name / symbol name / direction / shape /
    strides, scratch usable size, relocation patch offsets, presence of the kernel and scratch
    sections, and the BAR-slot resolution (`Vane.Verify.resolveBarTarget`) of the config-zero slot,
    every surface slot, the kernel slot, and the scratch slot. -/
theorem emitHwx_validateHwx_roundTrip (prog : HwxProgram) (bs : ByteArray)
    (h : emitHwx prog = .ok bs) :
    ∃ info : HwxInfo, validateHwx bs = .ok info ∧
      info.target = prog.target ∧
      info.ident = prog.ident ∧
      info.noteVersion = prog.noteVersion ∧
      info.surfaces.size = prog.surfaces.size ∧
      (∀ i, i < prog.surfaces.size →
        info.surfaces[i]!.shortName = prog.surfaces[i]!.shortName ∧
        info.surfaces[i]!.symbolName = prog.surfaces[i]!.symbolName ∧
        info.surfaces[i]!.direction = prog.surfaces[i]!.direction ∧
        info.surfaces[i]!.n = prog.surfaces[i]!.n ∧
        info.surfaces[i]!.channels = prog.surfaces[i]!.channels ∧
        info.surfaces[i]!.height = prog.surfaces[i]!.height ∧
        info.surfaces[i]!.width = prog.surfaces[i]!.width ∧
        info.surfaces[i]!.rowStride = prog.surfaces[i]!.rowStride ∧
        info.surfaces[i]!.planeStride = prog.surfaces[i]!.planeStride ∧
        info.surfaces[i]!.batchStride = prog.surfaces[i]!.batchStride) ∧
      info.scratchUsable = prog.scratch.map (·.usable) ∧
      info.relocPatchOffsets = prog.relocations.map (·.patchOffset) ∧
      info.kernelSection.isSome = prog.kernel.isSome ∧
      info.scratchSection.isSome = prog.scratch.isSome ∧
      Vane.Verify.resolveBarTarget info Vane.Register.barSlotConfigZero = .ok .configZero ∧
      (∀ i, i < prog.surfaces.size →
        Vane.Verify.resolveBarTarget info (prog.barTableSlot + i.toUInt8) = .ok (.surface info.surfaces[i]!)) ∧
      (∀ kSec, info.kernelSection = some kSec →
        Vane.Verify.resolveBarTarget info (prog.barTableSlot + prog.surfaces.size.toUInt8) = .ok (.kernel kSec)) ∧
      (∀ sSec, info.scratchSection = some sSec →
        Vane.Verify.resolveBarTarget info 3 = .ok (.scratch sSec)) := by
  obtain ⟨info, hOk, hProps, _⟩ := emitHwx_validateHwx_roundTrip_ext prog bs h
  exact ⟨info, hOk, hProps⟩

end Vane.Proofs.HwxRoundTrip
