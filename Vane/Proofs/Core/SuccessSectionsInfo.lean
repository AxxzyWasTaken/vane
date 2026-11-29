import Vane.Proofs.Hwx.RoundTrip

/-!
# Facts about a validated container that the load-section stage needs

The container round trip (`emitHwx_validateHwx_roundTrip_ext`) does not say what
`validateHwx` stores in `info.taskStream`, nor that a surface's span fits its VM size.
`emitHwx_validateHwx_sections` adds both: `info.taskStream` is the result of the TCB
`validateTaskStream` on the encoded task stream, and `span ≤ vmSize` for every surface.

`validateHwxG_ok_sections` replays the glue of `validateHwxG_ok` (same calls to the existing
lemmas, in the same order) with this stronger conclusion; `Vane/Proofs/Hwx/*` is not edited.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Proofs.HwxRoundTrip

/-! ## Postconditions of an `Except` computation -/

/-- Every successful result of `m` satisfies `P`. -/
def Post {α : Type} (P : α → Prop) (m : Except String α) : Prop := ∀ r, m = .ok r → P r

theorem Post.of_pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Post P (pure a) := by
  intro r hr; cases hr; exact h
theorem Post.of_throw {α : Type} {P : α → Prop} {e : String} : Post P (throw e) := by
  intro r hr; cases hr
theorem Post.of_throw_bind {α β : Type} {P : β → Prop} {e : String} {f : α → Except String β} :
    Post P ((throw e : Except String α) >>= f) := by
  intro r hr; cases hr
theorem Post.of_bind {α β : Type} {P : β → Prop} {m : Except String α} {f : α → Except String β}
    (h : ∀ a, Post P (f a)) : Post P (m >>= f) := by
  intro r hr
  obtain ⟨a, _, ha⟩ := except_bind_ok_elim hr
  exact h a r ha
theorem Post.of_ite {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {t e : Except String α}
    (ht : Post P t) (he : Post P e) : Post P (if c then t else e) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte] <;> assumption

/-- The tail of the container validator stores the result of `validateTaskStream` on the text
    section, and the surfaces it was given. -/
theorem tailG_taskStream (bs : ByteArray) (target : Target) (prof : TargetProfile) (symoff nsyms stroff strsize : UInt32)
    (allSections : Array SectionInfo) (vs : Array ValidatedSurface) (textSec constSec : SectionInfo)
    (k? s? : Option SectionInfo) (svm? : Option UInt64) (pd? : Option (Nat × Nat)) (hasScratch : Bool)
    (ident? : Option String) (note? : Option UInt32) (info : HwxInfo)
    (h : tailG bs target prof symoff nsyms stroff strsize allSections vs textSec constSec k? s? svm? pd? hasScratch
      ident? note? = .ok info) :
    ∃ textBytes ts, readSlice bs textSec.offset.toNat textSec.size.toNat = .ok textBytes ∧
      validateTaskStream target textBytes = .ok ts ∧ info.taskStream = ts ∧ info.surfaces = vs := by
  unfold tailG at h
  obtain ⟨_, _, h⟩ := except_bind_ok_elim h
  obtain ⟨_, h⟩ := except_if_throw_ok_elim h
  obtain ⟨_, _, h⟩ := except_bind_ok_elim h
  obtain ⟨_, _, h⟩ := except_bind_ok_elim h
  obtain ⟨textBytes, hText, h⟩ := except_bind_ok_elim h
  obtain ⟨ts, hTs, h⟩ := except_bind_ok_elim h
  refine ⟨textBytes, ts, hText, hTs, ?_⟩
  refine (?_ : Post (fun info : HwxInfo => info.taskStream = ts ∧ info.surfaces = vs) _) info h
  clear h
  rcases pd? with _ | loc
  · exact Post.of_throw_bind
  apply Post.of_bind; rintro ⟨pdOff, pdSize⟩
  refine Post.of_ite Post.of_throw_bind (Post.of_ite Post.of_throw_bind (Post.of_bind fun pdActual => ?_))
  refine Post.of_ite (Post.of_bind fun _ => Post.of_bind fun barTableOff => ?_) (Post.of_bind fun barTableOff => ?_)
  all_goals
    refine Post.of_bind fun records => Post.of_ite Post.of_throw_bind ?_
    refine Post.of_ite (Post.of_bind fun u => Post.of_ite Post.of_throw_bind (Post.of_bind fun wh => Post.of_bind ?_))
      (Post.of_bind fun wh => Post.of_bind ?_)
  all_goals
    rintro ⟨usable?, workHint⟩
    refine Post.of_ite Post.of_throw_bind (Post.of_bind fun _ => Post.of_bind fun _ => ?_)
    refine Post.of_ite ?_ (Post.of_pure ⟨rfl, rfl⟩)
    rcases k? with _ | k
    · exact Post.of_throw_bind
    · exact Post.of_bind fun kSec => Post.of_ite Post.of_throw_bind
        (Post.of_ite Post.of_throw_bind (Post.of_bind fun _ => Post.of_pure ⟨rfl, rfl⟩))

/-! ## The validated container -/

section Main
variable {BR TD SS : Type} (iBR : Inhabited BR) (iSS : Inhabited SS)
  (mkBR : UInt64 → String → BR) (brAddr : BR → UInt64) (brShort : BR → String)
  (mkTD : Nat → Nat → SurfaceDirection → UInt32 → UInt32 → UInt32 → UInt32 → UInt64 → UInt64 → UInt64 →
    String → String → TD)
  (tdDir : TD → SurfaceDirection) (tdN tdC tdH tdW : TD → UInt32) (tdBS tdPS tdRS : TD → UInt64)
  (tdSym tdShort : TD → String)
  (mkSS : UInt32 → UInt64 → SectionInfo → SS) (ssProt : SS → UInt32) (ssVm : SS → UInt64) (ssSect : SS → SectionInfo)
  (m9 : (motive : Option TD → Type) → (x : Option TD) → ((t : TD) → motive (some t)) → (Unit → motive none) → motive x)

/-- `validateHwxG_ok` with the surface-size and task-stream facts. -/
theorem validateHwxG_ok_sections (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)
    (hBR : ∀ a s, brAddr (mkBR a s) = a ∧ brShort (mkBR a s) = s)
    (hSS : ∀ p v s, ssProt (mkSS p v s) = p ∧ ssVm (mkSS p v s) = v ∧ ssSect (mkSS p v s) = s)
    (hTD : ∀ o c d n ch h w bS pS rS sy sh,
      let t := mkTD o c d n ch h w bS pS rS sy sh
      tdDir t = d ∧ tdN t = n ∧ tdC t = ch ∧ tdH t = h ∧ tdW t = w ∧ tdBS t = bS ∧ tdPS t = pS ∧
      tdRS t = rS ∧ tdSym t = sy ∧ tdShort t = sh)
    (hm9 : ∀ (motive : Option TD → Type) (t : TD) a c, m9 motive (some t) a c = a t) :
    ∃ info, validateHwxG iBR iSS mkBR brAddr brShort mkTD tdDir tdN tdC tdH tdW tdBS tdPS tdRS tdSym tdShort
      mkSS ssProt ssVm ssSect m9 bs = .ok info ∧
      (∀ i, i < prog.surfaces.size → info.surfaces[i]!.span ≤ info.surfaces[i]!.vmSize) ∧
      ∃ ts, validateTaskStream prog.target L.encText.bytes = .ok ts ∧ info.taskStream = ts := by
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
  obtain ⟨textBytes, ts, hSlice, hTs, hInfoTs, _⟩ := tailG_taskStream _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hTail
  have hEq : textBytes = L.encText.bytes :=
    Except.ok.inj (hSlice.symm.trans (hwxLayout_text_slice prog bs L _ rfl rfl))
  refine ⟨info, ?_, fun i hi => ?_, ts, hEq ▸ hTs, hInfoTs⟩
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
    obtain ⟨_, _, _, _, _, _, _, _, _, hSpan, hSect, _⟩ := L.hSurfValid i hi
    exact UInt64.le_trans hSpan hSect

end Main

/-- For a container `emitHwx` produced and `validateHwx` accepted: every surface's span fits its
    VM size, and `info.taskStream` is what `validateTaskStream` returns on the encoded stream. -/
theorem emitHwx_validateHwx_sections (prog : HwxProgram) (bs : ByteArray) (info : HwxInfo)
    (hEmit : emitHwx prog = .ok bs) (hInfo : validateHwx bs = .ok info) :
    (∀ i, i < prog.surfaces.size → info.surfaces[i]!.span ≤ info.surfaces[i]!.vmSize) ∧
    ∃ enc ts, encodeTaskStream prog.target prog.taskStream = .ok enc ∧
      validateTaskStream prog.target enc.bytes = .ok ts ∧ info.taskStream = ts := by
  obtain ⟨L⟩ := emitHwx_produces_layout prog bs hEmit
  obtain ⟨info', hOk, hSpan, ts, hTs, hEq⟩ :=
    (validateHwxG_ok_sections _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ prog bs L
      (fun _ _ => ⟨rfl, rfl⟩) (fun _ _ _ => ⟨rfl, rfl, rfl⟩)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (fun _ _ _ _ => rfl) :
      ∃ info, validateHwx bs = .ok info ∧
        (∀ i, i < prog.surfaces.size → info.surfaces[i]!.span ≤ info.surfaces[i]!.vmSize) ∧
        ∃ ts, validateTaskStream prog.target L.encText.bytes = .ok ts ∧ info.taskStream = ts)
  obtain rfl : info' = info := Except.ok.inj (hOk.symm.trans hInfo)
  exact ⟨hSpan, L.encText, ts, L.hEnc, hTs, hEq⟩

end Vane.Proofs.Core
