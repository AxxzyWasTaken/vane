import Vane.Proofs.C5HwxCmdLoop

/-!
# Sub-Milestone C5b — Closed-form facts about the state after the load-command loop
-/

namespace Vane.Proofs.C5HwxRoundTrip

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx

/-- Append `g 0, …, g (j-1)` to `base`. -/
def pushN {α : Type} (base : Array α) (g : Nat → α) : Nat → Array α
  | 0 => base
  | j + 1 => (pushN base g j).push (g j)

theorem pushN_size {α : Type} (base : Array α) (g : Nat → α) (j : Nat) :
    (pushN base g j).size = base.size + j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [pushN, ih]; omega

theorem pushN_get_new {α : Type} [Inhabited α] (base : Array α) (g : Nat → α) (j i : Nat) (hi : i < j) :
    (pushN base g j)[base.size + i]! = g i := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [pushN]
    by_cases h : i < j
    · rw [array_get!_push_lt _ _ _ (by rw [pushN_size]; omega)]; exact ih h
    · have : i = j := by omega
      subst this
      have := array_get!_push_eq (pushN base g i) (g i)
      rw [pushN_size] at this; exact this

theorem pushN_get_old {α : Type} [Inhabited α] (base : Array α) (g : Nat → α) (j i : Nat) (hi : i < base.size) :
    (pushN base g j)[i]! = base[i]! := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [pushN]
    rw [array_get!_push_lt _ _ _ (by rw [pushN_size]; omega)]; exact ih

section Final
variable {BR TD SS : Type} (mkBR : UInt64 → String → BR)
  (mkTD : Nat → Nat → SurfaceDirection → UInt32 → UInt32 → UInt32 → UInt32 → UInt64 → UInt64 → UInt64 →
    String → String → TD)
  (mkSS : UInt32 → UInt64 → SectionInfo → SS)
  (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)

/-- Fields untouched by the non-segment load commands. -/
def SameEarly (a b : AS BR TD SS) : Prop :=
  a.totalNonGuardVm = b.totalNonGuardVm ∧ a.allSections = b.allSections ∧ a.vmRanges = b.vmRanges ∧
  a.sectVmRanges = b.sectVmRanges ∧ a.fileRanges = b.fileRanges ∧ a.pageZeroCount = b.pageZeroCount ∧
  a.textCount = b.textCount ∧ a.textSegFlags = b.textSegFlags ∧ a.textSection? = b.textSection? ∧
  a.constSection? = b.constSection? ∧ a.kernSection? = b.kernSection? ∧ a.scratchSection? = b.scratchSection? ∧
  a.scratchVmSize? = b.scratchVmSize? ∧ a.surfaceSegs = b.surfaceSegs

theorem sameEarly_refl (a : AS BR TD SS) : SameEarly a a := by
  simp [SameEarly]

theorem sameEarly_trans {a b c : AS BR TD SS} (h1 : SameEarly a b) (h2 : SameEarly b c) : SameEarly a c := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14⟩ := h2
  exact ⟨a1.trans b1, a2.trans b2, a3.trans b3, a4.trans b4, a5.trans b5, a6.trans b6, a7.trans b7, a8.trans b8,
    a9.trans b9, a10.trans b10, a11.trans b11, a12.trans b12, a13.trans b13, a14.trans b14⟩

theorem sameEarly_sym (a : AS BR TD SS) : SameEarly a (symUpd prog bs L a) := by
  simp [SameEarly, symUpd]

theorem sameEarly_br (j : Nat) (a : AS BR TD SS) : SameEarly a (brAll mkBR prog bs L j a) := by
  induction j with
  | zero => exact sameEarly_refl a
  | succ j ih => exact sameEarly_trans ih (by simp [SameEarly, brAll])

theorem sameEarly_td (j : Nat) (a : AS BR TD SS) : SameEarly a (tdAll mkTD prog bs L j a) := by
  induction j with
  | zero => exact sameEarly_refl a
  | succ j ih => exact sameEarly_trans ih (by simp [SameEarly, tdAll])

theorem sameEarly_pd (a : AS BR TD SS) : SameEarly a (pdUpd prog bs L a) := by
  simp [SameEarly, pdUpd]

theorem sameEarly_ident (a : AS BR TD SS) : SameEarly a (identUpd prog bs L a) := by
  unfold identUpd; split <;> simp [SameEarly]

theorem sameEarly_note (a : AS BR TD SS) : SameEarly a (noteUpd prog bs L a) := by
  unfold noteUpd; split <;> simp [SameEarly]

/-- State after all segment commands. -/
def asSeg : AS BR TD SS :=
  fvmAll mkSS prog bs L prog.surfaces.size
    (kernUpd prog bs L (textUpd prog bs L (dataUpd prog bs L (pzUpd (cs0 BR TD SS).erase))))

theorem asFinal_sameEarly :
    SameEarly (asSeg mkSS prog bs L) (asFinal mkBR mkTD mkSS prog bs L) := by
  unfold asFinal asSeg
  exact sameEarly_trans (sameEarly_sym prog bs L _) (sameEarly_trans (sameEarly_br mkBR prog bs L _ _)
    (sameEarly_trans (sameEarly_td mkTD prog bs L _ _) (sameEarly_trans (sameEarly_pd prog bs L _)
      (sameEarly_trans (sameEarly_ident prog bs L _) (sameEarly_note prog bs L _)))))

end Final


/-- `Srt lo l hi`: the intervals `l` are non-empty, sorted, and lie inside `[lo, hi]`. -/
inductive Srt : Nat → List (Nat × Nat) → Nat → Prop
  | nil {lo hi : Nat} (h : lo ≤ hi) : Srt lo [] hi
  | cons {lo a b hi : Nat} {t : List (Nat × Nat)} (h1 : lo ≤ a) (h2 : 0 < b) (ht : Srt (a + b) t hi) :
      Srt lo ((a, b) :: t) hi

theorem srt_mono_lo {lo lo' hi : Nat} {l : List (Nat × Nat)} (h : Srt lo' l hi) (hle : lo ≤ lo') : Srt lo l hi := by
  cases h with
  | nil h0 => exact Srt.nil (by omega)
  | cons h1 h2 ht => exact Srt.cons (by omega) h2 ht

theorem srt_append {lo m hi : Nat} {l1 l2 : List (Nat × Nat)} (h1 : Srt lo l1 m) (h2 : Srt m l2 hi) :
    Srt lo (l1 ++ l2) hi := by
  induction h1 with
  | nil h0 => exact srt_mono_lo h2 h0
  | cons ha hb _ ih => exact Srt.cons ha hb (ih h2)

theorem srt_single {lo a b hi : Nat} (h1 : lo ≤ a) (h2 : 0 < b) (h3 : a + b ≤ hi) : Srt lo [(a, b)] hi :=
  Srt.cons h1 h2 (Srt.nil h3)

theorem srt_props {lo hi : Nat} {l : List (Nat × Nat)} (h : Srt lo l hi) :
    (∀ i, i < l.length → lo ≤ l[i]!.1 ∧ 0 < l[i]!.2 ∧ l[i]!.1 + l[i]!.2 ≤ hi) ∧
    (∀ i j, i < j → j < l.length → l[i]!.1 + l[i]!.2 ≤ l[j]!.1) := by
  induction h with
  | nil h0 => exact ⟨fun i hi => by simp at hi, fun i j _ hj => by simp at hj⟩
  | @cons lo a b hi t h1 h2 ht ih =>
    obtain ⟨ihA, ihB⟩ := ih
    refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
    · cases i with
      | zero => simp; have := srt_le ht; omega
      | succ i =>
        simp at hi
        have := ihA i hi
        simp only [List.getElem!_cons_succ]; omega
    · cases j with
      | zero => omega
      | succ j =>
        simp at hj
        cases i with
        | zero => simp only [List.getElem!_cons_zero, List.getElem!_cons_succ]; exact (ihA j hj).1
        | succ i => simp only [List.getElem!_cons_succ]; exact ihB i j (by omega) hj
where
  srt_le {lo hi : Nat} {l : List (Nat × Nat)} (h : Srt lo l hi) : lo ≤ hi := by
    induction h with
    | nil h0 => exact h0
    | cons h1 h2 _ ih => omega


section Fvm
variable {BR TD SS : Type} (mkSS : UInt32 → UInt64 → SectionInfo → SS)
  (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)

def surfVmPairs (j : Nat) : List (Nat × Nat) :=
  (List.range j).map (fun i => (L.surfVmAddrs[i]!.toNat, L.allocSizes[i]!.toNat))

def surfSectPairs (j : Nat) : List (Nat × Nat) :=
  (List.range j).map (fun i => (L.surfVmAddrs[i]!.toNat, L.sectSizes[i]!.toNat))

theorem fvmAll_closed (j : Nat) (a : AS BR TD SS) :
    let b := fvmAll mkSS prog bs L j a
    b.allSections = pushN a.allSections (fun i => surfSecOf prog bs L (a.allSections.size + i) i) j ∧
    b.surfaceSegs = pushN a.surfaceSegs (fun i => mkSS prog.surfaces[i]!.direction.toUInt32 L.allocSizes[i]!
      (surfSecOf prog bs L (a.allSections.size + i) i)) j ∧
    b.vmRanges = a.vmRanges ++ surfVmPairs prog bs L j ∧
    b.sectVmRanges = a.sectVmRanges ++ surfSectPairs prog bs L j ∧
    b.totalNonGuardVm = a.totalNonGuardVm + ((List.range j).map (fun i => alignUp L.allocSizes[i]!.toNat pageSize)).sum ∧
    b.fileRanges = a.fileRanges ∧ b.pageZeroCount = a.pageZeroCount ∧ b.textCount = a.textCount ∧
    b.textSegFlags = a.textSegFlags ∧ b.textSection? = a.textSection? ∧ b.constSection? = a.constSection? ∧
    b.kernSection? = a.kernSection? ∧ b.scratchSection? = a.scratchSection? ∧ b.scratchVmSize? = a.scratchVmSize? := by
  intro b
  induction j with
  | zero => simp [b, fvmAll, pushN, surfVmPairs, surfSectPairs]
  | succ j ih =>
    obtain ⟨_, _, _, hsz⟩ := fvmAll_basic mkSS prog bs L j a
    obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14⟩ := ih
    simp only [b, fvmAll, fvmUpd, pushN, surfVmPairs, surfSectPairs, List.range_succ, List.map_append,
      List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      ← List.append_assoc] at *
    rw [hsz]
    exact ⟨by rw [i1], by rw [i2], by rw [i3], by rw [i4], by rw [i5]; omega, i6, i7, i8, i9, i10, i11, i12,
      i13, i14⟩

end Fvm


section AsK
variable {BR TD SS : Type} (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)

/-- State after `__PAGEZERO`, `__DATA`?, `__TEXT`, `__KERN_0`?. -/
def asK : AS BR TD SS := kernUpd prog bs L (textUpd prog bs L (dataUpd prog bs L (pzUpd (cs0 BR TD SS).erase)))

def kernFileRanges : List (Nat × Nat) :=
  match prog.kernel with
  | some kb => [(L.kernFileOff, kb.size)]
  | none => []

def asD : AS BR TD SS := dataUpd prog bs L (pzUpd (cs0 BR TD SS).erase)
def asT : AS BR TD SS := textUpd prog bs L (asD (BR := BR) (TD := TD) (SS := SS) prog bs L)

def scratchSecOf : Option SectionInfo :=
  match prog.scratch, L.scratchVmAddr? with
  | some sc, some scAddr => some (bssSec 0 scAddr sc.size)
  | _, _ => none

def scVmPairs : List (Nat × Nat) :=
  match L.scratchVmSize?, L.scratchVmAddr? with
  | some v, some a => [(a.toNat, v.toNat)]
  | _, _ => []

def scSectPairs : List (Nat × Nat) :=
  match prog.scratch, L.scratchVmAddr? with
  | some sc, some a => [(a.toNat, sc.size.toNat)]
  | _, _ => []

theorem asD_facts :
    let d := asD (BR := BR) (TD := TD) (SS := SS) prog bs L
    d.allSections.size = (if prog.scratch.isSome then 1 else 0) ∧
    d.scratchSection? = scratchSecOf prog bs L ∧ d.scratchVmSize? = L.scratchVmSize? ∧
    d.totalNonGuardVm = (Option.map UInt64.toNat L.scratchVmSize?).getD 0 ∧
    d.vmRanges = [(0, pageSize)] ++ scVmPairs prog bs L ∧
    d.sectVmRanges = scSectPairs prog bs L ∧ d.fileRanges = [] ∧
    d.surfaceSegs = #[] ∧ d.kernSection? = none := by
  intro d
  have hS := L.hScratchSpec; unfold ScratchLayoutSpec at hS
  simp only [d, asD, dataUpd, pzUpd, scratchSecOf, scVmPairs, scSectPairs]
  cases h1 : prog.scratch <;> cases h2 : L.scratchVmSize? <;> cases h3 : L.scratchVmAddr? <;>
    simp only [h1, h2, h3] at hS ⊢ <;> (try exact hS.elim) <;> simp [cs0, CS.erase, rangePairs]
  rename_i sc v a
  exact alignUp_id_of_dvd _ _ hS.2.2.2.2.2.1

theorem asT_facts :
    let d := asT (BR := BR) (TD := TD) (SS := SS) prog bs L
    d.allSections.size = (if prog.scratch.isSome then 1 else 0) + 2 ∧
    d.scratchSection? = scratchSecOf prog bs L ∧ d.scratchVmSize? = L.scratchVmSize? ∧
    d.totalNonGuardVm = (Option.map UInt64.toNat L.scratchVmSize?).getD 0 + L.textVmSize ∧
    d.vmRanges = [(0, pageSize)] ++ scVmPairs prog bs L ++ [(L.textVmAddr.toNat, L.textVmSize)] ∧
    d.sectVmRanges = scSectPairs prog bs L ++
      [(L.textVmAddr.toNat, L.encText.bytes.size), (L.constVmAddr.toNat, prog.constants.size)] ∧
    d.fileRanges = [(L.textFileOff, L.textFileSize)] ++ relocRanges prog bs L ∧
    d.surfaceSegs = #[] ∧ d.kernSection? = none ∧ d.pageZeroCount = 1 ∧ d.textCount = 1 ∧
    d.textSegFlags = (if prog.scratch.isSome then 4 else 0) ∧
    d.textSection? = some (textSecOf prog bs L (if prog.scratch.isSome then 1 else 0)) ∧
    d.constSection? = some (constSecOf prog bs L (if prog.scratch.isSome then 1 else 0)) := by
  intro d
  have hB := hwxLayout_basic_bounds prog bs L
  have hTVmPg := hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := asD_facts (BR := BR) (TD := TD) (SS := SS) prog bs L
  have hpz : (asD (BR := BR) (TD := TD) (SS := SS) prog bs L).pageZeroCount = 1 ∧
      (asD (BR := BR) (TD := TD) (SS := SS) prog bs L).textCount = 0 := by
    simp only [asD, dataUpd, pzUpd]; split <;> simp [cs0, CS.erase]
  simp only [d, asT, textUpd, Array.size_push, d1, d2, d3, d4, d5, d6, d7, d8, d9, hpz.1,
    alignUp_id_of_dvd _ _ hTVmPg, List.nil_append, List.cons_append, true_and]

def kernSecOpt : Option SectionInfo :=
  match prog.kernel, L.kernVmAddr? with
  | some kb, some kAddr => some (kernSecOf prog bs L ((if prog.scratch.isSome then 1 else 0) + 2) kAddr kb)
  | _, _ => none

def kernVmPairs : List (Nat × Nat) :=
  match prog.kernel, L.kernVmAddr? with
  | some _, some kAddr => [(kAddr.toNat, L.kernVmSize)]
  | _, _ => []

def kernSectPairs : List (Nat × Nat) :=
  match prog.kernel, L.kernVmAddr? with
  | some kb, some kAddr => [(kAddr.toNat, kb.size)]
  | _, _ => []

theorem asK_facts :
    let d := asK (BR := BR) (TD := TD) (SS := SS) prog bs L
    d.allSections.size = (if prog.scratch.isSome then 1 else 0) + 2 + (if prog.kernel.isSome then 1 else 0) ∧
    d.scratchSection? = scratchSecOf prog bs L ∧ d.scratchVmSize? = L.scratchVmSize? ∧
    d.totalNonGuardVm = (Option.map UInt64.toNat L.scratchVmSize?).getD 0 + L.textVmSize + L.kernVmSize ∧
    d.vmRanges = [(0, pageSize)] ++ scVmPairs prog bs L ++ [(L.textVmAddr.toNat, L.textVmSize)] ++
      kernVmPairs prog bs L ∧
    d.sectVmRanges = scSectPairs prog bs L ++
      [(L.textVmAddr.toNat, L.encText.bytes.size), (L.constVmAddr.toNat, prog.constants.size)] ++
      kernSectPairs prog bs L ∧
    d.fileRanges = [(L.textFileOff, L.textFileSize)] ++ relocRanges prog bs L ++ kernFileRanges prog bs L ∧
    d.surfaceSegs = #[] ∧ d.kernSection? = kernSecOpt prog bs L ∧ d.pageZeroCount = 1 ∧ d.textCount = 1 ∧
    d.textSegFlags = (if prog.scratch.isSome then 4 else 0) ∧
    d.textSection? = some (textSecOf prog bs L (if prog.scratch.isSome then 1 else 0)) ∧
    d.constSection? = some (constSecOf prog bs L (if prog.scratch.isSome then 1 else 0)) := by
  intro d
  have hK := L.hKernSpec; unfold KernLayoutSpec at hK
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14⟩ :=
    asT_facts (BR := BR) (TD := TD) (SS := SS) prog bs L
  simp only [d, asK, kernFileRanges, kernSecOpt, kernVmPairs, kernSectPairs]
  rw [show textUpd prog bs L (dataUpd prog bs L (pzUpd (cs0 BR TD SS).erase)) =
    asT (BR := BR) (TD := TD) (SS := SS) prog bs L from rfl]
  unfold kernUpd
  cases h4 : prog.kernel <;> cases h5 : L.kernVmAddr? <;> cases h6 : L.kernOrdinal? <;>
    simp only [h4, h5, h6] at hK ⊢ <;> (try exact hK.elim) <;>
    simp [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, hK]
  exact alignUp_id_of_dvd _ _ (alignUp_dvd_local _ _ (by unfold pageSize; omega))

theorem asK_misc :
    let d := asK (BR := BR) (TD := TD) (SS := SS) prog bs L
    d.cursor = L.kernCmdOff + (if prog.kernel.isSome then 152 else 0) ∧
    d.symtab? = none ∧ d.bufRefs = #[] ∧ d.tensorDescs = #[] ∧ d.progDescLoc? = none ∧ d.ident? = none ∧
    d.noteVer? = none := by
  intro d
  have hO := hwxLayout_cmd_offsets prog bs L
  have hS := L.hScratchSpec; unfold ScratchLayoutSpec at hS
  have hK := L.hKernSpec; unfold KernLayoutSpec at hK
  have hD : (asD (BR := BR) (TD := TD) (SS := SS) prog bs L).cursor = L.textCmdOff ∧
      (asD (BR := BR) (TD := TD) (SS := SS) prog bs L).symtab? = none ∧
      (asD (BR := BR) (TD := TD) (SS := SS) prog bs L).bufRefs = #[] ∧
      (asD (BR := BR) (TD := TD) (SS := SS) prog bs L).tensorDescs = #[] ∧
      (asD (BR := BR) (TD := TD) (SS := SS) prog bs L).progDescLoc? = none ∧
      (asD (BR := BR) (TD := TD) (SS := SS) prog bs L).ident? = none ∧
      (asD (BR := BR) (TD := TD) (SS := SS) prog bs L).noteVer? = none := by
    have hT := hO.2.2.1
    simp only [asD, dataUpd, pzUpd]
    cases h1 : prog.scratch <;> cases h2 : L.scratchVmSize? <;> cases h3 : L.scratchVmAddr? <;>
      simp only [h1, h2, h3] at hS hT ⊢ <;> (try exact hS.elim) <;> simp [cs0, CS.erase, hT]
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hD
  simp only [d, asK]
  rw [show textUpd prog bs L (dataUpd prog bs L (pzUpd (cs0 BR TD SS).erase)) =
    asT (BR := BR) (TD := TD) (SS := SS) prog bs L from rfl]
  unfold kernUpd
  cases h4 : prog.kernel <;> cases h5 : L.kernVmAddr? <;> cases h6 : L.kernOrdinal? <;>
    simp only [h4, h5, h6] at hK ⊢ <;> (try exact hK.elim) <;>
    simp [asT, textUpd, c1, c2, c3, c4, c5, c6, c7, hO.2.2.2.1]

end AsK



section Late
variable {BR TD SS : Type} (mkBR : UInt64 → String → BR)
  (mkTD : Nat → Nat → SurfaceDirection → UInt32 → UInt32 → UInt32 → UInt32 → UInt64 → UInt64 → UInt64 →
    String → String → TD)
  (mkSS : UInt32 → UInt64 → SectionInfo → SS)
  (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)

theorem brAll_late (j : Nat) (a : AS BR TD SS) :
    (brAll mkBR prog bs L j a).bufRefs =
      pushN a.bufRefs (fun i => mkBR L.surfVmAddrs[i]! prog.surfaces[i]!.shortName) j ∧
    (brAll mkBR prog bs L j a).symtab? = a.symtab? ∧ (brAll mkBR prog bs L j a).tensorDescs = a.tensorDescs := by
  induction j with
  | zero => simp [brAll, pushN]
  | succ j ih => simp only [brAll, pushN]; exact ⟨by rw [ih.1], ih.2.1, ih.2.2⟩

def tdElem (i : Nat) : TD :=
  let sp := prog.surfaces[i]!
  mkTD L.tensorDescOffs[i]! L.tensorDescCmds[i]!.size sp.direction sp.n sp.channels sp.height sp.width
    sp.batchStride sp.planeStride sp.rowStride sp.symbolName sp.shortName

theorem tdAll_late (j : Nat) (hj : j ≤ prog.surfaces.size) (a : AS BR TD SS)
    (hc : a.cursor = L.symtabCmdOff + 24 + 32 * prog.surfaces.size) :
    (tdAll mkTD prog bs L j a).tensorDescs = pushN a.tensorDescs (tdElem mkTD prog bs L) j ∧
    (tdAll mkTD prog bs L j a).symtab? = a.symtab? ∧ (tdAll mkTD prog bs L j a).bufRefs = a.bufRefs := by
  induction j with
  | zero => simp [tdAll, pushN]
  | succ j ih =>
    obtain ⟨i1, i2, i3⟩ := ih (by omega)
    have hOff := (L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 j (by omega)).1
    simp only [tdAll, pushN]
    refine ⟨?_, i2, i3⟩
    rw [i1, tdAll_cursor, hc]
    simp only [tdElem, hOff]
    rfl

theorem asFinal_late :
    let f := asFinal mkBR mkTD mkSS prog bs L
    f.cursor = L.headerEnd ∧
    f.symtab? = some (L.symoff.toUInt32, prog.surfaces.size.toUInt32, L.stroff.toUInt32, L.strtab.size.toUInt32) ∧
    f.bufRefs = pushN #[] (fun i => mkBR L.surfVmAddrs[i]! prog.surfaces[i]!.shortName) prog.surfaces.size ∧
    f.tensorDescs = pushN #[] (tdElem mkTD prog bs L) prog.surfaces.size ∧
    f.progDescLoc? = some (L.progDescOff, L.progDesc.size) ∧
    f.ident? = prog.ident ∧ f.noteVer? = prog.noteVersion := by
  intro f
  have hO := hwxLayout_cmd_offsets prog bs L
  obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := asK_misc (BR := BR) (TD := TD) (SS := SS) prog bs L
  obtain ⟨g1, _, _, _⟩ := fvmAll_basic mkSS prog bs L prog.surfaces.size
    (asK (BR := BR) (TD := TD) (SS := SS) prog bs L)
  obtain ⟨q1, q2, q3, q4⟩ := fvmAll_keep mkSS prog bs L prog.surfaces.size (asK (BR := BR) (TD := TD) (SS := SS) prog bs L)
  have hBufS : (fvmAll mkSS prog bs L prog.surfaces.size (asK (BR := BR) (TD := TD) (SS := SS) prog bs L)).bufRefs = #[] ∧
      (fvmAll mkSS prog bs L prog.surfaces.size (asK (BR := BR) (TD := TD) (SS := SS) prog bs L)).tensorDescs = #[] := by
    have : ∀ j, (fvmAll mkSS prog bs L j (asK (BR := BR) (TD := TD) (SS := SS) prog bs L)).bufRefs = #[] ∧
        (fvmAll mkSS prog bs L j (asK (BR := BR) (TD := TD) (SS := SS) prog bs L)).tensorDescs = #[] := by
      intro j; induction j with
      | zero => exact ⟨k3, k4⟩
      | succ j ih => simpa [fvmAll, fvmUpd] using ih
    exact this _
  generalize ha5 : fvmAll mkSS prog bs L prog.surfaces.size (asK (BR := BR) (TD := TD) (SS := SS) prog bs L) = a5
    at g1 q1 q2 q3 q4 hBufS
  have hc5 : a5.cursor = L.symtabCmdOff := by rw [g1, k1, hO.2.2.2.2.1]
  have hsymC : (symUpd prog bs L a5).cursor = L.symtabCmdOff + 24 := by simp [symUpd, hc5]
  obtain ⟨b1, b2, b3⟩ := brAll_late mkBR prog bs L prog.surfaces.size (symUpd prog bs L a5)
  obtain ⟨bk1, bk2, bk3⟩ := brAll_keep mkBR prog bs L prog.surfaces.size (symUpd prog bs L a5)
  have hbC := brAll_cursor mkBR prog bs L prog.surfaces.size (symUpd prog bs L a5)
  generalize ha7 : brAll mkBR prog bs L prog.surfaces.size (symUpd prog bs L a5) = a7 at b1 b2 b3 bk1 bk2 bk3 hbC
  obtain ⟨t1, t2, t3⟩ := tdAll_late mkTD prog bs L prog.surfaces.size (Nat.le_refl _) a7 (by rw [hbC, hsymC])
  obtain ⟨tk1, tk2, tk3⟩ := tdAll_keep mkTD prog bs L prog.surfaces.size a7
  have htC := tdAll_cursor mkTD prog bs L prog.surfaces.size a7
  have hasF : f = noteUpd prog bs L (identUpd prog bs L (pdUpd prog bs L (tdAll mkTD prog bs L prog.surfaces.size a7))) := by
    simp only [f, asFinal, ← ha7, ← ha5, asK]
  generalize ha8 : tdAll mkTD prog bs L prog.surfaces.size a7 = a8 at t1 t2 t3 tk1 tk2 tk3 htC hasF
  have hc8 : a8.cursor = L.progDescOff := by
    rw [htC, hbC, hsymC, hO.2.2.2.2.2.1]; rfl
  have hPlI := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hPlN := L.hCmdPlacement.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hPI := L.hIdentCmd
  have hPN := L.hNoteCmd
  unfold OptChunkOffSpec at hPlI hPlN
  unfold OptCmdPost at hPI hPN
  rw [hasF]
  simp only [noteUpd, identUpd, pdUpd]
  cases h1 : prog.ident <;> cases h2 : L.identCmd? <;> simp only [h1, h2] at hPI hPlI ⊢ <;> (try exact hPI.elim) <;>
  cases h3 : prog.noteVersion <;> cases h4 : L.noteCmd? <;> simp only [h3, h4] at hPN hPlN ⊢ <;>
    (try exact hPN.elim) <;>
    simp [hc8, t1, t2, t3, tk2, tk3, b1, b2, b3, bk2, bk3, symUpd, q2, q3, q4, k5, k6, k7, hBufS,
      ]
  all_goals
    have hId := hO.2.2.2.2.2.2.1
    try obtain ⟨hPlN, -⟩ := hPlN
    try obtain ⟨hPlI, -⟩ := hPlI
    first
    | omega
    | (have hN := (noteCmdSpec_ok _ _ hPN).1; omega)

end Late

end Vane.Proofs.C5HwxRoundTrip
