import Vane.Proofs.C5HwxSurfaceMatch

/-!
# Sub-Milestone C5b — Global VM / section / file range disjointness of emitted HWX containers

The three `checkRangesDisjoint` calls of `validateHwx` succeed on the load-command loop's final state
for every container produced by `emitHwx`.
-/

namespace Vane.Proofs.C5HwxRoundTrip

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx

theorem srt_mono_hi {lo hi hi' : Nat} {l : List (Nat × Nat)} (h : Srt lo l hi) (hle : hi ≤ hi') :
    Srt lo l hi' := by
  induction h with
  | nil h0 => exact Srt.nil (by omega)
  | cons h1 h2 _ ih => exact Srt.cons h1 h2 (ih hle)

/-- A sequence of consecutive non-empty intervals `(st i, sz i)` is sorted. -/
theorem srt_seq (st sz : Nat → Nat) (lo : Nat) :
    ∀ j, (∀ i, i < j → 0 < sz i) → (∀ i, i < j → st i + sz i ≤ st (i + 1)) → lo ≤ st 0 →
      Srt lo ((List.range j).map fun i => (st i, sz i)) (st j) := by
  intro j
  induction j with
  | zero => intro _ _ h0; exact Srt.nil h0
  | succ j ih =>
    intro hpos hord h0
    rw [List.range_succ, List.map_append]
    exact srt_append (ih (fun i hi => hpos i (by omega)) (fun i hi => hord i (by omega)) h0)
      (srt_single (Nat.le_refl _) (hpos j (by omega)) (hord j (by omega)))

theorem rangePairs_length (rs : Array ByteRange) : (rangePairs rs).length = rs.size := by
  simp [rangePairs]

theorem rangePairs_getElem! (rs : Array ByteRange) (i : Nat) (hi : i < rs.size) :
    (rangePairs rs)[i]! = (rs[i]!.start, rs[i]!.size) := by
  have hl : i < (rangePairs rs).length := by rw [rangePairs_length]; exact hi
  rw [getElem!_pos (rangePairs rs) i hl, getElem!_pos rs i hi]
  simp [rangePairs]

/-- Index-form consequences of `Srt` on `rangePairs`. -/
theorem srt_rangePairs (rs : Array ByteRange) (lo hi : Nat) (h : Srt lo (rangePairs rs) hi) :
    (∀ i, i < rs.size → rs[i]!.size > 0 ∧ rs[i]!.start + rs[i]!.size ≤ hi) ∧
    (∀ i j, i < j → j < rs.size → rs[i]!.start + rs[i]!.size ≤ rs[j]!.start) := by
  obtain ⟨hA, hB⟩ := srt_props h
  rw [rangePairs_length] at hA hB
  refine ⟨fun i hi => ?_, fun i j hij hj => ?_⟩
  · have := hA i hi
    rw [rangePairs_getElem! rs i hi] at this
    exact ⟨this.2.1, this.2.2⟩
  · have := hB i j hij hj
    rw [rangePairs_getElem! rs i (by omega), rangePairs_getElem! rs j hj] at this
    exact this

/-- Pairwise disjointness of a list of intervals, in either order. -/
def DisjPair (a b : Nat × Nat) : Prop := a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1

theorem pw_index (l : List (Nat × Nat)) (h : l.Pairwise DisjPair) :
    ∀ i j, i < j → j < l.length → DisjPair l[i]! l[j]! := by
  intro i j hij hj
  rw [getElem!_pos l i (by omega), getElem!_pos l j hj]
  exact List.pairwise_iff_getElem.mp h i j (by omega) hj hij

section Ranges
variable {BR TD SS : Type} (mkBR : UInt64 → String → BR)
  (mkTD : Nat → Nat → SurfaceDirection → UInt32 → UInt32 → UInt32 → UInt32 → UInt64 → UInt64 → UInt64 →
    String → String → TD)
  (mkSS : UInt32 → UInt64 → SectionInfo → SS)
  (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)

/-- Start of surface `i`'s VM range (valid for every `i`, agrees with `L.surfVmAddrs` below the count). -/
def surfStart (i : Nat) : Nat :=
  L.textVmAddr.toNat + L.textVmSize + L.kernVmSize + ((List.range' 0 i).map (fun j => L.allocSizes[j]!.toNat)).sum

theorem surfStart_succ (i : Nat) : surfStart prog bs L (i + 1) = surfStart prog bs L i + L.allocSizes[i]!.toNat := by
  simp only [surfStart, List.range'_concat, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Nat.add_zero, Nat.zero_add, Nat.one_mul]
  omega

theorem final_vmRanges (sF : CS BR TD SS) (hE : sF.erase = asFinal mkBR mkTD mkSS prog bs L) :
    rangePairs sF.vmRanges =
      [(0, pageSize)] ++ scVmPairs prog bs L ++ [(L.textVmAddr.toNat, L.textVmSize)] ++ kernVmPairs prog bs L ++
        surfVmPairs prog bs L prog.surfaces.size := by
  have h1 : rangePairs sF.vmRanges = (asFinal mkBR mkTD mkSS prog bs L).vmRanges := by
    rw [← hE]; rfl
  rw [h1, ← (asFinal_sameEarly mkBR mkTD mkSS prog bs L).2.2.1]
  have hc := (fvmAll_closed mkSS prog bs L prog.surfaces.size (asK (BR := BR) (TD := TD) (SS := SS) prog bs L)).2.2.1
  unfold asSeg
  rw [show kernUpd prog bs L (textUpd prog bs L (dataUpd prog bs L (pzUpd (cs0 BR TD SS).erase))) =
    asK (BR := BR) (TD := TD) (SS := SS) prog bs L from rfl, hc, (asK_facts (BR := BR) (TD := TD) (SS := SS) prog bs L).2.2.2.2.1]

theorem final_sectVmRanges (sF : CS BR TD SS) (hE : sF.erase = asFinal mkBR mkTD mkSS prog bs L) :
    rangePairs sF.sectVmRanges =
      scSectPairs prog bs L ++
        [(L.textVmAddr.toNat, L.encText.bytes.size), (L.constVmAddr.toNat, prog.constants.size)] ++
        kernSectPairs prog bs L ++ surfSectPairs prog bs L prog.surfaces.size := by
  have h1 : rangePairs sF.sectVmRanges = (asFinal mkBR mkTD mkSS prog bs L).sectVmRanges := by
    rw [← hE]; rfl
  rw [h1, ← (asFinal_sameEarly mkBR mkTD mkSS prog bs L).2.2.2.1]
  have hc := (fvmAll_closed mkSS prog bs L prog.surfaces.size (asK (BR := BR) (TD := TD) (SS := SS) prog bs L)).2.2.2.1
  unfold asSeg
  rw [show kernUpd prog bs L (textUpd prog bs L (dataUpd prog bs L (pzUpd (cs0 BR TD SS).erase))) =
    asK (BR := BR) (TD := TD) (SS := SS) prog bs L from rfl, hc, (asK_facts (BR := BR) (TD := TD) (SS := SS) prog bs L).2.2.2.2.2.1]

theorem final_fileRanges (sF : CS BR TD SS) (hE : sF.erase = asFinal mkBR mkTD mkSS prog bs L) :
    rangePairs sF.fileRanges = [(L.textFileOff, L.textFileSize)] ++ relocRanges prog bs L ++ kernFileRanges prog bs L := by
  have h1 : rangePairs sF.fileRanges = (asFinal mkBR mkTD mkSS prog bs L).fileRanges := by
    rw [← hE]; rfl
  rw [h1, ← (asFinal_sameEarly mkBR mkTD mkSS prog bs L).2.2.2.2.1]
  have hc := (fvmAll_closed mkSS prog bs L prog.surfaces.size (asK (BR := BR) (TD := TD) (SS := SS) prog bs L)).2.2.2.2.2.1
  unfold asSeg
  rw [show kernUpd prog bs L (textUpd prog bs L (dataUpd prog bs L (pzUpd (cs0 BR TD SS).erase))) =
    asK (BR := BR) (TD := TD) (SS := SS) prog bs L from rfl, hc, (asK_facts (BR := BR) (TD := TD) (SS := SS) prog bs L).2.2.2.2.2.2.1]

theorem u64_toNat_pos {v : UInt64} (h : v ≠ 0) : 0 < v.toNat := by
  rcases Nat.eq_zero_or_pos v.toNat with h0 | h0
  · exact absurd (UInt64.toNat_inj.mp (by simpa using h0)) h
  · exact h0

theorem surfVmPairs_eq :
    surfVmPairs prog bs L prog.surfaces.size =
      (List.range prog.surfaces.size).map (fun i => (surfStart prog bs L i, L.allocSizes[i]!.toNat)) := by
  unfold surfVmPairs
  refine List.map_congr_left (fun i hi => ?_)
  rw [List.mem_range] at hi
  rw [(L.hSurfVmBase i hi).1]; rfl

theorem surfSectPairs_eq :
    surfSectPairs prog bs L prog.surfaces.size =
      (List.range prog.surfaces.size).map (fun i => (surfStart prog bs L i, L.sectSizes[i]!.toNat)) := by
  unfold surfSectPairs
  refine List.map_congr_left (fun i hi => ?_)
  rw [List.mem_range] at hi
  rw [(L.hSurfVmBase i hi).1]; rfl

theorem surfStart_zero : surfStart prog bs L 0 = L.textVmAddr.toNat + L.textVmSize + L.kernVmSize := by
  simp [surfStart]

theorem surfStart_top :
    surfStart prog bs L prog.surfaces.size ≤ pageSize + maxTotalNonGuardVmSize := by
  have hNG := L.hNonGuardVm
  have hT := L.hTotalSurfVm
  have hA := L.hTextVm.1
  unfold surfStart
  rw [← hT]
  omega

theorem surf_alloc_pos (i : Nat) (hi : i < prog.surfaces.size) : 0 < L.allocSizes[i]!.toNat :=
  u64_toNat_pos (L.hSurfValid i hi).2.2.2.2.2.2.2.2.2.2.2.1

theorem surf_sect_facts (i : Nat) (hi : i < prog.surfaces.size) :
    0 < L.sectSizes[i]!.toNat ∧ L.sectSizes[i]!.toNat ≤ L.allocSizes[i]!.toNat := by
  obtain ⟨_, _, _, _, _, _, _, _, hsp0, hsp1, hsp2, _⟩ := L.hSurfValid i hi
  have h1 := UInt64.le_iff_toNat_le.mp hsp1
  have h2 := UInt64.le_iff_toNat_le.mp hsp2
  have h0 := u64_toNat_pos hsp0
  exact ⟨by omega, h2⟩

/-- The scratch VM pair (if any) lies sorted inside `[pageSize, textVmAddr]`. -/
theorem scVm_srt : Srt pageSize (scVmPairs prog bs L) L.textVmAddr.toNat := by
  have hSp := L.hScratchSpec
  have hA := L.hTextVm.1
  unfold ScratchLayoutSpec at hSp
  unfold scVmPairs
  cases h0 : prog.scratch <;> cases h1 : L.scratchVmSize? <;> cases h2 : L.scratchVmAddr? <;>
    simp only [h0, h1, h2] at hSp hA ⊢ <;> (try (exfalso; simpa using hSp))
  · exact Srt.nil (by simp at hA; omega)
  · rename_i sc v a
    obtain ⟨_, _, _, _, hv0, _, _, _, ha⟩ := hSp
    simp only [Option.map_some, Option.getD_some] at hA
    exact srt_single (by omega) (u64_toNat_pos hv0) (by omega)

theorem scSect_srt : Srt 0 (scSectPairs prog bs L) L.textVmAddr.toNat := by
  have hSp := L.hScratchSpec
  have hA := L.hTextVm.1
  unfold ScratchLayoutSpec at hSp
  unfold scSectPairs
  cases h0 : prog.scratch <;> cases h1 : L.scratchVmSize? <;> cases h2 : L.scratchVmAddr? <;>
    simp only [h0, h1, h2] at hSp hA ⊢ <;> (try (exfalso; simpa using hSp))
  · exact Srt.nil (Nat.zero_le _)
  · rename_i sc v a
    obtain ⟨hs0, _, _, _, _, _, _, hsv, ha⟩ := hSp
    simp only [Option.map_some, Option.getD_some] at hA
    have := UInt64.le_iff_toNat_le.mp hsv
    exact srt_single (Nat.zero_le _) (u64_toNat_pos hs0) (by omega)

theorem kernVm_srt :
    Srt (L.textVmAddr.toNat + L.textVmSize) (kernVmPairs prog bs L)
      (L.textVmAddr.toNat + L.textVmSize + L.kernVmSize) := by
  have hK := L.hKernSpec
  unfold KernLayoutSpec at hK
  unfold kernVmPairs
  cases h0 : prog.kernel <;> cases h1 : L.kernVmAddr? <;> cases h2 : L.kernOrdinal? <;>
    simp only [h0, h1, h2] at hK ⊢ <;> (try (exfalso; simpa using hK))
  · exact Srt.nil (by omega)
  · rename_i kb kAddr kOrd
    obtain ⟨hkb0, _, hkv, _, hka, _⟩ := hK
    have := alignUp_ge_local kb.size pageSize
    exact srt_single (by omega) (by omega) (by omega)

theorem kernSect_srt :
    Srt (L.textVmAddr.toNat + L.textVmSize) (kernSectPairs prog bs L)
      (L.textVmAddr.toNat + L.textVmSize + L.kernVmSize) := by
  have hK := L.hKernSpec
  unfold KernLayoutSpec at hK
  unfold kernSectPairs
  cases h0 : prog.kernel <;> cases h1 : L.kernVmAddr? <;> cases h2 : L.kernOrdinal? <;>
    simp only [h0, h1, h2] at hK ⊢ <;> (try (exfalso; simpa using hK))
  · exact Srt.nil (by omega)
  · rename_i kb kAddr kOrd
    obtain ⟨hkb0, _, hkv, _, hka, _⟩ := hK
    have := alignUp_ge_local kb.size pageSize
    exact srt_single (by omega) (by omega) (by omega)

theorem vm_srt (sF : CS BR TD SS) (hE : sF.erase = asFinal mkBR mkTD mkSS prog bs L) :
    Srt 0 (rangePairs sF.vmRanges) (maxU64Nat + 1) := by
  rw [final_vmRanges mkBR mkTD mkSS prog bs L sF hE, surfVmPairs_eq]
  have hB := hwxLayout_basic_bounds prog bs L
  have hTop := surfStart_top prog bs L
  have hSF := srt_seq (surfStart prog bs L) (fun i => L.allocSizes[i]!.toNat)
    (L.textVmAddr.toNat + L.textVmSize + L.kernVmSize) prog.surfaces.size
    (fun i hi => surf_alloc_pos prog bs L i hi) (fun i _ => by rw [surfStart_succ]; exact Nat.le_refl _)
    (by rw [surfStart_zero]; exact Nat.le_refl _)
  refine srt_append (srt_append (srt_append (srt_append (srt_single (Nat.le_refl 0) (by decide) (by simp))
    (scVm_srt prog bs L)) (srt_single (Nat.le_refl _) (by omega) (Nat.le_refl _))) (kernVm_srt prog bs L)) ?_
  exact srt_mono_hi hSF (by unfold maxTotalNonGuardVmSize pageSize maxU64Nat at *; omega)

theorem sect_srt (sF : CS BR TD SS) (hE : sF.erase = asFinal mkBR mkTD mkSS prog bs L) :
    Srt 0 (rangePairs sF.sectVmRanges) (maxU64Nat + 1) := by
  rw [final_sectVmRanges mkBR mkTD mkSS prog bs L sF hE, surfSectPairs_eq]
  have hB := hwxLayout_basic_bounds prog bs L
  have hTop := surfStart_top prog bs L
  have hTV := L.hTextVm
  have hCP := L.hConstPos
  have hSF := srt_seq (surfStart prog bs L) (fun i => L.sectSizes[i]!.toNat)
    (L.textVmAddr.toNat + L.textVmSize + L.kernVmSize) prog.surfaces.size
    (fun i hi => (surf_sect_facts prog bs L i hi).1)
    (fun i hi => by rw [surfStart_succ]; have := (surf_sect_facts prog bs L i hi).2; omega)
    (by rw [surfStart_zero]; exact Nat.le_refl _)
  have hTxt : Srt L.textVmAddr.toNat
      [(L.textVmAddr.toNat, L.encText.bytes.size), (L.constVmAddr.toNat, prog.constants.size)]
      (L.textVmAddr.toNat + L.textVmSize) :=
    Srt.cons (Nat.le_refl _) (by omega) (Srt.cons (by omega) hCP (Srt.nil (by omega)))
  refine srt_append (srt_append (srt_append (scSect_srt prog bs L) hTxt) (kernSect_srt prog bs L)) ?_
  exact srt_mono_hi hSF (by unfold maxTotalNonGuardVmSize pageSize maxU64Nat at *; omega)

/-- The file ranges checked by `validateHwx` (load-command loop ranges, then symtab and strtab) are
    non-empty, lie inside `[headerEnd, bs.size]`, and are pairwise disjoint. -/
theorem file_pairs :
    let l := [(L.textFileOff, L.textFileSize)] ++ relocRanges prog bs L ++ kernFileRanges prog bs L ++
      [(L.symoff, prog.surfaces.size * 16), (L.stroff, L.strtab.size)]
    (∀ x ∈ l, 0 < x.2 ∧ L.headerEnd ≤ x.1 ∧ x.1 + x.2 ≤ bs.size) ∧ l.Pairwise DisjPair := by
  intro l
  dsimp only [l]
  have hB := hwxLayout_basic_bounds prog bs L
  have hOff := L.hOffsets
  have hKS := L.hKernSpec
  have hSC := L.hSurfCnt
  obtain ⟨_, _, _, _, hKF, hRS, hSt, hBs, _, _, hStr1, _⟩ := hOff
  dsimp only at hRS
  unfold KernLayoutSpec at hKS
  unfold relocRanges kernFileRanges
  have hge8 := alignUp_ge_local (L.textFileOff + L.textFileSize) pageSize
  cases hk : prog.kernel with
  | none =>
    simp only [hk] at hKF hRS ⊢
    cases hr : prog.relocations.isEmpty with
    | true =>
      simp only [hr, ↓reduceIte] at hRS ⊢
      have := alignUp_ge_local (L.textFileOff + L.textFileSize) 8
      simp only [List.cons_append, List.nil_append, List.append_nil]
      refine ⟨?_, ?_⟩ <;> simp [DisjPair] <;> omega
    | false =>
      simp only [hr, ↓reduceIte, Bool.false_eq_true] at hRS ⊢
      have hRpos : 0 < prog.relocations.size := by
        cases h : prog.relocations.size with
        | zero => simp [Array.isEmpty, h] at hr
        | succ n => omega
      have := alignUp_ge_local (L.textFileOff + L.textFileSize) 8
      simp only [List.cons_append, List.nil_append, List.append_nil]
      refine ⟨?_, ?_⟩ <;> simp [DisjPair] <;> omega
  | some kb =>
    simp only [hk] at hKF hRS ⊢
    have hkb : 0 < kb.size := by
      cases h1 : L.kernVmAddr? <;> cases h2 : L.kernOrdinal? <;> simp [hk, h1, h2] at hKS
      exact hKS.1
    cases hr : prog.relocations.isEmpty with
    | true =>
      simp only [hr, ↓reduceIte] at hRS ⊢
      have := alignUp_ge_local (L.kernFileOff + kb.size) 8
      simp only [List.cons_append, List.nil_append, List.append_nil]
      refine ⟨?_, ?_⟩ <;> simp [DisjPair] <;> omega
    | false =>
      simp only [hr, ↓reduceIte, Bool.false_eq_true] at hRS ⊢
      have hRpos : 0 < prog.relocations.size := by
        cases h : prog.relocations.size with
        | zero => simp [Array.isEmpty, h] at hr
        | succ n => omega
      have := alignUp_ge_local (L.kernFileOff + kb.size) 8
      simp only [List.cons_append, List.nil_append]
      refine ⟨?_, ?_⟩ <;> simp [DisjPair] <;> omega

theorem final_ranges_ok (sF : CS BR TD SS) (hE : sF.erase = asFinal mkBR mkTD mkSS prog bs L) :
    checkRangesDisjoint sF.vmRanges "segment VM" = .ok () ∧
    checkRangesDisjoint sF.sectVmRanges "section VM" = .ok () ∧
    checkRangesDisjoint ((sF.fileRanges.push { label := "symtab", start := L.symoff, size := prog.surfaces.size * 16 }).push
      { label := "strtab", start := L.stroff, size := L.strtab.size }) "file range"
      (minStart := L.headerEnd) (maxEnd := some bs.size) = .ok () := by
  obtain ⟨hVmA, hVmB⟩ := srt_rangePairs sF.vmRanges 0 _ (vm_srt mkBR mkTD mkSS prog bs L sF hE)
  obtain ⟨hSeA, hSeB⟩ := srt_rangePairs sF.sectVmRanges 0 _ (sect_srt mkBR mkTD mkSS prog bs L sF hE)
  let F := (sF.fileRanges.push { label := "symtab", start := L.symoff, size := prog.surfaces.size * 16 }).push
    { label := "strtab", start := L.stroff, size := L.strtab.size }
  have hFP : rangePairs F = [(L.textFileOff, L.textFileSize)] ++ relocRanges prog bs L ++ kernFileRanges prog bs L ++
      [(L.symoff, prog.surfaces.size * 16), (L.stroff, L.strtab.size)] := by
    simp only [F, rangePairs_push, final_fileRanges mkBR mkTD mkSS prog bs L sF hE, List.append_assoc,
      List.cons_append, List.nil_append]
  obtain ⟨hMem, hPw⟩ := file_pairs prog bs L
  rw [← hFP] at hMem hPw
  have hIdx := pw_index _ hPw
  rw [rangePairs_length] at hIdx
  refine validateHwx_disjointRanges_ok prog bs L sF.vmRanges sF.sectVmRanges F hVmA hVmB hSeA hSeB
    (fun i hi => ?_) (fun i j hij hj => ?_)
  · have hl : i < (rangePairs F).length := by rw [rangePairs_length]; exact hi
    have := hMem (rangePairs F)[i]! (by rw [getElem!_pos (rangePairs F) i hl]; exact List.getElem_mem hl)
    rw [rangePairs_getElem! F i hi] at this
    exact this
  · have := hIdx i j hij hj
    rw [rangePairs_getElem! F i (by omega), rangePairs_getElem! F j hj] at this
    exact this

end Ranges

end Vane.Proofs.C5HwxRoundTrip
