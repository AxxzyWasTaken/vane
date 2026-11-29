import Vane.Proofs.Core.SuccessSectionsBuild

/-!
# `validateSectionsWithInfo` accepts the built sections

`validateSections_ok`: on a container satisfying `SectionsReady`, the validator accepts any
sections with the contents `BuiltSections` describes, in particular the ones
`buildSectionsFromInfo` returns (`sections_ok`).
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Proofs.HwxRoundTrip

/-! ## Small facts the validator's checks need -/

theorem sCheckSectionSize_ok (bs : ByteArray) (name : String) (h1 : 40 ≤ bs.size) (h2 : bs.size ≤ 65536)
    (h3 : bs.size % 4 = 0) : sCheckSectionSize bs name = .ok () := by
  rw [sCheckSectionSize_def]
  simp [minSectionSize, maxSectionSize, Nat.not_lt.2 h1, Nat.not_lt.2 h2, h3, pure, Except.pure]

theorem sectionIds_size (info : HwxInfo) : (sectionIds info).size = info.surfaces.size := by
  simp [sectionIds, bufIdsFrom_length]

/-- Every surface id is a legal buffer id: not `2` or `3`, at most `maxBufferId`, and not the
    kernel resource tag. -/
theorem sectionIds_facts (info : HwxInfo) (hn : info.surfaces.size ≤ 4) (i : Nat) (hi : i < info.surfaces.size) :
    ((sectionIds info)[i]! == 2 || (sectionIds info)[i]! == 3) = false ∧
    ¬ (sectionIds info)[i]! > maxBufferId ∧ ((sectionIds info)[i]! == kernelResourceTag) = false := by
  have hsz := sectionIds_size info
  have hmem : (sectionIds info)[i]! ∈ bufIdsFrom 5 (info.surfaces.toList.map (·.direction)) := by
    have hlt : i < (sectionIds info).size := by omega
    rw [getElem!_pos _ i hlt]
    exact Array.mem_def.1 (Array.getElem_mem hlt)
  have h5 : (5 : UInt32).toNat = 5 := rfl
  have hr := bufIdsFrom_mem 5 _ (by simp; omega) _ hmem
  simp only [List.length_map, Array.length_toList, h5] at hr
  generalize (sectionIds info)[i]! = x at hr
  have h2 : x ≠ 2 := fun e => by subst e; have : (2 : UInt32).toNat = 2 := rfl; omega
  have h3 : x ≠ 3 := fun e => by subst e; have : (3 : UInt32).toNat = 3 := rfl; omega
  have hk : x ≠ kernelResourceTag := fun e => by
    subst e; have : kernelResourceTag.toNat = 1007 := rfl; omega
  refine ⟨by simp [h2, h3], ?_, by simp [hk]⟩
  rw [gt_iff_lt, UInt32.lt_iff_toNat_lt]
  show ¬ (60 < x.toNat)
  omega

/-- With at most one output, distinct surfaces have distinct ids. -/
theorem sectionIds_inj (info : HwxInfo) (hn : info.surfaces.size ≤ 4)
    (hOut : (info.surfaces.toList.map (·.direction)).countP (· == .output) ≤ 1) (i j : Nat)
    (hi : i < info.surfaces.size) (hj : j < info.surfaces.size)
    (h : (sectionIds info)[i]! = (sectionIds info)[j]!) : i = j := by
  have hsz := sectionIds_size info
  have hNd := bufIdsFrom_nodup 5 (info.surfaces.toList.map (·.direction)) (by decide)
    (by show 5 + _ ≤ 61; simp; omega) hOut
  rw [getElem!_pos _ i (by omega), getElem!_pos _ j (by omega)] at h
  have hP := List.pairwise_iff_getElem.1 hNd
  have hlen : (bufIdsFrom 5 (info.surfaces.toList.map (·.direction))).length = info.surfaces.size := by
    simp [bufIdsFrom_length]
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (hP i j (by omega) (by omega) hlt)
  · exact heq
  · exact absurd h.symm (hP j i (by omega) (by omega) hgt)

theorem u8_toUInt32_toUInt8 (s : UInt8) : s.toUInt32.toUInt8 = s := by
  apply UInt8.toNat_inj.mp
  simp

theorem u8_toUInt32_not_gt (s : UInt8) (h : s.toNat ≤ 63) : ¬ s.toUInt32 > 63 := by
  rw [gt_iff_lt, UInt32.lt_iff_toNat_lt]
  simp
  omega

theorem u8_toUInt32_inj (a b : UInt8) (h : a.toUInt32 = b.toUInt32) : a = b := by
  rw [← u8_toUInt32_toUInt8 a, ← u8_toUInt32_toUInt8 b, h]

/-- In a list where `a` is the only element satisfying `p`, `find?` returns `a`. -/
theorem find?_of_unique {α : Type} (p : α → Bool) (l : List α) (a : α) (ha : a ∈ l) (hp : p a = true)
    (hU : ∀ b ∈ l, p b = true → b = a) : l.find? p = some a := by
  induction l with
  | nil => cases ha
  | cons x rest ih =>
    by_cases hx : p x = true
    · rw [List.find?_cons_of_pos hx, hU x (List.mem_cons_self ..) hx]
    · rw [List.find?_cons_of_neg hx]
      rcases List.mem_cons.1 ha with rfl | ha'
      · exact absurd hp hx
      · exact ih ha' (fun b hb => hU b (List.mem_cons_of_mem _ hb))

/-- Looking a surface id up in the validator's id-to-address table finds that surface. -/
theorem find?_idTable (ids : Nat → UInt32) (addr : Nat → UInt64) (n i : Nat) (hi : i < n)
    (hInj : ∀ j, j < n → ids j = ids i → j = i) (A : Array (UInt32 × UInt64))
    (hA : A.toList = (List.range n).map (fun j => (ids j, addr j))) (p : UInt32 × UInt64 → Bool)
    (hp : ∀ x, p x = (x.1 == ids i)) : A.find? p = some (ids i, addr i) := by
  rw [← Array.find?_toList, hA]
  refine find?_of_unique p _ _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩) (by rw [hp]; simp) ?_
  intro b hb hpb
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
  rw [hp] at hpb
  rw [hInj j (List.mem_range.1 hj) (by simpa using hpb)]

/-- What the validator needs about the sorted bindings `S`: each is the binding of a BAR slot,
    their slots are pairwise distinct, and every BAR slot with a non-zero base has one. -/
theorem bindings_facts (info : HwxInfo) (vmOf : UInt8 → UInt64) (S B : Array (UInt32 × UInt32))
    (hPerm : S.toList.Perm B.toList) (hNd : info.taskStream.barSlots.toList.Nodup)
    (hmap : B.toList.map (·.1) =
      (info.taskStream.barSlots.toList.filter (fun s => vmOf s != 0)).map (·.toUInt32))
    (hall : ∀ p ∈ B.toList, ∃ s ∈ info.taskStream.barSlots.toList, BindRel info vmOf s p) :
    (∀ j, j < S.size → ∃ s ∈ info.taskStream.barSlots.toList, BindRel info vmOf s S[j]!) ∧
    (∀ i j, i < S.size → j < S.size → S[i]!.1 = S[j]!.1 → i = j) ∧
    (∀ s ∈ info.taskStream.barSlots.toList, vmOf s ≠ 0 → ∃ j, j < S.size ∧ S[j]!.1 = s.toUInt32) := by
  have hSNd : (S.toList.map (·.1)).Nodup := by
    rw [(hPerm.map _).nodup_iff, hmap]
    exact List.Pairwise.map _ (fun a b hab he => hab (u8_toUInt32_inj a b he)) (List.Pairwise.filter _ hNd)
  refine ⟨fun j hj => ?_, fun i j hi hj he => ?_, fun s hs hv => ?_⟩
  · refine hall _ (hPerm.mem_iff.1 ?_)
    rw [getElem!_pos S j hj]
    exact Array.mem_def.1 (Array.getElem_mem hj)
  · rw [getElem!_pos S i hi, getElem!_pos S j hj] at he
    have hP := List.pairwise_iff_getElem.1 hSNd
    have hi' : i < (S.toList.map (·.1)).length := by simpa using hi
    have hj' : j < (S.toList.map (·.1)).length := by simpa using hj
    have e : (S.toList.map (·.1))[i] = (S.toList.map (·.1))[j] := by
      simp only [List.getElem_map, Array.getElem_toList]; exact he
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact absurd e (hP i j hi' hj' hlt)
    · exact heq
    · exact absurd e.symm (hP j i hj' hi' hgt)
  · have hm : s.toUInt32 ∈ B.toList.map (·.1) := by
      rw [hmap]
      exact List.mem_map_of_mem (List.mem_filter.2 ⟨hs, by simpa using hv⟩)
    obtain ⟨p, hp, hp1⟩ := List.mem_map.1 hm
    obtain ⟨j, hj, hjp⟩ := List.mem_iff_getElem.1 (hPerm.mem_iff.2 hp)
    refine ⟨j, by simpa using hj, ?_⟩
    rw [getElem!_pos S j (by simpa using hj), ← hp1, ← hjp]
    rfl

/-! ## The validator -/

/-- **`validateSectionsWithInfo` accepts** sections with the contents `BuiltSections` describes. -/
theorem validateSections_ok (info : HwxInfo) (vmOf : UInt8 → UInt64) (secs : LoadSections)
    (h : SectionsReady info vmOf) (hb : BuiltSections info vmOf secs) :
    validateSectionsWithInfo info secs = .ok () := by
  obtain ⟨S, B, hOp, hPerm, hPos, hLe, hmap, hall⟩ := hb.op
  obtain ⟨hBind, hSlotInj, hCover⟩ := bindings_facts info vmOf S B hPerm h.slotsNodup hmap hall
  have hn := h.count
  have hSz : S.size = B.size := by simpa using hPerm.length_eq
  have hC1 := sCheckSectionSize_ok secs.generic "GENERIC" (by rw [hb.genSize]; omega) (by rw [hb.genSize]; omega)
    (by rw [hb.genSize]; omega)
  have hC2 := sCheckSectionSize_ok secs.operation "OPERATION" (by rw [hOp.size]; omega) (by rw [hOp.size]; omega)
    (by rw [hOp.size])
  have hC3 := sCheckSectionSize_ok secs.procedure "PROCEDURE" (by rw [hb.proc, procSection_size]; omega)
    (by rw [hb.proc, procSection_size]; omega) (by rw [hb.proc, procSection_size])
  have hC4 := sCheckSectionSize_ok secs.textProperties "TEXT_PROPERTIES" (by rw [hb.tpropSize]; omega)
    (by rw [hb.tpropSize]; omega) (by rw [hb.tpropSize])
  have hZ1 := checkAllZero_of_forall secs.generic 8 508 "GENERIC header reserved" (by rw [hb.genSize]; omega)
    (fun i hi => hb.genZero _ (by omega) (by omega))
  have hCnt : info.surfaces.size.toUInt32.toNat = info.surfaces.size := u32_toNat_of_le _ (by unfold maxU32Nat; omega)
  suffices hs : ∃ c, validateSectionsWithInfo info secs = .ok c ∧ True by
    obtain ⟨⟨⟩, hc, _⟩ := hs; exact hc
  rw [validateSectionsWithInfo.eq_1]
  simp only [↓except_throw_bind, ↓reduceIte, hwx_ok_bind, hC1, hC2, hC3, hC4, h.noScratch, h.noKernel, Option.isSome_none,
    Bool.false_eq_true, Nat.add_zero, hb.genSize, bne_self_eq_false, hb.genMagic, hb.genVer, hZ1, hb.genCount, hCnt,
    Bool.false_and, hOp.records, hOp.size, show (decide ((16 : UInt32) < 1) || decide ((16 : UInt32) > 16)) = false by decide,
    show (decide ((1 : UInt32) < 1) || decide ((1 : UInt32) > 64)) = false by decide,
    show ((1040 : Nat) != 4 + (1 : UInt32).toNat * 1036) = false by decide]
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
  refine ex_forIn_range_ok (fun i st =>
    st.1.toList = (List.range i).map (fun j => (sectionIds info)[j]!) ∧
    st.2.toList = (List.range i).map (fun j => ((sectionIds info)[j]!, info.surfaces[j]!.sect.addr)))
    ⟨rfl, rfl⟩ ?_ ?_
  · rintro a ⟨used, tbl⟩ hlt ⟨hU, hT⟩
    dsimp only at hU hT
    have E := hb.genEntry a hlt
    obtain ⟨hid1, hid2, _⟩ := sectionIds_facts info hn a hlt
    have k0 : readU32LE secs.generic (520 + a * 48) = .ok 1 := E.kind
    have hZ := fun lbl => checkAllZero_of_forall secs.generic (520 + a * 48 + 20) 12 lbl (by have := E.inside; omega)
      E.reserved
    have hNew : used.contains (sectionIds info)[a]! = false := by
      rw [Bool.eq_false_iff]
      intro hc
      obtain ⟨j, hj, he⟩ := List.mem_map.1 (hU ▸ Array.mem_def.1 (Array.contains_iff_mem.1 hc))
      have hja := List.mem_range.1 hj
      have := sectionIds_inj info hn h.oneOutput j a (by omega) hlt he
      omega
    have hSpan : ¬ info.surfaces[a]!.vmSize < info.surfaces[a]!.span := UInt64.not_lt.2 (h.spanLe a hlt)
    refine ⟨(used.push (sectionIds info)[a]!, tbl.push ((sectionIds info)[a]!, info.surfaces[a]!.sect.addr)), ?_,
      by simp [List.range_succ, hU], by simp [List.range_succ, hT]⟩
    simp only [k0, E.bufId, E.dirM1, E.pad0c, E.dir, hZ, E.size, E.tail, E.pad2c, hwx_ok_bind, ↓reduceIte, hid1, hid2,
      hNew, hlt, hSpan, bne_self_eq_false, Bool.false_eq_true, Bool.or_self, decide_false, gt_iff_lt,
      UInt64.lt_irrefl, pure, Except.pure]
  · rintro ⟨used, tbl⟩ ⟨_, hT⟩
    dsimp only at hT
    have hOne : (1 : UInt32).toNat = 1 := rfl
    have hCount : S.size.toUInt32.toNat = S.size := u32_toNat_of_le _ (by unfold maxU32Nat; omega)
    have hNotGt : ¬ S.size.toUInt32 > 64 := by
      rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, hCount]; show ¬ (64 < S.size); omega
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero, hOne, List.range', List.forIn_cons,
      List.forIn_nil, Nat.zero_mul, Nat.add_zero, Nat.reduceAdd, hOp.head0, hOp.head4, hOp.count, hwx_ok_bind,
      bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hNotGt, hCount, bind_assoc]
    refine ex_forIn_range_ok (fun i st => st.2.1 = false ∧
      st.2.2.toList = (List.range i).map (fun j => S[j]!.1) ∧
      st.1.toList = (List.range i).map (fun j => (S[j]!.1.toUInt8, S[j]!.2))) ⟨rfl, rfl, rfl⟩ ?_ ?_
    · rintro j ⟨bound, saw, seen⟩ hlt ⟨hsaw, hSeen, hBound⟩
      dsimp only at hsaw hSeen hBound
      subst hsaw
      obtain ⟨s, hs, hp1, hv, i0, hi0, ha, hp2⟩ := hBind j hlt
      obtain ⟨h63, hRd, _⟩ := h.slotOk s hs
      have hBase := (sResolveBarSlotBase_eq info s h63).trans hRd
      have hFind := find?_idTable (fun j => (sectionIds info)[j]!) (fun j => info.surfaces[j]!.sect.addr)
        info.surfaces.size i0 hi0 (fun k hk he => sectionIds_inj info hn h.oneOutput k i0 hk hi0 he) tbl hT
        (fun x => x.fst == (sectionIds info)[i0]!) (fun _ => rfl)
      have hk : (sectionIds info)[i0]! ≠ kernelResourceTag := by
        simpa using (sectionIds_facts info hn i0 hi0).2.2
      have hNew : seen.contains s.toUInt32 = false := by
        rw [Bool.eq_false_iff]
        intro hc
        obtain ⟨k, hk, he⟩ := List.mem_map.1 (hSeen ▸ Array.mem_def.1 (Array.contains_iff_mem.1 hc))
        have hkj := List.mem_range.1 hk
        have := hSlotInj k j (by omega) hlt (he.trans hp1.symm)
        omega
      refine ⟨(bound.push (s, (sectionIds info)[i0]!), false, seen.push s.toUInt32), ?_, rfl,
        by simp [List.range_succ, hSeen, hp1], by simp [List.range_succ, hBound, hp1, hp2]⟩
      simp only [hOp.slot j hlt, hOp.tag j hlt, hp1, hp2, hwx_ok_bind, u8_toUInt32_not_gt s h63, ↓reduceIte, hNew,
        Bool.false_eq_true, u8_toUInt32_toUInt8, hBase, beq_iff_eq, hv, hk,
        hFind, ha, bne_self_eq_false, pure, Except.pure]
    · rintro ⟨bound, saw, seen⟩ ⟨_, _, hBound⟩
      dsimp only at hBound
      have hZ := fun lbl => checkAllZero_of_forall secs.operation (4 + (12 + S.size * 8)) (1036 - (12 + S.size * 8))
        lbl (by rw [hOp.size]; omega) (fun i _ => hOp.rest _ (by omega))
      simp only [hZ, hwx_ok_bind, pure, Except.pure]
      refine ex_bind_ok (a := PUnit.unit) (except_forIn_array_unit_ok _ _ fun slot hmem => ?_) ?_
      · obtain ⟨h63, hRd, _⟩ := h.slotOk slot (Array.mem_def.1 hmem)
        have hBase := (sResolveBarSlotBase_eq info slot h63).trans hRd
        by_cases hv : vmOf slot = 0
        · simp [hBase, hv, bind, Except.bind]
        · obtain ⟨j, hj, hjs⟩ := hCover slot (Array.mem_def.1 hmem) hv
          have hAny : (bound.any fun a => a.fst == slot) = true := by
            rw [Array.any_eq_true']
            refine ⟨(S[j]!.1.toUInt8, S[j]!.2), Array.mem_def.2 ?_, by simp [hjs]⟩
            rw [hBound]
            exact List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩
          simp [hBase, hv, hAny, bind, Except.bind]
      · simp only [hb.proc, checkBytesEqual_self, hb.tprop, hwx_ok_bind]
        exact ⟨(), trivial, trivial⟩
/-- **The load-section stage succeeds**: on a ready container, `buildSectionsFromInfo` returns
    sections that `validateSectionsWithInfo` accepts. -/
theorem sections_ok (info : HwxInfo) (vmOf : UInt8 → UInt64) (h : SectionsReady info vmOf) :
    ∃ secs, buildSectionsFromInfo info = .ok secs ∧ validateSectionsWithInfo info secs = .ok () := by
  obtain ⟨secs, hB, hS⟩ := buildSections_ok info vmOf h
  exact ⟨secs, hB, validateSections_ok info vmOf secs h hS⟩

end Vane.Proofs.Core
