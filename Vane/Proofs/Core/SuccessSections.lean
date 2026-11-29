import Vane.Proofs.Core.SuccessSectionsValidate
import Vane.Proofs.Core.SuccessSectionsInfo
import Vane.Proofs.Core.SuccessSectionsSlots
import Vane.Proofs.Core.SuccessPack
import Vane.Proofs.Core.SuccessHwx
import Vane.Proofs.Core.PeEmit

/-!
# The load-section stage of `emitProgram` succeeds for every PE program

`sections_pe_ok` discharges the hypotheses of the general stage theorem `sections_ok`
(`SectionsReady`) for the container emitted for a PE task of any op: its two or three surfaces
at distinct addresses with one output, no kernel or scratch, and the BAR slots
`validateTaskStream` collects from the task's BAR-tagged records (`peBar_slots`): the surface
slots `6, 7, ..` and the zero config slot `4`.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Hwx
open Vane.Sections
open Vane.Program
open Vane.Pe
open Vane.Verify
open Vane.Proofs.HwxRoundTrip

/-- Records without BAR slots that encode leave the BAR slot list unchanged. -/
theorem foldl_recSlotStep_plain (l : List RegRecord) (B : Array UInt8)
    (hNone : ∀ r ∈ l, ∀ k ∈ recKeys r, k.2.2 = none) (hEnc : ∀ r ∈ l, ∃ e, encodeRegRecord r = .ok e) :
    l.foldl recSlotStep B = B := by
  induction l generalizing B with
  | nil => rfl
  | cons r rest ih =>
    have hStep : recSlotStep B r = B := by
      cases r with
      | bitmask _ _ _ => rfl
      | sequential base slot vals =>
        cases slot with
        | none => rfl
        | some s =>
          obtain ⟨⟨hdr, vs⟩, he⟩ := hEnc _ (List.mem_cons_self ..)
          have h1 := (Vane.Proofs.encodeRegRecord_sequential_header base (some s) vals hdr vs he).2.1
          have := hNone _ (List.mem_cons_self ..) ((base.toNat + 0) * 4, vals[0], some s)
            (List.mem_ofFn.2 ⟨⟨0, h1⟩, rfl⟩)
          cases this
    rw [List.foldl_cons, hStep]
    exact ih B (fun r hr => hNone r (List.mem_cons_of_mem _ hr)) (fun r hr => hEnc r (List.mem_cons_of_mem _ hr))

/-- The BAR slots `validateTaskStream` collects from the BAR-tagged records of a PE task: no
    repetition, slot 6 among them, and each either the zero config slot 4 or the slot `6 + i` of
    surface `i`. (`[6, 7, 4]` for a one-source task; `[6, 7, 8, 4]` or, with `rev`,
    `[7, 6, 8, 4]` for a two-source task.) -/
theorem peBar_slots (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling) :
    let S := ((peBar target (peGeom op d) t).toList.map barRecord).foldl recSlotStep #[]
    S.toList.Nodup ∧ S.size ≤ 64 ∧ 6 ∈ S.toList ∧
      ∀ s ∈ S.toList, s = 4 ∨ ∃ i, i < (peSurfSpecs op d).length ∧ s = 6 + i.toUInt8 := by
  rcases op with _ | _ | _ | ⟨b, xd, zd, _ | _⟩ <;>
    simp [peGeom, PeGeom.oneSrc, peBar, PeGeom.resBar, PeGeom.twoSrc, barRecord, recSlotStep, peSurfSpecs] <;>
    decide

/-- **The load-section stage succeeds for every PE program**: on the container `emitHwx` produced
    for the task `peTaskDesc` of `op` and `validateHwx` accepted, `buildSectionsFromInfo` returns
    sections that `validateSectionsWithInfo` accepts. The surfaces (two or three) lie at distinct
    addresses, each BAR slot the task uses resolves to one of them or to zero. -/
theorem sections_pe_ok (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling)
    (pr br : Array RegRecord) (hwx : ByteArray) (info : HwxInfo)
    (hPack : packTaskRecordsSplit (pePlain target op (peGeom op d) t) (peBar target (peGeom op d) t) = .ok (pr, br))
    (hEncAll : ∀ r ∈ pr ++ br, ∃ e, encodeRegRecord r = .ok e)
    (hHwx : emitHwx (programOfSpec (peProgramSpec target (peTaskDesc target op (peGeom op d) t)
        ((peSurfSpecs op d).map (PeSurfSpec.surface target)).toArray)
      (singleTaskStream target (peTaskHeader target (9 + recordWordsCount (pr ++ br))) (pr ++ br))) = .ok hwx)
    (hInfo : validateHwx hwx = .ok info) :
    ∃ secs, buildSectionsFromInfo info = .ok secs ∧ validateSectionsWithInfo info secs = .ok () := by
  obtain ⟨hPlain, hBr⟩ := packTaskRecordsSplit_ok_elim _ _ _ _ hPack
  obtain ⟨sorted, _, _, hKeys⟩ := packPlainWrites_keys _ _ hPlain
  obtain ⟨info', hInfo', hProps, _⟩ := emitHwx_validateHwx_roundTrip_ext _ _ hHwx
  obtain rfl : info = info' := Except.ok.inj (hInfo.symm.trans hInfo')
  obtain ⟨_, _, _, hSz, hSurf, _, _, hKern, hScr, hBar4, hBarSurf, _, _⟩ := hProps
  obtain ⟨hSpan, enc, ts, hEnc, hTs, hTsEq⟩ := emitHwx_validateHwx_sections _ _ info hHwx hInfo
  have hSlots : info.taskStream.barSlots =
      ((peBar target (peGeom op d) t).toList.map barRecord).foldl recSlotStep #[] := by
    rw [hTsEq, validateTaskStream_single_barSlots target _ _ _ enc ts rfl hEnc hTs, Array.toList_append,
      List.foldl_append, foldl_recSlotStep_plain pr.toList #[]
        (fun r hr k hk => by
          have hm : k ∈ pr.toList.flatMap recKeys := List.mem_flatMap.2 ⟨r, hr, hk⟩
          rw [hKeys] at hm
          obtain ⟨w, _, rfl⟩ := List.mem_map.1 hm
          rfl)
        (fun r hr => hEncAll r (Array.mem_append.2 (Or.inl (Array.mem_def.2 hr)))), hBr, Array.toList_map]
  obtain ⟨sNd, sCnt, s6, sAll⟩ := peBar_slots target op d t
  rw [← hSlots] at sNd sCnt s6 sAll
  obtain ⟨hLen2, hLen4, -, -, -, -, hOut⟩ := peSurfSpecs_wf op d
  have hLen : ((peSurfSpecs op d).map (PeSurfSpec.surface target)).toArray.size = (peSurfSpecs op d).length := by
    simp
  replace hSz : info.surfaces.size = (peSurfSpecs op d).length := hSz.trans hLen
  have hProgSurf : ∀ i (h : i < (peSurfSpecs op d).length),
      ((peSurfSpecs op d).map (PeSurfSpec.surface target)).toArray[i]! =
        (peSurfSpecs op d)[i].surface target := fun i h => by simp [h]
  have hName : ∀ i (h : i < (peSurfSpecs op d).length),
      info.surfaces[i]!.shortName = (peSurfSpecs op d)[i].short := fun i h =>
    (hSurf i (hLen ▸ h)).1.trans (congrArg SurfaceSpec.shortName (hProgSurf i h))
  have hDir : ∀ i (h : i < (peSurfSpecs op d).length),
      info.surfaces[i]!.direction = (peSurfSpecs op d)[i].dir := fun i h =>
    (hSurf i (hLen ▸ h)).2.2.1.trans (congrArg SurfaceSpec.direction (hProgSurf i h))
  have hBarS : ∀ i, i < (peSurfSpecs op d).length →
      resolveBarTarget info (6 + i.toUInt8) = .ok (.surface info.surfaces[i]!) := fun i h => hBarSurf i (hLen ▸ h)
  have hDirs : info.surfaces.toList.map (·.direction) = (peSurfSpecs op d).map (·.dir) := by
    refine List.ext_getElem (by simp [hSz]) fun i h1 h2 => ?_
    have hi : i < (peSurfSpecs op d).length := by simpa using h2
    have := hDir i hi
    rw [getElem!_pos _ i (by omega)] at this
    simpa using this
  -- The VM base the program descriptor holds for a BAR slot.
  obtain ⟨vmOf, hVmOf⟩ : ∃ vmOf : UInt8 → UInt64, ∀ s vm,
      readU64LE info.programDescBytes (16 * (s.toNat + 1)) = .ok vm → vmOf s = vm :=
    ⟨fun s => (readU64LE info.programDescBytes (16 * (s.toNat + 1))).toOption.getD 0,
      fun s vm h => by simp [h, Except.toOption]⟩
  have hSlot4 : (4 : UInt8).toNat ≤ 63 ∧ readU64LE info.programDescBytes (16 * ((4 : UInt8).toNat + 1)) =
      .ok (vmOf 4) ∧ vmOf 4 = 0 := by
    obtain ⟨h63, vm, hR, hZ, _⟩ := resolveBarTarget_elim info 4 _ hBar4
    obtain rfl := hVmOf 4 vm hR
    exact ⟨h63, hR, hZ rfl⟩
  have hSlotS : ∀ i, i < (peSurfSpecs op d).length → (6 + i.toUInt8).toNat ≤ 63 ∧
      readU64LE info.programDescBytes (16 * ((6 + i.toUInt8).toNat + 1)) = .ok (vmOf (6 + i.toUInt8)) ∧
      vmOf (6 + i.toUInt8) ≠ 0 ∧ info.surfaces[i]!.sect.addr = vmOf (6 + i.toUInt8) := by
    intro i hi
    obtain ⟨h63, vm, hR, _, hS⟩ := resolveBarTarget_elim info _ _ (hBarS i hi)
    obtain rfl := hVmOf _ vm hR
    obtain ⟨hv, hF⟩ := hS _ rfl
    exact ⟨h63, hR, hv, by simpa using Array.find?_some hF⟩
  refine sections_ok info vmOf
    { noScratch := by simpa [programOfSpec, peProgramSpec] using hScr
      noKernel := by simpa [programOfSpec, peProgramSpec] using hKern
      count := by omega
      oneOutput := by rw [hDirs, List.countP_map]; exact Nat.le_of_eq hOut
      addrInj := fun i j hi hj he =>
        surfaces_addr_inj info _ (fun i hi => ⟨_, hBarS i hi⟩)
          (fun i j hi hj hN => peSurfSpecs_short_inj op d i j hi hj
            (((hName i hi).symm.trans hN).trans (hName j hj))) i j (hSz ▸ hi) (hSz ▸ hj) he
      spanLe := fun i hi => hSpan i (show i < (List.map _ _).toArray.size by rw [hLen]; omega)
      slotsNodup := sNd
      slotCount := sCnt
      slotOk := fun s hs => by
        rcases sAll s hs with rfl | ⟨i, hi, rfl⟩
        · exact ⟨hSlot4.1, hSlot4.2.1, Or.inl hSlot4.2.2⟩
        · obtain ⟨h1, h2, _, h4⟩ := hSlotS i hi
          exact ⟨h1, h2, Or.inr ⟨i, by omega, h4⟩⟩
      someBound := ⟨6, s6, (hSlotS 0 (by omega)).2.2.1⟩ }

end Vane.Proofs.Core
