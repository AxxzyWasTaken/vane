import Vane.Proofs.Core.SuccessSectionsValidate
import Vane.Proofs.Core.SuccessSectionsInfo
import Vane.Proofs.Core.SuccessSectionsSlots
import Vane.Proofs.Core.SuccessPack
import Vane.Proofs.Core.PeEmit

/-!
# The load-section stage of `emitProgram` succeeds for the unary PE program

`sections_pe_ok` discharges the hypotheses of the general stage theorem `sections_ok`
(`SectionsReady`) for the container emitted for a unary PE task: two surfaces (input `x`,
output `y`) at distinct addresses, no kernel or scratch, and BAR slots `[6, 7, 4]` (the two
surface slots and the zero config slot), as `validateTaskStream` collects them from the task's
four BAR-tagged records.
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

/-- What a successful `resolveBarTarget` says about the program descriptor: the slot is in range
    and its base address reads back; the zero config slot has base `0`, and a surface slot has a
    non-zero base that the surface lookup resolves to that surface. -/
theorem resolveBarTarget_elim (info : HwxInfo) (slot : UInt8) (tgt : BarTarget)
    (h : resolveBarTarget info slot = .ok tgt) :
    slot.toNat ≤ 63 ∧ ∃ vm, readU64LE info.programDescBytes (16 * (slot.toNat + 1)) = .ok vm ∧
      (tgt = .configZero → vm = 0) ∧
      (∀ s, tgt = .surface s → vm ≠ 0 ∧ info.surfaces.find? (fun x => x.sect.addr == vm) = some s) := by
  unfold resolveBarTarget at h
  obtain ⟨vm, hvm, h⟩ := except_bind_ok_elim h
  rw [vResolveBarSlotVmBase_def] at hvm
  by_cases h63 : slot.toNat > 63
  · simp [h63, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hvm
  simp only [h63, ↓reduceIte] at hvm
  refine ⟨by omega, vm, hvm, ?_⟩
  by_cases hz : vm = 0
  · subst hz
    obtain rfl : BarTarget.configZero = tgt := by simpa [pure, Except.pure] using h
    exact ⟨fun _ => rfl, fun s hs => by cases hs⟩
  · have hz' : (vm == 0) = false := by simpa using hz
    simp only [hz', Bool.false_eq_true, ↓reduceIte] at h
    cases hf : Array.find? (fun s => s.sect.addr == vm) info.surfaces with
    | some surf =>
      rw [hf] at h
      obtain rfl : BarTarget.surface surf = tgt := by simpa [pure, Except.pure] using h
      exact ⟨fun hc => (by cases hc), fun s hs => by cases hs; exact ⟨hz, rfl⟩⟩
    | none =>
      rw [hf] at h
      have hNot : tgt ≠ .configZero ∧ ∀ s, tgt ≠ .surface s := by
        rcases hK : info.kernelSection with _ | k <;> rcases hS : info.scratchSection with _ | sc <;>
          simp only [hK, hS] at h <;> repeat' split at h
        all_goals (cases h; first | done | exact ⟨fun hc => (by cases hc), fun s hs => by cases hs⟩)
      exact ⟨fun hc => absurd hc hNot.1, fun s hs => absurd hs (hNot.2 s)⟩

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

/-- **The load-section stage succeeds for the unary PE program**: on the container `emitHwx`
    produced for the unary task `peTaskDesc` and `validateHwx` accepted, `buildSectionsFromInfo`
    returns sections that `validateSectionsWithInfo` accepts. -/
theorem sections_pe_ok (target : Target) (op : PeOp) (d : TensorDims) (t : PeTiling) (sX sY : SurfaceSpec)
    (pr br : Array RegRecord) (hwx : ByteArray) (info : HwxInfo) (hop : op = .abs ∨ op = .square)
    (hsX : makeFp16Surface target "x" "input_x" .input d.c d.h d.w = .ok sX)
    (hsY : makeFp16Surface target "y" "output_y" .output d.c d.h d.w = .ok sY)
    (hPack : packTaskRecordsSplit (pePlain target op (.oneSrc d) t) (peBar target (.oneSrc d) t) = .ok (pr, br))
    (hHwx : emitHwx (programOfSpec (peProgramSpec target (peTaskDesc target op (.oneSrc d) t) #[sX, sY])
      (singleTaskStream target (peTaskHeader target (9 + recordWordsCount (pr ++ br))) (pr ++ br))) = .ok hwx)
    (hInfo : validateHwx hwx = .ok info) :
    ∃ secs, buildSectionsFromInfo info = .ok secs ∧ validateSectionsWithInfo info secs = .ok () := by
  obtain ⟨pr', br', hPack', hEncAll⟩ := packTaskRecordsSplit_peUnary_ok target op d t hop
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj (hPack.symm.trans hPack'))
  obtain ⟨hPlain, hBr⟩ := packTaskRecordsSplit_ok_elim _ _ _ _ hPack
  obtain ⟨sorted, _, _, hKeys⟩ := packPlainWrites_keys _ _ hPlain
  obtain ⟨info', hInfo', hProps, _⟩ := emitHwx_validateHwx_roundTrip_ext _ _ hHwx
  obtain rfl : info = info' := Except.ok.inj (hInfo.symm.trans hInfo')
  obtain ⟨_, _, _, hSz, hSurf, _, _, hKern, hScr, hBar4, hBarSurf, _, _⟩ := hProps
  obtain ⟨hSpan, enc, ts, hEnc, hTs, hTsEq⟩ := emitHwx_validateHwx_sections _ _ info hHwx hInfo
  have hSlots : info.taskStream.barSlots = #[6, 7, 4] := by
    rw [hTsEq, validateTaskStream_single_barSlots target _ _ _ enc ts rfl hEnc hTs, Array.toList_append,
      List.foldl_append, foldl_recSlotStep_plain pr.toList #[]
        (fun r hr k hk => by
          have hm : k ∈ pr.toList.flatMap recKeys := List.mem_flatMap.2 ⟨r, hr, hk⟩
          rw [hKeys] at hm
          obtain ⟨w, _, rfl⟩ := List.mem_map.1 hm
          rfl)
        (fun r hr => hEncAll r (Array.mem_append.2 (Or.inl (Array.mem_def.2 hr)))), hBr]
    simp [peBar, barRecord, recSlotStep]
  have hsXe := ((makeFp16Surface_ok_iff target "x" "input_x" .input d.c d.h d.w sX).mp hsX).2.2.2.2.2.2.2
  have hsYe := ((makeFp16Surface_ok_iff target "y" "output_y" .output d.c d.h d.w sY).mp hsY).2.2.2.2.2.2.2
  have h0 : (0 : Nat) < 2 := by decide
  have h1 : (1 : Nat) < 2 := by decide
  have hSz2 : info.surfaces.size = 2 := hSz
  obtain ⟨_, vm6, hR6, _, hS6⟩ := resolveBarTarget_elim info 6 _ (hBarSurf 0 h0)
  obtain ⟨_, vm7, hR7, _, hS7⟩ := resolveBarTarget_elim info 7 _ (hBarSurf 1 h1)
  obtain ⟨_, vm4, hR4, hZ4, _⟩ := resolveBarTarget_elim info 4 _ hBar4
  obtain ⟨hv6, hF6⟩ := hS6 _ rfl
  obtain ⟨hv7, hF7⟩ := hS7 _ rfl
  obtain rfl := hZ4 rfl
  have hA0 : info.surfaces[0]!.sect.addr = vm6 := by simpa using Array.find?_some hF6
  have hA1 : info.surfaces[1]!.sect.addr = vm7 := by simpa using Array.find?_some hF7
  have hName0 : info.surfaces[0]!.shortName = "x" := by rw [(hSurf 0 h0).1]; subst hsXe; rfl
  have hName1 : info.surfaces[1]!.shortName = "y" := by rw [(hSurf 1 h1).1]; subst hsYe; rfl
  have hDir0 : info.surfaces[0]!.direction = .input := by rw [(hSurf 0 h0).2.2.1]; subst hsXe; rfl
  have hDir1 : info.surfaces[1]!.direction = .output := by rw [(hSurf 1 h1).2.2.1]; subst hsYe; rfl
  have hPair := array_eq_pair info.surfaces hSz2
  have hNe : vm6 ≠ vm7 := by
    intro he
    rw [hPair] at hF7
    simp [hA0, he] at hF7
    rw [hF7] at hName0
    rw [hName1] at hName0
    exact absurd hName0 (by decide)
  refine sections_ok info (fun s => if s = 6 then vm6 else if s = 7 then vm7 else 0)
    { noScratch := by simpa [programOfSpec, peProgramSpec] using hScr
      noKernel := by simpa [programOfSpec, peProgramSpec] using hKern
      count := by omega
      oneOutput := by rw [hPair]; simp [hDir0, hDir1, List.countP_cons, dir_input_beq, dir_output_beq]
      addrInj := fun i j hi hj he => by
        have hi' : i = 0 ∨ i = 1 := by omega
        have hj' : j = 0 ∨ j = 1 := by omega
        rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
        · rfl
        · exact absurd (hA0.symm.trans (he.trans hA1)) hNe
        · exact absurd (hA0.symm.trans (he.symm.trans hA1)) hNe
        · rfl
      spanLe := fun i hi => hSpan i (by rw [hSz2] at hi; exact hi)
      slotsNodup := by rw [hSlots]; decide
      slotCount := by rw [hSlots]; decide
      slotOk := fun s hs => by
        rw [hSlots] at hs
        have hs' : s = 6 ∨ s = 7 ∨ s = 4 := by simpa using hs
        rcases hs' with rfl | rfl | rfl
        · exact ⟨by decide, hR6, Or.inr ⟨0, by omega, hA0⟩⟩
        · exact ⟨by decide, hR7, Or.inr ⟨1, by omega, hA1⟩⟩
        · exact ⟨by decide, hR4, Or.inl rfl⟩
      someBound := ⟨6, by rw [hSlots]; simp, hv6⟩ }
end Vane.Proofs.Core
