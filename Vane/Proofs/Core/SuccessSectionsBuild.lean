import Vane.Proofs.Core.SuccessSectionsPriv
import Vane.Proofs.Core.SuccessSectionsGeneric
import Vane.Proofs.Core.SuccessSectionsOperation
import Vane.Proofs.Core.QSort

/-!
# `buildSectionsFromInfo` succeeds

`SectionsReady info vmOf` collects the conditions on a validated `HwxInfo` under which the four
load sections can be built: no scratch or kernel section, at most four surfaces of which at most
one is an output, distinct surface addresses, every surface span within its VM size, and every
BAR slot of the task stream resolving (to `vmOf slot`) either to zero or to a surface address,
with at least one non-zero. `buildSections_ok` then gives the sections together with
`BuiltSections`, the read-back facts the validator needs.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Sections
open Vane.Proofs.HwxRoundTrip

/-! ## Stepping through a `do` block towards an existential result -/

theorem ex_bind_ok {α β : Type} {m : Except String α} {a : α} {k : α → Except String β} {P : β → Prop}
    (hm : m = .ok a) (hk : ∃ c, k a = .ok c ∧ P c) : ∃ c, (m >>= k) = .ok c ∧ P c := by
  rw [hm]; exact hk

/-- A `for` loop over a list followed by `k`: an invariant carried through the loop is available
    to `k`. -/
theorem ex_forIn_ok {α β γ : Type} {f : α → β → Except String (ForInStep β)} (I : List α → β → Prop)
    {l : List α} {b : β} {k : β → Except String γ} {P : γ → Prop} (h0 : I l b)
    (hstep : ∀ a rest b, I (a :: rest) b → ∃ b', f a b = .ok (.yield b') ∧ I rest b')
    (hk : ∀ r, I [] r → ∃ c, k r = .ok c ∧ P c) : ∃ c, (forIn l b f >>= k) = .ok c ∧ P c := by
  obtain ⟨r, hr, hI⟩ := except_forIn_list_ok f I hstep l b h0
  exact ex_bind_ok hr (hk r hI)

/-- A `for` loop over `0, …, n - 1` followed by `k`, with an invariant indexed by the loop
    counter. -/
theorem ex_forIn_range_ok {β γ : Type} {f : Nat → β → Except String (ForInStep β)} (I : Nat → β → Prop)
    {n : Nat} {b : β} {k : β → Except String γ} {P : γ → Prop} (h0 : I 0 b)
    (hstep : ∀ i b, i < n → I i b → ∃ b', f i b = .ok (.yield b') ∧ I (i + 1) b')
    (hk : ∀ r, I n r → ∃ c, k r = .ok c ∧ P c) : ∃ c, (forIn (List.range' 0 n) b f >>= k) = .ok c ∧ P c := by
  obtain ⟨r, hr, hI⟩ := except_forIn_range_ok f I n b h0 hstep
  exact ex_bind_ok hr (hk r hI)

/-! ## Buffer identifiers -/

/-- The buffer ids `assignBufferIds` hands out: `4` to an output, consecutive ids from `next`
    to the inputs. -/
def bufIdsFrom : UInt32 → List SurfaceDirection → List UInt32
  | _, [] => []
  | next, .output :: rest => 4 :: bufIdsFrom next rest
  | next, .input :: rest => next :: bufIdsFrom (next + 1) rest

/-- The buffer ids of the surfaces of `info`. -/
def sectionIds (info : HwxInfo) : Array UInt32 :=
  (bufIdsFrom 5 (info.surfaces.toList.map (·.direction))).toArray

theorem bufIdsFrom_length (next : UInt32) (l : List SurfaceDirection) : (bufIdsFrom next l).length = l.length := by
  induction l generalizing next with
  | nil => rfl
  | cons d rest ih => cases d <;> simp [bufIdsFrom, ih]

theorem u32_succ_toNat (x : UInt32) (h : x.toNat ≤ 60) : (x + 1).toNat = x.toNat + 1 := by
  rw [UInt32.toNat_add]; simp; omega

/-- Every id is `4` or lies in the range handed to the inputs. -/
theorem bufIdsFrom_mem (next : UInt32) (l : List SurfaceDirection) (h : next.toNat + l.length ≤ 61) :
    ∀ x ∈ bufIdsFrom next l, x.toNat = 4 ∨ (next.toNat ≤ x.toNat ∧ x.toNat < next.toNat + l.length) := by
  induction l generalizing next with
  | nil => intro x hx; cases hx
  | cons d rest ih =>
    simp only [List.length_cons] at h
    intro x hx
    cases d with
    | output =>
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inl rfl
      · rcases ih next (by omega) x hx with h4 | h5
        · exact Or.inl h4
        · exact Or.inr ⟨h5.1, by simp only [List.length_cons]; omega⟩
    | input =>
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Or.inr ⟨Nat.le_refl _, by simp only [List.length_cons]; omega⟩
      · have hs := u32_succ_toNat next (by omega)
        rcases ih (next + 1) (by omega) x hx with h4 | h5
        · exact Or.inl h4
        · exact Or.inr ⟨by omega, by simp only [List.length_cons]; omega⟩

theorem dir_output_beq : (SurfaceDirection.output == SurfaceDirection.output) = true := rfl
theorem dir_input_beq : (SurfaceDirection.input == SurfaceDirection.output) = false := rfl

/-- Without an output, no id is `4`. -/
theorem four_not_mem_bufIdsFrom (next : UInt32) (l : List SurfaceDirection) (hc : l.countP (· == .output) = 0)
    (h5 : 5 ≤ next.toNat) (h : next.toNat + l.length ≤ 61) : (4 : UInt32) ∉ bufIdsFrom next l := by
  intro hm
  rcases bufIdsFrom_mem next l h 4 hm with h4 | h'
  · induction l generalizing next with
    | nil => cases hm
    | cons e r ih =>
      simp only [List.length_cons] at h
      cases e with
      | output => simp [List.countP_cons, dir_output_beq] at hc
      | input =>
        simp only [List.countP_cons, dir_input_beq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hc
        have hs := u32_succ_toNat next (by omega)
        rcases List.mem_cons.1 hm with he | hm
        · have : next.toNat = 4 := by rw [← he]; rfl
          omega
        · exact ih (next + 1) hc (by omega) (by omega) hm
  · have : (4 : UInt32).toNat = 4 := rfl
    omega

/-- With at most one output, the ids are pairwise distinct. -/
theorem bufIdsFrom_nodup (next : UInt32) (l : List SurfaceDirection) (h5 : 5 ≤ next.toNat)
    (h : next.toNat + l.length ≤ 61) (hOut : l.countP (· == .output) ≤ 1) : (bufIdsFrom next l).Nodup := by
  induction l generalizing next with
  | nil => exact List.nodup_nil
  | cons d rest ih =>
    simp only [List.length_cons] at h
    cases d with
    | output =>
      simp only [List.countP_cons, dir_output_beq, ↓reduceIte] at hOut
      exact List.nodup_cons.2 ⟨four_not_mem_bufIdsFrom next rest (by omega) h5 (by omega),
        ih next h5 (by omega) (by omega)⟩
    | input =>
      have hs := u32_succ_toNat next (by omega)
      simp only [List.countP_cons, dir_input_beq, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hOut
      refine List.nodup_cons.2 ⟨fun hmem => ?_, ih (next + 1) (by omega) (by omega) hOut⟩
      rcases bufIdsFrom_mem (next + 1) rest (by omega) next hmem with h4 | h' <;> omega

/-- The id loop of `assignBufferIds`, over any list of surfaces. -/
theorem assignLoop_ok (msg : UInt32 → String) (l : List ValidatedSurface) (next : UInt32) (acc : Array UInt32)
    (h : next.toNat + l.length ≤ 61) :
    ∃ next', forIn (m := Except String) l (next, acc) (fun s st =>
        match s.direction with
        | .output => pure (ForInStep.yield (st.1, st.2.push 4))
        | .input =>
          if st.1 > maxBufferId then
            (throw (msg st.1) : Except String PUnit) >>= fun _ => pure (ForInStep.yield (st.1 + 1, st.2.push st.1))
          else pure (ForInStep.yield (st.1 + 1, st.2.push st.1))) =
      .ok (next', acc ++ (bufIdsFrom next (l.map (·.direction))).toArray) := by
  induction l generalizing next acc with
  | nil => exact ⟨next, by simp [bufIdsFrom, pure, Except.pure]⟩
  | cons s rest ih =>
    simp only [List.length_cons] at h
    rw [List.forIn_cons]
    cases hd : s.direction with
    | output =>
      obtain ⟨n', hn'⟩ := ih next (acc.push 4) (by omega)
      refine ⟨n', ?_⟩
      simp only [pure, Except.pure] at hn'
      simp only [hd, pure, Except.pure, hwx_ok_bind, List.map_cons, bufIdsFrom]
      rw [hn']
      congr 1; congr 1
      apply Array.toList_inj.mp; simp
    | input =>
      have hle : ¬ next > maxBufferId := by
        rw [gt_iff_lt, UInt32.lt_iff_toNat_lt]; show ¬ (60 < next.toNat); omega
      obtain ⟨n', hn'⟩ := ih (next + 1) (acc.push next) (by rw [u32_succ_toNat next (by omega)]; omega)
      refine ⟨n', ?_⟩
      simp only [pure, Except.pure] at hn'
      simp only [hd, hle, ↓reduceIte, pure, Except.pure, hwx_ok_bind, List.map_cons, bufIdsFrom]
      rw [hn']
      congr 1; congr 1
      apply Array.toList_inj.mp; simp

/-- `assignBufferIds` on a program without scratch and with at most 56 surfaces. -/
theorem assignBufferIds_ok (info : HwxInfo) (hScr : info.scratchSection = none) (hn : info.surfaces.size ≤ 56) :
    assignBufferIds info = .ok { surfaceIds := sectionIds info, scratchId := none } := by
  obtain ⟨n', hn'⟩ := assignLoop_ok
    (fun x => toString "input buffer ID " ++ toString x ++ toString " exceeds " ++ toString maxBufferId)
    info.surfaces.toList 5 #[] (by show 5 + info.surfaces.toList.length ≤ 61; simp; omega)
  rw [assignBufferIds.eq_1, ← Array.forIn_toList]
  refine except_bind_ok_intro hn' ?_
  simp [hScr, sectionIds, pure, Except.pure]
  rfl

/-! ## PROCEDURE and TEXT_PROPERTIES -/

theorem put32_get_size (bs : ByteArray) (off : Nat) (v : UInt32) {n : Nat} (hs : bs.size = n) (h : off + 4 ≤ n) :
    ((putU32LE bs off v).toOption.get!).size = n := by
  obtain ⟨out, hOk, hSz, _, _⟩ := putU32LE_ok bs off v (by omega)
  rw [hOk]; exact hSz.trans hs

theorem put64_get_size (bs : ByteArray) (off : Nat) (v : UInt64) {n : Nat} (hs : bs.size = n) (h : off + 8 ≤ n) :
    ((putU64LE bs off v).toOption.get!).size = n := by
  obtain ⟨out, hOk, hSz, _, _⟩ := putU64LE_ok bs off v (by omega)
  rw [hOk]; exact hSz.trans hs

/-- The PROCEDURE section is 56 bytes long. -/
theorem procSection_size : (sBuildProcedureSection).size = 56 := by
  rw [sBuildProcedureSection_def]
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Id.run, List.size_toArray,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, Nat.reduceDiv, List.range', List.forIn_cons,
    List.forIn_nil, pure_bind]
  repeat (first | refine put32_get_size _ _ _ ?_ (by decide) | refine put64_get_size _ _ _ ?_ (by decide))
  exact ba_size_zeroBytes 56

/-- The TEXT_PROPERTIES section is always built, and is 40 bytes long. -/
theorem textProps_ok (taskCount : UInt32) (textSize : UInt64) :
    ∃ tp, sBuildTextPropertiesSection taskCount textSize = .ok tp ∧ tp.size = 40 := by
  have hz := ba_size_zeroBytes 40
  obtain ⟨b1, p1, f1, _⟩ := putU32LE_frame (zeroBytes 40) 0 1 (by omega)
  obtain ⟨b2, p2, f2, _⟩ := putU32LE_frame b1 4 0 (by rw [f1.1]; omega)
  obtain ⟨b3, p3, f3, _⟩ := putU32LE_frame b2 8 0 (by rw [f2.1, f1.1]; omega)
  obtain ⟨b4, p4, f4, _⟩ := putU32LE_frame b3 12 taskCount (by rw [f3.1, f2.1, f1.1]; omega)
  obtain ⟨b5, p5, f5, _⟩ := putU64LE_frame b4 16 0 (by rw [f4.1, f3.1, f2.1, f1.1]; omega)
  obtain ⟨b6, p6, f6, _⟩ := putU64LE_frame b5 24 0 (by rw [f5.1, f4.1, f3.1, f2.1, f1.1]; omega)
  obtain ⟨b7, p7, f7, _⟩ := putU64LE_frame b6 32 textSize (by rw [f6.1, f5.1, f4.1, f3.1, f2.1, f1.1]; omega)
  refine ⟨b7, ?_, by rw [f7.1, f6.1, f5.1, f4.1, f3.1, f2.1, f1.1]; exact hz⟩
  rw [sBuildTextPropertiesSection_def]
  simp only [p1, p2, p3, p4, p5, p6, p7, hwx_ok_bind]
  rfl

/-! ## BAR slot bindings -/

/-- A BAR slot within range resolves by reading its entry of the program descriptor. -/
theorem sResolveBarSlotBase_eq (info : HwxInfo) (slot : UInt8) (h : slot.toNat ≤ 63) :
    sResolveBarSlotBase info slot = readU64LE info.programDescBytes (16 * (slot.toNat + 1)) := by
  rw [sResolveBarSlotBase_def]
  simp only [show ¬ slot.toNat > 63 by omega, ↓reduceIte]

/-- The surface-matching loop for a base address that exactly one surface `i0` has: it returns
    that surface's tag. -/
theorem matchLoop_ok (n : Nat) (addr : Nat → UInt64) (tag : Nat → UInt32) (vm : UInt64) (msg : String) (i0 : Nat)
    (hi0 : i0 < n) (h0 : addr i0 = vm) (hUniq : ∀ i, i < n → addr i = vm → i = i0) :
    forIn (m := Except String) (List.range' 0 n) (none : Option UInt32) (fun i m =>
      if (addr i == vm) = true then
        if m.isSome = true then
          (throw msg : Except String PUnit) >>= fun _ => pure (ForInStep.yield (some (tag i)))
        else pure (ForInStep.yield (some (tag i)))
      else pure (ForInStep.yield m)) = .ok (some (tag i0)) := by
  obtain ⟨r, hr, hI⟩ := except_forIn_range_ok
    (fun i (m : Option UInt32) =>
      if (addr i == vm) = true then
        if m.isSome = true then
          (throw msg : Except String PUnit) >>= fun _ => pure (ForInStep.yield (some (tag i)))
        else pure (ForInStep.yield (some (tag i)))
      else pure (ForInStep.yield m))
    (fun i m => m = if i0 < i then some (tag i0) else none) n none (by simp)
    (fun a m hlt hm => by
      by_cases ha : addr a = vm
      · obtain rfl := hUniq a hlt ha
        exact ⟨some (tag a), by simp [ha, hm, pure, Except.pure], by simp⟩
      · have hne : a ≠ i0 := fun e => ha (e ▸ h0)
        refine ⟨m, by simp [ha, pure, Except.pure], ?_⟩
        rw [hm]
        by_cases h1 : i0 < a
        · simp [h1, show i0 < a + 1 by omega]
        · simp [h1, show ¬ i0 < a + 1 by omega])
  rw [hr, hI]
  simp [hi0]

/-- Binding `p` is the binding of BAR slot `s`: its slot number and the id of the surface the
    slot's base address `vmOf s` belongs to. -/
def BindRel (info : HwxInfo) (vmOf : UInt8 → UInt64) (s : UInt8) (p : UInt32 × UInt32) : Prop :=
  p.1 = s.toUInt32 ∧ vmOf s ≠ 0 ∧
    ∃ i, i < info.surfaces.size ∧ info.surfaces[i]!.sect.addr = vmOf s ∧ p.2 = (sectionIds info)[i]!

/-- Conditions on a validated container under which its load sections can be built and pass
    their validator. `vmOf slot` is the base address the program descriptor gives BAR slot `slot`. -/
structure SectionsReady (info : HwxInfo) (vmOf : UInt8 → UInt64) : Prop where
  noScratch : info.scratchSection = none
  noKernel : info.kernelSection = none
  count : info.surfaces.size ≤ 4
  oneOutput : (info.surfaces.toList.map (·.direction)).countP (· == .output) ≤ 1
  addrInj : ∀ i j, i < info.surfaces.size → j < info.surfaces.size →
    info.surfaces[i]!.sect.addr = info.surfaces[j]!.sect.addr → i = j
  spanLe : ∀ i, i < info.surfaces.size → info.surfaces[i]!.span ≤ info.surfaces[i]!.vmSize
  slotsNodup : info.taskStream.barSlots.toList.Nodup
  slotCount : info.taskStream.barSlots.size ≤ 64
  slotOk : ∀ s ∈ info.taskStream.barSlots.toList, s.toNat ≤ 63 ∧
    readU64LE info.programDescBytes (16 * (s.toNat + 1)) = .ok (vmOf s) ∧
    (vmOf s = 0 ∨ ∃ i, i < info.surfaces.size ∧ info.surfaces[i]!.sect.addr = vmOf s)
  someBound : ∃ s ∈ info.taskStream.barSlots.toList, vmOf s ≠ 0

/-- What `validateSectionsWithInfo` reads from the sections `buildSectionsFromInfo` builds. -/
structure BuiltSections (info : HwxInfo) (vmOf : UInt8 → UInt64) (secs : LoadSections) : Prop where
  genSize : secs.generic.size = 520 + info.surfaces.size * 48
  genMagic : readU32LE secs.generic 0 = .ok 1
  genVer : readU32LE secs.generic 4 = .ok 16
  genZero : ∀ i, 8 ≤ i → i < 516 → secs.generic.get! i = 0
  genCount : readU32LE secs.generic 516 = .ok info.surfaces.size.toUInt32
  genEntry : ∀ i, i < info.surfaces.size → GenEntry secs.generic (520 + i * 48) (sectionIds info)[i]!
    info.surfaces[i]!.direction.toUInt32 info.surfaces[i]!.vmSize
  op : ∃ S B : Array (UInt32 × UInt32), OpSpec secs.operation S ∧ S.toList.Perm B.toList ∧ 1 ≤ B.size ∧
    B.size ≤ 64 ∧
    B.toList.map (·.1) = (info.taskStream.barSlots.toList.filter (fun s => vmOf s != 0)).map (·.toUInt32) ∧
    ∀ p ∈ B.toList, ∃ s ∈ info.taskStream.barSlots.toList, BindRel info vmOf s p
  proc : secs.procedure = sBuildProcedureSection
  tprop : sBuildTextPropertiesSection info.taskStream.taskCount.toUInt32 info.textSection.size =
    .ok secs.textProperties
  tpropSize : secs.textProperties.size = 40

theorem except_throw_bind {α β : Type} (e : String) (f : α → Except String β) :
    ((throw e : Except String α) >>= f) = throw e := rfl

/-- **`buildSectionsFromInfo` succeeds** on a ready container, and its result has the contents
    `BuiltSections` describes. -/
theorem buildSections_ok (info : HwxInfo) (vmOf : UInt8 → UInt64) (h : SectionsReady info vmOf) :
    ∃ secs, buildSectionsFromInfo info = .ok secs ∧ BuiltSections info vmOf secs := by
  have hz := ba_size_zeroBytes (520 + info.surfaces.size * 48)
  obtain ⟨g1, p1, f1, r1⟩ := putU32LE_frame (zeroBytes (520 + info.surfaces.size * 48)) 0 1 (by omega)
  obtain ⟨g2, p2, f2, r2⟩ := putU32LE_frame g1 4 16 (by rw [f1.1]; omega)
  obtain ⟨g3, p3, f3, r3⟩ := putU32LE_frame g2 516 info.surfaces.size.toUInt32 (by rw [f2.1, f1.1]; omega)
  have s1 := f1.1; have s2 := f2.1; have s3 := f3.1
  obtain ⟨gF, hLoop, fL, hE⟩ := genLoop_ok info.surfaces.size (fun i => (sectionIds info)[i]!)
    (fun i => info.surfaces[i]!.direction.toUInt32) (fun i => info.surfaces[i]!.vmSize) g3 (by omega)
    (fun i hi => by rw [f3.2 i (by omega), f2.2 i (by omega), f1.2 i (by omega), ba_get!_zeroBytes])
  obtain ⟨tp, hTp, hTpSz⟩ := textProps_ok info.taskStream.taskCount.toUInt32 info.textSection.size
  rw [buildSectionsFromInfo.eq_1, assignBufferIds_ok info h.noScratch (by have := h.count; omega)]
  simp only [↓except_throw_bind, hwx_ok_bind, h.noScratch, h.noKernel, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
    Nat.add_zero, p1, p2, p3, Bool.false_and]
  refine ex_bind_ok (a := gF) (by rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]; exact hLoop) ?_
  rw [← Array.forIn_toList]
  refine ex_forIn_ok (fun rest st => st.2 = false ∧ ∃ done, done ++ rest = info.taskStream.barSlots.toList ∧
    st.1.toList.map (·.1) = (done.filter (fun s => vmOf s != 0)).map (·.toUInt32) ∧
    ∀ q ∈ st.1.toList, ∃ s ∈ info.taskStream.barSlots.toList, BindRel info vmOf s q)
    ⟨rfl, [], rfl, rfl, fun q hq => by cases hq⟩ ?_ ?_
  · rintro s rest ⟨B, b⟩ ⟨hb, done, hdone, hmap, hall⟩
    obtain rfl : b = false := hb
    have hs : s ∈ info.taskStream.barSlots.toList := by rw [← hdone]; simp
    obtain ⟨h63, hRd, hOr⟩ := h.slotOk s hs
    have hBase := (sResolveBarSlotBase_eq info s h63).trans hRd
    by_cases hv : vmOf s = 0
    · refine ⟨(B, false), ?_, rfl, done ++ [s], by simp [← hdone], ?_, hall⟩
      · simp [hBase, hv, pure, Except.pure, bind, Except.bind]
      · simp [List.filter_append, hv, hmap]
    · obtain ⟨i0, hi0, ha⟩ := hOr.resolve_left hv
      refine ⟨(B.push (s.toUInt32, (sectionIds info)[i0]!), false), ?_, rfl, done ++ [s], by simp [← hdone], ?_, ?_⟩
      · simp only [hBase, hwx_ok_bind, bne_iff_ne, ne_eq, hv, not_false_eq_true, ↓reduceIte]
        refine except_bind_ok_intro (a := some (sectionIds info)[i0]!) ?_ rfl
        rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
        exact matchLoop_ok info.surfaces.size (fun i => info.surfaces[i]!.sect.addr)
          (fun i => (sectionIds info)[i]!) (vmOf s) _ i0 hi0 ha
          (fun i hi he => h.addrInj i i0 hi hi0 (he.trans ha.symm))
      · simp [List.filter_append, hv, hmap]
      · intro q hq
        have hq' : q ∈ B ∨ q = (s.toUInt32, (sectionIds info)[i0]!) := by simpa using hq
        rcases hq' with hq' | rfl
        · exact hall q (Array.mem_def.1 hq')
        · exact ⟨s, hs, rfl, hv, i0, hi0, ha, rfl⟩
  · rintro ⟨B, b⟩ ⟨_, done, hdone, hmap, hall⟩
    rw [List.append_nil] at hdone
    subst hdone
    have hLen : B.size = (info.taskStream.barSlots.toList.filter (fun s => vmOf s != 0)).length := by
      simpa using congrArg List.length hmap
    obtain ⟨s0, hs0, hv0⟩ := h.someBound
    have hPos : 1 ≤ B.size := by
      rw [hLen]
      exact List.length_pos_of_mem (List.mem_filter.2 ⟨hs0, by simpa using hv0⟩)
    have hLe : B.size ≤ 64 := by
      have := List.length_filter_le (fun s => vmOf s != 0) info.taskStream.barSlots.toList
      have := h.slotCount
      simp only [Array.length_toList] at *
      omega
    have hPerm := QSort.qsort_perm B (fun a b => decide (a.fst < b.fst))
    have hSz : (B.qsort fun a b => decide (a.fst < b.fst)).size = B.size := by simpa using hPerm.length_eq
    obtain ⟨o1, o2, op, q1, q2, hOp, hSpec⟩ := opBuild_ok (B.qsort fun a b => decide (a.fst < b.fst)) (by omega)
    have hNe : B.isEmpty = false := by
      rw [Bool.eq_false_iff]; intro hE; have := Array.isEmpty_iff_size_eq_zero.mp hE; omega
    simp only [hNe, Bool.false_eq_true, ↓reduceIte, show ¬ B.size > 64 by omega, q1, q2, hwx_ok_bind]
    refine ex_bind_ok (a := op) (by rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]; exact hOp) ?_
    simp only [hTp, hwx_ok_bind]
    exact ⟨_, rfl,
      { genSize := by rw [fL.1]; omega
        genMagic := by
          rw [fL.read32 _ (by omega) (by omega), f3.read32 _ (by omega) (by omega),
            f2.read32 _ (by omega) (by omega)]
          exact r1
        genVer := by rw [fL.read32 _ (by omega) (by omega), f3.read32 _ (by omega) (by omega)]; exact r2
        genZero := fun i h1 h2 => by
          rw [fL.2 i (by omega), f3.2 i (by omega), f2.2 i (by omega), f1.2 i (by omega), ba_get!_zeroBytes]
        genCount := by rw [fL.read32 _ (by omega) (by omega)]; exact r3
        genEntry := hE
        op := ⟨_, B, hSpec, hPerm, hPos, hLe, hmap, hall⟩
        proc := rfl
        tprop := hTp
        tpropSize := hTpSz }⟩
end Vane.Proofs.Core
