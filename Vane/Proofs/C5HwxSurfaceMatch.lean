import Vane.Proofs.C5HwxFinalState

/-!
# Sub-Milestone C5b — The §5 surface-matching loops of `validateHwx` (generic-copy form)
-/

namespace Vane.Proofs.C5HwxRoundTrip

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx

section Steps5
variable {BR TD SS : Type} (iBR : Inhabited BR) (iSS : Inhabited SS)
  (brAddr : BR → UInt64) (brShort : BR → String)
  (tdDir : TD → SurfaceDirection) (tdN tdC tdH tdW : TD → UInt32) (tdBS tdPS tdRS : TD → UInt64)
  (tdSym tdShort : TD → String)
  (ssProt : SS → UInt32) (ssVm : SS → UInt64) (ssSect : SS → SectionInfo)
  (m9 : (motive : Option TD → Type) → (x : Option TD) → ((t : TD) → motive (some t)) → (Unit → motive none) → motive x)

theorem protBody_step (s : SS) (a b : Nat) :
    protBodyG ssProt s (a, b) = .ok (.yield
      (if ssProt s == 1 then a + 1 else a, if ssProt s == 1 then b else if ssProt s == 2 then b + 1 else b)) := by
  unfold protBodyG
  by_cases h1 : ssProt s == 1 <;> by_cases h2 : ssProt s == 2 <;> simp [h1, h2, pure, Except.pure]

theorem bufBody_step (bufRefs : Array BR) (surfaceSegs : Array SS) (i : Nat) (seen : Array String)
    (b : BR) (ss : SS) (hbr : bufRefs[i]! = b) (hss : surfaceSegs[i]! = ss) (hA : brAddr b = (ssSect ss).addr)
    (hC : brShort b ∉ seen) :
    bufBodyG iBR iSS brAddr brShort ssSect bufRefs surfaceSegs i seen = .ok (.yield (seen.push (brShort b))) := by
  simp [bufBodyG, hbr, hss, hA, hC, pure, Except.pure]

theorem tdBody_step (td : TD) (shorts syms : Array String)
    (hC1 : tdShort td ∉ shorts) (hC2 : tdSym td ∉ syms) :
    tdBodyG tdSym tdShort td (shorts, syms) = .ok (.yield (shorts.push (tdShort td), syms.push (tdSym td))) := by
  simp [tdBodyG, hC1, hC2, pure, Except.pure]

theorem valBody_step (bufRefs : Array BR) (surfaceSegs : Array SS) (tensorDescs : Array TD) (i : Nat)
    (acc : Array ValidatedSurface) (b : BR) (ss : SS) (td : TD) (mr mp mb sp : UInt64)
    (hbr : bufRefs[i]! = b) (hss : surfaceSegs[i]! = ss)
    (hfind : tensorDescs.find? (fun t => tdShort t == brShort b) = some td)
    (hm9 : ∀ (motive : Option TD → Type) (t : TD) a c, m9 motive (some t) a c = a t)
    (hdir : (tdDir td).toUInt32 = ssProt ss)
    (hn : tdN td ≠ 0) (hc : tdC td ≠ 0) (hh : tdH td ≠ 0) (hw : tdW td ≠ 0)
    (hmr : ∀ lbl, mulU64 (tdW td).toUInt64 2 lbl = .ok mr) (hmr' : mr ≤ tdRS td)
    (hmp : ∀ lbl, mulU64 (tdH td).toUInt64 (tdRS td) lbl = .ok mp) (hmp' : mp ≤ tdPS td)
    (hmb : ∀ lbl, mulU64 (tdC td).toUInt64 (tdPS td) lbl = .ok mb) (hmb' : mb ≤ tdBS td)
    (hsp : ∀ lbl, mulU64 (tdN td).toUInt64 (tdBS td) lbl = .ok sp)
    (hsp1 : sp ≠ 0) (hsp2 : sp ≤ (ssSect ss).size) (hsp3 : (ssSect ss).size ≤ ssVm ss) :
    valBodyG iBR iSS brShort tdDir tdN tdC tdH tdW tdBS tdPS tdRS tdSym tdShort ssProt ssVm ssSect m9
      bufRefs surfaceSegs tensorDescs i acc = .ok (.yield (acc.push
        { shortName := brShort b, symbolName := tdSym td, direction := tdDir td, n := tdN td, channels := tdC td,
          height := tdH td, width := tdW td, rowStride := tdRS td, planeStride := tdPS td, batchStride := tdBS td,
          span := sp, sect := ssSect ss, vmSize := ssVm ss })) := by
  have hmr2 : ¬ (tdRS td < mr) := fun h => absurd hmr' (UInt64.not_le.mpr h)
  have hmp2 : ¬ (tdPS td < mp) := fun h => absurd hmp' (UInt64.not_le.mpr h)
  have hmb2 : ¬ (tdBS td < mb) := fun h => absurd hmb' (UInt64.not_le.mpr h)
  have hsp2' : ¬ ((ssSect ss).size < sp) := fun h => absurd hsp2 (UInt64.not_le.mpr h)
  have hsp3' : ¬ (ssVm ss < (ssSect ss).size) := fun h => absurd hsp3 (UInt64.not_le.mpr h)
  simp [valBodyG, hbr, hss, hfind, hm9, hdir, hn, hc, hh, hw, hmr, hmp, hmb, hsp, hmr2, hmp2, hmb2, hsp1, hsp2',
    hsp3', pure, Except.pure, bind, Except.bind]

end Steps5

theorem pushN_toList {α : Type} (g : Nat → α) (k : Nat) : (pushN #[] g k).toList = (List.range k).map g := by
  induction k with
  | zero => rfl
  | succ k ih => simp [pushN, ih, List.range_succ]

theorem array_toList_eq_map {α : Type} [Inhabited α] (arr : Array α) :
    arr.toList = (List.range arr.size).map (fun i => arr[i]!) := by
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    rw [getElem!_pos arr n (by simpa using h1)]

/-- Iterate `h 0, h 1, …`. -/
def iterH {σ : Type} (h : Nat → σ → σ) : Nat → σ → σ
  | 0, a => a
  | j + 1, a => h j (iterH h j a)

theorem forIn_list_traj {α σ : Type} (l : List α) (f : α → σ → Except String (ForInStep σ)) (traj : Nat → σ)
    (h : ∀ i (hi : i < l.length), f l[i] (traj i) = .ok (.yield (traj (i + 1)))) :
    forIn (m := Except String) l (traj 0) f = .ok (traj l.length) := by
  induction l generalizing traj with
  | nil => rfl
  | cons a t ih =>
    simp only [List.forIn_cons]
    rw [show f a (traj 0) = .ok (.yield (traj 1)) from h 0 (by simp)]
    simp only [bind, Except.bind]
    exact ih (fun i => traj (i + 1)) (fun i hi => h (i + 1) (by simp; omega))

theorem forIn_pushN {α σ : Type} (g : Nat → α) (k : Nat) (f : α → σ → Except String (ForInStep σ))
    (h : Nat → σ → σ) (init : σ)
    (hf : ∀ j, j < k → f (g j) (iterH h j init) = .ok (.yield (h j (iterH h j init)))) :
    forIn (m := Except String) (pushN #[] g k) init f = .ok (iterH h k init) := by
  rw [← Array.forIn_toList, pushN_toList]
  have := forIn_list_traj ((List.range k).map g) f (fun i => iterH h i init)
    (fun i hi => by simp only [List.getElem_map, List.getElem_range]; exact hf i (by simpa using hi))
  simp only [List.length_map, List.length_range] at this
  exact this

theorem forIn_range_iter {σ : Type} (k : Nat) (f : Nat → σ → Except String (ForInStep σ))
    (h : Nat → σ → σ) (init : σ)
    (hf : ∀ j, j < k → f j (iterH h j init) = .ok (.yield (h j (iterH h j init)))) :
    forIn (m := Except String) [:k] init f = .ok (iterH h k init) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
  have := forIn_list_traj (List.range' 0 k) f (fun i => iterH h i init)
    (fun i hi => by
      simp only [List.getElem_range', Nat.zero_add, Nat.one_mul]; exact hf i (by simpa using hi))
  simp only [List.length_range'] at this
  exact this

theorem iterH_push {α : Type} (g : Nat → α) (k : Nat) :
    iterH (fun j (acc : Array α) => acc.push (g j)) k #[] = pushN #[] g k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterH, pushN, ih]

theorem pushN_mem {α : Type} (g : Nat → α) (k : Nat) (x : α) :
    x ∈ pushN #[] g k ↔ ∃ i, i < k ∧ g i = x := by
  rw [← Array.mem_toList_iff, pushN_toList]
  simp


section Loops5
variable {BR TD SS : Type} (iBR : Inhabited BR) (iSS : Inhabited SS)
  (mkBR : UInt64 → String → BR) (brAddr : BR → UInt64) (brShort : BR → String)
  (mkTD : Nat → Nat → SurfaceDirection → UInt32 → UInt32 → UInt32 → UInt32 → UInt64 → UInt64 → UInt64 →
    String → String → TD)
  (tdDir : TD → SurfaceDirection) (tdN tdC tdH tdW : TD → UInt32) (tdBS tdPS tdRS : TD → UInt64)
  (tdSym tdShort : TD → String)
  (mkSS : UInt32 → UInt64 → SectionInfo → SS) (ssProt : SS → UInt32) (ssVm : SS → UInt64) (ssSect : SS → SectionInfo)
  (m9 : (motive : Option TD → Type) → (x : Option TD) → ((t : TD) → motive (some t)) → (Unit → motive none) → motive x)
  (prog : HwxProgram) (bs : ByteArray) (L : HwxLayout prog bs)

def ssArr (n0 : Nat) : Array SS :=
  pushN #[] (fun i => mkSS prog.surfaces[i]!.direction.toUInt32 L.allocSizes[i]! (surfSecOf prog bs L (n0 + i) i))
    prog.surfaces.size

def brArr : Array BR := pushN #[] (fun i => mkBR L.surfVmAddrs[i]! prog.surfaces[i]!.shortName) prog.surfaces.size

def tdArr : Array TD := pushN #[] (tdElem mkTD prog bs L) prog.surfaces.size

def protH (j : Nat) (p : Nat × Nat) : Nat × Nat :=
  if prog.surfaces[j]!.direction = .input then (p.1 + 1, p.2) else (p.1, p.2 + 1)

theorem iterH_protH (j : Nat) :
    iterH (protH prog) j (0, 0) =
      ((List.range j).countP (fun i => prog.surfaces[i]!.direction == .input),
       (List.range j).countP (fun i => prog.surfaces[i]!.direction == .output)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [iterH, ih, protH, List.range_succ, List.countP_append]
    cases h : prog.surfaces[j]!.direction <;> simp [h] <;> decide

theorem protLoop_ok (n0 : Nat) (hSS : ∀ p v s, ssProt (mkSS p v s) = p) :
    ∃ ic oc, forIn (m := Except String) (ssArr mkSS prog bs L n0) (0, 0) (protBodyG ssProt) = .ok (ic, oc) ∧
      1 ≤ ic ∧ oc = 1 := by
  have hIO := L.hInOutCnt
  rw [array_toList_eq_map prog.surfaces, List.countP_map, List.countP_map] at hIO
  refine ⟨_, _, forIn_pushN _ _ _ (protH prog) _ (fun j _ => ?_), ?_⟩
  · generalize iterH (protH prog) j (0, 0) = acc
    obtain ⟨a, b⟩ := acc
    rw [protBody_step, hSS]
    simp only [protH]
    cases prog.surfaces[j]!.direction <;> simp [SurfaceDirection.toUInt32]
  · rw [iterH_protH]
    exact ⟨by simpa [Function.comp_def] using hIO.1, by simpa [Function.comp_def] using hIO.2⟩

theorem pushN_get0 {α : Type} [Inhabited α] (g : Nat → α) (k i : Nat) (hi : i < k) : (pushN #[] g k)[i]! = g i := by
  have := pushN_get_new #[] g k i hi
  simpa using this

theorem pushN_getElem0 {α : Type} [Inhabited α] (g : Nat → α) (k i : Nat) (hi : i < (pushN #[] g k).size) :
    (pushN #[] g k)[i] = g i := by
  have hk : i < k := by rw [pushN_size] at hi; simpa using hi
  rw [← getElem!_pos (pushN #[] g k) i hi]
  exact pushN_get0 g k i hk

theorem pushN_find {α : Type} [Inhabited α] (g : Nat → α) (k j : Nat) (hj : j < k) (p : α → Bool)
    (hp : p (g j) = true) (hno : ∀ i, i < j → p (g i) = false) :
    (pushN #[] g k).find? p = some (g j) := by
  have hsz : j < (pushN #[] g k).size := by rw [pushN_size]; simpa using hj
  rw [Array.find?_eq_some_iff_getElem]
  refine ⟨hp, j, hsz, pushN_getElem0 g k j hsz, fun i hi => ?_⟩
  rw [pushN_getElem0 g k i (by omega), hno i hi]; rfl

theorem bufLoop_ok (n0 : Nat)
    (hBR : ∀ a s, brAddr (mkBR a s) = a ∧ brShort (mkBR a s) = s)
    (hSS : ∀ p v s, ssProt (mkSS p v s) = p ∧ ssVm (mkSS p v s) = v ∧ ssSect (mkSS p v s) = s) :
    forIn (m := Except String) [:prog.surfaces.size] (#[] : Array String)
      (bufBodyG iBR iSS brAddr brShort ssSect (brArr mkBR prog bs L) (ssArr mkSS prog bs L n0)) =
      .ok (pushN #[] (fun i => prog.surfaces[i]!.shortName) prog.surfaces.size) := by
  rw [← iterH_push]
  refine forIn_range_iter _ _ _ _ (fun j hj => ?_)
  rw [iterH_push]
  unfold brArr ssArr
  have hA : brAddr (mkBR L.surfVmAddrs[j]! prog.surfaces[j]!.shortName) =
      (ssSect (mkSS prog.surfaces[j]!.direction.toUInt32 L.allocSizes[j]! (surfSecOf prog bs L (n0 + j) j))).addr := by
    rw [(hBR _ _).1, (hSS _ _ _).2.2]; rfl
  have hC : brShort (mkBR L.surfVmAddrs[j]! prog.surfaces[j]!.shortName) ∉
      pushN #[] (fun i => prog.surfaces[i]!.shortName) j := by
    rw [(hBR _ _).2, pushN_mem]
    rintro ⟨i, hi, heq⟩
    exact L.hSurfShortNodup i j hi hj heq
  rw [bufBody_step iBR iSS brAddr brShort ssSect _ _ j _ _ _
    (pushN_get0 (fun i => mkBR L.surfVmAddrs[i]! prog.surfaces[i]!.shortName) _ _ hj)
    (pushN_get0 (fun i => mkSS prog.surfaces[i]!.direction.toUInt32 L.allocSizes[i]!
      (surfSecOf prog bs L (n0 + i) i)) _ _ hj) hA hC, (hBR _ _).2]

theorem tdLoop_ok
    (hTD : ∀ o c d n ch h w bS pS rS sy sh,
      tdSym (mkTD o c d n ch h w bS pS rS sy sh) = sy ∧ tdShort (mkTD o c d n ch h w bS pS rS sy sh) = sh) :
    ∃ Y, forIn (m := Except String) (tdArr mkTD prog bs L) ((#[] : Array String), (#[] : Array String))
      (tdBodyG tdSym tdShort) = .ok Y := by
  refine ⟨_, forIn_pushN _ _ _ (fun j (p : Array String × Array String) =>
    (p.1.push prog.surfaces[j]!.shortName, p.2.push prog.surfaces[j]!.symbolName)) _ (fun j hj => ?_)⟩
  have hIt : ∀ j, iterH (fun j (p : Array String × Array String) =>
      (p.1.push prog.surfaces[j]!.shortName, p.2.push prog.surfaces[j]!.symbolName)) j (#[], #[]) =
      (pushN #[] (fun i => prog.surfaces[i]!.shortName) j, pushN #[] (fun i => prog.surfaces[i]!.symbolName) j) := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => simp [iterH, ih, pushN]
  rw [hIt]
  have h1 := hTD (L.tensorDescOffs[j]!) (L.tensorDescCmds[j]!.size) prog.surfaces[j]!.direction prog.surfaces[j]!.n
    prog.surfaces[j]!.channels prog.surfaces[j]!.height prog.surfaces[j]!.width prog.surfaces[j]!.batchStride
    prog.surfaces[j]!.planeStride prog.surfaces[j]!.rowStride prog.surfaces[j]!.symbolName prog.surfaces[j]!.shortName
  have := tdBody_step tdSym tdShort (tdElem mkTD prog bs L j)
    (pushN #[] (fun i => prog.surfaces[i]!.shortName) j) (pushN #[] (fun i => prog.surfaces[i]!.symbolName) j)
    (by simp only [tdElem, h1.2]; rw [pushN_mem]; rintro ⟨i, hi, heq⟩; exact L.hSurfShortNodup i j hi hj heq)
    (by simp only [tdElem, h1.1]; rw [pushN_mem]; rintro ⟨i, hi, heq⟩; exact L.hSurfSymNodup i j hi hj heq)
  rw [this]
  simp only [tdElem, h1.1, h1.2]

/-- The `ValidatedSurface` produced by the §5 matching loop for surface `i`. -/
def vsElem (n0 i : Nat) : ValidatedSurface :=
  let sp := prog.surfaces[i]!
  { shortName := sp.shortName, symbolName := sp.symbolName, direction := sp.direction, n := sp.n,
    channels := sp.channels, height := sp.height, width := sp.width, rowStride := sp.rowStride,
    planeStride := sp.planeStride, batchStride := sp.batchStride, span := L.spans[i]!,
    sect := surfSecOf prog bs L (n0 + i) i, vmSize := L.allocSizes[i]! }

theorem valLoop_ok (n0 : Nat)
    (hBR : ∀ a s, brAddr (mkBR a s) = a ∧ brShort (mkBR a s) = s)
    (hSS : ∀ p v s, ssProt (mkSS p v s) = p ∧ ssVm (mkSS p v s) = v ∧ ssSect (mkSS p v s) = s)
    (hTD : ∀ o c d n ch h w bS pS rS sy sh,
      let t := mkTD o c d n ch h w bS pS rS sy sh
      tdDir t = d ∧ tdN t = n ∧ tdC t = ch ∧ tdH t = h ∧ tdW t = w ∧ tdBS t = bS ∧ tdPS t = pS ∧
      tdRS t = rS ∧ tdSym t = sy ∧ tdShort t = sh)
    (hm9 : ∀ (motive : Option TD → Type) (t : TD) a c, m9 motive (some t) a c = a t) :
    forIn (m := Except String) [:prog.surfaces.size] (#[] : Array ValidatedSurface)
      (valBodyG iBR iSS brShort tdDir tdN tdC tdH tdW tdBS tdPS tdRS tdSym tdShort ssProt ssVm ssSect m9
        (brArr mkBR prog bs L) (ssArr mkSS prog bs L n0) (tdArr mkTD prog bs L)) =
      .ok (pushN #[] (vsElem prog bs L n0) prog.surfaces.size) := by
  rw [← iterH_push]
  refine forIn_range_iter _ _ _ _ (fun j hj => ?_)
  rw [iterH_push]
  have hT := hTD L.tensorDescOffs[j]! L.tensorDescCmds[j]!.size prog.surfaces[j]!.direction prog.surfaces[j]!.n
    prog.surfaces[j]!.channels prog.surfaces[j]!.height prog.surfaces[j]!.width prog.surfaces[j]!.batchStride
    prog.surfaces[j]!.planeStride prog.surfaces[j]!.rowStride prog.surfaces[j]!.symbolName prog.surfaces[j]!.shortName
  dsimp only at hT
  obtain ⟨hDir, hN, hC, hH, hW, hBS, hPS, hRS, hSy, hSh⟩ := hT
  obtain ⟨hn0, hc0, hh0, hw0, hmrE, hmpE, hmbE, hspE, hsp1, hsp2, hsp3, _⟩ := L.hSurfValid j hj
  obtain ⟨mr, hmr, hmr'⟩ := hmrE ""
  obtain ⟨mp, hmp, hmp'⟩ := hmpE ""
  obtain ⟨mb, hmb, hmb'⟩ := hmbE ""
  have hfind : (tdArr mkTD prog bs L).find?
      (fun t => tdShort t == brShort (mkBR L.surfVmAddrs[j]! prog.surfaces[j]!.shortName)) =
      some (tdElem mkTD prog bs L j) := by
    unfold tdArr
    haveI : Inhabited TD := ⟨tdElem mkTD prog bs L 0⟩
    refine pushN_find _ _ j hj _ ?_ (fun i hi => ?_)
    · simp only [tdElem, hSh, (hBR _ _).2, beq_self_eq_true]
    · have hTi := hTD L.tensorDescOffs[i]! L.tensorDescCmds[i]!.size prog.surfaces[i]!.direction
        prog.surfaces[i]!.n prog.surfaces[i]!.channels prog.surfaces[i]!.height prog.surfaces[i]!.width
        prog.surfaces[i]!.batchStride prog.surfaces[i]!.planeStride prog.surfaces[i]!.rowStride
        prog.surfaces[i]!.symbolName prog.surfaces[i]!.shortName
      dsimp only at hTi
      simp only [tdElem, hTi.2.2.2.2.2.2.2.2.2, (hBR _ _).2, beq_eq_false_iff_ne]
      exact L.hSurfShortNodup i j hi hj
  unfold brArr ssArr
  have hst := valBody_step iBR iSS brShort tdDir tdN tdC tdH tdW tdBS tdPS tdRS tdSym tdShort ssProt ssVm ssSect m9
    _ _ (tdArr mkTD prog bs L) j (pushN #[] (vsElem prog bs L n0) j) _ _ (tdElem mkTD prog bs L j) mr mp mb L.spans[j]!
    (pushN_get0 (fun i => mkBR L.surfVmAddrs[i]! prog.surfaces[i]!.shortName) _ _ hj)
    (pushN_get0 (fun i => mkSS prog.surfaces[i]!.direction.toUInt32 L.allocSizes[i]!
      (surfSecOf prog bs L (n0 + i) i)) _ _ hj)
    hfind hm9
    (by simp only [tdElem, hDir, (hSS _ _ _).1])
    (by simp only [tdElem, hN]; exact hn0) (by simp only [tdElem, hC]; exact hc0)
    (by simp only [tdElem, hH]; exact hh0) (by simp only [tdElem, hW]; exact hw0)
    (fun lbl => by simp only [tdElem, hW]; exact mulU64_label_indep hmr)
    (by simp only [tdElem, hRS]; exact hmr')
    (fun lbl => by simp only [tdElem, hH, hRS]; exact mulU64_label_indep hmp)
    (by simp only [tdElem, hPS]; exact hmp')
    (fun lbl => by simp only [tdElem, hC, hPS]; exact mulU64_label_indep hmb)
    (by simp only [tdElem, hBS]; exact hmb')
    (fun lbl => by simp only [tdElem, hN, hBS]; exact hspE lbl)
    hsp1 (by rw [(hSS _ _ _).2.2]; exact hsp2) (by rw [(hSS _ _ _).2.2, (hSS _ _ _).2.1]; exact hsp3)
  rw [hst]
  simp only [vsElem, tdElem, hDir, hN, hC, hH, hW, hBS, hPS, hRS, hSy, (hBR _ _).2, (hSS _ _ _).2.1,
    (hSS _ _ _).2.2]

end Loops5

end Vane.Proofs.C5HwxRoundTrip
