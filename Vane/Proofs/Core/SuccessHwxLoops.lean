import Vane.Proofs.Core.SuccessHwxCmds

/-!
# Success of the loops of `emitHwx`

`Vane.Hwx.emitHwx` has five loops over its surfaces. The container round trip
(`Vane/Proofs/Hwx/LayoutLoops.lean`) describes what each loop returned when it succeeded; here
each loop is shown to succeed, with the part of its result that later steps of `emitHwx` depend on:

* `surfVal_loop_ok`: the validation loop accepts surfaces satisfying `SurfaceOk` with pairwise
  distinct names, and returns the plans `specPlan`;
* `surfVm_loop_ok`: the VM assignment loop succeeds when the addresses do not overflow, and
  returns the sum of the alloc sizes;
* `cmdBuild_loop_ok`: the buffer-reference and tensor-descriptor commands are built;
* `symtab_loop_ok`: the symbol and string tables, with their sizes;
* `fvmlib_loop_ok`: the `__FVMLIB` segment and section headers.

All of them go through `forInRangeYields_ind` with a loop invariant.
-/

namespace Vane.Proofs.Core

open Vane.Binary
open Vane.TaskStream
open Vane.Hwx
open Vane.Proofs.HwxRoundTrip

/-! ## Generic loop facts -/

/-- A `for i in [:n]` loop, from its `List.range'` form. -/
theorem forIn_range_of_range' {σ : Type} (n : Nat) (init res : σ)
    (f : Nat → σ → Except String (ForInStep σ))
    (h : forIn (m := Except String) (List.range' 0 n) init f = .ok res) :
    forIn (m := Except String) [:n] init f = .ok res := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero]
  exact h

/-- A range loop whose every step continues and preserves `inv` succeeds, and `inv` holds at the
    end. -/
theorem forIn_range_inv {σ : Type} (n : Nat) (init : σ) (f : Nat → σ → Except String (ForInStep σ))
    (inv : Nat → σ → Prop) (h0 : inv 0 init)
    (hStep : ∀ k s, k < n → inv k s → ∃ s', f k s = .ok (.yield s') ∧ inv (k + 1) s') :
    ∃ res, forIn (m := Except String) [:n] init f = .ok res ∧ inv n res := by
  obtain ⟨sF, hY, hInv⟩ := forInRangeYields_ind (f := f) 0 n inv h0
    (fun k s hk hi => by simpa using hStep k s hk hi)
  exact ⟨sF, forIn_range_of_range' n init sF f (forInRangeYields_to_forIn hY), hInv⟩

theorem mulU64_ok_of_le (a b : UInt64) (lbl : String) (h : a.toNat * b.toNat ≤ maxU64Nat) :
    mulU64 a b lbl = .ok (a.toNat * b.toNat).toUInt64 := by
  unfold mulU64
  simp only [show ¬ (a.toNat * b.toNat > maxU64Nat) by omega, ↓reduceIte]
  rfl

theorem alignUpU64_ok_of_le (n a : UInt64) (h : alignUp n.toNat a.toNat ≤ maxU64Nat) :
    alignUpU64 n a = .ok (alignUp n.toNat a.toNat).toUInt64 := by
  unfold alignUpU64
  simp only [show ¬ (alignUp n.toNat a.toNat > maxU64Nat) by omega, ↓reduceIte]
  rfl

theorem take_succ_getElem! {α : Type} [Inhabited α] (a : Array α) (k : Nat) (hk : k < a.size) :
    a.toList.take (k + 1) = a.toList.take k ++ [a[k]!] := by
  rw [List.take_add_one, getElem!_pos a k hk]
  simp [hk]

/-! ## The surface validation loop -/

/-- The span `emitHwx` computes for a surface: `n * batchStride`. -/
def specSpan (s : SurfaceSpec) : UInt64 := (s.n.toUInt64.toNat * s.batchStride.toNat).toUInt64

/-- The section size `emitHwx` uses for a surface: the explicit one, else the span. -/
def specSect (s : SurfaceSpec) : UInt64 := s.sectionSize.getD (specSpan s)

/-- The alloc (VM) size `emitHwx` uses for a surface: the explicit one, else the section size
    rounded up to 16 KiB. -/
def specAlloc (s : SurfaceSpec) : UInt64 :=
  s.allocSize.getD (alignUp (specSect s).toNat pageSize.toUInt64.toNat).toUInt64

/-- The plan `emitHwx` records for a surface. -/
def specPlan (s : SurfaceSpec) : SurfaceSpec × UInt64 × UInt64 × UInt64 :=
  (s, specSpan s, specSect s, specAlloc s)

/-- Everything `emitHwx` requires of one surface: non-zero dimensions, strides that cover the
    shape, a non-empty span that fits 64 bits, a section size between the span and the alloc size,
    a 16 KiB aligned alloc size of at most 256 MiB, and ASCII names of legal length. -/
structure SurfaceOk (s : SurfaceSpec) : Prop where
  n_ne : s.n ≠ 0
  channels_ne : s.channels ≠ 0
  height_ne : s.height ≠ 0
  width_ne : s.width ≠ 0
  row : s.width.toNat * 2 ≤ s.rowStride.toNat
  plane : s.height.toNat * s.rowStride.toNat ≤ s.planeStride.toNat
  batch : s.channels.toNat * s.planeStride.toNat ≤ s.batchStride.toNat
  span_pos : 0 < s.n.toNat * s.batchStride.toNat
  span_fits : s.n.toNat * s.batchStride.toNat ≤ maxU64Nat
  sect_ge : (specSpan s).toNat ≤ (specSect s).toNat
  align_fits : alignUp (specSect s).toNat pageSize ≤ maxU64Nat
  alloc_pos : 0 < (specAlloc s).toNat
  alloc_aligned : (specAlloc s).toNat % pageSize = 0
  alloc_le : (specAlloc s).toNat ≤ maxSegmentVmSize
  sect_le : (specSect s).toNat ≤ (specAlloc s).toNat
  short_ascii : AsciiName s.shortName
  short_pos : 1 ≤ s.shortName.toUTF8.size
  short_le : s.shortName.toUTF8.size ≤ 7
  sym_ascii : AsciiName s.symbolName
  sym_pos : 1 ≤ s.symbolName.toUTF8.size
  sym_le : s.symbolName.toUTF8.size ≤ 255

/-- State of the surface validation loop: input count, output count, seen short names, seen
    symbol names, plans. -/
abbrev SurfValState := Nat × Nat × Array String × Array String × Array (SurfaceSpec × UInt64 × UInt64 × UInt64)

/-- The checks of one iteration of the surface validation loop after the direction count
    (the join point of the `match s.direction`). -/
def surfValChecks (s : SurfaceSpec) (seenShort seenSym : Array String)
    (surfacePlans : Array (SurfaceSpec × UInt64 × UInt64 × UInt64)) (inputCount outputCount : Nat) :
    Except String (ForInStep SurfValState) := do
  if seenShort.contains s.shortName then throw s!"duplicate surface shortName '{s.shortName}'"
  if seenSym.contains s.symbolName then throw s!"duplicate surface symbolName '{s.symbolName}'"
  let seenShort := seenShort.push s.shortName
  let seenSym := seenSym.push s.symbolName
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
  if span == 0 then throw s!"surface '{s.shortName}': span must be > 0"
  let sectSize := s.sectionSize.getD span
  if sectSize < span then throw s!"surface '{s.shortName}': sectionSize {sectSize} < span {span}"
  let defaultAlloc ← alignUpU64 sectSize pageSize.toUInt64
  let allocSize := s.allocSize.getD defaultAlloc
  if allocSize == 0 || allocSize.toNat % pageSize != 0 || allocSize.toNat > maxSegmentVmSize then
    throw s!"surface '{s.shortName}': allocSize {allocSize} must be 16 KiB aligned and <= 256 MiB"
  if sectSize > allocSize then throw s!"surface '{s.shortName}': sectionSize {sectSize} > allocSize {allocSize}"
  pure (.yield (inputCount, outputCount, seenShort, seenSym, surfacePlans.push (s, span, sectSize, allocSize)))

/-- Body of the surface validation loop of `emitHwx`. -/
def surfValStep (surfs : Array SurfaceSpec) : Nat → SurfValState → Except String (ForInStep SurfValState) :=
  fun i __s =>
    let s := surfs[i]!
    match s.direction with
    | .input => surfValChecks s __s.2.2.1 __s.2.2.2.1 __s.2.2.2.2 (__s.1 + 1) __s.2.1
    | .output => surfValChecks s __s.2.2.1 __s.2.2.2.1 __s.2.2.2.2 __s.1 (__s.2.1 + 1)

theorem u64_lt_ofNat_false (x : UInt64) (n : Nat) (hn : n ≤ maxU64Nat) (h : n ≤ x.toNat) :
    ¬ (x < n.toUInt64) := by
  rw [UInt64.lt_iff_toNat_lt, u64_toNat_of_le n hn]; omega

/-- The checks of one iteration pass on a surface satisfying `SurfaceOk` whose names are new. -/
theorem surfValChecks_ok (s : SurfaceSpec) (ss sy : Array String)
    (pl : Array (SurfaceSpec × UInt64 × UInt64 × UInt64)) (ic oc : Nat) (hOk : SurfaceOk s)
    (hs : ss.contains s.shortName = false) (hy : sy.contains s.symbolName = false) :
    surfValChecks s ss sy pl ic oc =
      .ok (.yield (ic, oc, ss.push s.shortName, sy.push s.symbolName, pl.push (specPlan s))) := by
  have hDims : (s.n == 0 || s.channels == 0 || s.height == 0 || s.width == 0) = false := by
    simp [hOk.n_ne, hOk.channels_ne, hOk.height_ne, hOk.width_ne]
  have hPlaneLe := UInt64.toNat_lt_size s.planeStride
  have hBatchLe := UInt64.toNat_lt_size s.batchStride
  have hRowLe := UInt64.toNat_lt_size s.rowStride
  have h2 : (2 : UInt64).toNat = 2 := rfl
  have hPg : pageSize.toUInt64.toNat = pageSize := rfl
  have hRow := hOk.row
  have hPlane := hOk.plane
  have hBatch := hOk.batch
  have hSpanFits := hOk.span_fits
  have hSpanNat : (specSpan s).toNat = s.n.toNat * s.batchStride.toNat := by
    unfold specSpan; rw [UInt32.toNat_toUInt64]; exact u64_toNat_of_le _ hSpanFits
  have hM1 : s.width.toUInt64.toNat * (2 : UInt64).toNat ≤ maxU64Nat := by
    rw [UInt32.toNat_toUInt64, h2]; unfold maxU64Nat UInt64.size at *; omega
  have hM2 : s.height.toUInt64.toNat * s.rowStride.toNat ≤ maxU64Nat := by
    rw [UInt32.toNat_toUInt64]; unfold maxU64Nat UInt64.size at *; omega
  have hM3 : s.channels.toUInt64.toNat * s.planeStride.toNat ≤ maxU64Nat := by
    rw [UInt32.toNat_toUInt64]; unfold maxU64Nat UInt64.size at *; omega
  have hM4 : s.n.toUInt64.toNat * s.batchStride.toNat ≤ maxU64Nat := by
    rw [UInt32.toNat_toUInt64]; exact hSpanFits
  have hL1 := u64_lt_ofNat_false s.rowStride _ hM1 (by rw [UInt32.toNat_toUInt64, h2]; exact hRow)
  have hL2 := u64_lt_ofNat_false s.planeStride _ hM2 (by rw [UInt32.toNat_toUInt64]; exact hPlane)
  have hL3 := u64_lt_ofNat_false s.batchStride _ hM3 (by rw [UInt32.toNat_toUInt64]; exact hBatch)
  have hSpan0 : (specSpan s == 0) = false := by
    rw [beq_eq_false_iff_ne]
    intro h0
    have := hOk.span_pos
    rw [← hSpanNat, h0] at this
    exact absurd this (by decide)
  have hSect : ¬ (specSect s < specSpan s) := by
    rw [UInt64.lt_iff_toNat_lt]; have := hOk.sect_ge; omega
  have hAlignFits : alignUp (specSect s).toNat pageSize.toUInt64.toNat ≤ maxU64Nat := hOk.align_fits
  have hAllocBad : (specAlloc s == 0 || (specAlloc s).toNat % pageSize != 0 ||
      decide ((specAlloc s).toNat > maxSegmentVmSize)) = false := by
    have hne : specAlloc s ≠ 0 := by
      intro h0
      have := hOk.alloc_pos
      rw [h0] at this
      exact absurd this (by decide)
    have h1 := hOk.alloc_aligned
    have h2 := hOk.alloc_le
    simp [hne, h1]
    omega
  have hSectLe : ¬ (specSect s > specAlloc s) := by
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]; have := hOk.sect_le; omega
  unfold specSpan at hSpan0
  unfold specSect specSpan at hSect hAlignFits
  unfold specAlloc specSect specSpan at hAllocBad hSectLe
  unfold surfValChecks specPlan specAlloc specSect specSpan
  simp only [hs, hy, hDims, Bool.false_eq_true, ↓reduceIte, mulU64_ok_of_le _ _ _ hM1, mulU64_ok_of_le _ _ _ hM2,
    mulU64_ok_of_le _ _ _ hM3, mulU64_ok_of_le _ _ _ hM4, hwx_ok_bind, hL1, hL2, hL3, hSpan0, hSect,
    alignUpU64_ok_of_le _ _ hAlignFits, hAllocBad, hSectLe]
  rfl

/-- What the surface validation loop returns: the direction counts and the plans. -/
structure SurfValResult (surfs : Array SurfaceSpec) (res : SurfValState) : Prop where
  inputs : res.1 = surfs.toList.countP (fun s => s.direction == .input)
  outputs : res.2.1 = surfs.toList.countP (fun s => s.direction == .output)
  plans : res.2.2.2.2 = surfs.map specPlan

/-- The surface validation loop of `emitHwx` succeeds on surfaces satisfying `SurfaceOk` with
    pairwise distinct short names and symbol names. -/
theorem surfVal_loop_ok (surfs : Array SurfaceSpec) (hOk : ∀ i, i < surfs.size → SurfaceOk surfs[i]!)
    (hShort : (surfs.toList.map (·.shortName)).Nodup) (hSym : (surfs.toList.map (·.symbolName)).Nodup) :
    ∃ res, forIn (m := Except String) [:surfs.size] ((0, 0, #[], #[], #[]) : SurfValState) (surfValStep surfs) =
      .ok res ∧ SurfValResult surfs res := by
  have hNew : ∀ (f : SurfaceSpec → String), (surfs.toList.map f).Nodup → ∀ k, k < surfs.size →
      ((surfs.toList.take k).map f).toArray.contains (f surfs[k]!) = false := by
    intro f hNd k hk
    have hSplit : surfs.toList = surfs.toList.take (k + 1) ++ surfs.toList.drop (k + 1) :=
      (List.take_append_drop _ _).symm
    rw [hSplit, take_succ_getElem! surfs k hk, List.map_append, List.map_append] at hNd
    have hNd' := (List.nodup_append.mp (List.nodup_append.mp hNd).1).2.2
    rw [List.contains_toArray, List.contains_eq_mem, decide_eq_false_iff_not]
    intro hMem
    exact hNd' _ hMem _ (by simp) rfl
  obtain ⟨res, hRes, hInv⟩ := forIn_range_inv surfs.size ((0, 0, #[], #[], #[]) : SurfValState) (surfValStep surfs)
    (fun k st =>
      st.1 = (surfs.toList.take k).countP (fun s => s.direction == .input) ∧
      st.2.1 = (surfs.toList.take k).countP (fun s => s.direction == .output) ∧
      st.2.2.1 = ((surfs.toList.take k).map (·.shortName)).toArray ∧
      st.2.2.2.1 = ((surfs.toList.take k).map (·.symbolName)).toArray ∧
      st.2.2.2.2 = ((surfs.toList.take k).map specPlan).toArray)
    (by simp)
    (fun k st hk hInv => by
      obtain ⟨ic, oc, ss, sy, pl⟩ := st
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hInv
      have hC := fun ic oc => surfValChecks_ok surfs[k]! _ _ ((surfs.toList.take k).map specPlan).toArray ic oc
        (hOk k hk) (hNew (·.shortName) hShort k hk) (hNew (·.symbolName) hSym k hk)
      simp only [surfValStep]
      rw [take_succ_getElem! surfs k hk]
      cases hd : surfs[k]!.direction <;>
        simp only [hC, Except.ok.injEq, ForInStep.yield.injEq, exists_eq_left'] <;>
        (simp [hd]; try decide))
  refine ⟨res, hRes, ?_, ?_, ?_⟩
  · rw [hInv.1, List.take_of_length_le (by simp)]
  · rw [hInv.2.1, List.take_of_length_le (by simp)]
  · rw [hInv.2.2.2.2, List.take_of_length_le (by simp)]
    apply Array.toList_inj.mp
    simp

/-! ## The VM assignment loop -/

/-- Body of the surface VM assignment loop of `emitHwx`. -/
def surfVmStep : SurfaceSpec × UInt64 × UInt64 × UInt64 → UInt64 × Nat × Array UInt64 × Array Nat × Nat →
    Except String (ForInStep (UInt64 × Nat × Array UInt64 × Array Nat × Nat)) :=
  fun p r => do
    let vm1 ← addU64 r.1 p.2.2.2 "surface VM"
    pure (.yield (vm1, r.2.1 + 1, r.2.2.1.push r.1, r.2.2.2.1.push r.2.1, r.2.2.2.2 + p.2.2.2.toNat))

theorem surfVm_list_ok (plans : List (SurfaceSpec × UInt64 × UInt64 × UInt64)) (vm : UInt64) (ord : Nat)
    (addrs : Array UInt64) (ords : Array Nat) (tot : Nat)
    (h : vm.toNat + (plans.map (·.2.2.2.toNat)).sum ≤ maxU64Nat) :
    ∃ res, forIn (m := Except String) plans (vm, ord, addrs, ords, tot) surfVmStep = .ok res ∧
      res.2.2.2.2 = tot + (plans.map (·.2.2.2.toNat)).sum ∧ res.2.2.1.size = addrs.size + plans.length := by
  induction plans generalizing vm ord addrs ords tot with
  | nil => exact ⟨_, rfl, by simp, by simp⟩
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons] at h
    have hAdd := addU64_ok_of_le vm p.2.2.2 "surface VM" (by omega)
    obtain ⟨res, hRes, hTot, hSz⟩ := ih (vm + p.2.2.2) (ord + 1) (addrs.push vm) (ords.push ord)
      (tot + p.2.2.2.toNat) (by
        rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by unfold maxU64Nat at h; omega)]; omega)
    refine ⟨res, ?_, ?_, ?_⟩
    · rw [List.forIn_cons]
      simp only [surfVmStep, hAdd, hwx_ok_bind, pure, Except.pure]
      exact hRes
    · rw [hTot, List.map_cons, List.sum_cons]; omega
    · rw [hSz, Array.size_push, List.length_cons]; omega

/-- The surface VM assignment loop succeeds when the addresses stay within 64 bits, and returns
    the sum of the alloc sizes as the total surface VM size. -/
theorem surfVm_loop_ok (plans : Array (SurfaceSpec × UInt64 × UInt64 × UInt64)) (vm0 : UInt64) (ord0 : Nat)
    (h : vm0.toNat + (plans.toList.map (·.2.2.2.toNat)).sum ≤ maxU64Nat) :
    ∃ res, forIn (m := Except String) plans (vm0, ord0, (#[] : Array UInt64), (#[] : Array Nat), (0 : Nat))
        surfVmStep = .ok res ∧
      res.2.2.2.2 = (plans.toList.map (·.2.2.2.toNat)).sum ∧ res.2.2.1.size = plans.size := by
  obtain ⟨res, hRes, hTot, hSz⟩ := surfVm_list_ok plans.toList vm0 ord0 #[] #[] 0 h
  refine ⟨res, ?_, by omega, by simpa using hSz⟩
  rw [← Array.forIn_toList]
  exact hRes

/-! ## The command-building loop -/

/-- Body of the loop of `emitHwx` that builds the buffer-reference and tensor-descriptor commands. -/
def cmdBuildStep (plans : Array (SurfaceSpec × UInt64 × UInt64 × UInt64)) (addrs : Array UInt64) :
    Nat → Array ByteArray × Array ByteArray → Except String (ForInStep (Array ByteArray × Array ByteArray)) :=
  fun i r => do
    let s := plans[i]!.1
    let bcmd ← bufRefSpec addrs[i]! s.shortName
    let tcmd ← buildTensorDescriptor s.direction s.n s.channels s.height s.width
      s.batchStride s.planeStride s.rowStride s.symbolName s.shortName none
    pure (.yield (r.1.push bcmd, r.2.push tcmd))

/-- The command-building loop succeeds on surfaces with legal names: `n` buffer references of
    32 bytes and `n` tensor descriptors of at most 16 KiB each. -/
theorem cmdBuild_loop_ok (plans : Array (SurfaceSpec × UInt64 × UInt64 × UInt64)) (addrs : Array UInt64)
    (hOk : ∀ i, i < plans.size → SurfaceOk plans[i]!.1) :
    ∃ res, forIn (m := Except String) [:plans.size] ((#[], #[]) : Array ByteArray × Array ByteArray)
        (cmdBuildStep plans addrs) = .ok res ∧
      res.1.size = plans.size ∧ res.2.size = plans.size ∧
      (∀ j, j < plans.size → res.1[j]!.size = 32 ∧ res.2[j]!.size ≤ 0x4000) := by
  obtain ⟨res, hRes, _⟩ := forIn_range_inv plans.size ((#[], #[]) : Array ByteArray × Array ByteArray)
    (cmdBuildStep plans addrs) (fun _ _ => True) trivial
    (fun k st hk _ => by
      have hS := hOk k hk
      obtain ⟨b, hb, _⟩ := bufRefSpec_ex addrs[k]! plans[k]!.1.shortName hS.short_ascii hS.short_pos hS.short_le
      obtain ⟨t, ht, _⟩ := buildTensorDescriptor_ex plans[k]!.1.direction plans[k]!.1.n plans[k]!.1.channels
        plans[k]!.1.height plans[k]!.1.width plans[k]!.1.batchStride plans[k]!.1.planeStride plans[k]!.1.rowStride
        plans[k]!.1.symbolName plans[k]!.1.shortName hS.sym_ascii hS.short_ascii hS.sym_pos hS.sym_le
        hS.short_pos hS.short_le
      exact ⟨_, by simp only [cmdBuildStep, hb, ht, hwx_ok_bind]; rfl, trivial⟩)
  have hList : forIn (m := Except String) (List.range' 0 plans.size)
      ((#[], #[]) : Array ByteArray × Array ByteArray) (cmdBuildStep plans addrs) = .ok res := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at hRes
    exact hRes
  obtain ⟨h1, h2, hAll⟩ := emitHwx_cmdBuild_loop_spec plans addrs res.1 res.2 hList
  refine ⟨res, hRes, h1, h2, fun j hj => ?_⟩
  obtain ⟨hb, ht⟩ := hAll j hj
  exact ⟨(bufRefSpec_ok _ _ _ hb).1, (buildTensorDescriptor_spec _ _ _ _ _ _ _ _ _ _ _ ht).2.1⟩

/-! ## The symbol table loop -/

/-- Body of the loop of `emitHwx` that builds the string table and the symbol entries. -/
def symtabStep (plans : Array (SurfaceSpec × UInt64 × UInt64 × UInt64)) (ords : Array Nat)
    (addrs : Array UInt64) : Nat → ByteArray × ByteArray → Except String (ForInStep (ByteArray × ByteArray)) :=
  fun i p =>
    let (s, _, _, _) := plans[i]!
    let strx := p.1.size.toUInt32
    let st1 := (p.1 ++ s.shortName.toUTF8).push 0
    let sy1 := pushU64LE (pushU16LE (pushU8 (pushU8 (pushU32LE p.2 strx) 0x0f) ords[i]!.toUInt8) 0) addrs[i]!
    pure (.yield (st1, sy1))

/-- The symbol table loop: 16 bytes of symbol entry per surface, and a string table of at most
    `1 + 8 n` bytes when every short name has at most 7 bytes. -/
theorem symtab_loop_ok (plans : Array (SurfaceSpec × UInt64 × UInt64 × UInt64)) (ords : Array Nat)
    (addrs : Array UInt64) (hLen : ∀ i, i < plans.size → plans[i]!.1.shortName.toUTF8.size ≤ 7) :
    ∃ res, forIn (m := Except String) [:plans.size] (ByteArray.empty.push 0, ByteArray.empty)
        (symtabStep plans ords addrs) = .ok res ∧
      res.1.size ≤ 1 + 8 * plans.size ∧ res.2.size = 16 * plans.size := by
  refine forIn_range_inv plans.size (ByteArray.empty.push 0, ByteArray.empty) (symtabStep plans ords addrs)
    (fun k st => st.1.size ≤ 1 + 8 * k ∧ st.2.size = 16 * k) ⟨by decide, by decide⟩
    (fun k st hk hInv => ⟨((st.1 ++ plans[k]!.1.shortName.toUTF8).push 0,
      pushU64LE (pushU16LE (pushU8 (pushU8 (pushU32LE st.2 st.1.size.toUInt32) 0x0f) ords[k]!.toUInt8) 0) addrs[k]!),
      rfl, ?_, ?_⟩)
  · have := hLen k hk
    simp only [ByteArray.size_push, ByteArray.size_append]
    omega
  · simp only [pushU64LE_size, pushU16LE_size, pushU8_size, pushU32LE_size]
    omega

/-! ## The `__FVMLIB` header loop -/

/-- Body of the loop of `emitHwx` that appends the `__FVMLIB` segment and section headers. -/
def fvmlibStep (plans : Array (SurfaceSpec × UInt64 × UInt64 × UInt64)) (addrs : Array UInt64) :
    Nat → ByteArray → Except String (ForInStep ByteArray) :=
  fun i out => do
    let (s, _, sectSize, allocSize) := plans[i]!
    let addr := addrs[i]!
    let (sectName, sectFlags) := match s.direction with
      | .input => ("__const", (0x21 : UInt32))
      | .output => ("__data", (0x23 : UInt32))
    let cSeg ← segHeaderSpec "__FVMLIB" addr allocSize 0 0 s.direction.toUInt32 1 6
    let cSec ← sectHeaderSpec sectName "__FVMLIB" addr sectSize 0 14 0 0 sectFlags
    pure (.yield ((out ++ cSeg) ++ cSec))

/-- The `__FVMLIB` header loop always succeeds and appends 152 bytes per surface. -/
theorem fvmlib_loop_ok (plans : Array (SurfaceSpec × UInt64 × UInt64 × UInt64)) (addrs : Array UInt64)
    (out0 : ByteArray) :
    ∃ res, forIn (m := Except String) [:plans.size] out0 (fvmlibStep plans addrs) = .ok res ∧
      res.size = out0.size + 152 * plans.size := by
  obtain ⟨res, hRes, _⟩ := forIn_range_inv plans.size out0 (fvmlibStep plans addrs) (fun _ _ => True) trivial
    (fun k st _ _ => by
      obtain ⟨cSeg, hSeg, _⟩ := segHeaderSpec_ex "__FVMLIB" addrs[k]! plans[k]!.2.2.2 0 0
        plans[k]!.1.direction.toUInt32 1 6 (by decide) (by decide)
      cases hd : plans[k]!.1.direction
      · obtain ⟨cSec, hSec, _⟩ := sectHeaderSpec_ex "__const" "__FVMLIB" addrs[k]! plans[k]!.2.2.1 0 14 0 0 0x21
          (by decide) (by decide) (by decide) (by decide)
        rw [hd] at hSeg
        exact ⟨_, by simp only [fvmlibStep, hd, hSeg, hSec, hwx_ok_bind]; rfl, trivial⟩
      · obtain ⟨cSec, hSec, _⟩ := sectHeaderSpec_ex "__data" "__FVMLIB" addrs[k]! plans[k]!.2.2.1 0 14 0 0 0x23
          (by decide) (by decide) (by decide) (by decide)
        rw [hd] at hSeg
        exact ⟨_, by simp only [fvmlibStep, hd, hSeg, hSec, hwx_ok_bind]; rfl, trivial⟩)
  have hList : forIn (m := Except String) (List.range' 0 plans.size) out0 (fvmlibStep plans addrs) = .ok res := by
    rw [Std.Legacy.Range.forIn_eq_forIn_range', range_size_zero] at hRes
    exact hRes
  exact ⟨res, hRes, (emitHwx_fvmlib_loop_spec plans addrs out0 res hList).2.1⟩

end Vane.Proofs.Core
