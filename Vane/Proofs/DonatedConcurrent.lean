module

public import Vane.Proofs.MachineFootprint.VerifyCommon
import Vane.Proofs.BackendDag
import Vane.Proofs.ConcurrentSync.Core
import Vane.Proofs.MachineFootprint.Refinement
public import Vane.Backend.ValidateDag

public section

/-!
# Aliased-BO Buffer Donation Concurrent Soundness (`DonatedConcurrent`)

Proves formal simulation soundness connecting:
- `Vane.Backend.ValidateDag.validateDonationsHwxRaw` (static buffer-donation safety and
  all-pairs happens-before validator over verified footprints),
- `Vane.Verify.verifyHwxTasksWithFootprints` (5-module TCB static safety verifier),
- `Vane.Spec.Machine.runProgram` (sequential fp16 HWX semantics),
- `Vane.Spec.MachineMicroOp.runProgramConcurrent` (4-micro-op concurrent semantics), and
- `Vane.Spec.MachineMicroOp.runProgramConcurrentDonated` (aliased-BO buffer-donation
  4-micro-op concurrent semantics where every donated `(inIdx, outIdx)` shares a single
  mutable `Surface UInt16` initialized to `inputs[inIdx]`).

Key theorems:
1. `runProgramConcurrentDonated_nil`: with `donations = []`, `runProgramConcurrentDonated`
   equals `runProgramConcurrent` identically.
2. `runProgramConcurrentDonated_defined_cells_agree`: unconditionally, for any HWX program
   passing `validateDonationsHwxRaw` and `verifyHwxTasksWithFootprints`, every complete
   concurrent trace produces a surface `yDon` of the exact same size as `yHwx` that agrees
   with `yHwx` on every defined (`isSome`) cell.
3. `runProgramConcurrentDonated_eq_runProgram`: whenever every donated input surface has
   `none` at every cell where `yHwx` is `none`, `runProgramConcurrentDonated` evaluates to
   the exact same `.ok #[yHwx]` as `runProgramConcurrent` and `Machine.runProgram`.
4. `runProgramConcurrentDonated_eq_runProgram_multiDag`: for any multi-output DAG passing
   `validateMultiDagHwx` and `validateDonationsHwxRaw` on `desc.inputSurfaces xs`, the
   cell-none condition is discharged automatically from `surfaceOf` + `validateMultiDagHwx_sound`,
   yielding exact equality `runProgramConcurrentDonated ... = .ok #[yHwx]`.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Reach
open Vane.Verify
open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateDag
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

-- ============================================================================
-- 1. Small `Except` / `forIn` / `List` / `Array` Helpers
-- ============================================================================

private theorem ex_bind_dc {α β : Type} {x : Except String α} {f : α → Except String β} {r : β}
    (h : (x >>= f) = .ok r) : ∃ a, x = .ok a ∧ f a = .ok r := by
  cases x with
  | error _ => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem guardOk_dc {c : Bool} {msg : String} (h : guardOk c msg = .ok ()) : c = true := by
  unfold guardOk at h
  cases c with
  | true => rfl
  | false => cases h

private theorem guardOk_bind_dc {β : Type} {c : Bool} {msg : String}
    {f : Unit → Except String β} {r : β}
    (h : (guardOk c msg >>= f) = .ok r) : c = true ∧ f () = .ok r := by
  obtain ⟨⟨⟩, h1, h2⟩ := ex_bind_dc h
  exact ⟨guardOk_dc h1, h2⟩

private theorem requireSome_dc {α : Type} {o : Option α} {msg : String} {a : α}
    (h : requireSome o msg = .ok a) : o = some a := by
  unfold requireSome at h
  cases o with
  | none => cases h
  | some _ => cases h; rfl

private theorem requireSome_bind_dc {α β : Type} {o : Option α} {msg : String}
    {f : α → Except String β} {r : β}
    (h : (requireSome o msg >>= f) = .ok r) : ∃ a, o = some a ∧ f a = .ok r := by
  obtain ⟨a, h1, h2⟩ := ex_bind_dc h
  exact ⟨a, requireSome_dc h1, h2⟩

private theorem array_getElem?_some_elim {α : Type} {a : Array α} {i : Nat} {x : α}
    (h : a[i]? = some x) : ∃ (hi : i < a.size), a[i] = x := by
  by_cases hi : i < a.size
  · exact ⟨hi, Option.some.inj (by rwa [Array.getElem?_eq_getElem hi] at h)⟩
  · rw [Array.getElem?_eq_none (by omega)] at h; cases h

private theorem array_any_of_mem_toList {α : Type} {xs : Array α} {p : α → Bool} {a : α}
    (hMem : a ∈ xs.toList) (hP : p a = true) : xs.any p = true := by
  rw [Array.any_eq_true]
  obtain ⟨idx, hidx, haEq⟩ := List.getElem_of_mem hMem
  have hidx' : idx < xs.size := by simpa using hidx
  have hGet : xs[idx]'hidx' = a := by simpa using haEq
  exact ⟨idx, hidx', hGet ▸ hP⟩

private theorem forIn_list_except_yield {α : Type} {f : α → Except String (ForInStep Unit)}
    (hYield : ∀ x s, f x = .ok s → s = .yield ()) :
    ∀ (l : List α),
      forIn (m := Except String) l () (fun x _ => f x) = .ok () →
      ∀ x ∈ l, f x = .ok (.yield ())
  | [], _, _, hm => nomatch hm
  | a :: rest, h, x, hm => by
    rw [List.forIn_cons] at h
    obtain ⟨step, hFa, hRest⟩ := ex_bind_dc h
    have hY := hYield a step hFa
    subst hY
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hFa
    · exact forIn_list_except_yield hYield rest hRest x hm'

private theorem forIn_range_except_yield {n : Nat} {f : Nat → Except String (ForInStep Unit)}
    (hYield : ∀ k s, f k = .ok s → s = .yield ())
    (h : forIn (m := Except String) [:n] () (fun k _ => f k) = .ok ()) :
    ∀ k < n, f k = .ok (.yield ()) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  have hRng : List.range' [:n].start [:n].size [:n].step = List.range' 0 n 1 := by
    simp [Std.Legacy.Range.size]
  rw [hRng] at h
  intro k hk
  exact forIn_list_except_yield hYield _ h k (List.mem_range'.mpr ⟨k, hk, by omega⟩)

private theorem nodup_all_zero_length_le_one {l : List Nat}
    (hNd : l.Nodup) (hZ : ∀ x ∈ l, x = 0) : l.length ≤ 1 := by
  match l with
  | [] | [_] => simp
  | a :: b :: _ =>
    exfalso
    rw [List.nodup_cons] at hNd
    exact hNd.1 (by simp [hZ a (by simp), hZ b (by simp)])

-- ============================================================================
-- 2. Surface Index Equivalence (`myFindSurfaceIndex` = `surfaceIndexOf`)
-- ============================================================================

private theorem forIn_range'_eq_findIdx?_loop {α : Type} [Inhabited α] (a : Array α) (p : α → Bool) :
    ∀ (k : Nat), k ≤ a.size →
      (forIn (m := Id) (List.range' k (a.size - k) 1) ((none : Option Nat), ()) (fun i _ =>
          if p a[i]! = true then ForInStep.done (some i, ())
          else ForInStep.yield (none, ()))).1 =
      Array.findIdx?.loop p a k := by
  intro k hk
  induction hRem : a.size - k generalizing k with
  | zero =>
    unfold Array.findIdx?.loop
    have hlt : ¬ (k < a.size) := by omega
    simp [hlt]; rfl
  | succ r ih =>
    have hkLt : k < a.size := by omega
    rw [List.range', List.forIn_cons]
    unfold Array.findIdx?.loop
    simp only [hkLt, ↓reduceDIte]
    rw [getElem!_pos a k hkLt]
    cases hp : p a[k] with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind]
      exact ih (k + 1) (by omega) (by omega)

/-- `myFindSurfaceIndex` (definitional mirror of `Vane.Verify.findSurfaceIndex`) equals
    `ValidateDag.surfaceIndexOf`. -/
theorem myFindSurfaceIndex_eq_surfaceIndexOf (info : HwxInfo) (surf : ValidatedSurface) :
    myFindSurfaceIndex info surf = surfaceIndexOf info surf := by
  unfold myFindSurfaceIndex surfaceIndexOf
  dsimp only [Id.run, bind, pure]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hRng : List.range' [:info.surfaces.size].start [:info.surfaces.size].size [:info.surfaces.size].step =
      List.range' 0 (info.surfaces.size - 0) 1 := by
    simp [Std.Legacy.Range.size]
  rw [hRng]
  have hLoop := forIn_range'_eq_findIdx?_loop info.surfaces
    (fun s => s.sect.addr == surf.sect.addr) 0 (Nat.zero_le _)
  unfold Array.findIdx?
  rw [← hLoop]
  cases (forIn (m := Id) (List.range' 0 (info.surfaces.size - 0) 1) ((none : Option Nat), ())
      (fun i _ => if (info.surfaces[i]!.sect.addr == surf.sect.addr) = true
        then ForInStep.done (some i, ()) else ForInStep.yield (none, ()))).1 <;> rfl

/-- `surfaceIndexOf` depends only on the surface's section VM address. -/
theorem surfaceIndexOf_eq_of_addr_eq {info : HwxInfo} {s1 s2 : ValidatedSurface}
    (h : s1.sect.addr = s2.sect.addr) :
    surfaceIndexOf info s1 = surfaceIndexOf info s2 := by
  unfold surfaceIndexOf
  rw [h]

-- ============================================================================
-- 3. Unpacking `validateDonationsHwxRaw`
-- ============================================================================

/-- Structural and all-pairs happens-before consequences of `validateDonationsHwxRaw`.
    Either both donation arrays are empty, or there is a unique single-output donation
    `(inIdx, 0)` with matching surface span and dims where every reader task `k` of
    `ins[inIdx]` strictly happens-before every writer task `i` of `outs[0]`. -/
theorem validateDonationsHwxRaw_elim
    {aneIn : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    (hDon : validateDonationsHwxRaw aneIn hwx info machineDonations = .ok ())
    (hVer : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)) :
    (aneIn.donations = #[] ∧ machineDonations = #[]) ∨
    (∃ (desc : MultiDagAneDesc) (inIdx : Nat),
      extractMultiDagAne? aneIn = some desc ∧
      machineDonations = aneIn.donations ∧
      aneIn.donations.toList = [(inIdx, 0)] ∧
      let ins := info.surfaces.filter (·.direction == .input)
      let outs := info.surfaces.filter (·.direction == .output)
      desc.outputs.size = 1 ∧
      ins.size = desc.inputs.size ∧
      outs.size = 1 ∧
      ∃ (hin : inIdx < ins.size) (hinD : inIdx < desc.inputs.size)
        (hout : 0 < outs.size) (houtD : 0 < desc.outputs.size),
        ins[inIdx].span = outs[0].span ∧
        desc.inputs[inIdx].dims = desc.outputs[0].dims ∧
        (∀ k i (hk : k < fps.size) (hi : i < fps.size),
          (∃ a ∈ fps[k].dramAccesses.toList, ∃ nm,
            a.resource = .surface (surfaceIndexOf info ins[inIdx]) nm ∧ a.isWrite = false) →
          (∃ b ∈ fps[i].dramAccesses.toList, ∃ nm',
            b.resource = .surface (surfaceIndexOf info outs[0]) nm' ∧ b.isWrite = true) →
          k < i ∧ reachB (buildHBReachTables fps).1 k i = true)) := by
  unfold validateDonationsHwxRaw at hDon
  by_cases hEmpty : (aneIn.donations.isEmpty && machineDonations.isEmpty) = true
  · left
    simpa [Bool.and_eq_true, Array.isEmpty_iff] using hEmpty
  · right
    simp only [hEmpty] at hDon
    obtain ⟨hEqDon, hDon⟩ := guardOk_bind_dc hDon
    have hEqDon : machineDonations = aneIn.donations := by simpa using hEqDon
    obtain ⟨desc, hDesc, hDon⟩ := requireSome_bind_dc hDon
    obtain ⟨hOut1, hDon⟩ := guardOk_bind_dc hDon
    have hOut1 : desc.outputs.size = 1 := by simpa using hOut1
    obtain ⟨hSurfSz, hDon⟩ := guardOk_bind_dc hDon
    simp only [Bool.and_eq_true, beq_iff_eq] at hSurfSz
    rcases hSurfSz with ⟨hInSz, hOutSz⟩
    obtain ⟨out0, hOut0, hDon⟩ := requireSome_bind_dc hDon
    obtain ⟨out0Desc, hOut0Desc, hDon⟩ := requireSome_bind_dc hDon
    obtain ⟨_, hDon⟩ := guardOk_bind_dc hDon
    obtain ⟨hOutNd, hDon⟩ := guardOk_bind_dc hDon
    have hOutNd : (aneIn.donations.toList.map Prod.snd).Nodup := by simpa using hOutNd
    obtain ⟨⟨⟩, hLoop1, hDon⟩ := ex_bind_dc hDon
    rw [← Array.forIn_toList] at hLoop1
    have hLoop1All := forIn_list_except_yield (fun _ _ h => by
      obtain ⟨_, _, h⟩ := ex_bind_dc h; obtain ⟨_, _, h⟩ := ex_bind_dc h
      obtain ⟨_, _, h⟩ := ex_bind_dc h; obtain ⟨_, _, h⟩ := ex_bind_dc h
      obtain ⟨_, _, h⟩ := ex_bind_dc h; cases h; rfl) aneIn.donations.toList hLoop1
    obtain ⟨⟨summary', fps'⟩, hVer', hDon⟩ := ex_bind_dc hDon
    rw [hVer] at hVer'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hVer'
    rcases hVer' with ⟨rfl, rfl⟩
    obtain ⟨⟨⟩, hDon, _⟩ := ex_bind_dc hDon
    rw [← Array.forIn_toList] at hDon
    have hLoop2All := forIn_list_except_yield (fun _ _ h => by
      obtain ⟨_, _, h⟩ := ex_bind_dc h; obtain ⟨_, _, h⟩ := ex_bind_dc h
      obtain ⟨_, _, h⟩ := ex_bind_dc h; cases h; rfl) aneIn.donations.toList hDon
    have hAllOut0 : ∀ p ∈ aneIn.donations.toList, p.2 = 0 := fun p hp => by
      obtain ⟨hBnd, _⟩ := guardOk_bind_dc (hLoop1All p hp)
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd; omega
    have hLenLe1 : aneIn.donations.toList.length ≤ 1 := by
      simpa using nodup_all_zero_length_le_one hOutNd fun x hx => by
        rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩; exact hAllOut0 p hp
    have hNonEmpty : aneIn.donations.toList ≠ [] := fun hNil =>
      hEmpty (by simp [Array.isEmpty_iff, hEqDon, ← Array.toList_eq_nil_iff, hNil])
    obtain ⟨inIdx, hListEq⟩ : ∃ inIdx, aneIn.donations.toList = [(inIdx, 0)] := by
      match hl : aneIn.donations.toList with
      | [] => exact absurd hl hNonEmpty
      | [(ii, oi)] =>
        have : oi = 0 := hAllOut0 (ii, oi) (by simp [hl])
        exact ⟨ii, by subst this; rfl⟩
      | _ :: _ :: _ => simp [hl] at hLenLe1
    -- Extract span & dims equality from `hLoop1All`
    obtain ⟨hBnd, hP1⟩ := guardOk_bind_dc (hLoop1All (inIdx, 0) (by simp [hListEq]))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
    have hInLt : inIdx < (info.surfaces.filter (·.direction == .input)).size := hBnd.1
    have hInDLt : inIdx < desc.inputs.size := by omega
    have hOutLt : 0 < (info.surfaces.filter (·.direction == .output)).size := by omega
    have hOutDLt : 0 < desc.outputs.size := by omega
    obtain ⟨inS, hInS, hP1⟩ := requireSome_bind_dc hP1
    obtain ⟨inDesc, hInDesc, hP1⟩ := requireSome_bind_dc hP1
    obtain ⟨hSpanEq, hP1⟩ := guardOk_bind_dc hP1
    have hSpanEq : inS.span = out0.span := by simpa using hSpanEq
    obtain ⟨hDimsB, _⟩ := guardOk_bind_dc hP1
    have hDimsEq : inDesc.dims = out0Desc.dims := by
      cases h1 : inDesc.dims; cases h2 : out0Desc.dims
      rw [h1, h2] at hDimsB
      change (_ == _ && (_ == _ && _ == _)) = true at hDimsB
      simp only [Bool.and_eq_true, beq_iff_eq] at hDimsB
      rcases hDimsB with ⟨rfl, rfl, rfl⟩; rfl
    have hInSEq := (array_getElem?_some_elim hInS).2.symm
    have hOut0Eq := (array_getElem?_some_elim hOut0).2.symm
    have hInDescEq := (array_getElem?_some_elim hInDesc).2.symm
    have hOut0DescEq := (array_getElem?_some_elim hOut0Desc).2.symm
    -- Extract all-pairs HB from `hLoop2All`
    obtain ⟨inS2, hInS2, hP2⟩ := requireSome_bind_dc (hLoop2All (inIdx, 0) (by simp [hListEq]))
    have hInS2Eq := (array_getElem?_some_elim hInS2).2.symm
    obtain ⟨outS2, hOutS2, hP2⟩ := requireSome_bind_dc hP2
    have hOutS2Eq := (array_getElem?_some_elim hOutS2).2.symm
    obtain ⟨⟨⟩, hKLoopRaw, _⟩ := ex_bind_dc hP2
    have hKLoop := forIn_range_except_yield (fun _ _ h => by
      split at h
      · obtain ⟨_, _, h⟩ := ex_bind_dc h; cases h; rfl
      · cases h; rfl) hKLoopRaw
    refine ⟨desc, inIdx, hDesc, hEqDon, hListEq, hOut1, hInSz, hOutSz,
      hInLt, hInDLt, hOutLt, hOutDLt,
      hInSEq ▸ hOut0Eq ▸ hSpanEq, hInDescEq ▸ hOut0DescEq ▸ hDimsEq, ?_⟩
    intro k i hk hi hRead hWrite
    have hStepK := hKLoop k hk
    have hReadsIn : (fps[k]!.dramAccesses.any fun a =>
        match a.resource with
        | .surface idx _ => idx == surfaceIndexOf info inS2 && !a.isWrite
        | _ => false) = true := by
      rw [getElem!_pos _ k hk]
      rcases hRead with ⟨a, haMem, _, haRes, haW⟩
      exact array_any_of_mem_toList haMem (by simp [haRes, haW, hInS2Eq])
    split at hStepK
    · obtain ⟨⟨⟩, hILoopRaw, _⟩ := ex_bind_dc hStepK
      have hILoop := forIn_range_except_yield (fun _ _ h => by
        split at h
        · obtain ⟨_, _, h⟩ := ex_bind_dc h; cases h; rfl
        · cases h; rfl) hILoopRaw
      have hStepI := hILoop i hi
      have hWritesOut : (fps[i]!.dramAccesses.any fun b =>
          match b.resource with
          | .surface idx _ => idx == surfaceIndexOf info outS2 && b.isWrite
          | _ => false) = true := by
        rw [getElem!_pos _ i hi]
        rcases hWrite with ⟨b, hbMem, _, hbRes, hbW⟩
        exact array_any_of_mem_toList hbMem (by simp [hbRes, hbW, hOutS2Eq])
      split at hStepI
      · obtain ⟨hOrd, _⟩ := guardOk_bind_dc hStepI
        simpa [Bool.and_eq_true, decide_eq_true_eq] using hOrd
      · rename_i hNotW; exact absurd hWritesOut hNotW
    · rename_i hNotR; exact absurd hReadsIn hNotR

-- ============================================================================
-- 4. Micro-Op Read/Write Classification & Trace Ordering
-- ============================================================================

private def opSrc1Target : DecodedTaskOp → MemTarget
  | .oneSrc _ _ _ src _ _ _ _ => src.target
  | .twoSrc _ _ _ _ _ _ _ _ _ src1 _ _ _ _ _ _ => src1.target
  | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ src _ _ _ _ _ => src.target
  | .pePool _ _ _ _ _ _ _ _ _ _ _ _ _ src _ _ _ => src.target
  | .nePool _ _ _ _ _ _ _ _ _ _ _ _ _ src _ _ _ => src.target
  | .peReduce _ _ _ _ _ _ src _ _ _ => src.target
  | .neChannelReduce _ _ _ _ src _ _ _ => src.target
  | .neView _ _ _ _ _ src _ _ _ => src.target
  | .neMatmul _ _ _ _ _ _ src _ _ _ => src.target

private def opKernTarget? : DecodedTaskOp → Option MemTarget
  | .neMatmul _ _ _ _ _ kern _ _ _ _ => some kern.target
  | _ => none

private def opSrc2Target? : DecodedTaskOp → Option MemTarget
  | .twoSrc _ _ _ _ _ _ _ _ _ _ src2 _ _ _ _ _ => some src2.target
  | _ => none

private def opDstTarget : DecodedTaskOp → MemTarget
  | .oneSrc _ _ _ _ dst _ _ _ => dst.target
  | .twoSrc _ _ _ _ _ _ _ _ _ _ _ dst _ _ _ _ => dst.target
  | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst _ _ _ _ => dst.target
  | .pePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst _ _ => dst.target
  | .nePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ dst _ _ => dst.target
  | .peReduce _ _ _ _ _ _ _ dst _ _ => dst.target
  | .neChannelReduce _ _ _ _ _ dst _ _ => dst.target
  | .neView _ _ _ _ _ _ dst _ _ => dst.target
  | .neMatmul _ _ _ _ _ _ _ dst _ _ => dst.target

/-- `m` is an `.s1` or `.s2` micro-op whose decoded task reads `.inputSurf inAddr _`. -/
private def microReadsInputAddr (ops : Array DecodedTaskOp) (inAddr : UInt64) (m : MicroOp) : Prop :=
  match ops[m.task]? with
  | none => False
  | some op =>
    match m with
    | .s1 _ => (∃ sp, opSrc1Target op = .inputSurf inAddr sp) ∨
               (∃ sp, opKernTarget? op = some (.inputSurf inAddr sp))
    | .s2 _ => ∃ sp, opSrc2Target? op = some (.inputSurf inAddr sp)
    | _ => False

/-- `m` is an `.r` micro-op whose decoded task writes `.outputSurf outAddr _`. -/
private def microWritesOutputAddr (ops : Array DecodedTaskOp) (outAddr : UInt64) (m : MicroOp) : Prop :=
  match ops[m.task]? with
  | none => False
  | some op =>
    match m with
    | .r _ => ∃ sp, opDstTarget op = .outputSurf outAddr sp
    | _ => False

/-- Trace-level property: no micro-op after any write to `outAddr` ever reads `inAddr`. -/
private def NoReadAfterWrite (ops : Array DecodedTaskOp) (inAddr outAddr : UInt64)
    (tr : List MicroOp) : Prop :=
  ∀ (trPre trSuf : List MicroOp) (mW : MicroOp),
    tr = trPre ++ mW :: trSuf →
    microWritesOutputAddr ops outAddr mW →
    ∀ mR ∈ trSuf, ¬ microReadsInputAddr ops inAddr mR

private theorem dramCovered_surf_access
    {info : HwxInfo} {fp : VerifiedTaskFootprint} {k : Nat} {m : MicroOp} {isW : Bool}
    {surf : ValidatedSurface} {tgt : MemTarget} {lo hi : Nat}
    (hTgt : (∃ sp, tgt = .inputSurf surf.sect.addr sp) ∨ (∃ sp, tgt = .outputSurf surf.sect.addr sp))
    (hCov : DramCovered info (mySurfRes info) fp k m isW tgt lo hi) :
    ∃ a ∈ fp.dramAccesses.toList, ∃ nm,
      a.resource = .surface (surfaceIndexOf info surf) nm ∧ a.isWrite = isW := by
  rcases hCov with ⟨a, haMem, _, hRes, haW, _, _⟩
  rcases hTgt with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
  · rcases hRes with ⟨s, hsFind, haRes⟩
    have hsAddr : s.sect.addr = surf.sect.addr := by simpa using Array.find?_some hsFind
    exact ⟨a, haMem, s.shortName, by
      rw [haRes, mySurfRes, myFindSurfaceIndex_eq_surfaceIndexOf, surfaceIndexOf_eq_of_addr_eq hsAddr],
      haW⟩

private theorem taskOp_readInput_dramAccess
    {info : HwxInfo} {ops : Array DecodedTaskOp} {fps : Array VerifiedTaskFootprint}
    {inS : ValidatedSurface} {m : MicroOp}
    (hSz : ops.size = fps.size)
    (hWf : ∀ t (ht : t < ops.size), DecodedTaskOpWf ops[t])
    (hFp : ∀ t (ht : t < ops.size), TaskOpWithinFootprint info (mySurfRes info) t ops[t] (fps[t]'(hSz ▸ ht)))
    (hRead : microReadsInputAddr ops inS.sect.addr m) :
    ∃ (hk : m.task < fps.size),
      ∃ a ∈ fps[m.task].dramAccesses.toList, ∃ nm,
        a.resource = .surface (surfaceIndexOf info inS) nm ∧ a.isWrite = false := by
  unfold microReadsInputAddr at hRead
  cases hOp : ops[m.task]? with
  | none => simp [hOp] at hRead
  | some op =>
    simp only [hOp] at hRead
    obtain ⟨hLt, hOpEq⟩ := array_getElem?_some_elim hOp
    have hFpK := hOpEq ▸ hFp m.task hLt
    have hWfK := hOpEq ▸ hWf m.task hLt
    refine ⟨hSz ▸ hLt, ?_⟩
    cases m with
    | s1 _ =>
      rcases hRead with ⟨sp, hSrc⟩ | ⟨sp, hKern⟩
      · cases op with
        | neMatmul _ _ _ _ _ _ _ _ _ _ =>
          simp only [opSrc1Target] at hSrc
          exact dramCovered_surf_access (.inl ⟨sp, hSrc⟩) (hFpK.2.2.1 (by rw [hSrc]; intro hc; cases hc))
        | _ =>
          simp only [opSrc1Target] at hSrc
          exact dramCovered_surf_access (.inl ⟨sp, hSrc⟩) (hFpK.2.1 (by rw [hSrc]; intro hc; cases hc))
      · cases op with
        | neMatmul _ _ _ _ _ _ _ _ _ _ =>
          simp only [opKernTarget?, Option.some.injEq] at hKern
          exact dramCovered_surf_access (.inl ⟨sp, hKern⟩) (hFpK.1 0 hWfK.1 0 hWfK.2.1 0 hWfK.2.2.1)
        | _ => simp [opKernTarget?] at hKern
    | s2 _ =>
      rcases hRead with ⟨sp, hSrc2⟩
      cases op with
      | twoSrc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        simp only [opSrc2Target?, Option.some.injEq] at hSrc2
        exact dramCovered_surf_access (.inl ⟨sp, hSrc2⟩) (hFpK.2.2.2.2.1 (by rw [hSrc2]; intro hc; cases hc))
      | _ => simp [opSrc2Target?] at hSrc2
    | c _ | r _ => exact False.elim hRead

private theorem taskOp_writeOutput_dramAccess
    {info : HwxInfo} {ops : Array DecodedTaskOp} {fps : Array VerifiedTaskFootprint}
    {out0 : ValidatedSurface} {m : MicroOp}
    (hSz : ops.size = fps.size)
    (hWf : ∀ t (ht : t < ops.size), DecodedTaskOpWf ops[t])
    (hFp : ∀ t (ht : t < ops.size), TaskOpWithinFootprint info (mySurfRes info) t ops[t] (fps[t]'(hSz ▸ ht)))
    (hWrite : microWritesOutputAddr ops out0.sect.addr m) :
    ∃ (hi : m.task < fps.size), m = .r m.task ∧
      ∃ b ∈ fps[m.task].dramAccesses.toList, ∃ nm,
        b.resource = .surface (surfaceIndexOf info out0) nm ∧ b.isWrite = true := by
  unfold microWritesOutputAddr at hWrite
  cases hOp : ops[m.task]? with
  | none => simp [hOp] at hWrite
  | some op =>
    simp only [hOp] at hWrite
    obtain ⟨hLt, hOpEq⟩ := array_getElem?_some_elim hOp
    have hFpI := hOpEq ▸ hFp m.task hLt
    have hWfI := hOpEq ▸ hWf m.task hLt
    cases m with
    | r _ =>
      rcases hWrite with ⟨sp, hDst⟩
      refine ⟨hSz ▸ hLt, rfl, ?_⟩
      cases op with
      | twoSrc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        simp only [opDstTarget] at hDst
        exact dramCovered_surf_access (.inr ⟨sp, hDst⟩) (hFpI.2.2.2.2.2.2.2.1 (by rw [hDst]; intro hc; cases hc))
      | neMatmul b m k n _ _ _ dst _ _ =>
        simp only [opDstTarget] at hDst
        have hNeL2 : dst.target ≠ .l2 := by rw [hDst]; intro hc; cases hc
        have hBase64 : dst.base % 64 = 0 := hWfI.2.2.2.2.2.2.1.1
        have hIsL2F : dst.isL2 = false := by
          have hRest := hWfI.2.2.2.2.2.2.1.2
          cases hl : dst.isL2 with
          | false => rfl
          | true => simp [hl] at hRest; exact absurd hRest.1 hNeL2
        have hTouch : neMatmulDstTouchesCell dst b m n (dst.base / 2) := by
          unfold neMatmulDstTouchesCell
          simp only [hIsL2F, Bool.false_eq_true, ↓reduceIte]
          have h2Base : 2 * (dst.base / 2) = dst.base := by omega
          rw [h2Base, Nat.sub_self, Nat.zero_div, Nat.zero_mod, Nat.zero_div, Nat.zero_mod]
          have hAlignPos : 0 < alignUp (2 * n) 64 := by
            have := alignUp64_ge_mf (2 * n); have := hWfI.2.2.2.1; omega
          exact ⟨Nat.le_refl _, hWfI.1, hWfI.2.1, hAlignPos⟩
        exact dramCovered_surf_access (.inr ⟨sp, hDst⟩) (hFpI.2.2.2.2.2.1 hNeL2 (dst.base / 2) hTouch)
      | _ =>
        simp only [opDstTarget] at hDst
        exact dramCovered_surf_access (.inr ⟨sp, hDst⟩) (hFpI.2.2.2.2.1 (by rw [hDst]; intro hc; cases hc))
    | s1 _ | s2 _ | c _ => exact False.elim hWrite

/-- Every complete concurrent trace of a donation-validated HWX program executes every read of
    the donated input surface strictly before every write to the aliased output surface. -/
private theorem donated_no_read_after_write
    {info : HwxInfo} {ops : Array DecodedTaskOp} {fps : Array VerifiedTaskFootprint}
    {inS out0 : ValidatedSurface} {tr : List MicroOp} {stEnd : ConcState}
    (hSz : ops.size = fps.size)
    (hWf : ∀ t (ht : t < ops.size), DecodedTaskOpWf ops[t])
    (hFp : ∀ t (ht : t < ops.size), TaskOpWithinFootprint info (mySurfRes info) t ops[t] (fps[t]'(hSz ▸ ht)))
    (hAllHB : ∀ k i (hk : k < fps.size) (hi : i < fps.size),
      (∃ a ∈ fps[k].dramAccesses.toList, ∃ nm,
        a.resource = .surface (surfaceIndexOf info inS) nm ∧ a.isWrite = false) →
      (∃ b ∈ fps[i].dramAccesses.toList, ∃ nm',
        b.resource = .surface (surfaceIndexOf info out0) nm' ∧ b.isWrite = true) →
      k < i ∧ reachB (buildHBReachTables fps).1 k i = true)
    (hTr : ConcTrace fps initConcState tr stEnd) :
    NoReadAfterWrite ops inS.sect.addr out0.sect.addr tr := by
  intro trPre trSuf mW hEq hW mR hInSuf hR
  obtain ⟨hi, hMW, hWriteAcc⟩ := taskOp_writeOutput_dramAccess hSz hWf hFp hW
  obtain ⟨hk, hReadAcc⟩ := taskOp_readInput_dramAccess hSz hWf hFp hR
  have hHB : HappensBefore fps mR.task mW.task :=
    (Vane.Proofs.buildHBReachTables_hb_iff fps mR.task mW.task hi).mp
      (hAllHB mR.task mW.task hk hi hReadAcc hWriteAcc).2
  rw [hMW] at hEq
  exact concTrace_hb_all_before_r hTr hHB mR rfl trPre trSuf hEq hInSuf

-- ============================================================================
-- 5. Empty Donations Case (`donations = []`)
-- ============================================================================

theorem syncDonatedInputs_nil (prog : ProgState) :
    syncDonatedInputs [] prog = prog := by
  cases prog
  simp only [syncDonatedInputs, List.find?_nil, ProgState.mk.injEq, and_true]
  exact Array.ext (by simp) (by intro _ _ _; simp)

private theorem evalMicroTrace_donated_nil (ops : Array DecodedTaskOp) :
    ∀ (tr : List MicroOp) (s : MicroProgState),
      evalMicroTrace (donatedMicroStep ops) tr { base := s, donations := [] } =
        (evalMicroTrace (machineMicroStep ops) tr s).map (fun s' => { base := s', donations := [] })
  | [], _ => rfl
  | m :: rest, s => by
    simp only [evalMicroTrace, donatedMicroStep, bind, Except.bind, pure, Except.pure]
    cases machineMicroStep ops m s with
    | error _ => rfl
    | ok s' =>
      cases m <;> simpa [syncDonatedInputs_nil] using evalMicroTrace_donated_nil ops rest s'

/-- With an empty donation list, `runProgramConcurrentDonated` is identical to `runProgramConcurrent`. -/
theorem runProgramConcurrentDonated_nil
    (hwx : ByteArray) (info : HwxInfo) (inputs : Array (Machine.Surface UInt16))
    (tr : List MicroOp) :
    runProgramConcurrentDonated hwx info [] inputs tr =
      runProgramConcurrent hwx info inputs tr := by
  unfold runProgramConcurrentDonated runProgramConcurrent
  cases readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat with
  | error _ => rfl
  | ok text =>
    dsimp only [bind, Except.bind]
    cases decodeTaskStream info.target text with
    | error _ => rfl
    | ok tasks =>
      dsimp only [bind, Except.bind]
      split; · rfl
      split; · rfl
      split; · rfl
      split; · rfl
      split; · rfl
      cases decodeProgramOps hwx info tasks with
      | error _ => rfl
      | ok ops =>
        dsimp only [bind, Except.bind, pure, Except.pure]
        simp only [List.find?_nil]
        have hInitOut :
            (Array.ofFn (n := (info.surfaces.filter (·.direction == .output)).size) fun oi =>
              ((info.surfaces.filter (·.direction == .output))[oi],
               Array.replicate ((info.surfaces.filter (·.direction == .output))[oi].span.toNat / 2) (none : Option UInt16))) =
            (info.surfaces.filter (·.direction == .output)).map
              (fun s => (s, Array.replicate (s.span.toNat / 2) none)) :=
          Array.ext (by simp) (by intro _ _ _; simp)
        rw [hInitOut, evalMicroTrace_donated_nil]
        cases evalMicroTrace (machineMicroStep ops) tr _ <;> rfl

-- ============================================================================
-- 6. Lockstep Simulation for Single Donation `[(inIdx, 0)]`
-- ============================================================================

/-- Lockstep simulation relation between aliased-BO state `d` and non-donated state `m`
    for a single donation `(inIdx, 0)` where `ins[inIdx]` and `out0` share a mutable buffer
    initialized to `yInit = inputs[inIdx]`. -/
private structure DonSimRel
    (ins : Array ValidatedSurface) (inIdx : Nat) (out0 : ValidatedSurface)
    (yInit : Surface UInt16) (outWritten : Bool) (W : Nat → Prop)
    (d : DonatedMicroState) (m : MicroProgState) : Prop where
  donEq : d.donations = [(inIdx, 0)]
  l2Eq : d.base.prog.l2 = m.prog.l2
  scratchEq : d.base.prog.scratch = m.prog.scratch
  src1Eq : d.base.src1Buf = m.src1Buf
  src2Eq : d.base.src2Buf = m.src2Buf
  resEq : d.base.resBuf = m.resBuf
  inSzM : m.prog.inputs.size = ins.size
  inSzD : d.base.prog.inputs.size = ins.size
  inSurfM : ∀ j (hj : j < ins.size), (m.prog.inputs[j]'(inSzM ▸ hj)).1 = ins[j]
  inSurfD : ∀ j (hj : j < ins.size), (d.base.prog.inputs[j]'(inSzD ▸ hj)).1 = ins[j]
  inAgreeNe : ∀ j (hj : j < ins.size), j ≠ inIdx →
    d.base.prog.inputs[j]'(inSzD ▸ hj) = m.prog.inputs[j]'(inSzM ▸ hj)
  inAgreeBefore : outWritten = false → d.base.prog.inputs = m.prog.inputs
  inInitVal : ∀ (hin : inIdx < ins.size), (m.prog.inputs[inIdx]'(inSzM ▸ hin)).2 = yInit
  outShape : ∃ yD yM,
    d.base.prog.outputs = #[(out0, yD)] ∧
    m.prog.outputs = #[(out0, yM)] ∧
    yD.size = yM.size ∧
    yInit.size ≤ yM.size ∧
    (outWritten = false → yD = yInit) ∧
    (∀ idx, (W idx → yD.getD idx none = yM.getD idx none) ∧
            (¬ W idx → yM.getD idx none = none ∧ yD.getD idx none = yInit.getD idx none))

private theorem array_find?_eq_of_agree_except
    {ins : Array ValidatedSurface} {inIdx : Nat} {a b : Array (ValidatedSurface × Surface UInt16)}
    {addr : UInt64}
    (hin : inIdx < ins.size)
    (hNe : addr ≠ ins[inIdx].sect.addr)
    (haSz : a.size = ins.size) (hbSz : b.size = ins.size)
    (ha1 : ∀ j (hj : j < ins.size), (a[j]'(haSz ▸ hj)).1 = ins[j])
    (hb1 : ∀ j (hj : j < ins.size), (b[j]'(hbSz ▸ hj)).1 = ins[j])
    (hAgree : ∀ j (hj : j < ins.size), j ≠ inIdx → a[j]'(haSz ▸ hj) = b[j]'(hbSz ▸ hj)) :
    a.find? (fun p => p.1.sect.addr == addr) = b.find? (fun p => p.1.sect.addr == addr) := by
  have hList : ∀ (k : Nat) (hk : k ≤ ins.size),
      (a.toList.drop k).find? (fun p => p.1.sect.addr == addr) =
      (b.toList.drop k).find? (fun p => p.1.sect.addr == addr) := by
    intro k hk
    induction hRem : ins.size - k generalizing k with
    | zero =>
      have hkEq : k = ins.size := by omega
      subst hkEq
      have haD : a.toList.drop ins.size = [] := by rw [List.drop_eq_nil_iff]; simp [haSz]
      have hbD : b.toList.drop ins.size = [] := by rw [List.drop_eq_nil_iff]; simp [hbSz]
      rw [haD, hbD]
    | succ r ih =>
      have hkLt : k < ins.size := by omega
      have haDrop : a.toList.drop k = a[k]'(haSz ▸ hkLt) :: a.toList.drop (k + 1) :=
        List.drop_eq_getElem_cons (by simp [haSz, hkLt])
      have hbDrop : b.toList.drop k = b[k]'(hbSz ▸ hkLt) :: b.toList.drop (k + 1) :=
        List.drop_eq_getElem_cons (by simp [hbSz, hkLt])
      rw [haDrop, hbDrop, List.find?_cons, List.find?_cons]
      have hPA : ((a[k]'(haSz ▸ hkLt)).1.sect.addr == addr) = (ins[k].sect.addr == addr) := by rw [ha1 k hkLt]
      have hPB : ((b[k]'(hbSz ▸ hkLt)).1.sect.addr == addr) = (ins[k].sect.addr == addr) := by rw [hb1 k hkLt]
      rw [hPA, hPB]
      by_cases hEq : k = inIdx
      · subst hEq
        have hF : (ins[k].sect.addr == addr) = false := by simp [beq_eq_false_iff_ne, Ne.symm hNe]
        rw [hF]; exact ih (k + 1) (by omega) (by omega)
      · cases ins[k].sect.addr == addr with
        | true => rw [hAgree k hkLt hEq]
        | false => exact ih (k + 1) (by omega) (by omega)
  rw [← Array.find?_toList, ← Array.find?_toList]
  simpa using hList 0 (Nat.zero_le _)

private theorem donSim_readBuf_eq
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState} {tgt : MemTarget}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hNotOut : ∀ a sp, tgt ≠ .outputSurf a sp)
    (hGuard : outWritten = true → ∀ sp, tgt ≠ .inputSurf ins[inIdx].sect.addr sp) :
    d.base.prog.readBuf tgt = m.prog.readBuf tgt := by
  cases tgt with
  | l2 => simp [ProgState.readBuf, hSim.l2Eq]
  | scratch _ => simp [ProgState.readBuf, hSim.scratchEq]
  | outputSurf a sp => exact False.elim (hNotOut a sp rfl)
  | inputSurf addr sp =>
    simp only [ProgState.readBuf]
    cases hW : outWritten with
    | false => rw [hSim.inAgreeBefore hW]
    | true =>
      have hNe : addr ≠ ins[inIdx].sect.addr := fun hc => hGuard hW sp (by rw [hc])
      rw [array_find?_eq_of_agree_except hin hNe hSim.inSzD hSim.inSzM
            hSim.inSurfD hSim.inSurfM hSim.inAgreeNe]

private theorem syncDonatedInputs_single_props
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yD : Surface UInt16} {prog : ProgState}
    (hin : inIdx < ins.size)
    (hSz : prog.inputs.size = ins.size)
    (hOut : prog.outputs = #[(out0, yD)]) :
    let prog' := syncDonatedInputs [(inIdx, 0)] prog
    prog'.outputs = prog.outputs ∧
    prog'.l2 = prog.l2 ∧
    prog'.scratch = prog.scratch ∧
    prog'.inputs.size = ins.size ∧
    (∀ j (hj : j < ins.size), (prog'.inputs[j]'(by simp [prog', syncDonatedInputs, hSz]; exact hj)).1 =
      (prog.inputs[j]'(hSz ▸ hj)).1) ∧
    (∀ j (hj : j < ins.size), j ≠ inIdx →
      prog'.inputs[j]'(by simp [prog', syncDonatedInputs, hSz]; exact hj) = prog.inputs[j]'(hSz ▸ hj)) ∧
    (prog'.inputs[inIdx]'(by simp [prog', syncDonatedInputs, hSz]; exact hin) =
      ((prog.inputs[inIdx]'(hSz ▸ hin)).1, yD)) := by
  have hOutSz : prog.outputs.size = 1 := by simp [hOut]
  refine ⟨rfl, rfl, rfl, by simp [syncDonatedInputs, hSz], ?_, ?_, by simp [syncDonatedInputs, hOut]⟩
  · intro j hj
    simp only [syncDonatedInputs, Array.getElem_ofFn, List.find?_cons, List.find?_nil, hOutSz]
    by_cases hEq : inIdx == j <;> simp [hEq]
  · intro j hj hNe
    simp [syncDonatedInputs, hOutSz, Ne.symm hNe]

private theorem syncDonatedInputs_single_noop
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {prog : ProgState}
    (hin : inIdx < ins.size)
    (hSz : prog.inputs.size = ins.size)
    (hOut : prog.outputs = #[(out0, yInit)])
    (hInVal : (prog.inputs[inIdx]'(hSz ▸ hin)).2 = yInit) :
    syncDonatedInputs [(inIdx, 0)] prog = prog := by
  have hP := syncDonatedInputs_single_props hin hSz hOut
  cases prog with
  | mk inputs outputs l2 scratch =>
    unfold syncDonatedInputs; dsimp only; congr 1
    apply Array.ext (by simp)
    intro j hj1 _
    have hj : j < ins.size := by simpa [hSz] using hj1
    by_cases hEq : j = inIdx
    · subst hEq
      exact hP.2.2.2.2.2.2.trans (Prod.ext rfl hInVal.symm)
    · exact hP.2.2.2.2.2.1 j hj hEq

/-- Syncing `[(inIdx, 0)]` after an update that preserves `outputs` (e.g. `l2`, `scratch`, or no-op)
    preserves `DonSimRel` with the same `outWritten` and `W`. -/
private theorem donSim_sync_sameOut
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (scratch' : Surface UInt16) :
    DonSimRel ins inIdx out0 yInit outWritten W
      { base := { prog := syncDonatedInputs d.donations { d.base.prog with scratch := scratch' },
                  src1Buf := d.base.src1Buf, src2Buf := d.base.src2Buf, resBuf := d.base.resBuf }
        donations := d.donations }
      { prog := { m.prog with scratch := scratch' },
        src1Buf := m.src1Buf, src2Buf := m.src2Buf, resBuf := m.resBuf } := by
  obtain ⟨yD, yM, hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ := hSim.outShape
  let progD1 : ProgState := { d.base.prog with scratch := scratch' }
  have hSP := syncDonatedInputs_single_props (prog := progD1) hin hSim.inSzD hOutD
  rw [hSim.donEq]
  exact
    { donEq := rfl
      l2Eq := hSP.2.1.trans hSim.l2Eq
      scratchEq := hSP.2.2.1
      src1Eq := hSim.src1Eq
      src2Eq := hSim.src2Eq
      resEq := hSim.resEq
      inSzM := hSim.inSzM
      inSzD := hSP.2.2.2.1
      inSurfM := hSim.inSurfM
      inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
      inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
      inAgreeBefore := fun hF => by
        have hInEq := hSim.inAgreeBefore hF
        have hNoop : syncDonatedInputs [(inIdx, 0)] progD1 = progD1 :=
          syncDonatedInputs_single_noop (prog := progD1) hin hSim.inSzD (hYBefore hF ▸ hOutD)
            (by simp only [progD1, hInEq]; exact hSim.inInitVal hin)
        rw [hNoop]; exact hInEq
      inInitVal := hSim.inInitVal
      outShape := ⟨yD, yM, hSP.1.trans hOutD, hOutM, hYSz, hYInitLe, hYBefore, hYCells⟩ }

/-- Syncing `[(inIdx, 0)]` on an unmodified `d.base.prog` preserves `DonSimRel`. -/
private theorem donSim_sync_noop
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m) :
    DonSimRel ins inIdx out0 yInit outWritten W
      { base := { prog := syncDonatedInputs d.donations d.base.prog,
                  src1Buf := d.base.src1Buf, src2Buf := d.base.src2Buf, resBuf := d.base.resBuf }
        donations := d.donations } m := by
  have h := donSim_sync_sameOut hin hSim d.base.prog.scratch
  have hM : MicroProgState.mk { m.prog with scratch := d.base.prog.scratch }
      m.src1Buf m.src2Buf m.resBuf = m := by rw [hSim.scratchEq]
  exact hM ▸ h

/-- Syncing `[(inIdx, 0)]` after an output-surface write producing `(yD', yM')` yields
    `DonSimRel` with `outWritten = true` and updated written-cell predicate `W'`. -/
private theorem donSim_sync_newOut
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit yD' yM' : Surface UInt16} {outWritten : Bool} {W W' : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hSz' : yD'.size = yM'.size)
    (hLe' : yInit.size ≤ yM'.size)
    (hCells' : ∀ idx, (W' idx → yD'.getD idx none = yM'.getD idx none) ∧
                      (¬ W' idx → yM'.getD idx none = none ∧ yD'.getD idx none = yInit.getD idx none)) :
    DonSimRel ins inIdx out0 yInit true W'
      { base := { prog := syncDonatedInputs d.donations { d.base.prog with outputs := #[(out0, yD')] },
                  src1Buf := d.base.src1Buf, src2Buf := d.base.src2Buf, resBuf := d.base.resBuf }
        donations := d.donations }
      { prog := { m.prog with outputs := #[(out0, yM')] },
        src1Buf := m.src1Buf, src2Buf := m.src2Buf, resBuf := m.resBuf } := by
  let progD1 : ProgState := { d.base.prog with outputs := #[(out0, yD')] }
  have hSP := syncDonatedInputs_single_props (prog := progD1) hin hSim.inSzD rfl
  rw [hSim.donEq]
  exact
    { donEq := rfl
      l2Eq := hSP.2.1.trans hSim.l2Eq
      scratchEq := hSP.2.2.1.trans hSim.scratchEq
      src1Eq := hSim.src1Eq
      src2Eq := hSim.src2Eq
      resEq := hSim.resEq
      inSzM := hSim.inSzM
      inSzD := hSP.2.2.2.1
      inSurfM := hSim.inSurfM
      inSurfD := fun j hj => (hSP.2.2.2.2.1 j hj).trans (hSim.inSurfD j hj)
      inAgreeNe := fun j hj hne => (hSP.2.2.2.2.2.1 j hj hne).trans (hSim.inAgreeNe j hj hne)
      inAgreeBefore := fun hF => by cases hF
      inInitVal := hSim.inInitVal
      outShape := ⟨yD', yM', hSP.1, rfl, hSz', hLe', (fun hF => by cases hF), hCells'⟩ }

/-- Generic cell-invariant preservation for all four `write*Region` surface updaters. -/
private theorem array_ofFn_write_donSim_step {α : Type}
    {yD yM yInit : Surface UInt16} {endCell : Nat}
    {coord : Nat → Option α} {inRow : Nat → Bool} {outVal : α → Option UInt16} {W : Nat → Prop}
    (hSzEq : yD.size = yM.size)
    (hInitLe : yInit.size ≤ yM.size)
    (hCells : ∀ idx, (W idx → yD.getD idx none = yM.getD idx none) ∧
                     (¬ W idx → yM.getD idx none = none ∧ yD.getD idx none = yInit.getD idx none)) :
    let upd (buf : Surface UInt16) : Surface UInt16 :=
      Array.ofFn (n := max buf.size endCell) fun i =>
        match coord i.val with
        | some c => outVal c
        | none => if inRow i.val then none else buf.getD i.val none
    let W' : Nat → Prop := fun idx => W idx ∨ (coord idx).isSome = true ∨ inRow idx = true
    (upd yD).size = (upd yM).size ∧
    yInit.size ≤ (upd yM).size ∧
    (∀ idx, (W' idx → (upd yD).getD idx none = (upd yM).getD idx none) ∧
            (¬ W' idx → (upd yM).getD idx none = none ∧ (upd yD).getD idx none = yInit.getD idx none)) := by
  intro upd W'
  refine ⟨by simp [upd, hSzEq], by simp [upd]; omega, fun idx => ?_⟩
  have hGet (buf : Surface UInt16) (hB : buf.size = yM.size) :
      (upd buf).getD idx none =
        if idx < max yM.size endCell then
          match coord idx with
          | some c => outVal c
          | none => if inRow idx then none else buf.getD idx none
        else none := by
    dsimp only [upd]
    rw [hB]
    by_cases hlt : idx < max yM.size endCell <;> simp [Array.getD, hlt]
  rw [hGet yD hSzEq, hGet yM rfl]
  constructor
  · intro hW'
    by_cases hlt : idx < max yM.size endCell
    · simp only [hlt, ↓reduceIte]
      cases hc : coord idx with
      | some _ => rfl
      | none =>
        cases hr : inRow idx with
        | true => rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases hW' with hW | hSome | hRow
          · exact (hCells idx).1 hW
          · simp [hc] at hSome
          · simp [hr] at hRow
    · simp [hlt]
  · intro hNotW'
    have hNotW : ¬ W idx := fun h => hNotW' (.inl h)
    have hCoordNone : coord idx = none := by
      cases hc : coord idx with
      | none => rfl
      | some _ => exact False.elim (hNotW' (.inr (.inl (by simp [hc]))))
    have hRowFalse : inRow idx = false := by
      cases hr : inRow idx with
      | false => rfl
      | true => exact False.elim (hNotW' (.inr (.inr hr)))
    by_cases hlt : idx < max yM.size endCell
    · simp only [hlt, ↓reduceIte, hCoordNone, hRowFalse, Bool.false_eq_true]
      exact (hCells idx).2 hNotW
    · simp only [hlt, ↓reduceIte]
      have hInitNone : yInit.getD idx none = none := by
        simp [Array.getD, show ¬(idx < yInit.size) by omega]
      exact ⟨trivial, hInitNone.symm⟩

/-- Unified `.r t` simulation step shared across all four `ProgState.write*Buf` variants
    (`writeBuf`, `writePeRedBuf`, `writeNeViewBuf`, `writeNeMatmulBuf`). -/
private theorem donSim_r_generic {α : Type}
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    {t : Nat} {tgt : MemTarget} {Q : Prop}
    (writeProg : ProgState → MemTarget → (Nat → Nat → Nat → Option UInt16) → Except String ProgState)
    (upd : (Nat → Nat → Nat → Option UInt16) → Surface UInt16 → Surface UInt16)
    (endCell : Nat)
    (coord : Nat → Option α)
    (inRow : Nat → Bool)
    (mkVal : (Nat → Nat → Nat → Option UInt16) → α → Option UInt16)
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hUpd : ∀ outVal buf, upd outVal buf =
      Array.ofFn (n := max buf.size endCell) fun i =>
        match coord i.val with
        | some c => mkVal outVal c
        | none => if inRow i.val then none else buf.getD i.val none)
    (hWriteSpec : ∀ (st : ProgState) (outVal : Nat → Nat → Nat → Option UInt16),
      match (generalizing := false) tgt with
      | .inputSurf _ _ => ∃ e, writeProg st tgt outVal = .error e
      | .scratch _ => writeProg st tgt outVal = .ok { st with scratch := upd outVal st.scratch }
      | .outputSurf addr _ =>
        if st.outputs.any (fun q => q.1.sect.addr == addr) then
          writeProg st tgt outVal = .ok { st with
            outputs := st.outputs.map fun q => if q.1.sect.addr == addr then (q.1, upd outVal q.2) else q }
        else ∃ e, writeProg st tgt outVal = .error e
      | .l2 => True)
    (hQ : (∃ sp, tgt = .outputSurf out0.sect.addr sp) → Q) :
    let stepM : Except String MicroProgState :=
      match (generalizing := false) tgt with
      | .l2 => .ok m
      | tgt' =>
        match m.resBuf t with
        | none => .error microOpErr
        | some outVal =>
          match writeProg m.prog tgt' outVal with
          | .error _ => .error microOpErr
          | .ok prog' => .ok { m with prog := prog' }
    let stepD : Except String DonatedMicroState :=
      (match (generalizing := false) tgt with
        | .l2 => .ok d.base
        | tgt' =>
          match d.base.resBuf t with
          | none => .error microOpErr
          | some outVal =>
            match writeProg d.base.prog tgt' outVal with
            | .error _ => .error microOpErr
            | .ok prog' => .ok { d.base with prog := prog' }) >>= fun base' =>
      pure { d with base := { base' with prog := syncDonatedInputs d.donations base'.prog } }
    match stepM with
    | .error e => stepD = .error e
    | .ok m' =>
      ∃ d' outWritten' W',
        stepD = .ok d' ∧
        DonSimRel ins inIdx out0 yInit outWritten' W' d' m' ∧
        (outWritten' = true → outWritten = true ∨ Q) := by
  dsimp only
  obtain ⟨yD, yM, hOutD, hOutM, hYSz, hYInitLe, _, hYCells⟩ := hSim.outShape
  have hResAt : d.base.resBuf t = m.resBuf t := congrFun hSim.resEq t
  cases tgt with
  | l2 =>
    simp only [bind, Except.bind, pure, Except.pure]
    exact ⟨_, outWritten, W, rfl, donSim_sync_noop hin hSim, fun h => .inl h⟩
  | inputSurf a sp =>
    rw [hResAt]
    cases m.resBuf t with
    | none => rfl
    | some outVal =>
      obtain ⟨eM, hEM⟩ := hWriteSpec m.prog outVal
      obtain ⟨eD, hED⟩ := hWriteSpec d.base.prog outVal
      simp [hEM, hED, bind, Except.bind]
  | scratch sp =>
    rw [hResAt]
    cases m.resBuf t with
    | none => rfl
    | some outVal =>
      have hWM := hWriteSpec m.prog outVal
      have hWD := hWriteSpec d.base.prog outVal
      simp only [hWM, hWD, bind, Except.bind, pure, Except.pure, hSim.scratchEq]
      exact ⟨_, outWritten, W, rfl, donSim_sync_sameOut hin hSim _, fun h => .inl h⟩
  | outputSurf addr sp =>
    rw [hResAt]
    cases m.resBuf t with
    | none => rfl
    | some outVal =>
      have hSpecM := hWriteSpec m.prog outVal
      have hSpecD := hWriteSpec d.base.prog outVal
      dsimp only at hSpecM hSpecD
      rw [hOutM] at hSpecM; rw [hOutD] at hSpecD
      have hAnyM : (#[(out0, yM)].any fun q => q.1.sect.addr == addr) = (out0.sect.addr == addr) := by simp
      have hAnyD : (#[(out0, yD)].any fun q => q.1.sect.addr == addr) = (out0.sect.addr == addr) := by simp
      rw [hAnyM] at hSpecM; rw [hAnyD] at hSpecD
      by_cases hAddr : (out0.sect.addr == addr) = true
      · simp only [hAddr, ↓reduceIte] at hSpecM hSpecD
        have hAddrEq : addr = out0.sect.addr := (beq_iff_eq.mp hAddr).symm
        have hMap (y : Surface UInt16) :
            (#[(out0, y)].map fun q => if (q.1.sect.addr == addr) = true then (q.1, upd outVal q.2) else q) =
              #[(out0, upd outVal y)] :=
          Array.ext (by simp) (by intro i hi _; have : i = 0 := by simp at hi; omega
                                  subst this; simp [hAddrEq])
        rw [hMap yM] at hSpecM; rw [hMap yD] at hSpecD
        simp only [hSpecM, hSpecD, bind, Except.bind, pure, Except.pure]
        have hWR := array_ofFn_write_donSim_step (endCell := endCell) (coord := coord)
          (inRow := inRow) (outVal := mkVal outVal) hYSz hYInitLe hYCells
        dsimp only at hWR
        rw [← hUpd outVal yD, ← hUpd outVal yM] at hWR
        exact ⟨_, true, _, rfl, donSim_sync_newOut hin hSim hWR.1 hWR.2.1 hWR.2.2,
          fun _ => .inr (hQ ⟨sp, hAddrEq ▸ rfl⟩)⟩
      · simp only [hAddr] at hSpecM hSpecD
        rcases hSpecM with ⟨eM, hEM⟩; rcases hSpecD with ⟨eD, hED⟩
        simp [hEM, hED, bind, Except.bind]

/-- Specialization of `donSim_r_generic` for `ProgState.writeBuf` (shared across 6 `DecodedTaskOp` kinds). -/
private theorem donSim_r_writeBuf
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    {t c h w : Nat} {dst : MemRegion} {Q : Prop}
    (hin : inIdx < ins.size)
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hQ : (∃ sp, dst.target = .outputSurf out0.sect.addr sp) → Q) :
    let stepM : Except String MicroProgState :=
      match dst.target with
      | .l2 => .ok m
      | tgt =>
        match m.resBuf t with
        | none => .error microOpErr
        | some outVal =>
          match m.prog.writeBuf tgt dst.port c h w outVal with
          | .error _ => .error microOpErr
          | .ok prog' => .ok { m with prog := prog' }
    let stepD : Except String DonatedMicroState :=
      (match dst.target with
        | .l2 => .ok d.base
        | tgt =>
          match d.base.resBuf t with
          | none => .error microOpErr
          | some outVal =>
            match d.base.prog.writeBuf tgt dst.port c h w outVal with
            | .error _ => .error microOpErr
            | .ok prog' => .ok { d.base with prog := prog' }) >>= fun base' =>
      pure { d with base := { base' with prog := syncDonatedInputs d.donations base'.prog } }
    match stepM with
    | .error e => stepD = .error e
    | .ok m' =>
      ∃ d' outWritten' W',
        stepD = .ok d' ∧
        DonSimRel ins inIdx out0 yInit outWritten' W' d' m' ∧
        (outWritten' = true → outWritten = true ∨ Q) :=
  donSim_r_generic (t := t) (tgt := dst.target) (Q := Q)
    (fun st tgt' v => st.writeBuf tgt' dst.port c h w v)
    (fun v buf => writeRegion buf dst.port c h w (dst.port.extent c h w) v)
    ((dst.port.base + dst.port.extent c h w) / 2)
    (fun i => dst.port.coordOf c h w (2 * i))
    (fun i => dst.port.inWrittenRow c h w (dst.port.extent c h w) (2 * i))
    (fun v x => v x.1 x.2.1 x.2.2)
    hin hSim
    (fun outVal buf => by
      unfold writeRegion; congr 1; funext i; cases dst.port.coordOf c h w (2 * i.val) <;> rfl)
    (fun st outVal => by
      cases hT : dst.target with
      | l2 => trivial
      | inputSurf _ _ => exact ⟨_, rfl⟩
      | scratch _ => rfl
      | outputSurf addr _ =>
        simp only [ProgState.writeBuf]
        split
        · rfl
        · exact ⟨_, rfl⟩)
    hQ

/-- Helper for `.s1` / `.s2` / `.c` updates that only modify `l2`, `src1Buf`, `src2Buf`, `resBuf`. -/
private theorem donSim_preserve_nonIO
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState}
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (l2' : Surface UInt16)
    (s1' s2' r' : Nat → Option (Nat → Nat → Nat → Option UInt16)) :
    DonSimRel ins inIdx out0 yInit outWritten W
      { d with base := { prog := { d.base.prog with l2 := l2' }, src1Buf := s1', src2Buf := s2', resBuf := r' } }
      { prog := { m.prog with l2 := l2' }, src1Buf := s1', src2Buf := s2', resBuf := r' } :=
  { donEq := hSim.donEq, l2Eq := rfl, scratchEq := hSim.scratchEq
    src1Eq := rfl, src2Eq := rfl, resEq := rfl
    inSzM := hSim.inSzM, inSzD := hSim.inSzD
    inSurfM := hSim.inSurfM, inSurfD := hSim.inSurfD
    inAgreeNe := hSim.inAgreeNe, inAgreeBefore := hSim.inAgreeBefore
    inInitVal := hSim.inInitVal, outShape := hSim.outShape }

/-- Branching non-IO update helper for `.s1` / `.s2` `if !allCoords ...` checks. -/
private theorem donSim_ite_nonIO
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {yInit : Surface UInt16} {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState} {Q : Prop}
    {c : Bool} {l2D l2M : Surface UInt16}
    {s1D s1M s2D s2M rD rM : Nat → Option (Nat → Nat → Nat → Option UInt16)}
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hl2 : l2D = l2M) (hs1 : s1D = s1M) (hs2 : s2D = s2M) (hr : rD = rM) :
    match (if c = true then (Except.error microOpErr : Except String MicroProgState)
           else Except.ok { prog := { m.prog with l2 := l2M }, src1Buf := s1M, src2Buf := s2M, resBuf := rM }) with
    | .error e =>
      ((if c = true then (Except.error microOpErr : Except String MicroProgState)
        else Except.ok { prog := { d.base.prog with l2 := l2D }, src1Buf := s1D, src2Buf := s2D, resBuf := rD }) >>= fun base' =>
        pure { d with base := base' }) = .error e
    | .ok m' =>
      ∃ d' outWritten' W',
        ((if c = true then (Except.error microOpErr : Except String MicroProgState)
          else Except.ok { prog := { d.base.prog with l2 := l2D }, src1Buf := s1D, src2Buf := s2D, resBuf := rD }) >>= fun base' =>
          pure { d with base := base' }) = .ok d' ∧
        DonSimRel ins inIdx out0 yInit outWritten' W' d' m' ∧
        (outWritten' = true → outWritten = true ∨ Q) := by
  subst hl2 hs1 hs2 hr
  cases c with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure]
    exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => .inl h⟩

/-- Single micro-op simulation step between `donatedMicroStep` and `machineMicroStep`. -/
private theorem donSim_step
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {ops : Array DecodedTaskOp} {yInit : Surface UInt16}
    {outWritten : Bool} {W : Nat → Prop}
    {d : DonatedMicroState} {m : MicroProgState} {opM : MicroOp}
    (hin : inIdx < ins.size)
    (hWf : ∀ t (ht : t < ops.size), DecodedTaskOpWf ops[t])
    (hSim : DonSimRel ins inIdx out0 yInit outWritten W d m)
    (hNoRead : outWritten = true → ¬ microReadsInputAddr ops ins[inIdx].sect.addr opM) :
    match machineMicroStep ops opM m with
    | .error e => donatedMicroStep ops opM d = .error e
    | .ok m' =>
      ∃ d' outWritten' W',
        donatedMicroStep ops opM d = .ok d' ∧
        DonSimRel ins inIdx out0 yInit outWritten' W' d' m' ∧
        (outWritten' = true → outWritten = true ∨ microWritesOutputAddr ops out0.sect.addr opM) := by
  unfold donatedMicroStep machineMicroStep
  cases hOp : ops[opM.task]? with
  | none =>
    simp only [bind, Except.bind, pure, Except.pure]
    cases opM with
    | s1 _ | s2 _ | c _ => exact ⟨d, outWritten, W, rfl, hSim, fun h => .inl h⟩
    | r _ => exact ⟨_, outWritten, W, rfl, donSim_sync_noop hin hSim, fun h => .inl h⟩
  | some op =>
    obtain ⟨hLt, hOpEq⟩ := array_getElem?_some_elim hOp
    have hOpWf : DecodedTaskOpWf op := hOpEq ▸ hWf opM.task hLt
    cases op with
    | oneSrc c h w src dst srcStage? dstStage? f =>
      cases opM with
      | s1 t =>
        dsimp only
        rw [donSim_readBuf_eq hin hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.1 fun hW sp hEq =>
          hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc1Target, hEq])]
        cases m.prog.readBuf src.target with
        | error _ => rfl
        | ok _ => exact donSim_ite_nonIO hSim (by rw [hSim.l2Eq]) (by rw [hSim.src1Eq]) hSim.src2Eq hSim.resEq
      | s2 _ => exact ⟨d, outWritten, W, rfl, hSim, fun h => .inl h⟩
      | c t =>
        dsimp only; rw [hSim.src1Eq]
        cases m.src1Buf t with
        | none => rfl
        | some _ =>
          cases dst.target <;> (
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => .inl h⟩)
      | r t =>
        dsimp only
        exact donSim_r_writeBuf (t := t) (c := c) (h := h) (w := w) (dst := dst)
          (Q := microWritesOutputAddr ops out0.sect.addr (.r t)) hin hSim
          (fun hEx => by simp [microWritesOutputAddr, hOp, opDstTarget, hEx])
    | twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? bop =>
      cases opM with
      | s1 t =>
        dsimp only
        rw [donSim_readBuf_eq hin hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 fun hW sp hEq =>
          hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc1Target, hEq])]
        cases m.prog.readBuf src1.target with
        | error _ => rfl
        | ok _ => exact donSim_ite_nonIO hSim (by rw [hSim.l2Eq]) (by rw [hSim.src1Eq]) hSim.src2Eq hSim.resEq
      | s2 t =>
        dsimp only
        rw [donSim_readBuf_eq hin hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 fun hW sp hEq =>
          hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc2Target?, hEq])]
        cases m.prog.readBuf src2.target with
        | error _ => rfl
        | ok _ => exact donSim_ite_nonIO hSim (by rw [hSim.l2Eq]) hSim.src1Eq (by rw [hSim.src2Eq]) hSim.resEq
      | c t =>
        dsimp only; rw [hSim.src1Eq, hSim.src2Eq]
        cases m.src1Buf t with
        | none => rfl
        | some _ =>
          cases m.src2Buf t with
          | none => rfl
          | some _ =>
            cases dst.target <;> (
              simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.resEq]
              exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => .inl h⟩)
      | r t =>
        dsimp only
        exact donSim_r_writeBuf (t := t) (c := c) (h := h) (w := w) (dst := dst)
          (Q := microWritesOutputAddr ops out0.sect.addr (.r t)) hin hSim
          (fun hEx => by simp [microWritesOutputAddr, hOp, opDstTarget, hEx])
    | neConv cin hin' win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage? _ _ =>
      cases opM with
      | s1 t =>
        dsimp only
        rw [donSim_readBuf_eq hin hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 fun hW sp hEq =>
          hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc1Target, hEq])]
        cases m.prog.readBuf src.target with
        | error _ => rfl
        | ok _ => exact donSim_ite_nonIO hSim (by rw [hSim.l2Eq]) (by rw [hSim.src1Eq]) hSim.src2Eq hSim.resEq
      | s2 _ => exact ⟨d, outWritten, W, rfl, hSim, fun h => .inl h⟩
      | c t =>
        dsimp only; rw [hSim.src1Eq]
        cases m.src1Buf t with
        | none => rfl
        | some _ =>
          cases dst.target <;> (
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => .inl h⟩)
      | r t =>
        dsimp only
        exact donSim_r_writeBuf (t := t) (c := cout) (h := hout) (w := wout) (dst := dst)
          (Q := microWritesOutputAddr ops out0.sect.addr (.r t)) hin hSim
          (fun hEx => by simp [microWritesOutputAddr, hOp, opDstTarget, hEx])
    | pePool cin hin' win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage? =>
      cases opM with
      | s1 t =>
        dsimp only
        rw [donSim_readBuf_eq hin hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 fun hW sp hEq =>
          hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc1Target, hEq])]
        cases m.prog.readBuf src.target with
        | error _ => rfl
        | ok _ => exact donSim_ite_nonIO hSim (by rw [hSim.l2Eq]) (by rw [hSim.src1Eq]) hSim.src2Eq hSim.resEq
      | s2 _ => exact ⟨d, outWritten, W, rfl, hSim, fun h => .inl h⟩
      | c t =>
        dsimp only; rw [hSim.src1Eq]
        cases m.src1Buf t with
        | none => rfl
        | some _ =>
          cases dst.target <;> (
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => .inl h⟩)
      | r t =>
        dsimp only
        exact donSim_r_writeBuf (t := t) (c := cout) (h := hout) (w := wout) (dst := dst)
          (Q := microWritesOutputAddr ops out0.sect.addr (.r t)) hin hSim
          (fun hEx => by simp [microWritesOutputAddr, hOp, opDstTarget, hEx])
    | nePool cin hin' win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage? =>
      cases opM with
      | s1 t =>
        dsimp only
        rw [donSim_readBuf_eq hin hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 fun hW sp hEq =>
          hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc1Target, hEq])]
        cases m.prog.readBuf src.target with
        | error _ => rfl
        | ok _ => exact donSim_ite_nonIO hSim (by rw [hSim.l2Eq]) (by rw [hSim.src1Eq]) hSim.src2Eq hSim.resEq
      | s2 _ => exact ⟨d, outWritten, W, rfl, hSim, fun h => .inl h⟩
      | c t =>
        dsimp only; rw [hSim.src1Eq]
        cases m.src1Buf t with
        | none => rfl
        | some _ =>
          cases dst.target <;> (
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => .inl h⟩)
      | r t =>
        dsimp only
        exact donSim_r_writeBuf (t := t) (c := cout) (h := hout) (w := wout) (dst := dst)
          (Q := microWritesOutputAddr ops out0.sect.addr (.r t)) hin hSim
          (fun hEx => by simp [microWritesOutputAddr, hOp, opDstTarget, hEx])
    | peReduce sN sC sH sD w kind src dst srcStage? dstStage? =>
      cases opM with
      | s1 t =>
        dsimp only
        rw [donSim_readBuf_eq hin hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.1 fun hW sp hEq =>
          hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc1Target, hEq])]
        cases m.prog.readBuf src.target with
        | error _ => rfl
        | ok _ => exact donSim_ite_nonIO hSim (by rw [hSim.l2Eq]) (by rw [hSim.src1Eq]) hSim.src2Eq hSim.resEq
      | s2 _ => exact ⟨d, outWritten, W, rfl, hSim, fun h => .inl h⟩
      | c t =>
        dsimp only; rw [hSim.src1Eq]
        cases m.src1Buf t with
        | none => rfl
        | some _ =>
          cases dst.target <;> (
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => .inl h⟩)
      | r t =>
        dsimp only
        exact donSim_r_generic (t := t) (tgt := dst.target)
          (Q := microWritesOutputAddr ops out0.sect.addr (.r t))
          (fun st _ v => st.writePeRedBuf dst sN sC (fun n c => v n c 0))
          (fun v buf => writePeRedDstRegion buf dst sN sC (dst.extent sN sC) (fun n c => v n c 0))
          ((dst.base + dst.extent sN sC) / 2)
          (fun i => dst.coordOf sN sC (2 * i))
          (fun i => dst.inWrittenRow sN sC (2 * i))
          (fun v (n, c) => v n c 0)
          hin hSim
          (fun outVal buf => by unfold writePeRedDstRegion; congr 1; funext i; cases dst.coordOf sN sC (2 * i.val) <;> rfl)
          (fun st outVal => by
            cases hT : dst.target with
            | l2 => trivial
            | inputSurf _ _ => simp only [ProgState.writePeRedBuf, hT]; exact ⟨_, rfl⟩
            | scratch _ => simp only [ProgState.writePeRedBuf, hT]
            | outputSurf addr _ =>
              simp only [ProgState.writePeRedBuf, hT]
              split
              · rfl
              · exact ⟨_, rfl⟩)
          (fun hEx => by simp [microWritesOutputAddr, hOp, opDstTarget, hEx])
    | neChannelReduce cin h w kind src dst srcStage? dstStage? =>
      cases opM with
      | s1 t =>
        dsimp only
        rw [donSim_readBuf_eq hin hSim hOpWf.2.2.2.2.2.2.2.2.2.1 fun hW sp hEq =>
          hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc1Target, hEq])]
        cases m.prog.readBuf src.target with
        | error _ => rfl
        | ok _ => exact donSim_ite_nonIO hSim (by rw [hSim.l2Eq]) (by rw [hSim.src1Eq]) hSim.src2Eq hSim.resEq
      | s2 _ => exact ⟨d, outWritten, W, rfl, hSim, fun h => .inl h⟩
      | c t =>
        dsimp only; rw [hSim.src1Eq]
        cases m.src1Buf t with
        | none => rfl
        | some _ =>
          cases dst.target <;> (
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => .inl h⟩)
      | r t =>
        dsimp only
        exact donSim_r_writeBuf (t := t) (c := 1) (h := h) (w := w) (dst := dst)
          (Q := microWritesOutputAddr ops out0.sect.addr (.r t)) hin hSim
          (fun hEx => by simp [microWritesOutputAddr, hOp, opDstTarget, hEx])
    | neView batchN c h w transposeCW src dst srcStage? dstStage? =>
      cases opM with
      | s1 t =>
        dsimp only
        rw [donSim_readBuf_eq hin hSim hOpWf.2.2.2.2.2.2.2.2.2.2.1 fun hW sp hEq =>
          hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc1Target, hEq])]
        cases m.prog.readBuf src.target with
        | error _ => rfl
        | ok _ => exact donSim_ite_nonIO hSim (by rw [hSim.l2Eq]) (by rw [hSim.src1Eq]) hSim.src2Eq hSim.resEq
      | s2 _ => exact ⟨d, outWritten, W, rfl, hSim, fun h => .inl h⟩
      | c t =>
        dsimp only; rw [hSim.src1Eq]
        cases m.src1Buf t with
        | none => rfl
        | some _ =>
          cases dst.target <;> (
            simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.src2Eq, hSim.resEq]
            exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => .inl h⟩)
      | r t =>
        dsimp only
        let outC := (if transposeCW = true then (w, c) else (c, w)).1
        let outW := (if transposeCW = true then (w, c) else (c, w)).2
        exact donSim_r_generic (t := t) (tgt := dst.target)
          (Q := microWritesOutputAddr ops out0.sect.addr (.r t))
          (fun st _ v => st.writeNeViewBuf dst batchN outC h outW (fun ni oc y ox => v (ni * outC + oc) y ox))
          (fun v buf => writeNeViewDstRegion buf dst batchN outC h outW (dst.extent batchN outC h outW)
            (fun ni oc y ox => v (ni * outC + oc) y ox))
          ((dst.base + dst.extent batchN outC h outW) / 2)
          (fun i => dst.coordOf batchN outC h outW (2 * i))
          (fun i => dst.inWrittenRow batchN outC h outW (2 * i))
          (fun v (ni, oc, y, ox) => v (ni * outC + oc) y ox)
          hin hSim
          (fun outVal buf => by unfold writeNeViewDstRegion; congr 1; funext i; cases dst.coordOf batchN outC h outW (2 * i.val) <;> rfl)
          (fun st outVal => by
            cases hT : dst.target with
            | l2 => trivial
            | inputSurf _ _ => simp only [ProgState.writeNeViewBuf, hT]; exact ⟨_, rfl⟩
            | scratch _ => simp only [ProgState.writeNeViewBuf, hT]
            | outputSurf addr _ =>
              simp only [ProgState.writeNeViewBuf, hT]
              split
              · rfl
              · exact ⟨_, rfl⟩)
          (fun hEx => by simp [microWritesOutputAddr, hOp, opDstTarget, hEx])
    | neMatmul b mm k n scaleBits kern src dst srcStage? dstStage? =>
      cases opM with
      | s1 t =>
        dsimp only
        rw [donSim_readBuf_eq hin hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.1 (fun hW sp hEq =>
              hNoRead hW (by simp [microReadsInputAddr, hOp, opKernTarget?, hEq])),
            donSim_readBuf_eq hin hSim hOpWf.2.2.2.2.2.2.2.2.2.2.2.2.1 (fun hW sp hEq =>
              hNoRead hW (by simp [microReadsInputAddr, hOp, opSrc1Target, hEq]))]
        cases m.prog.readBuf kern.target with
        | error _ => rfl
        | ok kernBuf =>
          by_cases hAllA : (!allCoords b mm k fun bi mi ki =>
              (if bi < b ∧ mi < mm ∧ ki < k then kernBuf.getD (kern.offset bi mi ki / 2) none else none).isSome) = true
          · simp only [hAllA, ↓reduceIte, bind, Except.bind]
          · simp only [hAllA]
            cases m.prog.readBuf src.target with
            | error _ => rfl
            | ok _ => exact donSim_ite_nonIO hSim (by rw [hSim.l2Eq]) (by rw [hSim.src1Eq]) (by rw [hSim.src2Eq]) hSim.resEq
      | s2 _ => exact ⟨d, outWritten, W, rfl, hSim, fun h => .inl h⟩
      | c t =>
        dsimp only; rw [hSim.src1Eq, hSim.src2Eq]
        cases m.src1Buf t with
        | none => rfl
        | some _ =>
          cases m.src2Buf t with
          | none => rfl
          | some _ =>
            cases dst.target <;> (
              simp only [bind, Except.bind, pure, Except.pure, hSim.l2Eq, hSim.resEq]
              exact ⟨_, outWritten, W, rfl, donSim_preserve_nonIO hSim _ _ _ _, fun h => .inl h⟩)
      | r t =>
        dsimp only
        exact donSim_r_generic (t := t) (tgt := dst.target)
          (Q := microWritesOutputAddr ops out0.sect.addr (.r t))
          (fun st _ v => st.writeNeMatmulBuf dst b mm n v)
          (fun v buf => writeNeMatmulDstRegion buf dst b mm n (dst.extent b mm n) v)
          ((dst.base + dst.extent b mm n) / 2)
          (fun i => dst.coordOf b mm n (2 * i))
          (fun i => dst.inWrittenRow b mm n (2 * i))
          (fun v (bi, mi, ni) => v bi mi ni)
          hin hSim
          (fun outVal buf => by unfold writeNeMatmulDstRegion; congr 1; funext i; cases dst.coordOf b mm n (2 * i.val) <;> rfl)
          (fun st outVal => by
            cases hT : dst.target with
            | l2 => trivial
            | inputSurf _ _ => simp only [ProgState.writeNeMatmulBuf, hT]; exact ⟨_, rfl⟩
            | scratch _ => simp only [ProgState.writeNeMatmulBuf, hT]
            | outputSurf addr _ =>
              simp only [ProgState.writeNeMatmulBuf, hT]
              split
              · rfl
              · exact ⟨_, rfl⟩)
          (fun hEx => by simp [microWritesOutputAddr, hOp, opDstTarget, hEx])

/-- Multi-step lockstep simulation along any trace `tr` satisfying `NoReadAfterWrite`. -/
private theorem donSim_trace
    {ins : Array ValidatedSurface} {inIdx : Nat} {out0 : ValidatedSurface}
    {ops : Array DecodedTaskOp} {yInit : Surface UInt16}
    (hin : inIdx < ins.size)
    (hWf : ∀ t (ht : t < ops.size), DecodedTaskOpWf ops[t]) :
    ∀ (tr : List MicroOp) {outWritten : Bool} {W : Nat → Prop}
      {d : DonatedMicroState} {m mEnd : MicroProgState},
      DonSimRel ins inIdx out0 yInit outWritten W d m →
      NoReadAfterWrite ops ins[inIdx].sect.addr out0.sect.addr tr →
      (outWritten = true → ∀ mR ∈ tr, ¬ microReadsInputAddr ops ins[inIdx].sect.addr mR) →
      evalMicroTrace (machineMicroStep ops) tr m = .ok mEnd →
      ∃ dEnd outWrittenEnd WEnd,
        evalMicroTrace (donatedMicroStep ops) tr d = .ok dEnd ∧
        DonSimRel ins inIdx out0 yInit outWrittenEnd WEnd dEnd mEnd
  | [], outWritten, W, d, _, _, hSim, _, _, hEval => by
    cases hEval; exact ⟨d, outWritten, W, rfl, hSim⟩
  | opM :: rest, _, _, d, m, _, hSim, hNRAW, hNoRem, hEval => by
    simp only [evalMicroTrace, bind, Except.bind] at hEval ⊢
    have hStep := donSim_step hin hWf hSim (fun hW => hNoRem hW opM (by simp))
    cases hM1 : machineMicroStep ops opM m with
    | error _ => rw [hM1] at hEval; cases hEval
    | ok m1 =>
      rw [hM1] at hEval hStep
      rcases hStep with ⟨d1, outWritten1, W1, hD1, hSim1, hImp1⟩
      rw [hD1]
      have hNRAWRest : NoReadAfterWrite ops ins[inIdx].sect.addr out0.sect.addr rest :=
        fun trPre trSuf mW hEq => hNRAW (opM :: trPre) trSuf mW (by simp [hEq])
      have hNoRem1 : outWritten1 = true → ∀ mR ∈ rest, ¬ microReadsInputAddr ops ins[inIdx].sect.addr mR := by
        intro hW1 mR hInRest
        rcases hImp1 hW1 with hW0 | hWriteOp
        · exact hNoRem hW0 mR (by simp [hInRest])
        · exact hNRAW [] rest opM rfl hWriteOp mR hInRest
      exact donSim_trace hin hWf rest hSim1 hNRAWRest hNoRem1 hEval

-- ============================================================================
-- 7. Helper: `surfaceOf` Is `none` Outside Valid Coordinates
-- ============================================================================

private theorem surfRow_even (d : TensorDims) : surfRow d % 2 = 0 := by
  have h64 := alignUp64_dvd (2 * d.w)
  unfold surfRow; omega

private theorem surfPlane_even (d : TensorDims) : surfPlane d % 2 = 0 := by
  unfold surfPlane; rw [Nat.mul_mod, surfRow_even d]; simp

/-- If `yHwx` is defined (`isSome`) at every valid `(ch, r, col)` coordinate of `d`, then
    every cell where `yHwx` is `none` is also `none` in `surfaceOf d x`. -/
theorem surfaceOf_none_outside_defined {d : TensorDims} (x : Tensor UInt16 d)
    {yHwx : Surface UInt16}
    (hDef : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w), (elem d yHwx ch r col).isSome = true) :
    ∀ idx, yHwx.getD idx none = none → (surfaceOf d x).getD idx none = none := by
  intro idx hNone
  unfold surfaceOf
  by_cases hlt : idx < surfSpan d / 2
  · rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp only [hlt, ↓reduceDIte, Option.getD_some]
    split
    · rename_i h
      exfalso
      have hDiv1 : 2 * idx = (2 * idx / surfPlane d) * surfPlane d + 2 * idx % surfPlane d := by
        simpa [Nat.mul_comm] using (Nat.div_add_mod (2 * idx) (surfPlane d)).symm
      have hDiv2 : 2 * idx % surfPlane d =
          (2 * idx % surfPlane d / surfRow d) * surfRow d + 2 * idx % surfPlane d % surfRow d := by
        simpa [Nat.mul_comm] using (Nat.div_add_mod (2 * idx % surfPlane d) (surfRow d)).symm
      have hMulEven1 : ((2 * idx / surfPlane d) * surfPlane d) % 2 = 0 := by
        rw [Nat.mul_mod, surfPlane_even d]; simp
      have hMulEven2 : ((2 * idx % surfPlane d / surfRow d) * surfRow d) % 2 = 0 := by
        rw [Nat.mul_mod, surfRow_even d]; simp
      have hOff : surfOffset d (2 * idx / surfPlane d) (2 * idx % surfPlane d / surfRow d)
          (2 * idx % surfPlane d % surfRow d / 2) = 2 * idx := by
        unfold surfOffset; omega
      have hElem := hDef ⟨2 * idx / surfPlane d, h.1⟩
        ⟨2 * idx % surfPlane d / surfRow d, h.2.1⟩
        ⟨2 * idx % surfPlane d % surfRow d / 2, h.2.2⟩
      unfold elem at hElem
      rw [hOff, Nat.mul_div_right _ (by omega), hNone] at hElem
      cases hElem
    · rfl
  · simp [Array.getD, hlt]

-- ============================================================================
-- 8. Top-Level Aliased-BO Buffer Donation Concurrent Soundness Theorems
-- ============================================================================

/-- Core simulation theorem: for any HWX program passing `validateDonationsHwxRaw` and
    `verifyHwxTasksWithFootprints`, every complete concurrent trace evaluates under
    `runProgramConcurrent` to `.ok #[yHwx]` AND under `runProgramConcurrentDonated` to
    `.ok #[yDon]` with `yDon.size = yHwx.size`, agreeing on every defined cell of `yHwx`,
    and agreeing on every unwritten cell with `inputs[inIdx]` (when donated). -/
private theorem runProgramConcurrentDonated_core
    {aneIn : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    {inputs : Array (Machine.Surface UInt16)} {yHwx : Machine.Surface UInt16}
    {tr : List MicroOp} {stEnd : ConcState}
    (hDon : validateDonationsHwxRaw aneIn hwx info machineDonations = .ok ())
    (hVer : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps))
    (hRun : Machine.runProgram hwx info inputs = .ok #[yHwx])
    (hTr : ConcTrace fps initConcState tr stEnd)
    (hDone : allDone fps.size stEnd) :
    runProgramConcurrent hwx info inputs tr = .ok #[yHwx] ∧
    ∃ yDon,
      runProgramConcurrentDonated hwx info aneIn.donations.toList inputs tr = .ok #[yDon] ∧
      yDon.size = yHwx.size ∧
      (∀ idx, (yHwx.getD idx none).isSome = true → yDon.getD idx none = yHwx.getD idx none) ∧
      (∀ inIdx outIdx, (inIdx, outIdx) ∈ aneIn.donations.toList →
        ∀ idx, yHwx.getD idx none = none →
          yDon.getD idx none = none ∨ yDon.getD idx none = inputs[inIdx]!.getD idx none) := by
  have hConc : runProgramConcurrent hwx info inputs tr = .ok #[yHwx] :=
    runProgramConcurrent_eq_runProgram hwx info summary fps inputs #[yHwx] hVer hRun tr stEnd hTr hDone
  rcases validateDonationsHwxRaw_elim hDon hVer with ⟨hEmpty, _⟩ | hSingle
  · refine ⟨hConc, yHwx, ?_, rfl, fun _ _ => rfl, fun _ _ hm => by simp [hEmpty] at hm⟩
    rw [hEmpty]; simp [runProgramConcurrentDonated_nil, hConc]
  · rcases hSingle with ⟨_, inIdx, _, _, hDonList, _, _, hOutSz,
      hin, _, hout, _, hSpanEq, _, hAllHB⟩
    obtain ⟨text, tasks, ops, hText, hTasks, hDecOps, hFpsSz, hOpsSz, _, _, hWf, hFp⟩ :=
      verifyHwxTasksWithFootprints_ops_footprint hVer hRun
    have hOpsFpsSz : ops.size = fps.size := by omega
    -- Extract the concrete `evalMicroTrace` from `hConc`
    have hConcUnf := hConc
    unfold runProgramConcurrent at hConcUnf
    rw [hText] at hConcUnf; dsimp only [bind, Except.bind] at hConcUnf
    rw [hTasks] at hConcUnf; dsimp only [bind, Except.bind] at hConcUnf
    split at hConcUnf; · cases hConcUnf
    rename_i hTasksPos
    split at hConcUnf; · cases hConcUnf
    rename_i hInNd
    split at hConcUnf; · cases hConcUnf
    rename_i hOutNd
    split at hConcUnf; · cases hConcUnf
    rename_i hInputsSz
    have hInputsSz' : inputs.size = (info.surfaces.filter (·.direction == .input)).size := by
      simpa using hInputsSz
    split at hConcUnf; · cases hConcUnf
    rename_i hSurfSizes
    have hSurfSizesAll : ((info.surfaces.filter (·.direction == .input)).zip inputs).all
        (fun p => p.2.size == p.1.span.toNat / 2) = true := by
      simpa using hSurfSizes
    rw [hDecOps] at hConcUnf
    dsimp only [bind, Except.bind, pure, Except.pure] at hConcUnf
    cases hEvalM : evalMicroTrace (machineMicroStep ops) tr _ with
    | error _ => rw [hEvalM] at hConcUnf; cases hConcUnf
    | ok mEnd =>
      rw [hEvalM] at hConcUnf
      simp only [Except.ok.injEq] at hConcUnf
      let ins := info.surfaces.filter (·.direction == .input)
      let outs := info.surfaces.filter (·.direction == .output)
      let out0 := outs[0]
      have hOutsEq : outs = #[out0] :=
        Array.ext (by simp [outs, hOutSz]) (by
          intro j hj _; have : j = 0 := by simp [outs, hOutSz] at hj; omega
          subst this; rfl)
      have hInIdxLtInputs : inIdx < inputs.size := by omega
      let yInit := inputs[inIdx]
      have hYInitSz : yInit.size = out0.span.toNat / 2 := by
        have hAt := (Array.all_eq_true.mp hSurfSizesAll) inIdx (by simp [hInputsSz', hin])
        have hSz1 : inputs[inIdx].size = ins[inIdx].span.toNat / 2 := by simpa using hAt
        exact hSpanEq ▸ hSz1
      have hInitOutM : outs.map (fun s => (s, Array.replicate (s.span.toNat / 2) (none : Option UInt16))) =
          #[(out0, Array.replicate (out0.span.toNat / 2) none)] := by rw [hOutsEq]; simp
      have hInitOutD :
          (Array.ofFn (n := outs.size) fun oi =>
            let s := outs[oi]
            match [(inIdx, 0)].find? (fun d => d.2 == oi.val && d.1 < inputs.size) with
            | some (ii, _) =>
              if h : ii < inputs.size then (s, inputs[ii])
              else (s, Array.replicate (s.span.toNat / 2) none)
            | none => (s, Array.replicate (s.span.toNat / 2) none)) =
          #[(out0, yInit)] :=
        Array.ext (by simp [outs, hOutSz]) (by
          intro j hj _; have : j = 0 := by simp [outs, hOutSz] at hj; omega
          subst this; simp [out0, yInit, hInIdxLtInputs])
      let st0M : ProgState := {
        inputs := ins.zip inputs
        outputs := outs.map fun s => (s, Array.replicate (s.span.toNat / 2) none)
        l2 := #[], scratch := #[]
      }
      let st0D : ProgState := {
        inputs := ins.zip inputs, outputs := #[(out0, yInit)], l2 := #[], scratch := #[]
      }
      have hSim0 : DonSimRel ins inIdx out0 yInit false (fun _ => False)
          { base := initMicroProgState st0D, donations := [(inIdx, 0)] }
          (initMicroProgState st0M) :=
        { donEq := rfl, l2Eq := rfl, scratchEq := rfl, src1Eq := rfl, src2Eq := rfl, resEq := rfl
          inSzM := by simp [initMicroProgState, st0M, ins, hInputsSz']
          inSzD := by simp [initMicroProgState, st0D, ins, hInputsSz']
          inSurfM := fun _ _ => by simp [initMicroProgState, st0M]
          inSurfD := fun _ _ => by simp [initMicroProgState, st0D]
          inAgreeNe := fun _ _ _ => rfl
          inAgreeBefore := fun _ => rfl
          inInitVal := fun _ => by simp [initMicroProgState, st0M, yInit]
          outShape := ⟨yInit, Array.replicate (out0.span.toNat / 2) none,
            rfl, hInitOutM, by simp [hYInitSz], by simp [hYInitSz], fun _ => rfl,
            fun _ => ⟨False.elim, fun _ => ⟨by simp [Array.getD], rfl⟩⟩⟩ }
      have hNRAW := donated_no_read_after_write hOpsFpsSz hWf hFp hAllHB hTr
      obtain ⟨dEnd, _, WEnd, hEvalD, hSimEnd⟩ :=
        donSim_trace hin hWf tr hSim0 hNRAW (fun hF => by cases hF) hEvalM
      obtain ⟨yD, yM, hOutD', hOutM', hYSz', _, _, hYCells'⟩ := hSimEnd.outShape
      have hYMEq : yM = yHwx := by
        rw [hOutM'] at hConcUnf
        have h0 := congrArg (fun a => a[0]?) hConcUnf
        simpa using h0
      subst hYMEq
      refine ⟨hConc, yD, ?_, hYSz', ?_, ?_⟩
      · unfold runProgramConcurrentDonated
        rw [hText]; dsimp only [bind, Except.bind]
        rw [hTasks]
        simp only [hTasksPos, hInNd, hOutNd, hInputsSz, hSurfSizes, ↓reduceIte, hDonList]
        change (decodeProgramOps hwx info tasks >>= fun ops' =>
          evalMicroTrace (donatedMicroStep ops') tr
            { base := initMicroProgState {
                inputs := ins.zip inputs
                outputs := Array.ofFn (n := outs.size) fun oi =>
                  let s := outs[oi]
                  match [(inIdx, 0)].find? (fun d => d.2 == oi.val && d.1 < inputs.size) with
                  | some (ii, _) =>
                    if h : ii < inputs.size then (s, inputs[ii])
                    else (s, Array.replicate (s.span.toNat / 2) none)
                  | none => (s, Array.replicate (s.span.toNat / 2) none)
                l2 := #[], scratch := #[] }
              donations := [(inIdx, 0)] } >>= fun dEnd' =>
          pure (dEnd'.base.prog.outputs.map Prod.snd)) = .ok #[yD]
        rw [hInitOutD, hDecOps]
        dsimp only [bind, Except.bind, pure, Except.pure]
        rw [hEvalD]; dsimp only; rw [hOutD']; simp
      · intro idx hSome
        by_cases hW : WEnd idx
        · exact (hYCells' idx).1 hW
        · exfalso; rw [((hYCells' idx).2 hW).1] at hSome; cases hSome
      · intro inIdx' outIdx' hMem idx hNone
        rw [hDonList, List.mem_singleton, Prod.mk.injEq] at hMem
        rcases hMem with ⟨rfl, rfl⟩
        by_cases hW : WEnd idx
        · exact .inl (by rw [(hYCells' idx).1 hW, hNone])
        · exact .inr (by rw [getElem!_pos inputs _ hInIdxLtInputs]; exact ((hYCells' idx).2 hW).2)

/-- Unconditional cell-agreement soundness for aliased-BO buffer donations:
    for any HWX program passing `validateDonationsHwxRaw` and `verifyHwxTasksWithFootprints`,
    every complete concurrent trace produces an output surface `yDon` of the exact same size
    as `yHwx` that agrees with `yHwx` on every defined (`isSome`) cell. -/
theorem runProgramConcurrentDonated_defined_cells_agree
    {aneIn : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    {inputs : Array (Machine.Surface UInt16)} {yHwx : Machine.Surface UInt16}
    {tr : List MicroOp} {stEnd : ConcState}
    (hDon : validateDonationsHwxRaw aneIn hwx info machineDonations = .ok ())
    (hVer : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps))
    (hRun : Machine.runProgram hwx info inputs = .ok #[yHwx])
    (hTr : ConcTrace fps initConcState tr stEnd)
    (hDone : allDone fps.size stEnd) :
    runProgramConcurrent hwx info inputs tr = .ok #[yHwx] ∧
    ∃ yDon,
      runProgramConcurrentDonated hwx info aneIn.donations.toList inputs tr = .ok #[yDon] ∧
      yDon.size = yHwx.size ∧
      ∀ idx, (yHwx.getD idx none).isSome = true → yDon.getD idx none = yHwx.getD idx none := by
  obtain ⟨hConc, yDon, hDonRun, hSz, hAgree, _⟩ :=
    runProgramConcurrentDonated_core hDon hVer hRun hTr hDone
  exact ⟨hConc, yDon, hDonRun, hSz, hAgree⟩

/-- Exact aliased-BO buffer donation concurrent soundness:
    whenever every donated input surface has `none` at every cell where `yHwx` is `none`,
    every complete concurrent trace evaluates under BOTH `runProgramConcurrent` AND
    `runProgramConcurrentDonated` to the exact same `.ok #[yHwx]`. -/
theorem runProgramConcurrentDonated_eq_runProgram
    {aneIn : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    {inputs : Array (Machine.Surface UInt16)} {yHwx : Machine.Surface UInt16}
    {tr : List MicroOp} {stEnd : ConcState}
    (hDon : validateDonationsHwxRaw aneIn hwx info machineDonations = .ok ())
    (hVer : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps))
    (hRun : Machine.runProgram hwx info inputs = .ok #[yHwx])
    (hCellNone : ∀ inIdx outIdx, (inIdx, outIdx) ∈ aneIn.donations.toList →
      ∀ idx, yHwx.getD idx none = none → inputs[inIdx]!.getD idx none = none)
    (hTr : ConcTrace fps initConcState tr stEnd)
    (hDone : allDone fps.size stEnd) :
    runProgramConcurrent hwx info inputs tr = .ok #[yHwx] ∧
    runProgramConcurrentDonated hwx info aneIn.donations.toList inputs tr = .ok #[yHwx] := by
  obtain ⟨hConc, yDon, hDonRun, hSz, hAgree, hUnwritten⟩ :=
    runProgramConcurrentDonated_core hDon hVer hRun hTr hDone
  have hEq : yDon = yHwx := Array.ext hSz fun idx hi1 hi2 => by
    have hGetEq : yDon.getD idx none = yHwx.getD idx none := by
      cases hy : yHwx.getD idx none with
      | some _ => exact (hAgree idx (by simp [hy])).trans hy
      | none =>
        cases hList : aneIn.donations.toList with
        | nil =>
          have hEmpty : aneIn.donations = #[] := Array.toList_eq_nil_iff.mp hList
          rw [hEmpty] at hDonRun
          simp [runProgramConcurrentDonated_nil, hConc] at hDonRun
          rw [← hDonRun, hy]
        | cons p _ =>
          rcases hUnwritten p.1 p.2 (by simp [hList]) idx hy with hN | hIn
          · exact hN
          · rw [hIn, hCellNone p.1 p.2 (by simp [hList]) idx hy]
    simpa [Array.getD, hi1, hi2] using hGetEq
  rw [hEq] at hDonRun
  exact ⟨hConc, hDonRun⟩

/-- End-to-end multi-output DAG aliased-BO buffer donation concurrent soundness:
    combines `validateMultiDagHwx_sound`, `validateDonationsHwxRaw`, and
    `verifyHwxTasksWithFootprints`, automatically discharging the unwritten-cell condition
    for `desc.inputSurfaces xs` via `surfaceOf_none_outside_defined`. -/
theorem runProgramConcurrentDonated_eq_runProgram_multiDag
    {aneIn : AneProgram} {desc : MultiDagAneDesc}
    {hwx : ByteArray} {info : HwxInfo}
    {machineDonations : Array (Nat × Nat)}
    {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    (hDesc : extractMultiDagAne? aneIn = some desc)
    (hMulti : validateMultiDagHwx aneIn hwx info true = .ok ())
    (hDon : validateDonationsHwxRaw aneIn hwx info machineDonations = .ok ())
    (hVer : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps))
    (xs : desc.Inputs)
    (hInputsNorm : desc.needsInputNeNorm = true →
      ∀ (ii : Fin desc.inputs.size)
        (ch : Fin desc.inputs[ii].dims.c) (r : Fin desc.inputs[ii].dims.h)
        (col : Fin desc.inputs[ii].dims.w),
        neNorm (xs ii ch r col) = xs ii ch r col)
    {tr : List MicroOp} {stEnd : ConcState}
    (hTr : ConcTrace fps initConcState tr stEnd)
    (hDone : allDone fps.size stEnd) :
    ∃ yHwx,
      Machine.runProgram hwx info (desc.inputSurfaces xs) = .ok #[yHwx] ∧
      runProgramConcurrent hwx info (desc.inputSurfaces xs) tr = .ok #[yHwx] ∧
      runProgramConcurrentDonated hwx info aneIn.donations.toList (desc.inputSurfaces xs) tr = .ok #[yHwx] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h) (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) yHwx ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  obtain ⟨yHwx, hRun, hElems⟩ := validateMultiDagHwx_sound aneIn hwx info true desc hDesc hMulti xs hInputsNorm
  have hCellNone : ∀ inIdx outIdx, (inIdx, outIdx) ∈ aneIn.donations.toList →
      ∀ idx, yHwx.getD idx none = none →
        (desc.inputSurfaces xs)[inIdx]!.getD idx none = none := by
    intro inIdx outIdx hMem idx hNone
    rcases validateDonationsHwxRaw_elim hDon hVer with ⟨hEmpty, _⟩ | hSingle
    · simp [hEmpty] at hMem
    · rcases hSingle with ⟨desc', inIdx', hDesc', _, hDonList, _, _, _,
        _, hinD', _, houtD', _, hDimsEq, _⟩
      rw [hDesc] at hDesc'; cases hDesc'
      rw [hDonList, List.mem_singleton, Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩
      have hSurfAt : (desc.inputSurfaces xs)[inIdx]! = surfaceOf desc.inputs[inIdx].dims (xs ⟨inIdx, hinD'⟩) := by
        simp [MultiDagAneDesc.inputSurfaces, getElem!_pos, hinD']
      rw [hSurfAt]
      have hDef : ∀ (ch : Fin desc.outputs[0].dims.c) (r : Fin desc.outputs[0].dims.h)
          (col : Fin desc.outputs[0].dims.w), (elem desc.outputs[0].dims yHwx ch r col).isSome = true := by
        intro ch r col
        have hE := hElems ⟨0, houtD'⟩ ch r col
        rw [packedOutOffset_zero, elemAt_zero_eq_elem] at hE
        exact Option.isSome_iff_exists.mpr ⟨_, hE⟩
      have hDefIn : ∀ (ch : Fin desc.inputs[inIdx].dims.c) (r : Fin desc.inputs[inIdx].dims.h)
          (col : Fin desc.inputs[inIdx].dims.w),
          (elem desc.inputs[inIdx].dims yHwx ch r col).isSome = true := by
        rw [hDimsEq]; exact hDef
      exact surfaceOf_none_outside_defined (xs ⟨inIdx, hinD'⟩) hDefIn idx hNone
  obtain ⟨hConc, hDonRun⟩ :=
    runProgramConcurrentDonated_eq_runProgram hDon hVer hRun hCellNone hTr hDone
  exact ⟨yHwx, hRun, hConc, hDonRun, hElems⟩

end Vane.Proofs
