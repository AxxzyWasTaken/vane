import Vane.Proofs.V2.MachineFootprint.Common

/-!
# Concrete `FootprintRespecting` Instance

Proves `machineMicroStep_footprintRespecting` over `MicroProgState`s.
-/

namespace Vane.Proofs.V2

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs

-- ============================================================================
-- 3. Concrete `FootprintRespecting` Instance
-- ============================================================================

private theorem memTargetRes_eq_of_same_output {info : HwxInfo}
    {surfRes : ValidatedSurface → BarResource} {addr : UInt64} {sp1 sp2 : Nat} {r1 r2 : BarResource}
    (h1 : MemTargetRes info surfRes (.outputSurf addr sp1) r1)
    (h2 : MemTargetRes info surfRes (.outputSurf addr sp2) r2) : r1 = r2 := by
  rcases h1 with ⟨s1, hf1, rfl⟩
  rcases h2 with ⟨s2, hf2, rfl⟩
  rw [hf1] at hf2; cases hf2; rfl

private theorem l2_disjoint_of_not_conflict
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {w1 w2 : Bool} {lo1 hi1 lo2 hi2 : Nat}
    (hW : w1 = true ∨ w2 = true)
    (hc1 : L2Covered fps[m1.task]! m1 w1 lo1 hi1)
    (hc2 : L2Covered fps[m2.task]! m2 w2 lo2 hi2) :
    hi1 ≤ lo2 ∨ hi2 ≤ lo1 := by
  rcases hc1 with ⟨a, haMem, haT, haW, haLo, haHi⟩
  rcases hc2 with ⟨b, hbMem, hbT, hbW, hbLo, hbHi⟩
  by_cases hDisj : hi1 ≤ lo2 ∨ hi2 ≤ lo1
  · exact hDisj
  · exfalso
    have hOv : vIntervalsOverlap a.lo a.hi b.lo b.hi = true := by
      unfold vIntervalsOverlap
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    have hWrite : a.isWrite = true ∨ b.isWrite = true := by
      rcases hW with rfl | rfl
      · exact Or.inl (haW.resolve_left (by decide))
      · exact Or.inr (hbW.resolve_left (by decide))
    exact hNoConf (Or.inr ⟨hne, Or.inl ⟨ht1, ht2, a, haMem, b, hbMem, haT, hbT, hWrite, hOv⟩⟩)

private theorem dram_disjoint_of_not_conflict
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {w1 w2 : Bool} {tgt1 tgt2 : MemTarget} {lo1 hi1 lo2 hi2 : Nat}
    (hW : w1 = true ∨ w2 = true)
    (hSame : (∃ s1 s2, tgt1 = .scratch s1 ∧ tgt2 = .scratch s2) ∨
             (∃ addr s1 s2, tgt1 = .outputSurf addr s1 ∧ tgt2 = .outputSurf addr s2))
    (hc1 : DramCovered info surfRes fps[m1.task]! m1.task m1 w1 tgt1 lo1 hi1)
    (hc2 : DramCovered info surfRes fps[m2.task]! m2.task m2 w2 tgt2 lo2 hi2) :
    hi1 ≤ lo2 ∨ hi2 ≤ lo1 := by
  rcases hc1 with ⟨a, haMem, haOp, haRes, haW, haLo, haHi⟩
  rcases hc2 with ⟨b, hbMem, hbOp, hbRes, hbW, hbLo, hbHi⟩
  have hResEq : a.resource = b.resource := by
    rcases hSame with ⟨s1, s2, rfl, rfl⟩ | ⟨addr, s1, s2, rfl, rfl⟩
    · simp [MemTargetRes] at haRes hbRes; rw [haRes, hbRes]
    · exact memTargetRes_eq_of_same_output haRes hbRes
  by_cases hDisj : hi1 ≤ lo2 ∨ hi2 ≤ lo1
  · exact hDisj
  · exfalso
    have hOv : vIntervalsOverlap a.lo a.hi b.lo b.hi = true := by
      unfold vIntervalsOverlap
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega
    have hWrite : a.isWrite = true ∨ b.isWrite = true := by
      rcases hW with rfl | rfl
      · exact Or.inl haW
      · exact Or.inr hbW
    exact hNoConf (Or.inr ⟨hne, Or.inr ⟨ht1, ht2, a, haMem, b, hbMem, haOp, hbOp, hResEq, hWrite, hOv⟩⟩)

/-- Abstract surface writer over a byte interval `[lo, hi)`, unifying 3D `MemPort` (`writeRegion`)
    and 2D `PeRedDstPort` (`writePeRedDstRegion`). -/
private structure SurfaceWriter where
  lo : Nat
  hi : Nat
  apply : Surface UInt16 → (Nat → Nat → Nat → Option UInt16) → Surface UInt16

private def WriterWf (w : SurfaceWriter) : Prop :=
  w.hi % 2 = 0 ∧
  (∀ buf v, (w.apply buf v).size = max buf.size (w.hi / 2)) ∧
  (∀ buf v i, (2 * i < w.lo ∨ w.hi ≤ 2 * i) → (w.apply buf v).getD i none = buf.getD i none) ∧
  (∀ buf1 buf2 v i, w.lo ≤ 2 * i → 2 * i < w.hi →
    buf1.getD i none = buf2.getD i none →
    (w.apply buf1 v).getD i none = (w.apply buf2 v).getD i none)

private def memPortWriter (p : MemPort) (c h w : Nat) : SurfaceWriter where
  lo := p.base
  hi := p.base + p.extent c h w
  apply := fun buf v => writeRegion buf p c h w (p.extent c h w) v

private theorem memPortWriter_wf {p : MemPort} {c h w : Nat}
    (hs : mfPortStridesOk p c h w) (hc : 0 < c) (hh : 0 < h) (hw : 0 < w) :
    WriterWf (memPortWriter p c h w) := by
  refine ⟨mf_port_base_ext_even hs, fun _ _ => by simp [memPortWriter, writeRegion],
    fun buf v i hDisj => writeRegion_getD_outside buf hs hc hh hw hDisj v, ?_⟩
  intro buf1 buf2 v i hlo hhi hEq
  dsimp only [memPortWriter] at hlo hhi
  have hev := mf_port_base_ext_even hs
  have hlt1 : i < max buf1.size ((p.base + p.extent c h w) / 2) := by omega
  have hlt2 : i < max buf2.size ((p.base + p.extent c h w) / 2) := by omega
  simp only [memPortWriter, writeRegion, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    hlt1, hlt2, ↓reduceDIte, Option.getD_some]
  cases p.coordOf c h w (2 * i) with
  | some _ => rfl
  | none =>
    cases p.inWrittenRow c h w (p.extent c h w) (2 * i) with
    | true => rfl
    | false => simpa [Array.getD_eq_getD_getElem?] using hEq

private def peRedDstWriter (p : PeRedDstPort) (sN sC : Nat) : SurfaceWriter where
  lo := p.base
  hi := p.base + p.extent sN sC
  apply := fun buf v => writePeRedDstRegion buf p sN sC (p.extent sN sC) (fun n c => v n c 0)

private theorem peRedDstWriter_wf {p : PeRedDstPort} {sN sC : Nat}
    (hs : peRedDstStridesOk p sN sC) (hN : 0 < sN) (hC : 0 < sC) :
    WriterWf (peRedDstWriter p sN sC) := by
  refine ⟨peRedDst_base_ext_even hs, fun _ _ => by simp [peRedDstWriter, writePeRedDstRegion],
    fun buf v i hDisj => writePeRedDstRegion_getD_outside buf hs hN hC hDisj (fun n c => v n c 0), ?_⟩
  intro buf1 buf2 v i hlo hhi hEq
  dsimp only [peRedDstWriter] at hlo hhi
  have hev := peRedDst_base_ext_even hs
  have hlt1 : i < max buf1.size ((p.base + p.extent sN sC) / 2) := by omega
  have hlt2 : i < max buf2.size ((p.base + p.extent sN sC) / 2) := by omega
  simp only [peRedDstWriter, writePeRedDstRegion, Array.getD_eq_getD_getElem?, Array.getElem?_ofFn,
    hlt1, hlt2, ↓reduceDIte, Option.getD_some]
  cases p.coordOf sN sC (2 * i) with
  | some _ => rfl
  | none =>
    cases p.inWrittenRow sN sC (2 * i) with
    | true => rfl
    | false => simpa [Array.getD_eq_getD_getElem?] using hEq

private theorem array_ext_getD {α : Type} {a b : Array α} (d : α)
    (hSz : a.size = b.size) (hGet : ∀ i, a.getD i d = b.getD i d) : a = b := by
  apply Array.ext hSz
  intro i hi1 hi2
  have h := hGet i
  simpa [Array.getD, hi1, hi2] using h

private theorem poisonRange_getD_inside (buf : Surface UInt16) {lo hi i : Nat}
    (hIn : lo ≤ 2 * i ∧ 2 * i < hi) :
    (poisonRange buf lo hi).getD i none = none := by
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : i < buf.size
  · simp [poisonRange, hlt, hIn]
  · simp [poisonRange, hlt]

private theorem writer_poisonRange_comm {w : SurfaceWriter} (hw : WriterWf w)
    (buf : Surface UInt16) {lo hi : Nat} (hDisj : hi ≤ w.lo ∨ w.hi ≤ lo)
    (v : Nat → Nat → Nat → Option UInt16) :
    poisonRange (w.apply buf v) lo hi = w.apply (poisonRange buf lo hi) v := by
  apply array_ext_getD none
  · rw [poisonRange_size, hw.2.1, hw.2.1, poisonRange_size]
  · intro i
    by_cases hInW : w.lo ≤ 2 * i ∧ 2 * i < w.hi
    · have hOutP : hi ≤ 2 * i ∨ 2 * i < lo := by omega
      rw [poisonRange_getD_outside _ hOutP]
      exact hw.2.2.2 buf (poisonRange buf lo hi) v i hInW.1 hInW.2 (poisonRange_getD_outside buf hOutP).symm
    · have hOutW : 2 * i < w.lo ∨ w.hi ≤ 2 * i := by omega
      rw [hw.2.2.1 (poisonRange buf lo hi) v i hOutW]
      by_cases hInP : lo ≤ 2 * i ∧ 2 * i < hi
      · rw [poisonRange_getD_inside _ hInP, poisonRange_getD_inside _ hInP]
      · have hOutP : hi ≤ 2 * i ∨ 2 * i < lo := by omega
        rw [poisonRange_getD_outside _ hOutP, poisonRange_getD_outside _ hOutP, hw.2.2.1 buf v i hOutW]

private theorem writer_poisonRanges_comm {w : SurfaceWriter} (hw : WriterWf w)
    (rs : List L2Range) (buf : Surface UInt16)
    (hDisj : ∀ r ∈ rs, r.hi ≤ w.lo ∨ w.hi ≤ r.lo)
    (v : Nat → Nat → Nat → Option UInt16) :
    poisonRanges (w.apply buf v) rs = w.apply (poisonRanges buf rs) v := by
  induction rs generalizing buf with
  | nil => rfl
  | cons r rs ih =>
    simp only [poisonRanges]
    rw [writer_poisonRange_comm hw buf (hDisj r (List.mem_cons_self ..)) v]
    exact ih (poisonRange buf r.lo r.hi) (fun r' hr' => hDisj r' (List.mem_cons_of_mem _ hr'))

private theorem writer_writer_comm {w1 w2 : SurfaceWriter}
    (hw1 : WriterWf w1) (hw2 : WriterWf w2) (buf : Surface UInt16)
    (hDisj : w1.hi ≤ w2.lo ∨ w2.hi ≤ w1.lo)
    (v1 v2 : Nat → Nat → Nat → Option UInt16) :
    w2.apply (w1.apply buf v1) v2 = w1.apply (w2.apply buf v2) v1 := by
  apply array_ext_getD none
  · rw [hw2.2.1, hw1.2.1, hw1.2.1, hw2.2.1]; omega
  · intro i
    by_cases hIn1 : w1.lo ≤ 2 * i ∧ 2 * i < w1.hi
    · have hOut2 : 2 * i < w2.lo ∨ w2.hi ≤ 2 * i := by omega
      rw [hw2.2.2.1 (w1.apply buf v1) v2 i hOut2]
      exact (hw1.2.2.2 (w2.apply buf v2) buf v1 i hIn1.1 hIn1.2 (hw2.2.2.1 buf v2 i hOut2)).symm
    · by_cases hIn2 : w2.lo ≤ 2 * i ∧ 2 * i < w2.hi
      · have hOut1 : 2 * i < w1.lo ∨ w1.hi ≤ 2 * i := by omega
        rw [hw1.2.2.1 (w2.apply buf v2) v1 i hOut1]
        exact hw2.2.2.2 (w1.apply buf v1) buf v2 i hIn2.1 hIn2.2 (hw1.2.2.1 buf v1 i hOut1)
      · have hOut1 : 2 * i < w1.lo ∨ w1.hi ≤ 2 * i := by omega
        have hOut2 : 2 * i < w2.lo ∨ w2.hi ≤ 2 * i := by omega
        rw [hw2.2.2.1 _ v2 i hOut2, hw1.2.2.1 _ v1 i hOut1, hw1.2.2.1 _ v1 i hOut1, hw2.2.2.1 _ v2 i hOut2]

private def writeProgTarget (st : ProgState) (tgt : MemTarget) (wr : SurfaceWriter)
    (val : Nat → Nat → Nat → Option UInt16) : Except String ProgState :=
  match tgt with
  | .inputSurf _ _ => .error "cannot write to an input surface"
  | .outputSurf addr _ =>
    if st.outputs.any (fun q => q.1.sect.addr == addr) then
      .ok { st with
        outputs := st.outputs.map fun q =>
          if q.1.sect.addr == addr then (q.1, wr.apply q.2 val) else q }
    else
      .error s!"output surface at {toHex addr.toNat} not found in machine state"
  | .l2 => .ok { st with l2 := wr.apply st.l2 val }
  | .scratch _ => .ok { st with scratch := wr.apply st.scratch val }

private theorem writeProgTarget_with_l2 (st : ProgState) (l2' : Surface UInt16) {tgt : MemTarget}
    (hne : tgt ≠ .l2) (wr : SurfaceWriter) (val : Nat → Nat → Nat → Option UInt16) :
    writeProgTarget { st with l2 := l2' } tgt wr val =
      (writeProgTarget st tgt wr val).map (fun st' => { st' with l2 := l2' }) := by
  cases tgt <;> simp [writeProgTarget, Except.map] at hne ⊢
  split <;> rfl

private theorem writeProgTarget_nonL2_l2 {st st' : ProgState} {tgt : MemTarget}
    (hne : tgt ≠ .l2) {wr : SurfaceWriter} {val : Nat → Nat → Nat → Option UInt16}
    (hOk : writeProgTarget st tgt wr val = .ok st') : st'.l2 = st.l2 := by
  cases tgt <;> simp [writeProgTarget] at hne hOk
  · split at hOk <;> cases hOk; rfl
  · cases hOk; rfl

/-- Helper action descriptors to factor the 4×4 distinct-task commutativity proof cleanly!
    Every `machineMicroStep ops m` reduces to one of 5 primitive micro-actions. -/
private inductive MicroAction where
  | noop
  | load (isSrc2 : Bool) (t : Nat) (c h w lo hi : Nat)
      (tgt : MemTarget) (stage? : Option L2Range)
      (offAt : Nat → Nat → Nat → Nat)
  | computeL2 (t : Nat) (wr : SurfaceWriter) (need2 : Bool)
      (makeOut : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
                 (Nat → Nat → Nat → Option UInt16))
  | computeDma (t : Nat) (dstStage? : Option L2Range) (need2 : Bool)
      (makeOut : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
                 (Nat → Nat → Nat → Option UInt16))
  | drainDma (t : Nat) (tgt : MemTarget) (wr : SurfaceWriter)

private def readLoad (st : ProgState) (c h w : Nat) (tgt : MemTarget)
    (offAt : Nat → Nat → Nat → Nat) :
    Except String (Nat → Nat → Nat → Option UInt16) :=
  match st.readBuf tgt with
  | .error _ => .error microOpErr
  | .ok srcBuf =>
    let read (ch y x : Nat) : Option UInt16 :=
      if ch < c ∧ y < h ∧ x < w then
        srcBuf.getD (offAt ch y x / 2) none
      else none
    if !allCoords c h w (fun ch y x => (read ch y x).isSome) then .error microOpErr
    else .ok read

private def fetchSrcs (s : MicroProgState) (t : Nat) (need2 : Bool)
    (mk : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
          (Nat → Nat → Nat → Option UInt16)) :
    Option (Nat → Nat → Nat → Option UInt16) :=
  if need2 then
    match s.src1Buf t, s.src2Buf t with
    | some r1, some r2 => some (mk r1 r2)
    | _, _ => none
  else
    match s.src1Buf t with
    | some r1 => some (mk r1 (fun _ _ _ => none))
    | none => none

private def execAction (act : MicroAction) (s : MicroProgState) : Except String MicroProgState :=
  match act with
  | .noop => .ok s
  | .load isSrc2 t c h w _ _ tgt stage? offAt =>
    match readLoad s.prog c h w tgt offAt with
    | .error e => .error e
    | .ok read =>
      if isSrc2 then
        .ok { s with
          prog := { s.prog with l2 := poisonRanges s.prog.l2 stage?.toList }
          src2Buf := fun k => if k == t then some read else s.src2Buf k }
      else
        .ok { s with
          prog := { s.prog with l2 := poisonRanges s.prog.l2 stage?.toList }
          src1Buf := fun k => if k == t then some read else s.src1Buf k }
  | .computeL2 t wr need2 makeOut =>
    match fetchSrcs s t need2 makeOut with
    | none => .error microOpErr
    | some outVal =>
      .ok { s with prog := { s.prog with l2 := wr.apply s.prog.l2 outVal } }
  | .computeDma t dstStage? need2 makeOut =>
    match fetchSrcs s t need2 makeOut with
    | none => .error microOpErr
    | some outVal =>
      .ok { s with
        prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }
        resBuf := fun k => if k == t then some outVal else s.resBuf k }
  | .drainDma t tgt wr =>
    match s.resBuf t with
    | none => .error microOpErr
    | some outVal =>
      match writeProgTarget s.prog tgt wr outVal with
      | .error _ => .error microOpErr
      | .ok prog' => .ok { s with prog := prog' }

private def ActionWf (info : HwxInfo) (surfRes : ValidatedSurface → BarResource)
    (fp : VerifiedTaskFootprint) (m : MicroOp) : MicroAction → Prop
  | .noop => True
  | .load _ t c h w lo hi tgt stage? offAt =>
    t = m.task ∧
    (∀ ch < c, ∀ y < h, ∀ x < w, offAt ch y x % 2 = 0 ∧ lo ≤ offAt ch y x ∧ offAt ch y x + 1 < hi) ∧
    (∀ a s, tgt ≠ .outputSurf a s) ∧
    (tgt = .l2 → L2Covered fp m false lo hi) ∧
    (tgt ≠ .l2 → DramCovered info surfRes fp t m false tgt lo hi) ∧
    (∀ r, stage? = some r → L2Covered fp m true r.lo r.hi)
  | .computeL2 t wr _ _ =>
    t = m.task ∧ WriterWf wr ∧ L2Covered fp m true wr.lo wr.hi
  | .computeDma t dstStage? _ _ =>
    t = m.task ∧ ∀ r, dstStage? = some r → L2Covered fp m true r.lo r.hi
  | .drainDma t tgt wr =>
    t = m.task ∧ WriterWf wr ∧
    tgt ≠ .l2 ∧ (∀ a s, tgt ≠ .inputSurf a s) ∧
    DramCovered info surfRes fp t m true tgt wr.lo wr.hi

private theorem action_of_microStep
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {ops : Array DecodedTaskOp} {fps : Array VerifiedTaskFootprint}
    (hSz : ops.size = fps.size)
    (hWf : ∀ i (hi : i < ops.size), DecodedTaskOpWf ops[i])
    (hFp : ∀ i (hi : i < ops.size), TaskOpWithinFootprint info surfRes i ops[i] (fps[i]'(by omega)))
    (m : MicroOp) (hm : m.task < ops.size) :
    ∃ act : MicroAction,
      (∀ s, machineMicroStep ops m s = execAction act s) ∧
      ActionWf info surfRes fps[m.task]! m act := by
  have hAt : ops[m.task]? = some ops[m.task] := by simp [hm]
  have hW := hWf m.task hm
  have hF := hFp m.task hm
  have hFpEq : fps[m.task]! = fps[m.task]'(by omega) := getElem!_pos fps m.task (by omega)
  rw [hFpEq]
  cases hOp : ops[m.task] with
  | oneSrc c h w src dst srcStage? dstStage? f =>
    rw [hOp] at hAt hW hF
    rcases hW with ⟨hc0, hh0, hw0, hsSrc, hsDst, _, _, _, _, _, _, hSrcNoOut, hDstNoIn, _⟩
    rcases hF with ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩
    cases m with
    | s1 t =>
      dsimp only [MicroOp.task] at hAt hF1 hF2 hF3 ⊢
      refine ⟨.load false t c h w src.port.base (src.port.base + src.port.extent c h w) src.target srcStage?
        (fun a b d => src.port.offset a b d), ?_, ?_⟩
      · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction, readLoad]
        cases s.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf => dsimp only; split <;> simp
      · refine ⟨rfl, fun a ha b hb d hd => ⟨mf_port_offset_even hsSrc a b d, mf_port_offset_in_extent hsSrc ha hb hd⟩,
          hSrcNoOut, hF1, hF2, hF3⟩
    | s2 t =>
      dsimp only [MicroOp.task] at hAt
      exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, execAction], trivial⟩
    | c t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      cases hDt : dst.target with
      | l2 =>
        refine ⟨.computeL2 t (memPortWriter dst.port c h w) false
          (fun r1 _ ch y x => if ch < c ∧ y < h ∧ x < w then (r1 ch y x).map f else none), ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs, memPortWriter]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, memPortWriter_wf hsDst hc0 hh0 hw0, hF4 hDt⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        refine ⟨.computeDma t dstStage? false (fun r1 _ ch y x => if ch < c ∧ y < h ∧ x < w then (r1 ch y x).map f else none), ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, hF6⟩
    | r t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      cases hDt : dst.target with
      | l2 =>
        exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, hDt, execAction], trivial⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
        refine ⟨.drainDma t dst.target (memPortWriter dst.port c h w), ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction]; rw [hDt]
          cases s.resBuf t with
          | none => rfl
          | some v =>
            have hEqW : writeProgTarget s.prog dst.target (memPortWriter dst.port c h w) v =
                s.prog.writeBuf dst.target dst.port c h w v := by cases dst.target <;> rfl
            dsimp only; rw [← hDt, hEqW]; cases s.prog.writeBuf dst.target dst.port c h w v <;> rfl
        · exact ⟨rfl, memPortWriter_wf hsDst hc0 hh0 hw0, hNeL2, hDstNoIn, hF5 hNeL2⟩
  | twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? bop =>
    rw [hOp] at hAt hW hF
    rcases hW with ⟨hc0, hh0, hw0, hc1, hh1, hw1, hc2, hh2, hw2, hsSrc1, hsSrc2, hsDst,
      _, _, _, _, _, _, hS1NoOut, hS2NoOut, hDstNoIn, _⟩
    rcases hF with ⟨hF1, hF2, hF3, hF4, hF5, hF6, hF7, hF8, hF9⟩
    cases m with
    | s1 t =>
      dsimp only [MicroOp.task] at hAt hF1 hF2 hF3 ⊢
      refine ⟨.load false t c h w src1.port.base (src1.port.base + src1.port.extent c1 h1 w1) src1.target src1Stage?
        (fun a b d => src1.port.offset (bcastIdx c1 a) (bcastIdx h1 b) (bcastIdx w1 d)), ?_, ?_⟩
      · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction, readLoad]
        cases s.prog.readBuf src1.target with
        | error _ => rfl
        | ok srcBuf => dsimp only; split <;> simp
      · refine ⟨rfl, fun a ha b hb d hd =>
          ⟨mf_port_offset_even hsSrc1 _ _ _,
           mf_port_offset_in_extent hsSrc1 (bcastIdx_lt hc0 hc1 ha) (bcastIdx_lt hh0 hh1 hb) (bcastIdx_lt hw0 hw1 hd)⟩,
          hS1NoOut, hF1, hF2, hF3⟩
    | s2 t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      refine ⟨.load true t c h w src2.port.base (src2.port.base + src2.port.extent c2 h2 w2) src2.target src2Stage?
        (fun a b d => src2.port.offset (bcastIdx c2 a) (bcastIdx h2 b) (bcastIdx w2 d)), ?_, ?_⟩
      · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction, readLoad]
        cases s.prog.readBuf src2.target with
        | error _ => rfl
        | ok srcBuf => dsimp only; split <;> simp
      · refine ⟨rfl, fun a ha b hb d hd =>
          ⟨mf_port_offset_even hsSrc2 _ _ _,
           mf_port_offset_in_extent hsSrc2 (bcastIdx_lt hc0 hc2 ha) (bcastIdx_lt hh0 hh2 hb) (bcastIdx_lt hw0 hw2 hd)⟩,
          hS2NoOut, hF4, hF5, hF6⟩
    | c t =>
      dsimp only [MicroOp.task] at hAt hF7 hF8 hF9 ⊢
      cases hDt : dst.target with
      | l2 =>
        refine ⟨.computeL2 t (memPortWriter dst.port c h w) true (fun r1 r2 ch y x =>
            if ch < c ∧ y < h ∧ x < w then (r1 ch y x).bind fun a => (r2 ch y x).map fun b => peF16Binary bop a b else none), ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs, memPortWriter]; cases s.src1Buf t <;> cases s.src2Buf t <;> simp
        · exact ⟨rfl, memPortWriter_wf hsDst hc0 hh0 hw0, hF7 hDt⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        refine ⟨.computeDma t dstStage? true (fun r1 r2 ch y x =>
            if ch < c ∧ y < h ∧ x < w then (r1 ch y x).bind fun a => (r2 ch y x).map fun b => peF16Binary bop a b else none), ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs]; cases s.src1Buf t <;> cases s.src2Buf t <;> simp
        · exact ⟨rfl, hF9⟩
    | r t =>
      dsimp only [MicroOp.task] at hAt hF7 hF8 hF9 ⊢
      cases hDt : dst.target with
      | l2 =>
        exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, hDt, execAction], trivial⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
        refine ⟨.drainDma t dst.target (memPortWriter dst.port c h w), ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction]; rw [hDt]
          cases s.resBuf t with
          | none => rfl
          | some v =>
            have hEqW : writeProgTarget s.prog dst.target (memPortWriter dst.port c h w) v =
                s.prog.writeBuf dst.target dst.port c h w v := by cases dst.target <;> rfl
            dsimp only; rw [← hDt, hEqW]; cases s.prog.writeBuf dst.target dst.port c h w v <;> rfl
        · exact ⟨rfl, memPortWriter_wf hsDst hc0 hh0 hw0, hNeL2, hDstNoIn, hF8 hNeL2⟩
  | neConv cin hin win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage? =>
    rw [hOp] at hAt hW hF
    rcases hW with ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, _, hsSrc, hsDst, _, _, _, _, hSrcNoOut, hDstNoIn, _⟩
    rcases hF with ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩
    cases m with
    | s1 t =>
      dsimp only [MicroOp.task] at hAt hF1 hF2 hF3 ⊢
      refine ⟨.load false t cin hin win src.port.base (src.port.base + src.port.extent cin hin win) src.target srcStage?
        (fun a b d => src.port.offset a b d), ?_, ?_⟩
      · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction, readLoad]
        cases s.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf => dsimp only; split <;> simp
      · refine ⟨rfl, fun a ha b hb d hd => ⟨mf_port_offset_even hsSrc a b d, mf_port_offset_in_extent hsSrc ha hb hd⟩,
          hSrcNoOut, hF1, hF2, hF3⟩
    | s2 t =>
      dsimp only [MicroOp.task] at hAt
      exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, execAction], trivial⟩
    | c t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      let mkOut := fun (readOpt : Nat → Nat → Nat → Option UInt16) (_ : Nat → Nat → Nat → Option UInt16) (oc oy ox : Nat) =>
        let cinW := if isDw then 1 else cin
        let taps := kh * kw
        let readIn (ch y x : Nat) : UInt16 := (readOpt ch y x).getD 0x0000
        let weightAt (oc ci tp : Nat) : UInt16 := kern.weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
        let biasAt (oc : Nat) : UInt16 := kern.bias.getD oc 0x0000
        if oc < cout ∧ oy < hout ∧ ox < wout then
          some (neConvPostOp kern.relu kern.lut? kern.neScale
            (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw readIn weightAt biasAt oc oy ox))
        else none
      cases hDt : dst.target with
      | l2 =>
        refine ⟨.computeL2 t (memPortWriter dst.port cout hout wout) false mkOut, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs, memPortWriter, mkOut]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, memPortWriter_wf hsDst hcout0 hhout0 hwout0, hF4 hDt⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        refine ⟨.computeDma t dstStage? false mkOut, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs, mkOut]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, hF6⟩
    | r t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      cases hDt : dst.target with
      | l2 =>
        exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, hDt, execAction], trivial⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
        refine ⟨.drainDma t dst.target (memPortWriter dst.port cout hout wout), ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction]; rw [hDt]
          cases s.resBuf t with
          | none => rfl
          | some v =>
            have hEqW : writeProgTarget s.prog dst.target (memPortWriter dst.port cout hout wout) v =
                s.prog.writeBuf dst.target dst.port cout hout wout v := by cases dst.target <;> rfl
            dsimp only; rw [← hDt, hEqW]; cases s.prog.writeBuf dst.target dst.port cout hout wout v <;> rfl
        · exact ⟨rfl, memPortWriter_wf hsDst hcout0 hhout0 hwout0, hNeL2, hDstNoIn, hF5 hNeL2⟩
  | pePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage? =>
    rw [hOp] at hAt hW hF
    rcases hW with ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, _, hsSrc, hsDst, _, _, _, _, hSrcNoOut, hDstNoIn, _⟩
    rcases hF with ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩
    cases m with
    | s1 t =>
      dsimp only [MicroOp.task] at hAt hF1 hF2 hF3 ⊢
      refine ⟨.load false t cin hin win src.port.base (src.port.base + src.port.extent cin hin win) src.target srcStage?
        (fun a b d => src.port.offset a b d), ?_, ?_⟩
      · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction, readLoad]
        cases s.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf => dsimp only; split <;> simp
      · refine ⟨rfl, fun a ha b hb d hd => ⟨mf_port_offset_even hsSrc a b d, mf_port_offset_in_extent hsSrc ha hb hd⟩,
          hSrcNoOut, hF1, hF2, hF3⟩
    | s2 t =>
      dsimp only [MicroOp.task] at hAt
      exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, execAction], trivial⟩
    | c t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      let mkOut := fun (readOpt : Nat → Nat → Nat → Option UInt16) (_ : Nat → Nat → Nat → Option UInt16) (ch oy ox : Nat) =>
        let readIn (c y x : Nat) : UInt16 := (readOpt c y x).getD 0x0000
        if ch < cout ∧ oy < hout ∧ ox < wout then
          some (evalPePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox)
        else none
      cases hDt : dst.target with
      | l2 =>
        refine ⟨.computeL2 t (memPortWriter dst.port cout hout wout) false mkOut, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs, memPortWriter, mkOut]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, memPortWriter_wf hsDst hcout0 hhout0 hwout0, hF4 hDt⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        refine ⟨.computeDma t dstStage? false mkOut, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs, mkOut]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, hF6⟩
    | r t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      cases hDt : dst.target with
      | l2 =>
        exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, hDt, execAction], trivial⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
        refine ⟨.drainDma t dst.target (memPortWriter dst.port cout hout wout), ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction]; rw [hDt]
          cases s.resBuf t with
          | none => rfl
          | some v =>
            have hEqW : writeProgTarget s.prog dst.target (memPortWriter dst.port cout hout wout) v =
                s.prog.writeBuf dst.target dst.port cout hout wout v := by cases dst.target <;> rfl
            dsimp only; rw [← hDt, hEqW]; cases s.prog.writeBuf dst.target dst.port cout hout wout v <;> rfl
        · exact ⟨rfl, memPortWriter_wf hsDst hcout0 hhout0 hwout0, hNeL2, hDstNoIn, hF5 hNeL2⟩
  | nePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage? =>
    rw [hOp] at hAt hW hF
    rcases hW with ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, _, hsSrc, hsDst, _, _, _, _, hSrcNoOut, hDstNoIn, _⟩
    rcases hF with ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩
    cases m with
    | s1 t =>
      dsimp only [MicroOp.task] at hAt hF1 hF2 hF3 ⊢
      refine ⟨.load false t cin hin win src.port.base (src.port.base + src.port.extent cin hin win) src.target srcStage?
        (fun a b d => src.port.offset a b d), ?_, ?_⟩
      · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction, readLoad]
        cases s.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf => dsimp only; split <;> simp
      · refine ⟨rfl, fun a ha b hb d hd => ⟨mf_port_offset_even hsSrc a b d, mf_port_offset_in_extent hsSrc ha hb hd⟩,
          hSrcNoOut, hF1, hF2, hF3⟩
    | s2 t =>
      dsimp only [MicroOp.task] at hAt
      exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, execAction], trivial⟩
    | c t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      let mkOut := fun (readOpt : Nat → Nat → Nat → Option UInt16) (_ : Nat → Nat → Nat → Option UInt16) (ch oy ox : Nat) =>
        let readIn (c y x : Nat) : UInt16 := (readOpt c y x).getD 0x0000
        if ch < cout ∧ oy < hout ∧ ox < wout then
          some (evalNePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox)
        else none
      cases hDt : dst.target with
      | l2 =>
        refine ⟨.computeL2 t (memPortWriter dst.port cout hout wout) false mkOut, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs, memPortWriter, mkOut]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, memPortWriter_wf hsDst hcout0 hhout0 hwout0, hF4 hDt⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        refine ⟨.computeDma t dstStage? false mkOut, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs, mkOut]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, hF6⟩
    | r t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      cases hDt : dst.target with
      | l2 =>
        exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, hDt, execAction], trivial⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
        refine ⟨.drainDma t dst.target (memPortWriter dst.port cout hout wout), ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction]; rw [hDt]
          cases s.resBuf t with
          | none => rfl
          | some v =>
            have hEqW : writeProgTarget s.prog dst.target (memPortWriter dst.port cout hout wout) v =
                s.prog.writeBuf dst.target dst.port cout hout wout v := by cases dst.target <;> rfl
            dsimp only; rw [← hDt, hEqW]; cases s.prog.writeBuf dst.target dst.port cout hout wout v <;> rfl
        · exact ⟨rfl, memPortWriter_wf hsDst hcout0 hhout0 hwout0, hNeL2, hDstNoIn, hF5 hNeL2⟩
  | peReduce sN sC sH sD w kind src dst srcStage? dstStage? =>
    rw [hOp] at hAt hW hF
    rcases hW with ⟨hsN0, hsC0, hsH0, hsD0, hw0, hsSrc, hsDst, _, _, _, _, hSrcNoOut, hDstNoIn, _⟩
    rcases hF with ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩
    cases m with
    | s1 t =>
      dsimp only [MicroOp.task] at hAt hF1 hF2 hF3 ⊢
      refine ⟨.load false t (sN * sC) (sH * sD) w src.base (src.base + src.extent sN sC sH sD w) src.target srcStage?
        (fun nc hd x => src.offset (nc / sC) (nc % sC) (hd / sD) (hd % sD) x), ?_, ?_⟩
      · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction, readLoad]
        cases s.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf => dsimp only; split <;> simp
      · refine ⟨rfl, fun nc hnc hd hhd x hx => ?_, hSrcNoOut, hF1, hF2, hF3⟩
        have hn : nc / sC < sN := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hnc)
        have hc : nc % sC < sC := Nat.mod_lt nc hsC0
        have hh : hd / sD < sH := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hhd)
        have hd' : hd % sD < sD := Nat.mod_lt hd hsD0
        exact ⟨peRedSrc_offset_even hsSrc _ _ _ _ _, peRedSrc_offset_in_extent hsSrc hn hc hh hd' hx⟩
    | s2 t =>
      dsimp only [MicroOp.task] at hAt
      exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, execAction], trivial⟩
    | c t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      let mkOut := fun (readOpt : Nat → Nat → Nat → Option UInt16) (_ : Nat → Nat → Nat → Option UInt16) (n c _ : Nat) =>
        if n < sN ∧ c < sC then
          let readIn (h d x : Nat) : UInt16 := (readOpt (n * sC + c) (h * sD + d) x).getD 0x0000
          some (evalPeReduceCell sH sD w kind readIn)
        else none
      cases hDt : dst.target with
      | l2 =>
        refine ⟨.computeL2 t (peRedDstWriter dst sN sC) false mkOut, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs, peRedDstWriter, mkOut]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, peRedDstWriter_wf hsDst hsN0 hsC0, hF4 hDt⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        refine ⟨.computeDma t dstStage? false mkOut, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs, mkOut]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, hF6⟩
    | r t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      cases hDt : dst.target with
      | l2 =>
        exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, hDt, execAction], trivial⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
        refine ⟨.drainDma t dst.target (peRedDstWriter dst sN sC), ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction]; rw [hDt]
          cases s.resBuf t with
          | none => rfl
          | some v =>
            have hEqW : writeProgTarget s.prog dst.target (peRedDstWriter dst sN sC) v =
                s.prog.writePeRedBuf dst sN sC (fun n c => v n c 0) := by
              unfold writeProgTarget ProgState.writePeRedBuf peRedDstWriter; cases dst.target <;> rfl
            dsimp only; rw [← hDt, hEqW]; cases s.prog.writePeRedBuf dst sN sC (fun n c => v n c 0) <;> rfl
        · exact ⟨rfl, peRedDstWriter_wf hsDst hsN0 hsC0, hNeL2, hDstNoIn, hF5 hNeL2⟩
  | neChannelReduce cin h w kind src dst srcStage? dstStage? =>
    rw [hOp] at hAt hW hF
    rcases hW with ⟨hcin0, hh0, hw0, hsSrc, hsDst, _, _, _, _, hSrcNoOut, hDstNoIn, _⟩
    rcases hF with ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩
    cases m with
    | s1 t =>
      dsimp only [MicroOp.task] at hAt hF1 hF2 hF3 ⊢
      refine ⟨.load false t cin h w src.port.base (src.port.base + src.port.extent cin h w) src.target srcStage?
        (fun a b d => src.port.offset a b d), ?_, ?_⟩
      · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction, readLoad]
        cases s.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf => dsimp only; split <;> simp
      · refine ⟨rfl, fun a ha b hb d hd => ⟨mf_port_offset_even hsSrc a b d, mf_port_offset_in_extent hsSrc ha hb hd⟩,
          hSrcNoOut, hF1, hF2, hF3⟩
    | s2 t =>
      dsimp only [MicroOp.task] at hAt
      exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, execAction], trivial⟩
    | c t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      let mkOut := fun (readOpt : Nat → Nat → Nat → Option UInt16) (_ : Nat → Nat → Nat → Option UInt16) (ch oy ox : Nat) =>
        let readIn (c y x : Nat) : UInt16 := (readOpt c y x).getD 0x0000
        if ch < 1 ∧ oy < h ∧ ox < w then
          some (evalNeChannelReducePixel cin kind readIn oy ox)
        else none
      cases hDt : dst.target with
      | l2 =>
        refine ⟨.computeL2 t (memPortWriter dst.port 1 h w) false mkOut, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs, memPortWriter, mkOut]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, memPortWriter_wf hsDst (by omega) hh0 hw0, hF4 hDt⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        refine ⟨.computeDma t dstStage? false mkOut, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs, mkOut]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, hF6⟩
    | r t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      cases hDt : dst.target with
      | l2 =>
        exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, hDt, execAction], trivial⟩
      | inputSurf _ _ | outputSurf _ _ | scratch _ =>
        have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
        refine ⟨.drainDma t dst.target (memPortWriter dst.port 1 h w), ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction]; rw [hDt]
          cases s.resBuf t with
          | none => rfl
          | some v =>
            have hEqW : writeProgTarget s.prog dst.target (memPortWriter dst.port 1 h w) v =
                s.prog.writeBuf dst.target dst.port 1 h w v := by cases dst.target <;> rfl
            dsimp only; rw [← hDt, hEqW]; cases s.prog.writeBuf dst.target dst.port 1 h w v <;> rfl
        · exact ⟨rfl, memPortWriter_wf hsDst (by omega) hh0 hw0, hNeL2, hDstNoIn, hF5 hNeL2⟩

private theorem fun_update_comm {α : Type} {t1 t2 : Nat} (hne : t1 ≠ t2) (v1 v2 : α) (f : Nat → α) :
    (fun k => if k = t2 then v2 else if k = t1 then v1 else f k) =
    (fun k => if k = t1 then v1 else if k = t2 then v2 else f k) := by
  funext k
  by_cases h1 : k = t1 <;> by_cases h2 : k = t2
  · exact absurd (h1.symm.trans h2) hne
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp [h1, h2]

private theorem load_read_invariant_under_l2
    {c h w lo hi : Nat} {tgt : MemTarget} {offAt : Nat → Nat → Nat → Nat}
    {st : ProgState} {l2' : Surface UInt16}
    (hOff : ∀ ch < c, ∀ y < h, ∀ x < w, offAt ch y x % 2 = 0 ∧ lo ≤ offAt ch y x ∧ offAt ch y x + 1 < hi)
    (hL2Eq : tgt = .l2 → ∀ i, lo ≤ 2 * i → 2 * i < hi → l2'.getD i none = st.l2.getD i none) :
    match st.readBuf tgt, ({ st with l2 := l2' }).readBuf tgt with
    | .ok b1, .ok b2 =>
      (fun ch y x => if ch < c ∧ y < h ∧ x < w then b1.getD (offAt ch y x / 2) none else none) =
      (fun ch y x => if ch < c ∧ y < h ∧ x < w then b2.getD (offAt ch y x / 2) none else none)
    | .error _, .error _ => True
    | _, _ => False := by
  cases ht : tgt with
  | l2 =>
    simp only [ProgState.readBuf]
    funext ch y x
    split
    · rename_i hB
      have ⟨hev, hlo, hhi⟩ := hOff ch hB.1 y hB.2.1 x hB.2.2
      exact (hL2Eq ht (offAt ch y x / 2) (by omega) (by omega)).symm
    · rfl
  | inputSurf a sp | outputSurf a sp | scratch sp =>
    have hEq := readBuf_with_l2 st l2' (tgt := tgt) (by rw [ht]; intro hc; cases hc)
    rw [ht] at hEq; rw [hEq]
    cases st.readBuf _ <;> simp

private theorem writeProgTarget_readBuf_invariant
    {st st' : ProgState} {dstTgt srcTgt : MemTarget} {wr : SurfaceWriter} {c h w lo hi : Nat}
    {offAt : Nat → Nat → Nat → Nat} {outVal : Nat → Nat → Nat → Option UInt16}
    (hOff : ∀ ch < c, ∀ y < h, ∀ x < w, offAt ch y x % 2 = 0 ∧ lo ≤ offAt ch y x ∧ offAt ch y x + 1 < hi)
    (hWrWf : WriterWf wr)
    (hDstNeL2 : dstTgt ≠ .l2) (hDstNoIn : ∀ a s, dstTgt ≠ .inputSurf a s)
    (hSrcNoOut : ∀ a s, srcTgt ≠ .outputSurf a s)
    (hScrDisj : ∀ s1 s2, dstTgt = .scratch s1 → srcTgt = .scratch s2 → wr.hi ≤ lo ∨ hi ≤ wr.lo)
    (hWr : writeProgTarget st dstTgt wr outVal = .ok st') :
    match st.readBuf srcTgt, st'.readBuf srcTgt with
    | .ok b1, .ok b2 =>
      (fun ch y x => if ch < c ∧ y < h ∧ x < w then b1.getD (offAt ch y x / 2) none else none) =
      (fun ch y x => if ch < c ∧ y < h ∧ x < w then b2.getD (offAt ch y x / 2) none else none)
    | .error _, .error _ => True
    | _, _ => False := by
  cases hdt : dstTgt with
  | l2 => exact absurd hdt hDstNeL2
  | inputSurf a sp => exact absurd hdt (hDstNoIn a sp)
  | outputSurf a sp =>
    rw [hdt] at hWr; simp only [writeProgTarget] at hWr
    split at hWr
    · cases hWr
      cases hst : srcTgt with
      | outputSurf a2 sp2 => exact absurd hst (hSrcNoOut a2 sp2)
      | inputSurf _ _ => simp only [ProgState.readBuf]; cases st.inputs.find? _ <;> simp
      | l2 => simp [ProgState.readBuf]
      | scratch _ => simp [ProgState.readBuf]
    · cases hWr
  | scratch sp1 =>
    rw [hdt] at hWr; simp only [writeProgTarget, Except.ok.injEq] at hWr; subst hWr
    cases hst : srcTgt with
    | outputSurf a2 sp2 => exact absurd hst (hSrcNoOut a2 sp2)
    | inputSurf _ _ => simp only [ProgState.readBuf]; cases st.inputs.find? _ <;> simp
    | l2 => simp [ProgState.readBuf]
    | scratch sp2 =>
      simp only [ProgState.readBuf]
      funext ch y x
      split
      · rename_i hB
        have ⟨hev, hlo, hhi⟩ := hOff ch hB.1 y hB.2.1 x hB.2.2
        have hDisj := hScrDisj sp1 sp2 hdt hst
        exact (hWrWf.2.2.1 st.scratch outVal (offAt ch y x / 2) (by omega)).symm
      · rfl

private def MicroAction.rank : MicroAction → Nat
  | .noop => 0
  | .load _ _ _ _ _ _ _ _ _ _ => 1
  | .computeL2 _ _ _ _ => 2
  | .computeDma _ _ _ _ => 3
  | .drainDma _ _ _ => 4

private theorem microOpsConflict_symm {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (h : MicroOpsConflict fps m1 m2) : MicroOpsConflict fps m2 m1 := by
  rcases h with ⟨heq, hph⟩ | ⟨hne, hcd⟩
  · exact Or.inl ⟨heq.symm, fun hp => hph (Or.elim hp (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩))⟩
  · refine Or.inr ⟨hne.symm, ?_⟩
    rcases hcd with ⟨h1, h2, a, ha, b, hb, hta, htb, hw, hov⟩ | ⟨h1, h2, a, ha, b, hb, hoa, hob, hres, hw, hov⟩
    · exact Or.inl ⟨h2, h1, b, hb, a, ha, htb, hta, Or.elim hw Or.inr Or.inl, by rw [vIntervalsOverlap_symm]; exact hov⟩
    · exact Or.inr ⟨h2, h1, b, hb, a, ha, hob, hoa, hres.symm, Or.elim hw Or.inr Or.inl, by rw [vIntervalsOverlap_symm]; exact hov⟩

private theorem readLoad_error_eq {st : ProgState} {c h w : Nat} {tgt : MemTarget}
    {offAt : Nat → Nat → Nat → Nat} {e : String}
    (h : readLoad st c h w tgt offAt = .error e) : e = microOpErr := by
  unfold readLoad at h
  cases hR : st.readBuf tgt with
  | error _ => rw [hR] at h; cases h; rfl
  | ok _ => rw [hR] at h; dsimp only at h; split at h <;> cases h; rfl

private theorem readLoad_with_l2
    {c h w lo hi : Nat} {tgt : MemTarget} {offAt : Nat → Nat → Nat → Nat}
    {st : ProgState} {l2' : Surface UInt16}
    (hOff : ∀ ch < c, ∀ y < h, ∀ x < w, offAt ch y x % 2 = 0 ∧ lo ≤ offAt ch y x ∧ offAt ch y x + 1 < hi)
    (hL2Eq : tgt = .l2 → ∀ i, lo ≤ 2 * i → 2 * i < hi → l2'.getD i none = st.l2.getD i none) :
    readLoad { st with l2 := l2' } c h w tgt offAt = readLoad st c h w tgt offAt := by
  have hInv := load_read_invariant_under_l2 hOff hL2Eq
  unfold readLoad
  cases h1 : st.readBuf tgt <;> cases h2 : ({ st with l2 := l2' }).readBuf tgt
  · rfl
  · rw [h1, h2] at hInv; exact False.elim hInv
  · rw [h1, h2] at hInv; exact False.elim hInv
  · rw [h1, h2] at hInv; dsimp only at hInv ⊢
    exact congrArg (fun rd : Nat → Nat → Nat → Option UInt16 =>
      if !allCoords c h w (fun ch y x => (rd ch y x).isSome) then Except.error microOpErr else Except.ok rd) hInv.symm

private theorem readLoad_writeProgTarget
    {st st' : ProgState} {dstTgt srcTgt : MemTarget} {wr : SurfaceWriter} {c h w lo hi : Nat}
    {offAt : Nat → Nat → Nat → Nat} {outVal : Nat → Nat → Nat → Option UInt16}
    (hOff : ∀ ch < c, ∀ y < h, ∀ x < w, offAt ch y x % 2 = 0 ∧ lo ≤ offAt ch y x ∧ offAt ch y x + 1 < hi)
    (hWrWf : WriterWf wr)
    (hDstNeL2 : dstTgt ≠ .l2) (hDstNoIn : ∀ a s, dstTgt ≠ .inputSurf a s)
    (hSrcNoOut : ∀ a s, srcTgt ≠ .outputSurf a s)
    (hScrDisj : ∀ s1 s2, dstTgt = .scratch s1 → srcTgt = .scratch s2 → wr.hi ≤ lo ∨ hi ≤ wr.lo)
    (hWr : writeProgTarget st dstTgt wr outVal = .ok st') :
    readLoad st' c h w srcTgt offAt = readLoad st c h w srcTgt offAt := by
  have hInv := writeProgTarget_readBuf_invariant hOff hWrWf hDstNeL2 hDstNoIn hSrcNoOut hScrDisj hWr
  unfold readLoad
  cases h1 : st.readBuf srcTgt <;> cases h2 : st'.readBuf srcTgt
  · rfl
  · rw [h1, h2] at hInv; exact False.elim hInv
  · rw [h1, h2] at hInv; exact False.elim hInv
  · rw [h1, h2] at hInv; dsimp only at hInv ⊢
    exact congrArg (fun rd : Nat → Nat → Nat → Option UInt16 =>
      if !allCoords c h w (fun ch y x => (rd ch y x).isSome) then Except.error microOpErr else Except.ok rd) hInv.symm

private theorem fetchSrcs_with_prog (s : MicroProgState) (p : ProgState) (t : Nat) (need2 : Bool)
    (mk : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
          (Nat → Nat → Nat → Option UInt16)) :
    fetchSrcs { s with prog := p } t need2 mk = fetchSrcs s t need2 mk := rfl

private theorem fetchSrcs_with_res (s : MicroProgState) (p : ProgState)
    (rb : Nat → Option (Nat → Nat → Nat → Option UInt16)) (t : Nat) (need2 : Bool)
    (mk : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
          (Nat → Nat → Nat → Option UInt16)) :
    fetchSrcs { s with prog := p, resBuf := rb } t need2 mk = fetchSrcs s t need2 mk := rfl

private theorem fetchSrcs_with_src1 (s : MicroProgState) (p : ProgState) {t1 t2 : Nat} (hne : t1 ≠ t2)
    (v : Option (Nat → Nat → Nat → Option UInt16)) (need2 : Bool)
    (mk : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
          (Nat → Nat → Nat → Option UInt16)) :
    fetchSrcs { s with prog := p, src1Buf := fun k => if k = t1 then v else s.src1Buf k } t2 need2 mk =
    fetchSrcs s t2 need2 mk := by
  simp [fetchSrcs, hne.symm]

private theorem fetchSrcs_with_src2 (s : MicroProgState) (p : ProgState) {t1 t2 : Nat} (hne : t1 ≠ t2)
    (v : Option (Nat → Nat → Nat → Option UInt16)) (need2 : Bool)
    (mk : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
          (Nat → Nat → Nat → Option UInt16)) :
    fetchSrcs { s with prog := p, src2Buf := fun k => if k = t1 then v else s.src2Buf k } t2 need2 mk =
    fetchSrcs s t2 need2 mk := by
  simp [fetchSrcs, hne.symm]

private theorem execAction_comm_distinct_le
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp} {a1 a2 : MicroAction}
    (hrank : a1.rank ≤ a2.rank)
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    (hw1 : ActionWf info surfRes fps[m1.task]! m1 a1)
    (hw2 : ActionWf info surfRes fps[m2.task]! m2 a2)
    (s : MicroProgState) :
    (execAction a1 s >>= execAction a2) = (execAction a2 s >>= execAction a1) := by
  cases a1 with
  | noop =>
    rw [show execAction .noop s = .ok s from rfl]
    dsimp only [bind, Except.bind]
    cases execAction a2 s <;> rfl
  | load is2_1 t1 c1 h1 w1 lo1 hi1 tgt1 stg1 off1 =>
    rcases hw1 with ⟨rfl, hoff1, hnoOut1, hl2_1, hdram1, hstg1⟩
    cases a2 with
    | noop => simp [MicroAction.rank] at hrank
    | load is2_2 t2 c2 h2 w2 lo2 hi2 tgt2 stg2 off2 =>
      rcases hw2 with ⟨rfl, hoff2, hnoOut2, hl2_2, hdram2, hstg2⟩
      have hRL12 := readLoad_with_l2 (st := s.prog) (l2' := poisonRanges s.prog.l2 stg1.toList)
        hoff2 (fun ht2l2 i hlo hhi => by
          apply poisonRanges_getD_outside; intro r hr
          cases hsr : stg1 with
          | none => rw [hsr] at hr; cases hr
          | some r0 =>
            rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
            have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl) (hstg1 r hsr) (hl2_2 ht2l2)
            omega)
      have hRL21 := readLoad_with_l2 (st := s.prog) (l2' := poisonRanges s.prog.l2 stg2.toList)
        hoff1 (fun ht1l2 i hlo hhi => by
          apply poisonRanges_getD_outside; intro r hr
          cases hsr : stg2 with
          | none => rw [hsr] at hr; cases hr
          | some r0 =>
            rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
            have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inr rfl) (hl2_1 ht1l2) (hstg2 r hsr)
            omega)
      simp only [execAction]
      cases hE1 : readLoad s.prog c1 h1 w1 tgt1 off1 <;> cases hE2 : readLoad s.prog c2 h2 w2 tgt2 off2
      · rw [readLoad_error_eq hE1, readLoad_error_eq hE2]; rfl
      · cases is2_2 <;> simp [execAction, bind, Except.bind, hRL21, hE1]
      · cases is2_1 <;> simp [execAction, bind, Except.bind, hRL12, hE2]
      · cases is2_1
        · cases is2_2
          · simp [execAction, bind, Except.bind, hRL12, hRL21, hE1, hE2, poisonRanges_comm, fun_update_comm hne]
          · simp [execAction, bind, Except.bind, hRL12, hRL21, hE1, hE2, poisonRanges_comm]
        · cases is2_2
          · simp [execAction, bind, Except.bind, hRL12, hRL21, hE1, hE2, poisonRanges_comm]
          · simp [execAction, bind, Except.bind, hRL12, hRL21, hE1, hE2, poisonRanges_comm, fun_update_comm hne]
    | computeL2 t2 wr2 need2 mk2 =>
      rcases hw2 with ⟨rfl, hwr2, hl2_2⟩
      simp only [execAction]
      cases hE1 : readLoad s.prog c1 h1 w1 tgt1 off1 <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rw [readLoad_error_eq hE1]; rfl
      · rename_i e1 outVal
        have hRL := readLoad_with_l2 (st := s.prog) (l2' := wr2.apply s.prog.l2 outVal)
          hoff1 (fun ht1l2 i hlo hhi => by
            have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inr rfl) (hl2_1 ht1l2) hl2_2
            exact hwr2.2.2.1 s.prog.l2 outVal i (by omega))
        simp [execAction, bind, Except.bind, hRL, hE1]
      · cases is2_1
        · simp [execAction, bind, Except.bind, fetchSrcs_with_src1 s _ hne, hE2]
        · simp [execAction, bind, Except.bind, fetchSrcs_with_src2 s _ hne, hE2]
      · rename_i r1 outVal
        have hRL := readLoad_with_l2 (st := s.prog) (l2' := wr2.apply s.prog.l2 outVal)
          hoff1 (fun ht1l2 i hlo hhi => by
            have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inr rfl) (hl2_1 ht1l2) hl2_2
            exact hwr2.2.2.1 s.prog.l2 outVal i (by omega))
        have hPW : poisonRanges (wr2.apply s.prog.l2 outVal) stg1.toList =
            wr2.apply (poisonRanges s.prog.l2 stg1.toList) outVal := by
          apply writer_poisonRanges_comm hwr2 stg1.toList s.prog.l2
          intro r hr
          cases hsr : stg1 with
          | none => rw [hsr] at hr; cases hr
          | some r0 =>
            rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
            exact l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl) (hstg1 r hsr) hl2_2
        cases is2_1
        · simp [execAction, bind, Except.bind, hRL, hE1, fetchSrcs_with_src1 s _ hne, hE2, hPW]
        · simp [execAction, bind, Except.bind, hRL, hE1, fetchSrcs_with_src2 s _ hne, hE2, hPW]
    | computeDma t2 dstStg2 need2 mk2 =>
      rcases hw2 with ⟨rfl, hstg2⟩
      have hRL := readLoad_with_l2 (st := s.prog) (l2' := poisonRanges s.prog.l2 dstStg2.toList)
        hoff1 (fun ht1l2 i hlo hhi => by
          apply poisonRanges_getD_outside; intro r hr
          cases hsr : dstStg2 with
          | none => rw [hsr] at hr; cases hr
          | some r0 =>
            rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
            have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inr rfl) (hl2_1 ht1l2) (hstg2 r hsr)
            omega)
      simp only [execAction]
      cases hE1 : readLoad s.prog c1 h1 w1 tgt1 off1 <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rw [readLoad_error_eq hE1]; rfl
      · simp [execAction, bind, Except.bind, hRL, hE1]
      · cases is2_1
        · simp [execAction, bind, Except.bind, fetchSrcs_with_src1 s _ hne, hE2]
        · simp [execAction, bind, Except.bind, fetchSrcs_with_src2 s _ hne, hE2]
      · cases is2_1
        · simp [execAction, bind, Except.bind, hRL, hE1, fetchSrcs_with_src1 s _ hne, hE2, poisonRanges_comm]
        · simp [execAction, bind, Except.bind, hRL, hE1, fetchSrcs_with_src2 s _ hne, hE2, poisonRanges_comm]
    | drainDma t2 tgt2 wr2 =>
      rcases hw2 with ⟨rfl, hwr2, hNeL2, hNoIn2, hdram2⟩
      simp only [execAction]
      cases hRes : s.resBuf m2.task with
      | none =>
        cases hE1 : readLoad s.prog c1 h1 w1 tgt1 off1
        · rw [readLoad_error_eq hE1]; rfl
        · cases is2_1 <;> simp [execAction, bind, Except.bind, hRes]
      | some outVal =>
        have hW2L2 := writeProgTarget_with_l2 s.prog (poisonRanges s.prog.l2 stg1.toList) hNeL2 wr2 outVal
        cases hWr : writeProgTarget s.prog tgt2 wr2 outVal with
        | error e =>
          rw [hWr] at hW2L2; simp only [Except.map] at hW2L2
          cases hE1 : readLoad s.prog c1 h1 w1 tgt1 off1
          · simp [bind, Except.bind, hWr, readLoad_error_eq hE1]
          · cases is2_1 <;> simp [execAction, bind, Except.bind, hRes, hWr, hW2L2]
        | ok prog' =>
          rw [hWr] at hW2L2; simp only [Except.map] at hW2L2
          have hL2Eq := writeProgTarget_nonL2_l2 hNeL2 hWr
          have hRL := readLoad_writeProgTarget hoff1 hwr2 hNeL2 hNoIn2 hnoOut1
            (fun sp1 sp2 hdt2 hst1 => by
              have hSrcNeL2 : tgt1 ≠ .l2 := by rw [hst1]; intro hc; cases hc
              have hd := dram_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inr rfl)
                (Or.inl ⟨sp2, sp1, hst1, hdt2⟩) (hdram1 hSrcNeL2) hdram2
              omega) hWr
          cases hE1 : readLoad s.prog c1 h1 w1 tgt1 off1
          · simp [execAction, bind, Except.bind, hWr, hRL, hE1]
          · cases is2_1 <;> simp [execAction, bind, Except.bind, hRes, hWr, hW2L2, hRL, hE1, hL2Eq]
  | computeL2 t1 wr1 need1 mk1 =>
    rcases hw1 with ⟨rfl, hwr1, hl2_1⟩
    cases a2 with
    | noop => simp [MicroAction.rank] at hrank
    | load _ _ _ _ _ _ _ _ _ _ => simp [MicroAction.rank] at hrank
    | computeL2 t2 wr2 need2 mk2 =>
      rcases hw2 with ⟨rfl, hwr2, hl2_2⟩
      have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl) hl2_1 hl2_2
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rfl
      · simp [execAction, bind, Except.bind, fetchSrcs_with_prog, hE1]
      · simp [execAction, bind, Except.bind, fetchSrcs_with_prog, hE2]
      · simp [execAction, bind, Except.bind, fetchSrcs_with_prog, hE1, hE2,
          writer_writer_comm hwr1 hwr2 s.prog.l2 hd]
    | computeDma t2 dstStg2 need2 mk2 =>
      rcases hw2 with ⟨rfl, hstg2⟩
      have hPW : ∀ v, poisonRanges (wr1.apply s.prog.l2 v) dstStg2.toList =
          wr1.apply (poisonRanges s.prog.l2 dstStg2.toList) v := by
        intro v
        apply writer_poisonRanges_comm hwr1 dstStg2.toList s.prog.l2
        intro r hr
        cases hsr : dstStg2 with
        | none => rw [hsr] at hr; cases hr
        | some r0 =>
          rw [hsr] at hr; simp at hr; subst hr
          have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl) hl2_1 (hstg2 r hsr)
          omega
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rfl
      · simp [execAction, bind, Except.bind, fetchSrcs_with_res, hE1]
      · simp [execAction, bind, Except.bind, fetchSrcs_with_prog, hE2]
      · simp [execAction, bind, Except.bind, fetchSrcs_with_res, hE1, hE2, hPW]
    | drainDma t2 tgt2 wr2 =>
      rcases hw2 with ⟨rfl, hwr2, hNeL2, hNoIn2, hdram2⟩
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hRes : s.resBuf m2.task
      · rfl
      · simp only [bind, Except.bind]
        cases writeProgTarget s.prog tgt2 wr2 _ <;> simp [execAction, fetchSrcs_with_prog, hE1]
      · simp [execAction, bind, Except.bind, hRes]
      · rename_i v1 outVal
        cases hWr : writeProgTarget s.prog tgt2 wr2 outVal with
        | error e =>
          have hWL2 := writeProgTarget_with_l2 s.prog (wr1.apply s.prog.l2 v1) hNeL2 wr2 outVal
          rw [hWr] at hWL2; simp only [Except.map] at hWL2
          simp [execAction, bind, Except.bind, hRes, hWr, hWL2]
        | ok prog' =>
          have hL2Eq := writeProgTarget_nonL2_l2 hNeL2 hWr
          have hWL2 := writeProgTarget_with_l2 s.prog (wr1.apply s.prog.l2 v1) hNeL2 wr2 outVal
          rw [hWr] at hWL2; simp only [Except.map] at hWL2
          simp [execAction, bind, Except.bind, hRes, hWr, hWL2, fetchSrcs_with_prog, hE1, hL2Eq]
  | computeDma t1 dstStg1 need1 mk1 =>
    rcases hw1 with ⟨rfl, hstg1⟩
    cases a2 with
    | noop => simp [MicroAction.rank] at hrank
    | load _ _ _ _ _ _ _ _ _ _ => simp [MicroAction.rank] at hrank
    | computeL2 _ _ _ _ => simp [MicroAction.rank] at hrank
    | computeDma t2 dstStg2 need2 mk2 =>
      rcases hw2 with ⟨rfl, hstg2⟩
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rfl
      · simp [execAction, bind, Except.bind, fetchSrcs_with_res, hE1]
      · simp [execAction, bind, Except.bind, fetchSrcs_with_res, hE2]
      · simp [execAction, bind, Except.bind, fetchSrcs_with_res, hE1, hE2, poisonRanges_comm, fun_update_comm hne]
    | drainDma t2 tgt2 wr2 =>
      rcases hw2 with ⟨rfl, hwr2, hNeL2, hNoIn2, hdram2⟩
      have hneB : (m2.task == m1.task) = false := beq_false_of_ne hne.symm
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hRes : s.resBuf m2.task
      · rfl
      · simp only [bind, Except.bind]
        cases writeProgTarget s.prog tgt2 wr2 _ <;> simp [execAction, fetchSrcs_with_prog, hE1]
      · simp [execAction, bind, Except.bind, hneB, hRes]
      · rename_i v1 outVal
        have hWL2 := writeProgTarget_with_l2 s.prog (poisonRanges s.prog.l2 dstStg1.toList) hNeL2 wr2 outVal
        cases hWr : writeProgTarget s.prog tgt2 wr2 outVal with
        | error e =>
          rw [hWr] at hWL2; simp only [Except.map] at hWL2
          simp [execAction, bind, Except.bind, hneB, hRes, hWr, hWL2]
        | ok prog' =>
          have hL2Eq := writeProgTarget_nonL2_l2 hNeL2 hWr
          rw [hWr] at hWL2; simp only [Except.map] at hWL2
          simp [execAction, bind, Except.bind, hneB, hRes, hWr, hWL2, fetchSrcs_with_prog, hE1, hL2Eq]
  | drainDma t1 tgt1 wr1 =>
    rcases hw1 with ⟨rfl, hwr1, hNeL2_1, hNoIn1, hdram1⟩
    cases a2 with
    | noop => simp [MicroAction.rank] at hrank
    | load _ _ _ _ _ _ _ _ _ _ => simp [MicroAction.rank] at hrank
    | computeL2 _ _ _ _ => simp [MicroAction.rank] at hrank
    | computeDma _ _ _ _ => simp [MicroAction.rank] at hrank
    | drainDma t2 tgt2 wr2 =>
      rcases hw2 with ⟨rfl, hwr2, hNeL2_2, hNoIn2, hdram2⟩
      simp only [execAction]
      cases hR1 : s.resBuf m1.task <;> cases hR2 : s.resBuf m2.task
      · rfl
      · simp only [bind, Except.bind]
        cases writeProgTarget s.prog tgt2 wr2 _ <;> simp [execAction, hR1]
      · simp only [bind, Except.bind]
        cases writeProgTarget s.prog tgt1 wr1 _ <;> simp [execAction, hR2]
      · rename_i v1 v2
        simp only [bind, Except.bind]
        cases hdt1 : tgt1 with
        | l2 => exact absurd hdt1 hNeL2_1
        | inputSurf a sp => exact absurd hdt1 (hNoIn1 a sp)
        | scratch sp1 =>
          cases hdt2 : tgt2 with
          | l2 => exact absurd hdt2 hNeL2_2
          | inputSurf a sp => exact absurd hdt2 (hNoIn2 a sp)
          | scratch sp2 =>
            have hd := dram_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl)
              (Or.inl ⟨sp1, sp2, hdt1, hdt2⟩) hdram1 hdram2
            simp [execAction, hR1, hR2, writeProgTarget,
              writer_writer_comm hwr1 hwr2 s.prog.scratch hd]
          | outputSurf a2 sp2 =>
            simp only [writeProgTarget]
            cases hA2 : s.prog.outputs.any (fun q => q.1.sect.addr == a2) <;>
              simp [execAction, hR1, hR2, writeProgTarget, hA2]
        | outputSurf a1 sp1 =>
          cases hdt2 : tgt2 with
          | l2 => exact absurd hdt2 hNeL2_2
          | inputSurf a sp => exact absurd hdt2 (hNoIn2 a sp)
          | scratch sp2 =>
            simp only [writeProgTarget]
            cases hA1 : s.prog.outputs.any (fun q => q.1.sect.addr == a1) <;>
              simp [execAction, hR1, hR2, writeProgTarget, hA1]
          | outputSurf a2 sp2 =>
            simp only [writeProgTarget]
            have hAny1 : (s.prog.outputs.map fun q => if q.1.sect.addr == a2 then (q.1, wr2.apply q.2 v2) else q).any (fun q => q.1.sect.addr == a1) =
                s.prog.outputs.any (fun q => q.1.sect.addr == a1) := by
              apply Bool.eq_iff_iff.mpr
              rw [Array.any_iff_exists, Array.any_iff_exists]
              simp only [Array.size_map, Array.getElem_map]
              constructor
              · rintro ⟨i, hi, hq⟩; refine ⟨i, hi, ?_⟩
                by_cases h : (s.prog.outputs[i].1.sect.addr == a2) = true <;> simpa [h] using hq
              · rintro ⟨i, hi, hq⟩; refine ⟨i, hi, ?_⟩
                by_cases h : (s.prog.outputs[i].1.sect.addr == a2) = true <;> simpa [h] using hq
            have hAny2 : (s.prog.outputs.map fun q => if q.1.sect.addr == a1 then (q.1, wr1.apply q.2 v1) else q).any (fun q => q.1.sect.addr == a2) =
                s.prog.outputs.any (fun q => q.1.sect.addr == a2) := by
              apply Bool.eq_iff_iff.mpr
              rw [Array.any_iff_exists, Array.any_iff_exists]
              simp only [Array.size_map, Array.getElem_map]
              constructor
              · rintro ⟨i, hi, hq⟩; refine ⟨i, hi, ?_⟩
                by_cases h : (s.prog.outputs[i].1.sect.addr == a1) = true <;> simpa [h] using hq
              · rintro ⟨i, hi, hq⟩; refine ⟨i, hi, ?_⟩
                by_cases h : (s.prog.outputs[i].1.sect.addr == a1) = true <;> simpa [h] using hq
            cases hA1 : s.prog.outputs.any (fun q => q.1.sect.addr == a1) <;>
            cases hA2 : s.prog.outputs.any (fun q => q.1.sect.addr == a2)
            · simp
            · simp only [execAction, hR1, writeProgTarget, hA1, hAny1,
                Bool.false_eq_true, ↓reduceIte]
            · simp only [execAction, hR2, writeProgTarget, hA2, hAny2,
                Bool.false_eq_true, ↓reduceIte]
            · simp only [execAction, hR1, hR2, writeProgTarget, hA1, hA2, hAny1, hAny2, ↓reduceIte,
                Except.ok.injEq, MicroProgState.mk.injEq, ProgState.mk.injEq, true_and, and_true]
              rw [Array.map_map, Array.map_map]
              apply Array.map_congr_left
              intro q _
              dsimp only [Function.comp]
              by_cases ha : a1 = a2
              · subst ha
                have hd := dram_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl)
                  (Or.inr ⟨a1, sp1, sp2, hdt1, hdt2⟩) hdram1 hdram2
                by_cases hq : q.1.sect.addr = a1
                · simp [hq, writer_writer_comm hwr1 hwr2 q.2 hd]
                · simp [hq]
              · by_cases hq1 : q.1.sect.addr = a1
                · simp only [hq1, BEq.refl, ↓reduceIte, beq_false_of_ne ha, Bool.false_eq_true]
                · by_cases hq2 : q.1.sect.addr = a2
                  · simp only [hq2, BEq.refl, ↓reduceIte, beq_false_of_ne (Ne.symm ha), Bool.false_eq_true]
                  · simp only [beq_false_of_ne hq1, beq_false_of_ne hq2, Bool.false_eq_true, ↓reduceIte]

private theorem execAction_comm_distinct
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp} {a1 a2 : MicroAction}
    (ht1 : m1.task < fps.size) (ht2 : m2.task < fps.size) (hne : m1.task ≠ m2.task)
    (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    (hw1 : ActionWf info surfRes fps[m1.task]! m1 a1)
    (hw2 : ActionWf info surfRes fps[m2.task]! m2 a2)
    (s : MicroProgState) :
    (execAction a1 s >>= execAction a2) = (execAction a2 s >>= execAction a1) := by
  by_cases hle : a1.rank ≤ a2.rank
  · exact execAction_comm_distinct_le hle ht1 ht2 hne hNoConf hw1 hw2 s
  · exact (execAction_comm_distinct_le (by omega) ht2 ht1 hne.symm
      (fun hc => hNoConf (microOpsConflict_symm hc)) hw2 hw1 s).symm

private theorem machineMicroStep_comm_s1_s2
    {ops : Array DecodedTaskOp} {t : Nat} (ht : t < ops.size)
    (hWf : DecodedTaskOpWf ops[t]) (s : MicroProgState) :
    (machineMicroStep ops (.s1 t) s >>= machineMicroStep ops (.s2 t)) =
    (machineMicroStep ops (.s2 t) s >>= machineMicroStep ops (.s1 t)) := by
  have hAt : ops[t]? = some ops[t] := by simp [ht]
  cases hOp : ops[t] with
  | oneSrc _ _ _ _ _ _ _ _ =>
    have h2 : ∀ st, machineMicroStep ops (.s2 t) st = .ok st := fun st => by
      simp [machineMicroStep, MicroOp.task, hAt, hOp]
    rw [h2 s]; cases h1 : machineMicroStep ops (.s1 t) s <;> simp [bind, Except.bind, h2, h1]
  | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have h2 : ∀ st, machineMicroStep ops (.s2 t) st = .ok st := fun st => by
      simp [machineMicroStep, MicroOp.task, hAt, hOp]
    rw [h2 s]; cases h1 : machineMicroStep ops (.s1 t) s <;> simp [bind, Except.bind, h2, h1]
  | pePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have h2 : ∀ st, machineMicroStep ops (.s2 t) st = .ok st := fun st => by
      simp [machineMicroStep, MicroOp.task, hAt, hOp]
    rw [h2 s]; cases h1 : machineMicroStep ops (.s1 t) s <;> simp [bind, Except.bind, h2, h1]
  | nePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have h2 : ∀ st, machineMicroStep ops (.s2 t) st = .ok st := fun st => by
      simp [machineMicroStep, MicroOp.task, hAt, hOp]
    rw [h2 s]; cases h1 : machineMicroStep ops (.s1 t) s <;> simp [bind, Except.bind, h2, h1]
  | peReduce _ _ _ _ _ _ _ _ _ _ =>
    have h2 : ∀ st, machineMicroStep ops (.s2 t) st = .ok st := fun st => by
      simp [machineMicroStep, MicroOp.task, hAt, hOp]
    rw [h2 s]; cases h1 : machineMicroStep ops (.s1 t) s <;> simp [bind, Except.bind, h2, h1]
  | neChannelReduce _ _ _ _ _ _ _ _ =>
    have h2 : ∀ st, machineMicroStep ops (.s2 t) st = .ok st := fun st => by
      simp [machineMicroStep, MicroOp.task, hAt, hOp]
    rw [h2 s]; cases h1 : machineMicroStep ops (.s1 t) s <;> simp [bind, Except.bind, h2, h1]
  | twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst stg1 stg2 dstStg bop =>
    rw [hOp] at hWf
    rcases hWf with ⟨hc0, hh0, hw0, hc1, hh1, hw1, hc2, hh2, hw2, hs1, hs2, _,
      _, _, _, _, _, _, _, _, _, hL2⟩
    have hRL12 := readLoad_with_l2 (c := c) (h := h) (w := w)
      (lo := src2.port.base) (hi := src2.port.base + src2.port.extent c2 h2 w2)
      (tgt := src2.target) (st := s.prog) (l2' := poisonRanges s.prog.l2 stg1.toList)
      (offAt := fun a b d => src2.port.offset (bcastIdx c2 a) (bcastIdx h2 b) (bcastIdx w2 d))
      (fun a ha b hb d hd =>
        ⟨mf_port_offset_even hs2 _ _ _,
         mf_port_offset_in_extent hs2 (bcastIdx_lt hc0 hc2 ha) (bcastIdx_lt hh0 hh2 hb) (bcastIdx_lt hw0 hw2 hd)⟩)
      (fun ht2l2 i hlo hhi => by
        apply poisonRanges_getD_outside; intro r hr
        cases hsr : stg1 with
        | none => rw [hsr] at hr; cases hr
        | some r0 =>
          rw [hsr] at hr; simp at hr; subst hr
          have hd := checkIntraTaskL2_pairs hL2 (l1 := (l2AccessOfRegion src1 c1 h1 w1 false).toList)
            (l2 := { range := { lo := src2.port.base, hi := src2.port.base + src2.port.extent c2 h2 w2 }, isWrite := false } ::
                   ((stg2.map fun r => { range := r, isWrite := true : L2Access }).toList ++
                    (l2AccessOfRegion dst c h w true).toList ++
                    (dstStg.map fun r => { range := r, isWrite := true : L2Access }).toList))
            (a := { range := r, isWrite := true })
            (b := { range := { lo := src2.port.base, hi := src2.port.base + src2.port.extent c2 h2 w2 }, isWrite := false })
            (by simp [twoSrcL2Accesses, hsr, l2AccessOfRegion, ht2l2, List.append_assoc])
            (List.mem_cons_self ..) (Or.inl rfl)
          dsimp only at hd hlo hhi
          unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
          omega)
    have hRL21 := readLoad_with_l2 (c := c) (h := h) (w := w)
      (lo := src1.port.base) (hi := src1.port.base + src1.port.extent c1 h1 w1)
      (tgt := src1.target) (st := s.prog) (l2' := poisonRanges s.prog.l2 stg2.toList)
      (offAt := fun a b d => src1.port.offset (bcastIdx c1 a) (bcastIdx h1 b) (bcastIdx w1 d))
      (fun a ha b hb d hd =>
        ⟨mf_port_offset_even hs1 _ _ _,
         mf_port_offset_in_extent hs1 (bcastIdx_lt hc0 hc1 ha) (bcastIdx_lt hh0 hh1 hb) (bcastIdx_lt hw0 hw1 hd)⟩)
      (fun ht1l2 i hlo hhi => by
        apply poisonRanges_getD_outside; intro r hr
        cases hsr : stg2 with
        | none => rw [hsr] at hr; cases hr
        | some r0 =>
          rw [hsr] at hr; simp at hr; subst hr
          have hd := checkIntraTaskL2_pairs hL2 (l1 := [])
            (l2 := (stg1.map fun r => { range := r, isWrite := true : L2Access }).toList ++
                   (l2AccessOfRegion src2 c2 h2 w2 false).toList ++
                   ({ range := r, isWrite := true } ::
                    ((l2AccessOfRegion dst c h w true).toList ++
                     (dstStg.map fun r => { range := r, isWrite := true : L2Access }).toList)))
            (a := { range := { lo := src1.port.base, hi := src1.port.base + src1.port.extent c1 h1 w1 }, isWrite := false })
            (b := { range := r, isWrite := true })
            (by simp [twoSrcL2Accesses, hsr, l2AccessOfRegion, ht1l2, List.append_assoc])
            (by simp) (Or.inr rfl)
          dsimp only at hd hlo hhi
          unfold L2Range.disjoint at hd; simp only [Bool.or_eq_true, decide_eq_true_eq] at hd
          omega)
    have hStep1 : ∀ st, machineMicroStep ops (.s1 t) st =
        match readLoad st.prog c h w src1.target (fun a b d => src1.port.offset (bcastIdx c1 a) (bcastIdx h1 b) (bcastIdx w1 d)) with
        | .error e => .error e
        | .ok rd => .ok { st with
            prog := { st.prog with l2 := poisonRanges st.prog.l2 stg1.toList }
            src1Buf := fun k => if k == t then some rd else st.src1Buf k } := by
      intro st; simp only [machineMicroStep, MicroOp.task, hAt, hOp, readLoad]
      cases st.prog.readBuf src1.target with
      | error _ => rfl
      | ok srcBuf => dsimp only; split <;> rfl
    have hStep2 : ∀ st, machineMicroStep ops (.s2 t) st =
        match readLoad st.prog c h w src2.target (fun a b d => src2.port.offset (bcastIdx c2 a) (bcastIdx h2 b) (bcastIdx w2 d)) with
        | .error e => .error e
        | .ok rd => .ok { st with
            prog := { st.prog with l2 := poisonRanges st.prog.l2 stg2.toList }
            src2Buf := fun k => if k == t then some rd else st.src2Buf k } := by
      intro st; simp only [machineMicroStep, MicroOp.task, hAt, hOp, readLoad]
      cases st.prog.readBuf src2.target with
      | error _ => rfl
      | ok srcBuf => dsimp only; split <;> rfl
    rw [hStep1 s, hStep2 s]
    cases hE1 : readLoad s.prog c h w src1.target (fun a b d => src1.port.offset (bcastIdx c1 a) (bcastIdx h1 b) (bcastIdx w1 d)) <;>
    cases hE2 : readLoad s.prog c h w src2.target (fun a b d => src2.port.offset (bcastIdx c2 a) (bcastIdx h2 b) (bcastIdx w2 d))
    · rw [readLoad_error_eq hE1, readLoad_error_eq hE2]; rfl
    · simp [bind, Except.bind, hStep1, hRL21, hE1]
    · simp [bind, Except.bind, hStep2, hRL12, hE2]
    · simp [bind, Except.bind, hStep1, hStep2, hRL12, hRL21, hE1, hE2, poisonRanges_comm]

/-- Concrete `FootprintRespecting` instance for `machineMicroStep ops` over all `MicroProgState`s. -/
theorem machineMicroStep_footprintRespecting
    {info : HwxInfo} {surfRes : ValidatedSurface → BarResource}
    {ops : Array DecodedTaskOp} {fps : Array VerifiedTaskFootprint}
    (hSz : ops.size = fps.size)
    (hWf : ∀ i (hi : i < ops.size), DecodedTaskOpWf ops[i])
    (hFp : ∀ i (hi : i < ops.size), TaskOpWithinFootprint info surfRes i ops[i] (fps[i]'(by omega))) :
    FootprintRespecting fps (machineMicroStep ops) := by
  intro m1 m2 hNoConf s
  by_cases h1 : m1.task < ops.size
  · by_cases h2 : m2.task < ops.size
    · by_cases heq : m1.task = m2.task
      · have hPh : (m1.phase = 0 ∧ m2.phase = 1) ∨ (m1.phase = 1 ∧ m2.phase = 0) := by
          by_cases hP : (m1.phase = 0 ∧ m2.phase = 1) ∨ (m1.phase = 1 ∧ m2.phase = 0)
          · exact hP
          · exfalso; exact hNoConf (Or.inl ⟨heq, hP⟩)
        rcases hPh with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
        · cases m1 <;> cases m2 <;> simp [MicroOp.phase, MicroOp.task] at hp1 hp2 heq
          subst heq
          exact machineMicroStep_comm_s1_s2 h1 (hWf _ h1) s
        · cases m1 <;> cases m2 <;> simp [MicroOp.phase, MicroOp.task] at hp1 hp2 heq
          subst heq
          exact (machineMicroStep_comm_s1_s2 h1 (hWf _ h1) s).symm
      · obtain ⟨a1, hEq1, hAw1⟩ := action_of_microStep hSz hWf hFp m1 h1
        obtain ⟨a2, hEq2, hAw2⟩ := action_of_microStep hSz hWf hFp m2 h2
        have hL : (machineMicroStep ops m1 s >>= machineMicroStep ops m2) =
            (execAction a1 s >>= execAction a2) := by
          rw [hEq1 s]; cases execAction a1 s <;> simp [bind, Except.bind, hEq2]
        have hR : (machineMicroStep ops m2 s >>= machineMicroStep ops m1) =
            (execAction a2 s >>= execAction a1) := by
          rw [hEq2 s]; cases execAction a2 s <;> simp [bind, Except.bind, hEq1]
        rw [hL, hR]
        exact execAction_comm_distinct (by omega) (by omega) heq hNoConf hAw1 hAw2 s
    · have hNone : ops[m2.task]? = none := by simp [Nat.not_lt.mp h2]
      have hStep2 : ∀ st, machineMicroStep ops m2 st = .ok st := fun st => by
        simp [machineMicroStep, hNone]
      rw [hStep2 s]; cases hM1 : machineMicroStep ops m1 s <;> simp [bind, Except.bind, hStep2, hM1]
  · have hNone : ops[m1.task]? = none := by simp [Nat.not_lt.mp h1]
    have hStep1 : ∀ st, machineMicroStep ops m1 st = .ok st := fun st => by
      simp [machineMicroStep, hNone]
    rw [hStep1 s]; cases hM2 : machineMicroStep ops m2 s <;> simp [bind, Except.bind, hStep1, hM2]

end Vane.Proofs.V2
