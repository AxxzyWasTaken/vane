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
      · exact Or.inl (by rcases haW with h | h; exact absurd h (by decide); exact h)
      · exact Or.inr (by rcases hbW with h | h; exact absurd h (by decide); exact h)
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
      · exact Or.inl (by rcases haW with h | h; exact absurd h (by decide); exact h)
      · exact Or.inr (by rcases hbW with h | h; exact absurd h (by decide); exact h)
    exact hNoConf (Or.inr ⟨hne, Or.inr ⟨ht1, ht2, a, haMem, b, hbMem, haOp, hbOp, hResEq, hWrite, hOv⟩⟩)

/-- Helper action descriptors to factor the 4×4 distinct-task commutativity proof cleanly!
    Every `machineMicroStep ops m` reduces to one of 4 primitive micro-actions:
    - `noop`: returns `.ok s`
    - `load bufKind c h w src stage? readFn`: reads `src`, checks `allCoords`, writes `src1Buf`/`src2Buf`, poisons `stage?`
    - `computeL2 t c h w dst need2 valFn`: reads `src1Buf`/`src2Buf`, writes `dst` in L2
    - `computeDma t dstStage? need2 valFn`: reads `src1Buf`/`src2Buf`, poisons `dstStage?` in L2, writes `resBuf t`
    - `drainDma t c h w dst`: reads `resBuf t`, calls `writeBuf dst.target` (with `dst.target ≠ .l2`) -/
private inductive MicroAction where
  | noop
  | load (isSrc2 : Bool) (t : Nat) (c h w sc sh sw : Nat)
      (src : MemRegion) (stage? : Option L2Range)
      (coordMap : Nat → Nat → Nat → Nat × Nat × Nat)
  | computeL2 (t : Nat) (c h w : Nat) (dst : MemRegion) (need2 : Bool)
      (makeOut : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
                 (Nat → Nat → Nat → Option UInt16))
  | computeDma (t : Nat) (dstStage? : Option L2Range) (need2 : Bool)
      (makeOut : (Nat → Nat → Nat → Option UInt16) → (Nat → Nat → Nat → Option UInt16) →
                 (Nat → Nat → Nat → Option UInt16))
  | drainDma (t : Nat) (c h w : Nat) (dst : MemRegion)

private def readLoad (st : ProgState) (c h w : Nat) (src : MemRegion)
    (coordMap : Nat → Nat → Nat → Nat × Nat × Nat) :
    Except String (Nat → Nat → Nat → Option UInt16) :=
  match st.readBuf src.target with
  | .error _ => .error microOpErr
  | .ok srcBuf =>
    let read (ch y x : Nat) : Option UInt16 :=
      if ch < c ∧ y < h ∧ x < w then
        srcBuf.getD (src.port.offset (coordMap ch y x).1 (coordMap ch y x).2.1 (coordMap ch y x).2.2 / 2) none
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
  | .load isSrc2 t c h w _ _ _ src stage? coordMap =>
    match readLoad s.prog c h w src coordMap with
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
  | .computeL2 t c h w dst need2 makeOut =>
    match fetchSrcs s t need2 makeOut with
    | none => .error microOpErr
    | some outVal =>
      .ok { s with
        prog := { s.prog with l2 := writeRegion s.prog.l2 dst.port c h w (dst.port.extent c h w) outVal } }
  | .computeDma t dstStage? need2 makeOut =>
    match fetchSrcs s t need2 makeOut with
    | none => .error microOpErr
    | some outVal =>
      .ok { s with
        prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }
        resBuf := fun k => if k == t then some outVal else s.resBuf k }
  | .drainDma t c h w dst =>
    match s.resBuf t with
    | none => .error microOpErr
    | some outVal =>
      match s.prog.writeBuf dst.target dst.port c h w outVal with
      | .error _ => .error microOpErr
      | .ok prog' => .ok { s with prog := prog' }

private def MicroAction.task? : MicroAction → Option Nat
  | .noop => none
  | .load _ t _ _ _ _ _ _ _ _ _ => some t
  | .computeL2 t _ _ _ _ _ _ => some t
  | .computeDma t _ _ _ => some t
  | .drainDma t _ _ _ _ => some t

private def ActionWf (info : HwxInfo) (surfRes : ValidatedSurface → BarResource)
    (fp : VerifiedTaskFootprint) (m : MicroOp) : MicroAction → Prop
  | .noop => True
  | .load _ t c h w sc sh sw src stage? coordMap =>
    t = m.task ∧ 0 < sc ∧ 0 < sh ∧ 0 < sw ∧ mfPortStridesOk src.port sc sh sw ∧
    (∀ ch < c, ∀ y < h, ∀ x < w,
      let (a, b, d) := coordMap ch y x; a < sc ∧ b < sh ∧ d < sw) ∧
    (∀ a s, src.target ≠ .outputSurf a s) ∧
    (src.target = .l2 → L2Covered fp m false src.port.base (src.port.base + src.port.extent sc sh sw)) ∧
    (src.target ≠ .l2 → DramCovered info surfRes fp t m false src.target src.port.base (src.port.base + src.port.extent sc sh sw)) ∧
    (∀ r, stage? = some r → L2Covered fp m true r.lo r.hi)
  | .computeL2 t c h w dst _ _ =>
    t = m.task ∧ 0 < c ∧ 0 < h ∧ 0 < w ∧ mfPortStridesOk dst.port c h w ∧ dst.target = .l2 ∧
    L2Covered fp m true dst.port.base (dst.port.base + dst.port.extent c h w)
  | .computeDma t dstStage? _ _ =>
    t = m.task ∧ ∀ r, dstStage? = some r → L2Covered fp m true r.lo r.hi
  | .drainDma t c h w dst =>
    t = m.task ∧ 0 < c ∧ 0 < h ∧ 0 < w ∧ mfPortStridesOk dst.port c h w ∧
    dst.target ≠ .l2 ∧ (∀ a s, dst.target ≠ .inputSurf a s) ∧
    DramCovered info surfRes fp t m true dst.target dst.port.base (dst.port.base + dst.port.extent c h w)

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
      refine ⟨.load false t c h w c h w src srcStage? (fun a b d => (a, b, d)), ?_, ?_⟩
      · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction, readLoad]
        cases s.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf => dsimp only; split <;> simp
      · exact ⟨rfl, hc0, hh0, hw0, hsSrc, fun a ha b hb d hd => ⟨ha, hb, hd⟩, hSrcNoOut, hF1, hF2, hF3⟩
    | s2 t =>
      dsimp only [MicroOp.task] at hAt
      exact ⟨.noop, fun s => by simp [machineMicroStep, MicroOp.task, hAt, execAction], trivial⟩
    | c t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      cases hDt : dst.target with
      | l2 =>
        refine ⟨.computeL2 t c h w dst false (fun r1 _ ch y x => if ch < c ∧ y < h ∧ x < w then (r1 ch y x).map f else none), ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, hc0, hh0, hw0, hsDst, hDt, hF4 hDt⟩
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
        refine ⟨.drainDma t c h w dst, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction]; rw [hDt]
          cases s.resBuf t with | none => rfl | some v => rw [← hDt]; cases s.prog.writeBuf dst.target dst.port c h w v <;> rfl
        · exact ⟨rfl, hc0, hh0, hw0, hsDst, hNeL2, hDstNoIn, hF5 hNeL2⟩
  | twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? bop =>
    rw [hOp] at hAt hW hF
    rcases hW with ⟨hc0, hh0, hw0, hc1, hh1, hw1, hc2, hh2, hw2, hsSrc1, hsSrc2, hsDst,
      _, _, _, _, _, _, hS1NoOut, hS2NoOut, hDstNoIn, _⟩
    rcases hF with ⟨hF1, hF2, hF3, hF4, hF5, hF6, hF7, hF8, hF9⟩
    have hc1p : 0 < c1 := by rcases hc1 with rfl | rfl <;> omega
    have hh1p : 0 < h1 := by rcases hh1 with rfl | rfl <;> omega
    have hw1p : 0 < w1 := by rcases hw1 with rfl | rfl <;> omega
    have hc2p : 0 < c2 := by rcases hc2 with rfl | rfl <;> omega
    have hh2p : 0 < h2 := by rcases hh2 with rfl | rfl <;> omega
    have hw2p : 0 < w2 := by rcases hw2 with rfl | rfl <;> omega
    cases m with
    | s1 t =>
      dsimp only [MicroOp.task] at hAt hF1 hF2 hF3 ⊢
      refine ⟨.load false t c h w c1 h1 w1 src1 src1Stage? (fun a b d => (bcastIdx c1 a, bcastIdx h1 b, bcastIdx w1 d)), ?_, ?_⟩
      · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction, readLoad]
        cases s.prog.readBuf src1.target with
        | error _ => rfl
        | ok srcBuf => dsimp only; split <;> simp
      · exact ⟨rfl, hc1p, hh1p, hw1p, hsSrc1,
          fun a ha b hb d hd => ⟨bcastIdx_lt hc0 hc1 ha, bcastIdx_lt hh0 hh1 hb, bcastIdx_lt hw0 hw1 hd⟩,
          hS1NoOut, hF1, hF2, hF3⟩
    | s2 t =>
      dsimp only [MicroOp.task] at hAt hF4 hF5 hF6 ⊢
      refine ⟨.load true t c h w c2 h2 w2 src2 src2Stage? (fun a b d => (bcastIdx c2 a, bcastIdx h2 b, bcastIdx w2 d)), ?_, ?_⟩
      · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction, readLoad]
        cases s.prog.readBuf src2.target with
        | error _ => rfl
        | ok srcBuf => dsimp only; split <;> simp
      · exact ⟨rfl, hc2p, hh2p, hw2p, hsSrc2,
          fun a ha b hb d hd => ⟨bcastIdx_lt hc0 hc2 ha, bcastIdx_lt hh0 hh2 hb, bcastIdx_lt hw0 hw2 hd⟩,
          hS2NoOut, hF4, hF5, hF6⟩
    | c t =>
      dsimp only [MicroOp.task] at hAt hF7 hF8 hF9 ⊢
      cases hDt : dst.target with
      | l2 =>
        refine ⟨.computeL2 t c h w dst true (fun r1 r2 ch y x =>
            if ch < c ∧ y < h ∧ x < w then (r1 ch y x).bind fun a => (r2 ch y x).map fun b => peF16Binary bop a b else none), ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs]; cases s.src1Buf t <;> cases s.src2Buf t <;> simp
        · exact ⟨rfl, hc0, hh0, hw0, hsDst, hDt, hF7 hDt⟩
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
        refine ⟨.drainDma t c h w dst, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction]; rw [hDt]
          cases s.resBuf t with | none => rfl | some v => rw [← hDt]; cases s.prog.writeBuf dst.target dst.port c h w v <;> rfl
        · exact ⟨rfl, hc0, hh0, hw0, hsDst, hNeL2, hDstNoIn, hF8 hNeL2⟩
  | neConv cin hin win cout hout wout kh kw sy sx pt pl isDw kern src dst srcStage? dstStage? =>
    rw [hOp] at hAt hW hF
    rcases hW with ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, _, hsSrc, hsDst, _, _, _, _, hSrcNoOut, hDstNoIn, _⟩
    rcases hF with ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩
    cases m with
    | s1 t =>
      dsimp only [MicroOp.task] at hAt hF1 hF2 hF3 ⊢
      refine ⟨.load false t cin hin win cin hin win src srcStage? (fun a b d => (a, b, d)), ?_, ?_⟩
      · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction, readLoad]
        cases s.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf => dsimp only; split <;> simp
      · exact ⟨rfl, hcin0, hhin0, hwin0, hsSrc, fun a ha b hb d hd => ⟨ha, hb, hd⟩, hSrcNoOut, hF1, hF2, hF3⟩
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
          some (neConvPostOp kern.relu kern.pwl?
            (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw readIn weightAt biasAt oc oy ox))
        else none
      cases hDt : dst.target with
      | l2 =>
        refine ⟨.computeL2 t cout hout wout dst false mkOut, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs, mkOut]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, hcout0, hhout0, hwout0, hsDst, hDt, hF4 hDt⟩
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
        refine ⟨.drainDma t cout hout wout dst, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction]; rw [hDt]
          cases s.resBuf t with | none => rfl | some v => rw [← hDt]; cases s.prog.writeBuf dst.target dst.port cout hout wout v <;> rfl
        · exact ⟨rfl, hcout0, hhout0, hwout0, hsDst, hNeL2, hDstNoIn, hF5 hNeL2⟩
  | pePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage? =>
    rw [hOp] at hAt hW hF
    rcases hW with ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, _, hsSrc, hsDst, _, _, _, _, hSrcNoOut, hDstNoIn, _⟩
    rcases hF with ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩
    cases m with
    | s1 t =>
      dsimp only [MicroOp.task] at hAt hF1 hF2 hF3 ⊢
      refine ⟨.load false t cin hin win cin hin win src srcStage? (fun a b d => (a, b, d)), ?_, ?_⟩
      · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction, readLoad]
        cases s.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf => dsimp only; split <;> simp
      · exact ⟨rfl, hcin0, hhin0, hwin0, hsSrc, fun a ha b hb d hd => ⟨ha, hb, hd⟩, hSrcNoOut, hF1, hF2, hF3⟩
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
        refine ⟨.computeL2 t cout hout wout dst false mkOut, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs, mkOut]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, hcout0, hhout0, hwout0, hsDst, hDt, hF4 hDt⟩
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
        refine ⟨.drainDma t cout hout wout dst, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction]; rw [hDt]
          cases s.resBuf t with | none => rfl | some v => rw [← hDt]; cases s.prog.writeBuf dst.target dst.port cout hout wout v <;> rfl
        · exact ⟨rfl, hcout0, hhout0, hwout0, hsDst, hNeL2, hDstNoIn, hF5 hNeL2⟩
  | nePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage? =>
    rw [hOp] at hAt hW hF
    rcases hW with ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, _, hsSrc, hsDst, _, _, _, _, hSrcNoOut, hDstNoIn, _⟩
    rcases hF with ⟨hF1, hF2, hF3, hF4, hF5, hF6⟩
    cases m with
    | s1 t =>
      dsimp only [MicroOp.task] at hAt hF1 hF2 hF3 ⊢
      refine ⟨.load false t cin hin win cin hin win src srcStage? (fun a b d => (a, b, d)), ?_, ?_⟩
      · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction, readLoad]
        cases s.prog.readBuf src.target with
        | error _ => rfl
        | ok srcBuf => dsimp only; split <;> simp
      · exact ⟨rfl, hcin0, hhin0, hwin0, hsSrc, fun a ha b hb d hd => ⟨ha, hb, hd⟩, hSrcNoOut, hF1, hF2, hF3⟩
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
        refine ⟨.computeL2 t cout hout wout dst false mkOut, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, hDt, execAction, fetchSrcs, mkOut]; cases s.src1Buf t <;> simp
        · exact ⟨rfl, hcout0, hhout0, hwout0, hsDst, hDt, hF4 hDt⟩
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
        refine ⟨.drainDma t cout hout wout dst, ?_, ?_⟩
        · intro s; simp only [machineMicroStep, MicroOp.task, hAt, execAction]; rw [hDt]
          cases s.resBuf t with | none => rfl | some v => rw [← hDt]; cases s.prog.writeBuf dst.target dst.port cout hout wout v <;> rfl
        · exact ⟨rfl, hcout0, hhout0, hwout0, hsDst, hNeL2, hDstNoIn, hF5 hNeL2⟩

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
    {c h w sc sh sw : Nat} {src : MemRegion} {coordMap : Nat → Nat → Nat → Nat × Nat × Nat}
    {st : ProgState} {l2' : Surface UInt16}
    (hs : mfPortStridesOk src.port sc sh sw)
    (hMap : ∀ ch < c, ∀ y < h, ∀ x < w, let (a, b, d) := coordMap ch y x; a < sc ∧ b < sh ∧ d < sw)
    (hL2Eq : src.target = .l2 → ∀ i, src.port.base ≤ 2 * i → 2 * i < src.port.base + src.port.extent sc sh sw →
      l2'.getD i none = st.l2.getD i none) :
    match st.readBuf src.target, ({ st with l2 := l2' }).readBuf src.target with
    | .ok b1, .ok b2 =>
      (fun ch y x => if ch < c ∧ y < h ∧ x < w then
          b1.getD (src.port.offset (coordMap ch y x).1 (coordMap ch y x).2.1 (coordMap ch y x).2.2 / 2) none else none) =
      (fun ch y x => if ch < c ∧ y < h ∧ x < w then
          b2.getD (src.port.offset (coordMap ch y x).1 (coordMap ch y x).2.1 (coordMap ch y x).2.2 / 2) none else none)
    | .error _, .error _ => True
    | _, _ => False := by
  cases ht : src.target with
  | l2 =>
    simp only [ProgState.readBuf]
    funext ch y x
    split
    · rename_i hB
      have hM := hMap ch hB.1 y hB.2.1 x hB.2.2
      rcases hcm : coordMap ch y x with ⟨a, b, d⟩
      rw [hcm] at hM
      dsimp only at hM ⊢
      have hev := mf_port_offset_even hs a b d
      have ⟨hlo, hhi⟩ := mf_port_offset_in_extent hs hM.1 hM.2.1 hM.2.2
      exact (hL2Eq ht (src.port.offset a b d / 2) (by omega) (by omega)).symm
    · rfl
  | inputSurf a sp | outputSurf a sp | scratch sp =>
    have hEq := readBuf_with_l2 st l2' (tgt := src.target) (by rw [ht]; intro hc; cases hc)
    rw [ht] at hEq
    rw [hEq]
    cases st.readBuf _ <;> simp

private theorem writeBuf_readBuf_invariant
    {st st' : ProgState} {dst src : MemRegion} {dc dh dw c h w sc sh sw : Nat}
    {coordMap : Nat → Nat → Nat → Nat × Nat × Nat} {outVal : Nat → Nat → Nat → Option UInt16}
    (hsSrc : mfPortStridesOk src.port sc sh sw)
    (hsDst : mfPortStridesOk dst.port dc dh dw) (hdc : 0 < dc) (hdh : 0 < dh) (hdw : 0 < dw)
    (hMap : ∀ ch < c, ∀ y < h, ∀ x < w, let (a, b, d) := coordMap ch y x; a < sc ∧ b < sh ∧ d < sw)
    (hDstNeL2 : dst.target ≠ .l2) (hDstNoIn : ∀ a s, dst.target ≠ .inputSurf a s)
    (hSrcNoOut : ∀ a s, src.target ≠ .outputSurf a s)
    (hScrDisj : ∀ s1 s2, dst.target = .scratch s1 → src.target = .scratch s2 →
      dst.port.base + dst.port.extent dc dh dw ≤ src.port.base ∨
      src.port.base + src.port.extent sc sh sw ≤ dst.port.base)
    (hWr : st.writeBuf dst.target dst.port dc dh dw outVal = .ok st') :
    match st.readBuf src.target, st'.readBuf src.target with
    | .ok b1, .ok b2 =>
      (fun ch y x => if ch < c ∧ y < h ∧ x < w then
          b1.getD (src.port.offset (coordMap ch y x).1 (coordMap ch y x).2.1 (coordMap ch y x).2.2 / 2) none else none) =
      (fun ch y x => if ch < c ∧ y < h ∧ x < w then
          b2.getD (src.port.offset (coordMap ch y x).1 (coordMap ch y x).2.1 (coordMap ch y x).2.2 / 2) none else none)
    | .error _, .error _ => True
    | _, _ => False := by
  cases hdt : dst.target with
  | l2 => exact absurd hdt hDstNeL2
  | inputSurf a sp => exact absurd hdt (hDstNoIn a sp)
  | outputSurf a sp =>
    rw [hdt] at hWr; simp only [ProgState.writeBuf] at hWr
    split at hWr
    · cases hWr
      cases hst : src.target with
      | outputSurf a2 sp2 => exact absurd hst (hSrcNoOut a2 sp2)
      | inputSurf _ _ => simp only [ProgState.readBuf]; cases st.inputs.find? _ <;> simp
      | l2 => simp [ProgState.readBuf]
      | scratch _ => simp [ProgState.readBuf]
    · cases hWr
  | scratch sp1 =>
    rw [hdt] at hWr; simp only [ProgState.writeBuf, Except.ok.injEq] at hWr; subst hWr
    cases hst : src.target with
    | outputSurf a2 sp2 => exact absurd hst (hSrcNoOut a2 sp2)
    | inputSurf _ _ =>
      simp only [ProgState.readBuf]; cases st.inputs.find? _ <;> simp
    | l2 => simp [ProgState.readBuf]
    | scratch sp2 =>
      simp only [ProgState.readBuf]
      funext ch y x
      split
      · rename_i hB
        have hM := hMap ch hB.1 y hB.2.1 x hB.2.2
        rcases hcm : coordMap ch y x with ⟨a, b, d⟩
        rw [hcm] at hM
        dsimp only at hM ⊢
        have hev := mf_port_offset_even hsSrc a b d
        have ⟨hlo, hhi⟩ := mf_port_offset_in_extent hsSrc hM.1 hM.2.1 hM.2.2
        have hDisj := hScrDisj sp1 sp2 hdt hst
        exact (writeRegion_getD_outside st.scratch hsDst hdc hdh hdw (by omega) outVal).symm
      · rfl

private def MicroAction.rank : MicroAction → Nat
  | .noop => 0
  | .load _ _ _ _ _ _ _ _ _ _ _ => 1
  | .computeL2 _ _ _ _ _ _ _ => 2
  | .computeDma _ _ _ _ => 3
  | .drainDma _ _ _ _ _ => 4

private theorem microOpsConflict_symm {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (h : MicroOpsConflict fps m1 m2) : MicroOpsConflict fps m2 m1 := by
  rcases h with ⟨heq, hph⟩ | ⟨hne, hcd⟩
  · exact Or.inl ⟨heq.symm, fun hp => hph (Or.elim hp (fun ⟨a, b⟩ => Or.inr ⟨b, a⟩) (fun ⟨a, b⟩ => Or.inl ⟨b, a⟩))⟩
  · refine Or.inr ⟨hne.symm, ?_⟩
    rcases hcd with ⟨h1, h2, a, ha, b, hb, hta, htb, hw, hov⟩ | ⟨h1, h2, a, ha, b, hb, hoa, hob, hres, hw, hov⟩
    · exact Or.inl ⟨h2, h1, b, hb, a, ha, htb, hta, Or.elim hw Or.inr Or.inl, by rw [vIntervalsOverlap_symm]; exact hov⟩
    · exact Or.inr ⟨h2, h1, b, hb, a, ha, hob, hoa, hres.symm, Or.elim hw Or.inr Or.inl, by rw [vIntervalsOverlap_symm]; exact hov⟩

private theorem readLoad_error_eq {st : ProgState} {c h w : Nat} {src : MemRegion}
    {coordMap : Nat → Nat → Nat → Nat × Nat × Nat} {e : String}
    (h : readLoad st c h w src coordMap = .error e) : e = microOpErr := by
  unfold readLoad at h
  cases hR : st.readBuf src.target with
  | error _ => rw [hR] at h; cases h; rfl
  | ok _ => rw [hR] at h; dsimp only at h; split at h <;> cases h; rfl

private theorem readLoad_with_l2
    {c h w sc sh sw : Nat} {src : MemRegion} {coordMap : Nat → Nat → Nat → Nat × Nat × Nat}
    {st : ProgState} {l2' : Surface UInt16}
    (hs : mfPortStridesOk src.port sc sh sw)
    (hMap : ∀ ch < c, ∀ y < h, ∀ x < w, let (a, b, d) := coordMap ch y x; a < sc ∧ b < sh ∧ d < sw)
    (hL2Eq : src.target = .l2 → ∀ i, src.port.base ≤ 2 * i → 2 * i < src.port.base + src.port.extent sc sh sw →
      l2'.getD i none = st.l2.getD i none) :
    readLoad { st with l2 := l2' } c h w src coordMap = readLoad st c h w src coordMap := by
  have hInv := load_read_invariant_under_l2 hs hMap hL2Eq
  unfold readLoad
  cases h1 : st.readBuf src.target <;> cases h2 : ({ st with l2 := l2' }).readBuf src.target
  · rfl
  · rw [h1, h2] at hInv; exact False.elim hInv
  · rw [h1, h2] at hInv; exact False.elim hInv
  · rw [h1, h2] at hInv; dsimp only at hInv ⊢
    exact congrArg (fun rd : Nat → Nat → Nat → Option UInt16 =>
      if !allCoords c h w (fun ch y x => (rd ch y x).isSome) then Except.error microOpErr else Except.ok rd) hInv.symm

private theorem readLoad_writeBuf
    {st st' : ProgState} {dst src : MemRegion} {dc dh dw c h w sc sh sw : Nat}
    {coordMap : Nat → Nat → Nat → Nat × Nat × Nat} {outVal : Nat → Nat → Nat → Option UInt16}
    (hsSrc : mfPortStridesOk src.port sc sh sw)
    (hsDst : mfPortStridesOk dst.port dc dh dw) (hdc : 0 < dc) (hdh : 0 < dh) (hdw : 0 < dw)
    (hMap : ∀ ch < c, ∀ y < h, ∀ x < w, let (a, b, d) := coordMap ch y x; a < sc ∧ b < sh ∧ d < sw)
    (hDstNeL2 : dst.target ≠ .l2) (hDstNoIn : ∀ a s, dst.target ≠ .inputSurf a s)
    (hSrcNoOut : ∀ a s, src.target ≠ .outputSurf a s)
    (hScrDisj : ∀ s1 s2, dst.target = .scratch s1 → src.target = .scratch s2 →
      dst.port.base + dst.port.extent dc dh dw ≤ src.port.base ∨
      src.port.base + src.port.extent sc sh sw ≤ dst.port.base)
    (hWr : st.writeBuf dst.target dst.port dc dh dw outVal = .ok st') :
    readLoad st' c h w src coordMap = readLoad st c h w src coordMap := by
  have hInv := writeBuf_readBuf_invariant hsSrc hsDst hdc hdh hdw hMap hDstNeL2 hDstNoIn hSrcNoOut hScrDisj hWr
  unfold readLoad
  cases h1 : st.readBuf src.target <;> cases h2 : st'.readBuf src.target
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
  | load is2_1 t1 c1 h1 w1 sc1 sh1 sw1 src1 stg1 map1 =>
    rcases hw1 with ⟨rfl, hsc1, hsh1, hsw1, hs1, hmap1, hnoOut1, hl2_1, hdram1, hstg1⟩
    cases a2 with
    | noop => simp [MicroAction.rank] at hrank
    | load is2_2 t2 c2 h2 w2 sc2 sh2 sw2 src2 stg2 map2 =>
      rcases hw2 with ⟨rfl, hsc2, hsh2, hsw2, hs2, hmap2, hnoOut2, hl2_2, hdram2, hstg2⟩
      have hRL12 := readLoad_with_l2 (st := s.prog) (l2' := poisonRanges s.prog.l2 stg1.toList)
        hs2 hmap2 (fun ht2l2 i hlo hhi => by
          apply poisonRanges_getD_outside; intro r hr
          cases hsr : stg1 with
          | none => rw [hsr] at hr; cases hr
          | some r0 =>
            rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
            have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl) (hstg1 r hsr) (hl2_2 ht2l2)
            omega)
      have hRL21 := readLoad_with_l2 (st := s.prog) (l2' := poisonRanges s.prog.l2 stg2.toList)
        hs1 hmap1 (fun ht1l2 i hlo hhi => by
          apply poisonRanges_getD_outside; intro r hr
          cases hsr : stg2 with
          | none => rw [hsr] at hr; cases hr
          | some r0 =>
            rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
            have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inr rfl) (hl2_1 ht1l2) (hstg2 r hsr)
            omega)
      simp only [execAction]
      cases hE1 : readLoad s.prog c1 h1 w1 src1 map1 <;> cases hE2 : readLoad s.prog c2 h2 w2 src2 map2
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
    | computeL2 t2 c2 h2 w2 dst2 need2 mk2 =>
      rcases hw2 with ⟨rfl, hc2, hh2, hw2, hs2, hdt2, hl2_2⟩
      simp only [execAction]
      cases hE1 : readLoad s.prog c1 h1 w1 src1 map1 <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rw [readLoad_error_eq hE1]; rfl
      · rename_i e1 outVal
        have hRL := readLoad_with_l2 (st := s.prog)
          (l2' := writeRegion s.prog.l2 dst2.port c2 h2 w2 (dst2.port.extent c2 h2 w2) outVal)
          hs1 hmap1 (fun ht1l2 i hlo hhi => by
            have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inr rfl) (hl2_1 ht1l2) hl2_2
            exact writeRegion_getD_outside s.prog.l2 hs2 hc2 hh2 hw2 (by omega) outVal)
        simp [execAction, bind, Except.bind, hRL, hE1]
      · cases is2_1
        · simp [execAction, bind, Except.bind, fetchSrcs_with_src1 s _ hne, hE2]
        · simp [execAction, bind, Except.bind, fetchSrcs_with_src2 s _ hne, hE2]
      · rename_i r1 outVal
        have hRL := readLoad_with_l2 (st := s.prog)
          (l2' := writeRegion s.prog.l2 dst2.port c2 h2 w2 (dst2.port.extent c2 h2 w2) outVal)
          hs1 hmap1 (fun ht1l2 i hlo hhi => by
            have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inr rfl) (hl2_1 ht1l2) hl2_2
            exact writeRegion_getD_outside s.prog.l2 hs2 hc2 hh2 hw2 (by omega) outVal)
        have hPW : poisonRanges (writeRegion s.prog.l2 dst2.port c2 h2 w2 (dst2.port.extent c2 h2 w2) outVal) stg1.toList =
            writeRegion (poisonRanges s.prog.l2 stg1.toList) dst2.port c2 h2 w2 (dst2.port.extent c2 h2 w2) outVal := by
          apply writeRegion_poisonRanges_comm stg1.toList s.prog.l2 hs2 hc2 hh2 hw2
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
        hs1 hmap1 (fun ht1l2 i hlo hhi => by
          apply poisonRanges_getD_outside; intro r hr
          cases hsr : dstStg2 with
          | none => rw [hsr] at hr; cases hr
          | some r0 =>
            rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
            have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inr rfl) (hl2_1 ht1l2) (hstg2 r hsr)
            omega)
      simp only [execAction]
      cases hE1 : readLoad s.prog c1 h1 w1 src1 map1 <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rw [readLoad_error_eq hE1]; rfl
      · simp [execAction, bind, Except.bind, hRL, hE1]
      · cases is2_1
        · simp [execAction, bind, Except.bind, fetchSrcs_with_src1 s _ hne, hE2]
        · simp [execAction, bind, Except.bind, fetchSrcs_with_src2 s _ hne, hE2]
      · cases is2_1
        · simp [execAction, bind, Except.bind, hRL, hE1, fetchSrcs_with_src1 s _ hne, hE2, poisonRanges_comm]
        · simp [execAction, bind, Except.bind, hRL, hE1, fetchSrcs_with_src2 s _ hne, hE2, poisonRanges_comm]
    | drainDma t2 c2 h2 w2 dst2 =>
      rcases hw2 with ⟨rfl, hc2, hh2, hw2, hs2, hNeL2, hNoIn2, hdram2⟩
      simp only [execAction]
      cases hRes : s.resBuf m2.task with
      | none =>
        cases hE1 : readLoad s.prog c1 h1 w1 src1 map1
        · rw [readLoad_error_eq hE1]; rfl
        · cases is2_1 <;> simp [execAction, bind, Except.bind, hRes]
      | some outVal =>
        have hW2L2 := writeBuf_with_l2 s.prog (poisonRanges s.prog.l2 stg1.toList) hNeL2 dst2.port c2 h2 w2 outVal
        cases hWr : s.prog.writeBuf dst2.target dst2.port c2 h2 w2 outVal with
        | error e =>
          rw [hWr] at hW2L2; simp only [Except.map] at hW2L2
          cases hE1 : readLoad s.prog c1 h1 w1 src1 map1
          · simp [bind, Except.bind, hWr, readLoad_error_eq hE1]
          · cases is2_1 <;> simp [execAction, bind, Except.bind, hRes, hWr, hW2L2]
        | ok prog' =>
          rw [hWr] at hW2L2; simp only [Except.map] at hW2L2
          have hL2Eq := writeBuf_nonL2_l2 hNeL2 hWr
          have hRL := readLoad_writeBuf hs1 hs2 hc2 hh2 hw2 hmap1 hNeL2 hNoIn2 hnoOut1
            (fun sp1 sp2 hdt2 hst1 => by
              have hSrcNeL2 : src1.target ≠ .l2 := by rw [hst1]; intro hc; cases hc
              have hd := dram_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inr rfl)
                (Or.inl ⟨sp2, sp1, hst1, hdt2⟩) (hdram1 hSrcNeL2) hdram2
              omega) hWr
          cases hE1 : readLoad s.prog c1 h1 w1 src1 map1
          · simp [execAction, bind, Except.bind, hWr, hRL, hE1]
          · cases is2_1 <;> simp [execAction, bind, Except.bind, hRes, hWr, hW2L2, hRL, hE1, hL2Eq]
  | computeL2 t1 c1 h1 w1 dst1 need1 mk1 =>
    rcases hw1 with ⟨rfl, hc1, hh1, hw1, hs1, hdt1, hl2_1⟩
    cases a2 with
    | noop => simp [MicroAction.rank] at hrank
    | load _ _ _ _ _ _ _ _ _ _ _ => simp [MicroAction.rank] at hrank
    | computeL2 t2 c2 h2 w2 dst2 need2 mk2 =>
      rcases hw2 with ⟨rfl, hc2, hh2, hw2, hs2, hdt2, hl2_2⟩
      have hd := l2_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl) hl2_1 hl2_2
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rfl
      · simp [execAction, bind, Except.bind, fetchSrcs_with_prog, hE1]
      · simp [execAction, bind, Except.bind, fetchSrcs_with_prog, hE2]
      · simp [execAction, bind, Except.bind, fetchSrcs_with_prog, hE1, hE2,
          writeRegion_writeRegion_comm s.prog.l2 hs1 hc1 hh1 hw1 hs2 hc2 hh2 hw2 hd]
    | computeDma t2 dstStg2 need2 mk2 =>
      rcases hw2 with ⟨rfl, hstg2⟩
      have hPW : ∀ v, poisonRanges (writeRegion s.prog.l2 dst1.port c1 h1 w1 (dst1.port.extent c1 h1 w1) v) dstStg2.toList =
          writeRegion (poisonRanges s.prog.l2 dstStg2.toList) dst1.port c1 h1 w1 (dst1.port.extent c1 h1 w1) v := by
        intro v
        apply writeRegion_poisonRanges_comm dstStg2.toList s.prog.l2 hs1 hc1 hh1 hw1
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
    | drainDma t2 c2 h2 w2 dst2 =>
      rcases hw2 with ⟨rfl, hc2, hh2, hw2, hs2, hNeL2, hNoIn2, hdram2⟩
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hRes : s.resBuf m2.task
      · rfl
      · simp only [bind, Except.bind]
        cases s.prog.writeBuf dst2.target dst2.port c2 h2 w2 _ <;> simp [execAction, fetchSrcs_with_prog, hE1]
      · simp [execAction, bind, Except.bind, hRes]
      · rename_i v1 outVal
        cases hWr : s.prog.writeBuf dst2.target dst2.port c2 h2 w2 outVal with
        | error e =>
          have hWL2 := writeBuf_with_l2 s.prog (writeRegion s.prog.l2 dst1.port c1 h1 w1 (dst1.port.extent c1 h1 w1) v1) hNeL2 dst2.port c2 h2 w2 outVal
          rw [hWr] at hWL2; simp only [Except.map] at hWL2
          simp [execAction, bind, Except.bind, hRes, hWr, hWL2]
        | ok prog' =>
          have hL2Eq := writeBuf_nonL2_l2 hNeL2 hWr
          have hWL2 := writeBuf_with_l2 s.prog (writeRegion s.prog.l2 dst1.port c1 h1 w1 (dst1.port.extent c1 h1 w1) v1) hNeL2 dst2.port c2 h2 w2 outVal
          rw [hWr] at hWL2; simp only [Except.map] at hWL2
          simp [execAction, bind, Except.bind, hRes, hWr, hWL2, fetchSrcs_with_prog, hE1, hL2Eq]
  | computeDma t1 dstStg1 need1 mk1 =>
    rcases hw1 with ⟨rfl, hstg1⟩
    cases a2 with
    | noop => simp [MicroAction.rank] at hrank
    | load _ _ _ _ _ _ _ _ _ _ _ => simp [MicroAction.rank] at hrank
    | computeL2 _ _ _ _ _ _ _ => simp [MicroAction.rank] at hrank
    | computeDma t2 dstStg2 need2 mk2 =>
      rcases hw2 with ⟨rfl, hstg2⟩
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hE2 : fetchSrcs s m2.task need2 mk2
      · rfl
      · simp [execAction, bind, Except.bind, fetchSrcs_with_res, hE1]
      · simp [execAction, bind, Except.bind, fetchSrcs_with_res, hE2]
      · simp [execAction, bind, Except.bind, fetchSrcs_with_res, hE1, hE2, poisonRanges_comm, fun_update_comm hne]
    | drainDma t2 c2 h2 w2 dst2 =>
      rcases hw2 with ⟨rfl, hc2, hh2, hw2, hs2, hNeL2, hNoIn2, hdram2⟩
      have hneB : (m2.task == m1.task) = false := beq_false_of_ne hne.symm
      simp only [execAction]
      cases hE1 : fetchSrcs s m1.task need1 mk1 <;> cases hRes : s.resBuf m2.task
      · rfl
      · simp only [bind, Except.bind]
        cases s.prog.writeBuf dst2.target dst2.port c2 h2 w2 _ <;> simp [execAction, fetchSrcs_with_prog, hE1]
      · simp [execAction, bind, Except.bind, hneB, hRes]
      · rename_i v1 outVal
        have hWL2 := writeBuf_with_l2 s.prog (poisonRanges s.prog.l2 dstStg1.toList) hNeL2 dst2.port c2 h2 w2 outVal
        cases hWr : s.prog.writeBuf dst2.target dst2.port c2 h2 w2 outVal with
        | error e =>
          rw [hWr] at hWL2; simp only [Except.map] at hWL2
          simp [execAction, bind, Except.bind, hneB, hRes, hWr, hWL2]
        | ok prog' =>
          have hL2Eq := writeBuf_nonL2_l2 hNeL2 hWr
          rw [hWr] at hWL2; simp only [Except.map] at hWL2
          simp [execAction, bind, Except.bind, hneB, hRes, hWr, hWL2, fetchSrcs_with_prog, hE1, hL2Eq]
  | drainDma t1 c1 h1 w1 dst1 =>
    rcases hw1 with ⟨rfl, hc1, hh1, hw1, hs1, hNeL2_1, hNoIn1, hdram1⟩
    cases a2 with
    | noop => simp [MicroAction.rank] at hrank
    | load _ _ _ _ _ _ _ _ _ _ _ => simp [MicroAction.rank] at hrank
    | computeL2 _ _ _ _ _ _ _ => simp [MicroAction.rank] at hrank
    | computeDma _ _ _ _ => simp [MicroAction.rank] at hrank
    | drainDma t2 c2 h2 w2 dst2 =>
      rcases hw2 with ⟨rfl, hc2, hh2, hw2, hs2, hNeL2_2, hNoIn2, hdram2⟩
      simp only [execAction]
      cases hR1 : s.resBuf m1.task <;> cases hR2 : s.resBuf m2.task
      · rfl
      · simp only [bind, Except.bind]
        cases s.prog.writeBuf dst2.target dst2.port c2 h2 w2 _ <;> simp [execAction, hR1]
      · simp only [bind, Except.bind]
        cases s.prog.writeBuf dst1.target dst1.port c1 h1 w1 _ <;> simp [execAction, hR2]
      · rename_i v1 v2
        simp only [bind, Except.bind]
        cases hdt1 : dst1.target with
        | l2 => exact absurd hdt1 hNeL2_1
        | inputSurf a sp => exact absurd hdt1 (hNoIn1 a sp)
        | scratch sp1 =>
          cases hdt2 : dst2.target with
          | l2 => exact absurd hdt2 hNeL2_2
          | inputSurf a sp => exact absurd hdt2 (hNoIn2 a sp)
          | scratch sp2 =>
            have hd := dram_disjoint_of_not_conflict ht1 ht2 hne hNoConf (Or.inl rfl)
              (Or.inl ⟨sp1, sp2, hdt1, hdt2⟩) hdram1 hdram2
            simp [execAction, hR1, hR2, ProgState.writeBuf, hdt1, hdt2,
              writeRegion_writeRegion_comm s.prog.scratch hs1 hc1 hh1 hw1 hs2 hc2 hh2 hw2 hd]
          | outputSurf a2 sp2 =>
            simp only [ProgState.writeBuf]
            cases hA2 : s.prog.outputs.any (fun q => q.1.sect.addr == a2) <;>
              simp [execAction, hR1, hR2, ProgState.writeBuf, hdt1, hdt2, hA2]
        | outputSurf a1 sp1 =>
          cases hdt2 : dst2.target with
          | l2 => exact absurd hdt2 hNeL2_2
          | inputSurf a sp => exact absurd hdt2 (hNoIn2 a sp)
          | scratch sp2 =>
            simp only [ProgState.writeBuf]
            cases hA1 : s.prog.outputs.any (fun q => q.1.sect.addr == a1) <;>
              simp [execAction, hR1, hR2, ProgState.writeBuf, hdt1, hdt2, hA1]
          | outputSurf a2 sp2 =>
            simp only [ProgState.writeBuf]
            have hAny1 : (s.prog.outputs.map fun q => if q.1.sect.addr == a2 then (q.1, writeRegion q.2 dst2.port c2 h2 w2 (dst2.port.extent c2 h2 w2) v2) else q).any (fun q => q.1.sect.addr == a1) =
                s.prog.outputs.any (fun q => q.1.sect.addr == a1) := by
              apply Bool.eq_iff_iff.mpr
              rw [Array.any_iff_exists, Array.any_iff_exists]
              simp only [Array.size_map, Array.getElem_map]
              constructor
              · rintro ⟨i, hi, hq⟩; refine ⟨i, hi, ?_⟩
                by_cases h : (s.prog.outputs[i].1.sect.addr == a2) = true <;> simpa [h] using hq
              · rintro ⟨i, hi, hq⟩; refine ⟨i, hi, ?_⟩
                by_cases h : (s.prog.outputs[i].1.sect.addr == a2) = true <;> simpa [h] using hq
            have hAny2 : (s.prog.outputs.map fun q => if q.1.sect.addr == a1 then (q.1, writeRegion q.2 dst1.port c1 h1 w1 (dst1.port.extent c1 h1 w1) v1) else q).any (fun q => q.1.sect.addr == a2) =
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
            · simp only [execAction, hR1, ProgState.writeBuf, hdt1, hA1, hAny1,
                Bool.false_eq_true, ↓reduceIte]
            · simp only [execAction, hR2, ProgState.writeBuf, hdt2, hA2, hAny2,
                Bool.false_eq_true, ↓reduceIte]
            · simp only [execAction, hR1, hR2, ProgState.writeBuf, hdt1, hdt2, hA1, hA2, hAny1, hAny2, ↓reduceIte,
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
                · simp [hq, writeRegion_writeRegion_comm q.2 hs1 hc1 hh1 hw1 hs2 hc2 hh2 hw2 hd]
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
  | twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst stg1 stg2 dstStg bop =>
    rw [hOp] at hWf
    rcases hWf with ⟨hc0, hh0, hw0, hc1, hh1, hw1, hc2, hh2, hw2, hs1, hs2, _,
      _, _, _, _, _, _, _, _, _, hL2⟩
    have hRL12 := readLoad_with_l2 (c := c) (h := h) (w := w) (st := s.prog)
      (l2' := poisonRanges s.prog.l2 stg1.toList)
      (coordMap := fun a b d => (bcastIdx c2 a, bcastIdx h2 b, bcastIdx w2 d))
      hs2 (fun a ha b hb d hd => ⟨bcastIdx_lt hc0 hc2 ha, bcastIdx_lt hh0 hh2 hb, bcastIdx_lt hw0 hw2 hd⟩)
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
    have hRL21 := readLoad_with_l2 (c := c) (h := h) (w := w) (st := s.prog)
      (l2' := poisonRanges s.prog.l2 stg2.toList)
      (coordMap := fun a b d => (bcastIdx c1 a, bcastIdx h1 b, bcastIdx w1 d))
      hs1 (fun a ha b hb d hd => ⟨bcastIdx_lt hc0 hc1 ha, bcastIdx_lt hh0 hh1 hb, bcastIdx_lt hw0 hw1 hd⟩)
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
        match readLoad st.prog c h w src1 (fun a b d => (bcastIdx c1 a, bcastIdx h1 b, bcastIdx w1 d)) with
        | .error e => .error e
        | .ok rd => .ok { st with
            prog := { st.prog with l2 := poisonRanges st.prog.l2 stg1.toList }
            src1Buf := fun k => if k == t then some rd else st.src1Buf k } := by
      intro st; simp only [machineMicroStep, MicroOp.task, hAt, hOp, readLoad]
      cases st.prog.readBuf src1.target with
      | error _ => rfl
      | ok srcBuf => dsimp only; split <;> rfl
    have hStep2 : ∀ st, machineMicroStep ops (.s2 t) st =
        match readLoad st.prog c h w src2 (fun a b d => (bcastIdx c2 a, bcastIdx h2 b, bcastIdx w2 d)) with
        | .error e => .error e
        | .ok rd => .ok { st with
            prog := { st.prog with l2 := poisonRanges st.prog.l2 stg2.toList }
            src2Buf := fun k => if k == t then some rd else st.src2Buf k } := by
      intro st; simp only [machineMicroStep, MicroOp.task, hAt, hOp, readLoad]
      cases st.prog.readBuf src2.target with
      | error _ => rfl
      | ok srcBuf => dsimp only; split <;> rfl
    rw [hStep1 s, hStep2 s]
    cases hE1 : readLoad s.prog c h w src1 (fun a b d => (bcastIdx c1 a, bcastIdx h1 b, bcastIdx w1 d)) <;>
    cases hE2 : readLoad s.prog c h w src2 (fun a b d => (bcastIdx c2 a, bcastIdx h2 b, bcastIdx w2 d))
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
