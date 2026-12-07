module

public import Vane.Proofs.MachineFootprint.Common
import Vane.Proofs.ProofHelpers

public section

/-!
# Sequential Machine-to-MicroOp Refinement

Proves `evalMicroTrace_seqTrace_eq_runProgram`: `Machine.runProgram` factors into
static `decodeProgramOps` followed by evaluating `seqTrace tasks.size` under `machineMicroStep`.
-/

namespace Vane.Proofs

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
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 0. Goal-Directed Step/Decode Peeling & Micro-Op Execution Helpers
-- ============================================================================

private theorem step_dec_bind {α β γ : Type} {P : β → Prop} {a : γ}
    {m : Except String α} {kS : α → Except String γ} {kD : α → Except String β}
    (hCont : ∀ x, m = .ok x → kS x = .ok a → ∃ op, kD x = .ok op ∧ P op) :
    (m >>= kS) = .ok a → ∃ op, (m >>= kD) = .ok op ∧ P op := by
  intro hStep
  obtain ⟨x, hx, hS⟩ := ex_bind_mf hStep
  obtain ⟨op, hD, hP⟩ := hCont x hx hS
  exact ⟨op, by rw [hx]; exact hD, hP⟩

private theorem step_dec_ite_fail {β γ : Type} {P : β → Prop} {a : γ}
    {c : Bool} {e : Except String Unit} (he : ∀ u, e ≠ .ok u)
    {kS : Unit → Except String γ} {kD : Unit → Except String β}
    (hCont : c = false → kS () = .ok a → ∃ op, kD () = .ok op ∧ P op) :
    (if c = true then e >>= kS else kS ()) = .ok a →
    ∃ op, (if c = true then e >>= kD else kD ()) = .ok op ∧ P op := by
  intro hStep
  cases hc : c with
  | true =>
    simp only [hc, ↓reduceIte] at hStep
    obtain ⟨u, hu, _⟩ := ex_bind_mf hStep
    exact absurd hu (he u)
  | false =>
    simp only [hc, Bool.false_eq_true, ↓reduceIte] at hStep ⊢
    exact hCont hc hStep

private theorem step_dec_ite_err {β γ : Type} {P : β → Prop} {a : γ}
    {c : Bool} {msg : String} {kS : Unit → Except String γ} {kD : Unit → Except String β}
    (hCont : c = false → kS () = .ok a → ∃ op, kD () = .ok op ∧ P op) :
    (if c = true then Except.error msg >>= kS else kS ()) = .ok a →
    ∃ op, (if c = true then Except.error msg >>= kD else kD ()) = .ok op ∧ P op :=
  step_dec_ite_fail (fun _ h => by cases h) hCont

private theorem step_dec_ite_unsup {β γ : Type} {P : β → Prop} {a : γ}
    {c : Bool} {msg : String} {kS : Unit → Except String γ} {kD : Unit → Except String β}
    (hCont : c = false → kS () = .ok a → ∃ op, kD () = .ok op ∧ P op) :
    (if c = true then unsupported msg >>= kS else kS ()) = .ok a →
    ∃ op, (if c = true then unsupported msg >>= kD else kD ()) = .ok op ∧ P op :=
  step_dec_ite_fail (fun _ h => by cases h) hCont

private theorem step_dec_ite2_err {β γ : Type} {P : β → Prop} {a : γ}
    {c1 c2 : Bool} {msg : String} {kS : Unit → Except String γ} {kD : Unit → Except String β}
    (hCont : kS () = .ok a → ∃ op, kD () = .ok op ∧ P op) :
    (have jp := kS; if c1 = true then if c2 = true then (Except.error msg >>= fun r => jp r) else jp () else jp ()) = .ok a →
    ∃ op, (have jp := kD; if c1 = true then if c2 = true then (Except.error msg >>= fun r => jp r) else jp () else jp ()) = .ok op ∧ P op := by
  intro hStep; dsimp only at hStep ⊢
  cases c1 with
  | false => exact hCont hStep
  | true => exact step_dec_ite_err (fun _ => hCont) hStep

private theorem step_dec_find_unsup {β γ : Type} {P : β → Prop} {a : γ}
    {ws : Array DecodedWrite} {regs : List Nat} {tail : String}
    {kS : Unit → Except String γ} {kD : Unit → Except String β}
    (hCont : kS () = .ok a → ∃ op, kD () = .ok op ∧ P op) :
    (have jp := kS; match ws.find? (fun w => !regs.contains w.byteAddr) with
        | some w => (unsupported (toString "register " ++ toString (toHex w.byteAddr) ++ toString tail) >>= fun r => jp r)
        | _ => jp ()) = .ok a →
    ∃ op, (have jp := kD; match ws.find? (fun w => !regs.contains w.byteAddr) with
        | some w => (unsupported (toString "register " ++ toString (toHex w.byteAddr) ++ toString tail) >>= fun r => jp r)
        | _ => jp ()) = .ok op ∧ P op := by
  intro hStep; dsimp only at hStep ⊢
  cases h : ws.find? (fun w => !regs.contains w.byteAddr) with
  | some w => simp only [h] at hStep; obtain ⟨_, hu, _⟩ := ex_bind_mf hStep; cases hu
  | none => simp only [h] at hStep ⊢; exact hCont hStep

private theorem step_dec_find_reloc {β γ : Type} {P : β → Prop} {a : γ}
    {info : HwxInfo} {ws : Array DecodedWrite}
    {kS : Unit → Except String γ} {kD : Unit → Except String β}
    (hCont : kS () = .ok a → ∃ op, kD () = .ok op ∧ P op) :
    (have jp := kS; match ws.find? (fun w => info.relocPatchOffsets.contains w.payloadOffset.toUInt32) with
        | some w => (Except.error s!"neMatmul register {toHex w.byteAddr} must not carry a Mach-O __KERN_0 relocation" >>= fun r => jp r)
        | _ => jp ()) = .ok a →
    ∃ op, (have jp := kD; match ws.find? (fun w => info.relocPatchOffsets.contains w.payloadOffset.toUInt32) with
        | some w => (Except.error s!"neMatmul register {toHex w.byteAddr} must not carry a Mach-O __KERN_0 relocation" >>= fun r => jp r)
        | _ => jp ()) = .ok op ∧ P op := by
  intro hStep; dsimp only at hStep ⊢
  cases h : ws.find? (fun w => info.relocPatchOffsets.contains w.payloadOffset.toUInt32) with
  | some w => simp only [h] at hStep; obtain ⟨_, hu, _⟩ := ex_bind_mf hStep; cases hu
  | none => simp only [h] at hStep ⊢; exact hCont hStep

private theorem step_dec_src2Cfg {β γ : Type} {P : β → Prop} {a : γ}
    {ws : Array DecodedWrite} {kS : Unit → Except String γ} {kD : Unit → Except String β}
    (hCont : kS () = .ok a → ∃ op, kD () = .ok op ∧ P op) :
    (have jp := kS; match ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
        | some s2 => if (s2.value != src2CfgValue) = true then (unsupported "enabled second source port" >>= fun r => jp r) else jp ()
        | _ => jp ()) = .ok a →
    ∃ op, (have jp := kD; match ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
        | some s2 => if (s2.value != src2CfgValue) = true then (unsupported "enabled second source port" >>= fun r => jp r) else jp ()
        | _ => jp ()) = .ok op ∧ P op := by
  intro hStep; dsimp only at hStep ⊢
  cases h : ws.find? (fun w : DecodedWrite => w.byteAddr == regSrc2Cfg) with
  | none => simp only [h] at hStep ⊢; exact hCont hStep
  | some s2 => simp only [h] at hStep ⊢; exact step_dec_ite_unsup (fun _ => hCont) hStep

private theorem step_dec_peOp_twoSrc {β γ : Type} {P : β → Prop} {a : γ}
    {ws : Array DecodedWrite} {kS : BinaryOp → Except String γ} {kD : BinaryOp → Except String β}
    (hCont : ∀ op, kS op = .ok a → ∃ r, kD op = .ok r ∧ P r) :
    (have jp := kS; match ws.find? (fun w : DecodedWrite => w.byteAddr == regPeOp) with
        | none => (Except.error "two-source PE task without a peOp register" >>= fun r => jp r)
        | some w => match BinaryOp.ofWord? w.value with
          | some op => (pure op >>= fun r => jp r)
          | none => (unsupported s!"two-source peOp {toHex w.value.toNat}" >>= fun r => jp r)) = .ok a →
    ∃ r, (have jp := kD; match ws.find? (fun w : DecodedWrite => w.byteAddr == regPeOp) with
        | none => (Except.error "two-source PE task without a peOp register" >>= fun r => jp r)
        | some w => match BinaryOp.ofWord? w.value with
          | some op => (pure op >>= fun r => jp r)
          | none => (unsupported s!"two-source peOp {toHex w.value.toNat}" >>= fun r => jp r)) = .ok r ∧ P r := by
  intro hStep; dsimp only at hStep ⊢
  cases hpo : ws.find? (fun w : DecodedWrite => w.byteAddr == regPeOp) with
  | none => simp only [hpo] at hStep; obtain ⟨_, hErr, _⟩ := ex_bind_mf hStep; cases hErr
  | some w =>
    simp only [hpo] at hStep ⊢
    cases hbo : BinaryOp.ofWord? w.value with
    | none => simp only [hbo] at hStep; obtain ⟨_, hErr, _⟩ := ex_bind_mf hStep; cases hErr
    | some op => simp only [hbo] at hStep ⊢; exact hCont op hStep

private theorem step_dec_dwGroups {β γ : Type} {P : β → Prop} {a : γ}
    {ws : Array DecodedWrite} {cin cout ocg kh kw sx sy : Nat}
    {kS : Bool → Except String γ} {kD : Bool → Except String β}
    (hCont : ∀ isDw, (isDw = true → cin = cout) → kS isDw = .ok a → ∃ op, kD isDw = .ok op ∧ P op) :
    (do
      let isDw ← match ws.find? (fun w : DecodedWrite => w.byteAddr == regDwGroups) with
        | none => pure false
        | some wDw =>
          if (← decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn") != 1 then
            unsupported "NE conv dwGroups perGroupIn != 1"
          if cin != cout || cin <= 1 then
            .error s!"NE conv dwGroups requires Cin == Cout > 1 (got {cin}, {cout})"
          if ocg != 0 then
            .error s!"NE conv depthwise requires ocg = 0 (got {ocg})"
          if kh == 1 && kw == 1 && sx == 1 && sy == 1 then
            .error "NE conv dwGroups forbidden on 1x1 stride-(1,1)"
          pure true
      kS isDw) = .ok a →
    ∃ op, (do
      let isDw ← match ws.find? (fun w : DecodedWrite => w.byteAddr == regDwGroups) with
        | none => pure false
        | some wDw =>
          if (← decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn") != 1 then
            unsupported "NE conv dwGroups perGroupIn != 1"
          if cin != cout || cin <= 1 then
            .error s!"NE conv dwGroups requires Cin == Cout > 1 (got {cin}, {cout})"
          if ocg != 0 then
            .error s!"NE conv depthwise requires ocg = 0 (got {ocg})"
          if kh == 1 && kw == 1 && sx == 1 && sy == 1 then
            .error "NE conv dwGroups forbidden on 1x1 stride-(1,1)"
          pure true
      kD isDw) = .ok op ∧ P op := by
  intro hStep; dsimp only at hStep ⊢
  cases h : ws.find? (fun w : DecodedWrite => w.byteAddr == regDwGroups) with
  | none => simp only [h] at hStep ⊢; exact hCont false (fun hc => by cases hc) hStep
  | some wDw =>
    simp only [h] at hStep ⊢
    revert hStep
    refine step_dec_bind fun _ _ => ?_
    refine step_dec_ite_unsup fun _ => ?_
    refine step_dec_ite_err fun hCC => ?_
    refine step_dec_ite_err fun _ => ?_
    refine step_dec_ite_err fun _ => ?_
    have hEqCC : cin = cout := by
      simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hCC; exact hCC.1
    exact hCont true (fun _ => hEqCC)

private theorem step_dec_peRed_dstStage {β γ : Type} {P : β → Prop} {a : γ}
    {ws : Array DecodedWrite} {tgt : MemTarget}
    {kS : Option L2Range → Except String γ} {kD : Option L2Range → Except String β}
    (hCont : ∀ dstStage?, (tgt = .l2 → dstStage? = none) →
        (∀ r : L2Range, dstStage? = some r → r.lo < r.hi) →
        kS dstStage? = .ok a → ∃ op, kD dstStage? = .ok op ∧ P op) :
    (have jp := kS; match tgt with
        | .l2 => (pure none >>= fun r => jp r)
        | _ => (reg ws regResBase "result port L2 staging base" >>= fun lo =>
                (some <$> checkStageRange lo.toNat 2048 "result port") >>= fun r => jp r)) = .ok a →
    ∃ op, (have jp := kD; match tgt with
        | .l2 => (pure none >>= fun r => jp r)
        | _ => (reg ws regResBase "result port L2 staging base" >>= fun lo =>
                (some <$> checkStageRange lo.toNat 2048 "result port") >>= fun r => jp r)) = .ok op ∧ P op := by
  intro hStep; dsimp only at hStep ⊢
  cases tgt with
  | l2 => exact hCont none (fun _ => rfl) (fun _ hc => by cases hc) hStep
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    revert hStep
    refine step_dec_bind fun _ _ => ?_
    refine step_dec_bind fun ds hMap => ?_
    obtain ⟨r0, hChk, rfl⟩ := ex_map_ok hMap
    exact hCont (some r0) (fun hc => by cases hc) (fun _ hr => by cases hr; exact checkStageRange_props hChk)

private theorem allCoords_guarded_false {c h w : Nat} {f : Nat → Nat → Nat → Option UInt16}
    (hAll : (!allCoords c h w (fun ch y x => (f ch y x).isSome)) = false) :
    (!allCoords c h w (fun ch y x => (if ch < c ∧ y < h ∧ x < w then f ch y x else none).isSome)) = false := by
  rw [allCoords_congr c h w (f2 := fun ch y x => (f ch y x).isSome)
    (fun ch hch y hy x hx => by simp only [hch, hy, hx, and_self, ↓reduceIte])]
  exact hAll

private theorem stage_disj_of_checkIntraTaskL2
    {l1 l2 : List L2Access} {stage? : Option L2Range} {tgtRange : L2Range} {isW : Bool}
    (hL2 : checkIntraTaskL2
      (l1 ++ (stage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++ l2) = .ok ())
    (hMem : { range := tgtRange, isWrite := isW } ∈ l2) :
    ∀ r ∈ stage?.toList, r.hi ≤ tgtRange.lo ∨ tgtRange.hi ≤ r.lo := by
  intro r hr
  cases hsr : stage? with
  | none => rw [hsr] at hr; cases hr
  | some r0 =>
    rw [hsr] at hr; simp only [Option.toList_some, List.mem_singleton] at hr; subst hr
    rw [hsr] at hL2
    have hd := checkIntraTaskL2_pairs hL2 (l1 := l1) (l2 := l2)
      (a := { range := r, isWrite := true }) (b := { range := tgtRange, isWrite := isW })
      (by simp only [Option.map_some, Option.toList_some, List.cons_append, List.nil_append, List.append_assoc])
      hMem (Or.inl rfl)
    unfold L2Range.disjoint at hd
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hd
    exact hd

private theorem writeBuf_c_r_finish
    {dst : MemRegion} {outC outH outW : Nat} {dstStage? : Option L2Range}
    {preStages : List L2Range} {st st1 : ProgState}
    {vMicro vSeq : Nat → Nat → Nat → Option UInt16}
    (hsDst : mfPortStridesOk dst.port outC outH outW)
    (hc0 : 0 < outC) (hh0 : 0 < outH) (hw0 : 0 < outW)
    (hDSl2 : dst.target = .l2 → dstStage? = none)
    (hPreDisj : dst.target = .l2 → ∀ r ∈ preStages,
      r.hi ≤ dst.port.base ∨ dst.port.base + dst.port.extent outC outH outW ≤ r.lo)
    (hOutEq : ∀ ch < outC, ∀ y < outH, ∀ x < outW, vMicro ch y x = vSeq ch y x)
    (hWr : st.writeBuf dst.target dst.port outC outH outW vSeq = .ok st1) :
    match dst.target with
    | .l2 =>
      { st with l2 := writeRegion (poisonRanges st.l2 preStages) dst.port outC outH outW (dst.port.extent outC outH outW) vMicro } =
        { st1 with l2 := poisonRanges st1.l2 (preStages ++ dstStage?.toList) }
    | tgt =>
      ({ st with l2 := poisonRanges (poisonRanges st.l2 preStages) dstStage?.toList }).writeBuf tgt dst.port outC outH outW vMicro =
        .ok { st1 with l2 := poisonRanges st1.l2 (preStages ++ dstStage?.toList) } := by
  cases hDt : dst.target with
  | l2 =>
    have hDSnone := hDSl2 hDt
    rw [hDt] at hWr; simp only [ProgState.writeBuf, Except.ok.injEq] at hWr; subst hWr
    simp only [hDSnone, Option.toList_none, List.append_nil]
    rw [writeRegion_val_congr _ _ _ _ _ _ hOutEq,
        ← writeRegion_poisonRanges_comm preStages st.l2 hsDst hc0 hh0 hw0 (hPreDisj hDt)]
  | inputSurf a sp | outputSurf a sp | scratch sp =>
    have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
    have hValWr : st.writeBuf dst.target dst.port outC outH outW vMicro = .ok st1 := by
      rw [writeBuf_val_congr st dst.target dst.port outC outH outW hOutEq, hWr]
    have hW2 := writeBuf_with_l2 st
      (poisonRanges (poisonRanges st.l2 preStages) dstStage?.toList) hNeL2 dst.port outC outH outW vMicro
    rw [hValWr, hDt] at hW2
    simp only [Except.map] at hW2
    dsimp only
    rw [hW2, ← poisonRanges_append, ← writeBuf_nonL2_l2 hNeL2 hWr]

private theorem evalMicroTrace_four {σ : Type} {sem : MicroOp → σ → Except String σ}
    {m1 m2 m3 m4 : MicroOp} {s0 s1 s2 s3 s4 : σ}
    (h1 : sem m1 s0 = .ok s1) (h2 : sem m2 s1 = .ok s2)
    (h3 : sem m3 s2 = .ok s3) (h4 : sem m4 s3 = .ok s4) :
    evalMicroTrace sem [m1, m2, m3, m4] s0 = .ok s4 := by
  simp only [evalMicroTrace, bind, Except.bind, h1, h2, h3, h4]

private theorem micro_finish_writeBuf {ops : Array DecodedTaskOp} {t : Nat}
    {dst : MemRegion} {outC outH outW : Nat} {dstStage? : Option L2Range}
    {preStages : List L2Range} {st st1 : ProgState}
    {mst2 : MicroProgState} {vMicro vSeq : Nat → Nat → Nat → Option UInt16}
    (hProg2 : mst2.prog = { st with l2 := poisonRanges st.l2 preStages })
    (hsDst : mfPortStridesOk dst.port outC outH outW)
    (hc0 : 0 < outC) (hh0 : 0 < outH) (hw0 : 0 < outW)
    (hDSl2 : dst.target = .l2 → dstStage? = none)
    (hPreDisj : dst.target = .l2 → ∀ r ∈ preStages,
      r.hi ≤ dst.port.base ∨ dst.port.base + dst.port.extent outC outH outW ≤ r.lo)
    (hOutEq : ∀ ch < outC, ∀ y < outH, ∀ x < outW, vMicro ch y x = vSeq ch y x)
    (hWr : st.writeBuf dst.target dst.port outC outH outW vSeq = .ok st1)
    (hCL2 : dst.target = .l2 →
      machineMicroStep ops (.c t) mst2 = .ok { mst2 with
        prog := { mst2.prog with l2 := writeRegion mst2.prog.l2 dst.port outC outH outW (dst.port.extent outC outH outW) vMicro } } ∧
      ∀ s, machineMicroStep ops (.r t) s = .ok s)
    (hCNonL2 : ∀ tgt, dst.target = tgt → tgt ≠ .l2 →
      machineMicroStep ops (.c t) mst2 = .ok { mst2 with
        prog := { mst2.prog with l2 := poisonRanges mst2.prog.l2 dstStage?.toList }
        resBuf := fun k => if k == t then some vMicro else mst2.resBuf k } ∧
      ∀ s prog', s.resBuf t = some vMicro → s.prog.writeBuf tgt dst.port outC outH outW vMicro = .ok prog' →
        machineMicroStep ops (.r t) s = .ok { s with prog := prog' }) :
    ∃ mst3 mst4,
      machineMicroStep ops (.c t) mst2 = .ok mst3 ∧
      machineMicroStep ops (.r t) mst3 = .ok mst4 ∧
      mst4.prog = { st1 with l2 := poisonRanges st1.l2 (preStages ++ dstStage?.toList) } := by
  have hFin := writeBuf_c_r_finish hsDst hc0 hh0 hw0 hDSl2 hPreDisj hOutEq hWr
  cases hDt : dst.target with
  | l2 =>
    rw [hDt] at hFin
    obtain ⟨hC, hR⟩ := hCL2 hDt
    refine ⟨_, _, hC, hR _, ?_⟩
    dsimp only; rw [hProg2]; exact hFin
  | inputSurf a sp | outputSurf a sp | scratch sp =>
    rw [hDt] at hFin
    have hNe : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
    obtain ⟨hC, hR⟩ := hCNonL2 dst.target rfl hNe
    have hWr3 : ({ mst2.prog with l2 := poisonRanges mst2.prog.l2 dstStage?.toList }).writeBuf dst.target dst.port outC outH outW vMicro =
        .ok { st1 with l2 := poisonRanges st1.l2 (preStages ++ dstStage?.toList) } := by
      rw [hProg2, hDt]; exact hFin
    exact ⟨_, _, hC, hR _ _ (by simp only [BEq.refl, ↓reduceIte]) hWr3, rfl⟩

private theorem disj_to_elem_outside {lo hi base ext off : Nat}
    (hDisj : hi ≤ base ∨ base + ext ≤ lo) (hev : off % 2 = 0)
    (hlo : base ≤ off) (hhi : off + 2 ≤ base + ext) :
    hi ≤ 2 * (off / 2) ∨ 2 * (off / 2) < lo := by
  have h2 : 2 * (off / 2) = off := by
    have h := Nat.div_add_mod off 2; rw [hev, Nat.add_zero] at h; exact h
  rw [h2]
  exact hDisj.imp (fun h => Nat.le_trans h hlo)
    (fun h => Nat.lt_of_lt_of_le (Nat.lt_of_succ_lt (Nat.lt_of_succ_le hhi)) h)

private theorem int_toNat_lt_of_bounds {x : Int} {n : Nat} (h : 0 ≤ x ∧ x < (n : Int)) :
    x.toNat < n :=
  Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg h.1]; exact h.2)

private theorem evalNeConvQuantIntPixel_read_congr
    {cin hin win cinW kh kw pt pl scalePexp biasShift oc oy ox : Nat}
    {wKind : UInt32} {hasZP biasInKernel relu : Bool}
    {r1 r2 : Nat → Nat → Nat → UInt16}
    {codeAt : Nat → Nat → Nat → UInt8} {zpAt : Nat → UInt8}
    {scaleAt biasAt : Nat → UInt16}
    (hCinW : cinW ≤ cin)
    (heq : ∀ ch < cin, ∀ y < hin, ∀ x < win, r1 ch y x = r2 ch y x) :
    evalNeConvQuantIntPixel hin win cinW kh kw pt pl wKind hasZP biasInKernel
      scalePexp biasShift relu r1 codeAt zpAt scaleAt biasAt oc oy ox =
    evalNeConvQuantIntPixel hin win cinW kh kw pt pl wKind hasZP biasInKernel
      scalePexp biasShift relu r2 codeAt zpAt scaleAt biasAt oc oy ox := by
  unfold evalNeConvQuantIntPixel
  dsimp only
  cases relu <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
    (try apply congrArg neRelu) <;>
    apply congrArg extToF16 <;>
    apply congrArg (fun a => extMul (q15QuantToExtF16 a) (scaleToExt (scaleAt oc) scalePexp)) <;>
    apply list_foldl_congr
  all_goals
    intro accCi ci hci
    rw [List.mem_range] at hci
    apply array_foldl_congr
    intro accTp tpOpt _
    cases tpOpt with
    | none => rfl
    | some tp =>
      dsimp only
      split
      · rename_i hB
        rw [heq ci (Nat.lt_of_lt_of_le hci hCinW) _ (int_toNat_lt_of_bounds ⟨hB.1, hB.2.1⟩)
            _ (int_toNat_lt_of_bounds hB.2.2)]
      · rfl

private theorem decodeNeConvCfg_hv_pos {ws : Array DecodedWrite}
    {hin win hout wout kh kw sy sx pt pl hx vy : Nat}
    (h : decodeNeConvCfg ws hin win hout wout = .ok (kh, kw, sy, sx, pt, pl, hx, vy)) :
    0 < hx ∧ 0 < vy := by
  unfold decodeNeConvCfg at h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h⟩ := except_bind_5 h
  obtain ⟨_, _, hxU, vyU, _, _, _, _, h⟩ := except_bind_4 h
  have ⟨_, h⟩ := ex_ite_err h
  have ⟨_, h⟩ := ex_ite_err h
  have ⟨hHv, h⟩ := ex_ite_err h
  have ⟨_, h⟩ := ex_ite_err h
  have ⟨_, h⟩ := ex_ite_err h
  have ⟨_, h⟩ := ex_ite_err h
  have ⟨_, h⟩ := ex_ite_err h
  cases h
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hHv
  have hPos : ∀ n : Nat, n = 1 ∨ n = 2 → 0 < n := by
    rintro n (rfl | rfl) <;> exact Nat.zero_lt_succ _
  exact ⟨hPos _ hHv.1, hPos _ hHv.2⟩

private theorem decodePeRedSrcStage_props {ws : Array DecodedWrite} {sC sD w th peK : Nat}
    {tgt : MemTarget} {srcStage? : Option L2Range}
    (hOk : decodePeRedSrcStage ws sC sD w th peK tgt = .ok srcStage?) :
    (tgt = .l2 → srcStage? = none) ∧
    (∀ r : L2Range, srcStage? = some r → r.lo < r.hi) := by
  unfold decodePeRedSrcStage at hOk
  cases ht : tgt with
  | l2 =>
    rw [ht] at hOk; cases hOk
    exact ⟨(fun _ => rfl), (fun _ hc => by cases hc)⟩
  | inputSurf _ _ | outputSurf _ _ | scratch _ =>
    rw [ht] at hOk; dsimp only at hOk
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hOk⟩ := except_bind_5 hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    have ⟨_, hOk⟩ := ex_ite_err hOk
    obtain ⟨r0, hChk, rfl⟩ := ex_map_ok hOk
    exact ⟨(fun hc => by cases hc), (fun _ hr => by cases hr; exact checkStageRange_props hChk)⟩

-- ============================================================================
-- 1. Per-Task Step-to-Decode + MicroOp Refinement
-- ============================================================================

private theorem stepOneSrc_eq_decode_and_micro
    {info : HwxInfo} {ws : Array DecodedWrite} {known : List Nat} {isNeAct : Bool}
    {f : UInt16 → UInt16} {st st' : ProgState}
    (hStep : stepOneSrc info ws known isNeAct f st = .ok st') :
    ∃ op, decodeOneSrcOp info ws known isNeAct f = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepOneSrc at hStep; unfold decodeOneSrcOp; revert hStep
  refine step_dec_find_unsup ?_
  refine step_dec_bind fun ⟨c, h, w⟩ hDims => ?_
  refine step_dec_bind fun th _ => ?_
  refine step_dec_src2Cfg ?_
  refine step_dec_bind fun src hSrc => ?_
  refine step_dec_bind fun dst hDst => ?_
  refine step_dec_bind fun ⟨⟩ _ => ?_
  refine step_dec_bind fun srcStage? hSS => ?_
  refine step_dec_bind fun dstStage? hDS => ?_
  refine step_dec_bind fun ⟨⟩ hL2 => ?_
  intro hStep
  have ⟨hc0, hh0, hw0⟩ := decodeDims_pos hDims
  have ⟨hsSrc, hSrcNoOut⟩ := decodeSrcMemPort_props hSrc
  have ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
  have ⟨hSSl2, hSSne, hSSlt⟩ := decodeSrcStage_props hSS
  have ⟨hDSl2, hDSne, hDSlt⟩ := decodeResStage_props hDS
  refine ⟨.oneSrc c h w src dst srcStage? dstStage? f, rfl,
    ⟨hc0, hh0, hw0, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt, hSSne, hDSne, hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg; subst hProg
  obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
  have ⟨hAll, hStep⟩ := ex_ite_err hStep
  obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
  let read1 (ch y x : Nat) : Option UInt16 :=
    if ch < c ∧ y < h ∧ x < w then srcBuf.getD (src.port.offset ch y x / 2) none else none
  let mst1 : MicroProgState := { mst with
    prog := { mst.prog with l2 := poisonRanges mst.prog.l2 srcStage?.toList }
    src1Buf := fun k => if k == t then some read1 else mst.src1Buf k }
  have hS1 : machineMicroStep ops (.s1 t) mst = .ok mst1 := by
    simp only [machineMicroStep, MicroOp.task, hOps, hRd, allCoords_guarded_false hAll, Bool.false_eq_true, ↓reduceIte, mst1, read1]
  have hS2 : machineMicroStep ops (.s2 t) mst1 = .ok mst1 := by
    simp only [machineMicroStep, MicroOp.task, hOps]
  have hPreDisj : dst.target = .l2 → ∀ r ∈ srcStage?.toList,
      r.hi ≤ dst.port.base ∨ dst.port.base + dst.port.extent c h w ≤ r.lo := fun hDt =>
    stage_disj_of_checkIntraTaskL2
      (l1 := (l2AccessOfRegion src c h w false).toList)
      (l2 := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent c h w }, isWrite := true } ::
             (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
      (by simpa [oneSrcL2Accesses, l2AccessOfRegion, hDt, List.append_assoc] using hL2)
      (List.mem_cons_self ..)
  obtain ⟨mst3, mst4, hC, hR, hP4⟩ := micro_finish_writeBuf (ops := ops) (t := t) (mst2 := mst1) rfl
    hsDst hc0 hh0 hw0 hDSl2 hPreDisj
    (vMicro := fun ch y x => if ch < c ∧ y < h ∧ x < w then (read1 ch y x).map f else none)
    (fun ch hch y hy x hx => by simp only [read1, hch, hy, hx, and_self, ↓reduceIte]) hWr
    (fun hDt => ⟨by simp only [machineMicroStep, MicroOp.task, hOps, mst1, BEq.refl, ↓reduceIte, hDt],
                 fun s => by simp only [machineMicroStep, MicroOp.task, hOps, hDt]⟩)
    (fun tgt hDt hNe => ⟨by cases tgt with
        | l2 => exact absurd rfl hNe
        | inputSurf _ _ | outputSurf _ _ | scratch _ =>
          simp only [machineMicroStep, MicroOp.task, hOps, mst1, BEq.refl, ↓reduceIte, hDt],
      fun s prog' hRes hW => by cases tgt with
        | l2 => exact absurd rfl hNe
        | inputSurf _ _ | outputSurf _ _ | scratch _ =>
          simp only [machineMicroStep, MicroOp.task, hOps, hDt, hRes, hW]⟩)
  exact ⟨mst4, evalMicroTrace_four hS1 hS2 hC hR, hP4⟩

private theorem stepTwoSrc_eq_decode_and_micro
    {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepTwoSrc info ws st = .ok st') :
    ∃ op, decodeTwoSrcOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepTwoSrc at hStep; unfold decodeTwoSrcOp; revert hStep
  refine step_dec_peOp_twoSrc fun op => ?_
  refine step_dec_find_unsup ?_
  refine step_dec_bind fun ⟨c, h, w⟩ hDims => ?_
  refine step_dec_bind fun th _ => ?_
  refine step_dec_bind fun bcast _ => ?_
  refine step_dec_bind fun ⟨c1, h1, w1⟩ hD1 => ?_
  refine step_dec_bind fun ⟨c2, h2, w2⟩ hD2 => ?_
  refine step_dec_bind fun src1 hSrc1 => ?_
  refine step_dec_bind fun src2 hSrc2 => ?_
  refine step_dec_bind fun dst hDst => ?_
  refine step_dec_bind fun ⟨⟩ _ => ?_
  refine step_dec_bind fun ⟨⟩ _ => ?_
  refine step_dec_bind fun src1Stage? hSS1 => ?_
  refine step_dec_bind fun src2Stage? hSS2 => ?_
  refine step_dec_bind fun dstStage? hDS => ?_
  refine step_dec_bind fun ⟨⟩ hL2 => ?_
  intro hStep
  have ⟨hc0, hh0, hw0⟩ := decodeDims_pos hDims
  have ⟨hc1, hh1, hw1⟩ := srcDims_cases hD1
  have ⟨hc2, hh2, hw2⟩ := srcDims_cases hD2
  have ⟨hsSrc1, hS1NoOut⟩ := decodeSrcMemPort_props hSrc1
  have ⟨hsSrc2, hS2NoOut⟩ := decodeSrcMemPort_props hSrc2
  have ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
  have ⟨hS1l2, _, hS1lt⟩ := decodeSrcStage_props hSS1
  have ⟨hS2l2, _, hS2lt⟩ := decodeSrcStage_props hSS2
  have ⟨hDSl2, _, hDSlt⟩ := decodeResStage_props hDS
  refine ⟨.twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? op, rfl,
    ⟨hc0, hh0, hw0, hc1, hh1, hw1, hc2, hh2, hw2, hsSrc1, hsSrc2, hsDst,
      hS1l2, hS2l2, hDSl2, hS1lt, hS2lt, hDSlt, hS1NoOut, hS2NoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg; subst hProg
  obtain ⟨buf1, hRd1, hStep⟩ := ex_bind_mf hStep
  obtain ⟨buf2, hRd2, hStep⟩ := ex_bind_mf hStep
  have ⟨hAll, hStep⟩ := ex_ite_err hStep
  obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
  rw [allCoords_and, Bool.not_eq_false', Bool.and_eq_true] at hAll
  have hAll1 : (!allCoords c h w (fun ch y x =>
      (buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none).isSome)) = false := by
    rw [hAll.1]; rfl
  have hAll2 : (!allCoords c h w (fun ch y x =>
      (buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).isSome)) = false := by
    rw [hAll.2]; rfl
  let buf2' := match src2.target with | .l2 => poisonRanges mst.prog.l2 src1Stage?.toList | _ => buf2
  have hRd2After : ({ mst.prog with l2 := poisonRanges mst.prog.l2 src1Stage?.toList }).readBuf src2.target = .ok buf2' := by
    cases ht2 : src2.target with
    | l2 => dsimp only [buf2']; rw [ht2]; rfl
    | inputSurf _ _ | outputSurf _ _ | scratch _ =>
      dsimp only [buf2']; rw [ht2] at hRd2 ⊢; exact hRd2
  have hBuf2Eq : ∀ ch < c, ∀ y < h, ∀ x < w,
      buf2'.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none =
      buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none := by
    intro ch hch y hy x hx
    cases ht2 : src2.target with
    | l2 =>
      dsimp only [buf2']; rw [ht2] at hRd2 ⊢; simp only [ProgState.readBuf, Except.ok.injEq] at hRd2; subst hRd2
      have hch2 := bcastIdx_lt hc0 hc2 hch
      have hy2 := bcastIdx_lt hh0 hh2 hy
      have hx2 := bcastIdx_lt hw0 hw2 hx
      have hev := mf_port_offset_even hsSrc2 (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x)
      have ⟨hlo, hhi⟩ := mf_port_offset_in_extent hsSrc2 hch2 hy2 hx2
      apply poisonRanges_getD_outside
      have hDisj := stage_disj_of_checkIntraTaskL2
        (l1 := (l2AccessOfRegion src1 c1 h1 w1 false).toList)
        (l2 := { range := { lo := src2.port.base, hi := src2.port.base + src2.port.extent c2 h2 w2 }, isWrite := false } ::
               ((src2Stage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
                (l2AccessOfRegion dst c h w true).toList ++
                (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList))
        (by simpa [twoSrcL2Accesses, l2AccessOfRegion, ht2, List.append_assoc] using hL2)
        (List.mem_cons_self ..)
      exact fun r hr => disj_to_elem_outside (hDisj r hr) hev hlo hhi
    | inputSurf _ _ | outputSurf _ _ | scratch _ => dsimp only [buf2']; rw [ht2]
  have hAll2' : (!allCoords c h w (fun ch y x =>
      (buf2'.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).isSome)) = false := by
    rw [allCoords_congr c h w (f2 := fun ch y x =>
      (buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none).isSome)
      (fun ch hch y hy x hx => by rw [hBuf2Eq ch hch y hy x hx])]
    exact hAll2
  let read1 (ch y x : Nat) : Option UInt16 :=
    if ch < c ∧ y < h ∧ x < w then
      buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none
    else none
  let read2 (ch y x : Nat) : Option UInt16 :=
    if ch < c ∧ y < h ∧ x < w then
      buf2'.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none
    else none
  let mst1 : MicroProgState := { mst with
    prog := { mst.prog with l2 := poisonRanges mst.prog.l2 src1Stage?.toList }
    src1Buf := fun k => if k == t then some read1 else mst.src1Buf k }
  let mst2 : MicroProgState := { mst1 with
    prog := { mst1.prog with l2 := poisonRanges mst1.prog.l2 src2Stage?.toList }
    src2Buf := fun k => if k == t then some read2 else mst1.src2Buf k }
  have hS1 : machineMicroStep ops (.s1 t) mst = .ok mst1 := by
    simp only [machineMicroStep, MicroOp.task, hOps, hRd1, allCoords_guarded_false hAll1, Bool.false_eq_true, ↓reduceIte, mst1, read1]
  have hS2 : machineMicroStep ops (.s2 t) mst1 = .ok mst2 := by
    simp only [machineMicroStep, MicroOp.task, hOps, mst1, hRd2After, allCoords_guarded_false hAll2', Bool.false_eq_true, ↓reduceIte, mst2, read2]
  have hPreDisj : dst.target = .l2 → ∀ r ∈ src1Stage?.toList ++ src2Stage?.toList,
      r.hi ≤ dst.port.base ∨ dst.port.base + dst.port.extent c h w ≤ r.lo := by
    intro hDt r hr
    rcases List.mem_append.mp hr with hr1 | hr2
    · exact stage_disj_of_checkIntraTaskL2
        (l1 := (l2AccessOfRegion src1 c1 h1 w1 false).toList)
        (l2 := (l2AccessOfRegion src2 c2 h2 w2 false).toList ++
               (src2Stage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
               ({ range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent c h w }, isWrite := true } ::
                (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList))
        (by simpa [twoSrcL2Accesses, l2AccessOfRegion, hDt, List.append_assoc] using hL2)
        (List.mem_append.mpr (Or.inr (List.mem_cons_self ..))) r hr1
    · exact stage_disj_of_checkIntraTaskL2
        (l1 := (l2AccessOfRegion src1 c1 h1 w1 false).toList ++
               (src1Stage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
               (l2AccessOfRegion src2 c2 h2 w2 false).toList)
        (l2 := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent c h w }, isWrite := true } ::
               (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
        (by simpa [twoSrcL2Accesses, l2AccessOfRegion, hDt, List.append_assoc] using hL2)
        (List.mem_cons_self ..) r hr2
  have hProg2 : mst2.prog = { mst.prog with l2 := poisonRanges mst.prog.l2 (src1Stage?.toList ++ src2Stage?.toList) } := by
    simp only [mst2, mst1, poisonRanges_append]
  obtain ⟨mst3, mst4, hC, hR, hP4⟩ := micro_finish_writeBuf (ops := ops) (t := t) hProg2
    hsDst hc0 hh0 hw0 hDSl2 hPreDisj
    (vMicro := fun ch y x => if ch < c ∧ y < h ∧ x < w then (read1 ch y x).bind fun a => (read2 ch y x).map fun b => peF16Binary op a b else none)
    (fun ch hch y hy x hx => by simp only [read1, read2, hch, hy, hx, and_self, ↓reduceIte, hBuf2Eq ch hch y hy x hx]) hWr
    (fun hDt => ⟨by simp only [machineMicroStep, MicroOp.task, hOps, mst2, mst1, BEq.refl, ↓reduceIte, hDt],
                 fun s => by simp only [machineMicroStep, MicroOp.task, hOps, hDt]⟩)
    (fun tgt hDt hNe => ⟨by cases tgt with
        | l2 => exact absurd rfl hNe
        | inputSurf _ _ | outputSurf _ _ | scratch _ =>
          simp only [machineMicroStep, MicroOp.task, hOps, mst2, mst1, BEq.refl, ↓reduceIte, hDt],
      fun s prog' hRes hW => by cases tgt with
        | l2 => exact absurd rfl hNe
        | inputSurf _ _ | outputSurf _ _ | scratch _ =>
          simp only [machineMicroStep, MicroOp.task, hOps, hDt, hRes, hW]⟩)
  exact ⟨mst4, evalMicroTrace_four hS1 hS2 hC hR, by rw [hP4, List.append_assoc]⟩

private theorem stepNeConv_eq_decode_and_micro
    {hwx : ByteArray} {info : HwxInfo} {totalTasks taskId : Nat}
    {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepNeConv hwx info totalTasks taskId ws st = .ok st') :
    ∃ op, decodeNeConvOp hwx info totalTasks taskId ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepNeConv at hStep; unfold decodeNeConvOp; revert hStep
  refine step_dec_find_unsup ?_
  refine step_dec_bind fun ⟨cin, hin, win, cout, hout, wout⟩ hDims => ?_
  refine step_dec_bind fun ⟨kh, kw, sy, sx, pt, pl, hx, vy⟩ hCfg => ?_
  have ⟨hHxPos, hVyPos⟩ := decodeNeConvCfg_hv_pos hCfg
  refine step_dec_bind fun th _ => ?_
  refine step_dec_src2Cfg ?_
  refine step_dec_bind fun neCom _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_ite_unsup fun _ => ?_
  refine step_dec_bind fun fU _ => ?_
  refine step_dec_bind fun neTile _ => ?_
  refine step_dec_bind fun ocgU _ => ?_
  refine step_dec_bind fun fatU _ => ?_
  refine step_dec_bind fun wuU _ => ?_
  refine step_dec_dwGroups fun isDw hDwEq => ?_
  refine step_dec_bind fun kern _ => ?_
  refine step_dec_bind fun src hSrc => ?_
  refine step_dec_bind fun dst hDst => ?_
  refine step_dec_bind fun ⟨⟩ _ => ?_
  refine step_dec_bind fun srcStage? hSS => ?_
  refine step_dec_bind fun dstStage? hDS => ?_
  refine step_dec_bind fun ⟨⟩ hL2 => ?_
  intro hStep
  have ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0⟩ := decodeNeConvDims_pos hDims
  have hOutH0 := Nat.mul_pos hhout0 hVyPos
  have hOutW0 := Nat.mul_pos hwout0 hHxPos
  have ⟨hsSrc, hSrcNoOut⟩ := decodeSrcMemPort_props hSrc
  have ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
  have ⟨hSSl2, hSSlt⟩ := decodeNeConvSrcStage_props hSS
  have ⟨hDSl2, hDSlt⟩ := decodeNeConvResStage_props hDS
  refine ⟨.neConv cin hin win cout (hout * vy) (wout * hx) kh kw sy sx pt pl isDw kern src dst srcStage? dstStage? hx vy, rfl,
    ⟨hcin0, hhin0, hwin0, hcout0, hOutH0, hOutW0, hDwEq, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt,
      hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg; subst hProg
  obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
  have ⟨hAll, hStep⟩ := ex_ite_err hStep
  have hCinWLe : (if isDw then 1 else cin) ≤ cin := by cases isDw; exact Nat.le_refl _; exact hcin0
  let readOpt (ch y x : Nat) : Option UInt16 :=
    if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none
  let vMicro (oc oy ox : Nat) : Option UInt16 :=
    if oc < cout ∧ oy < hout * vy ∧ ox < wout * hx then
      some (evalNeConvKernelPixel hin win (if isDw then 1 else cin) kh kw sy sx pt pl isDw kern
        (fun ch y x => (readOpt ch y x).getD 0x0000) oc oy ox hx vy)
    else none
  have hWrAndEq : ∃ (st1 : ProgState) (pixVal : Nat → Nat → Nat → UInt16),
      st' = { st1 with l2 := poisonRanges st1.l2 (srcStage?.toList ++ dstStage?.toList) } ∧
      mst.prog.writeBuf dst.target dst.port cout (hout * vy) (wout * hx) (fun oc oy ox => some (pixVal oc oy ox)) = .ok st1 ∧
      (∀ oc < cout, ∀ oy < hout * vy, ∀ ox < wout * hx, vMicro oc oy ox = some (pixVal oc oy ox)) := by
    cases hQuant : kern.quant? with
    | none =>
      simp only [hQuant] at hStep
      obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
      refine ⟨st1, _, rfl, hWr, fun oc hoc oy hoy ox hox => ?_⟩
      simp only [vMicro, hoc, hoy, hox, and_self, ↓reduceIte, evalNeConvKernelPixel, hQuant]
      exact congrArg some (congrArg (neConvPostOp kern.relu kern.lut? kern.neScale)
        (evalNeConvPixel_read_congr (cin := cin) (edgePad := kern.edgePad)
          (fun his => hDwEq his ▸ hoc) (fun his => by simp [his])
          (fun ch hch y hy x hx' => by simp only [readOpt, hch, hy, hx', and_self, ↓reduceIte])))
    | some q =>
      cases q with
      | pal _ _ _ =>
        simp only [hQuant] at hStep
        obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
        refine ⟨st1, _, rfl, hWr, fun oc hoc oy hoy ox hox => ?_⟩
        simp only [vMicro, hoc, hoy, hox, and_self, ↓reduceIte, evalNeConvKernelPixel, hQuant]
        exact congrArg some (congrArg (neConvPostOp kern.relu kern.lut? kern.neScale)
          (evalNeConvPixel_read_congr (cin := cin)
            (fun his => hDwEq his ▸ hoc) (fun his => by simp [his])
            (fun ch hch y hy x hx' => by simp only [readOpt, hch, hy, hx', and_self, ↓reduceIte])))
      | int wKind hasZP biasInKernel codes scales scalePexp zeroPoints biasShift =>
        simp only [hQuant] at hStep
        obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
        refine ⟨st1, _, rfl, hWr, fun oc hoc oy hoy ox hox => ?_⟩
        simp only [vMicro, hoc, hoy, hox, and_self, ↓reduceIte, evalNeConvKernelPixel, hQuant]
        exact congrArg some (congrArg (neConvPostOp kern.relu kern.lut? fp16OneBits.toUInt16)
          (evalNeConvQuantIntPixel_read_congr hCinWLe
            (fun ch hch y hy x hx' => by simp only [readOpt, hch, hy, hx', and_self, ↓reduceIte])))
  obtain ⟨st1, pixVal, rfl, hWr, hOutEq⟩ := hWrAndEq
  let mst1 : MicroProgState := { mst with
    prog := { mst.prog with l2 := poisonRanges mst.prog.l2 srcStage?.toList }
    src1Buf := fun k => if k == t then some readOpt else mst.src1Buf k }
  have hS1 : machineMicroStep ops (.s1 t) mst = .ok mst1 := by
    simp only [machineMicroStep, MicroOp.task, hOps, hRd, allCoords_guarded_false hAll, Bool.false_eq_true, ↓reduceIte, mst1, readOpt]
  have hS2 : machineMicroStep ops (.s2 t) mst1 = .ok mst1 := by
    simp only [machineMicroStep, MicroOp.task, hOps]
  have hPreDisj : dst.target = .l2 → ∀ r ∈ srcStage?.toList,
      r.hi ≤ dst.port.base ∨ dst.port.base + dst.port.extent cout (hout * vy) (wout * hx) ≤ r.lo := fun hDt =>
    stage_disj_of_checkIntraTaskL2
      (l1 := (l2AccessOfRegion src cin hin win false).toList)
      (l2 := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent cout (hout * vy) (wout * hx) }, isWrite := true } ::
             (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
      (by simpa [neConvL2Accesses, l2AccessOfRegion, hDt, List.append_assoc] using hL2)
      (List.mem_cons_self ..)
  obtain ⟨mst3, mst4, hC, hR, hP4⟩ := micro_finish_writeBuf (ops := ops) (t := t) (mst2 := mst1) rfl
    hsDst hcout0 hOutH0 hOutW0 hDSl2 hPreDisj hOutEq hWr
    (fun hDt => ⟨by simp only [machineMicroStep, MicroOp.task, hOps, mst1, BEq.refl, ↓reduceIte, hDt, vMicro],
                 fun s => by simp only [machineMicroStep, MicroOp.task, hOps, hDt]⟩)
    (fun tgt hDt hNe => ⟨by cases tgt with
        | l2 => exact absurd rfl hNe
        | inputSurf _ _ | outputSurf _ _ | scratch _ =>
          simp only [machineMicroStep, MicroOp.task, hOps, mst1, BEq.refl, ↓reduceIte, hDt, vMicro],
      fun s prog' hRes hW => by cases tgt with
        | l2 => exact absurd rfl hNe
        | inputSurf _ _ | outputSurf _ _ | scratch _ =>
          simp only [machineMicroStep, MicroOp.task, hOps, hDt, hRes, hW]⟩)
  exact ⟨mst4, evalMicroTrace_four hS1 hS2 hC hR, hP4⟩

private theorem stepPePool_eq_decode_and_micro
    {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepPePool info ws st = .ok st') :
    ∃ op, decodePePoolOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepPePool at hStep; unfold decodePePoolOp; revert hStep
  refine step_dec_find_unsup ?_
  refine step_dec_bind fun ⟨cin, hin, win, cout, hout, wout⟩ hDims => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_ite_unsup fun _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_ite_unsup fun _ => ?_
  refine step_dec_bind fun ⟨kh, kw, sy, sx, pt, pl⟩ _ => ?_
  refine step_dec_bind fun th _ => ?_
  refine step_dec_src2Cfg ?_
  refine step_dec_bind fun kind _ => ?_
  refine step_dec_bind fun src hSrc => ?_
  refine step_dec_bind fun dst hDst => ?_
  refine step_dec_bind fun ⟨⟩ _ => ?_
  refine step_dec_bind fun srcStage? hSS => ?_
  refine step_dec_bind fun dstStage? hDS => ?_
  refine step_dec_bind fun ⟨⟩ hL2 => ?_
  intro hStep
  have ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, hCoutEq⟩ := decodePePoolDims_pos hDims
  have ⟨hsSrc, hSrcNoOut⟩ := decodeSrcMemPort_props hSrc
  have ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
  have ⟨hSSl2, hSSlt⟩ := decodePoolSrcStage_props hSS
  have ⟨hDSl2, _, hDSlt⟩ := decodeResStage_props hDS
  refine ⟨.pePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage?, rfl,
    ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, hCoutEq, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt,
      hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg; subst hProg
  obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
  have ⟨hAll, hStep⟩ := ex_ite_err hStep
  obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
  let readOpt (ch y x : Nat) : Option UInt16 :=
    if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none
  let vMicro (ch oy ox : Nat) : Option UInt16 :=
    if ch < cout ∧ oy < hout ∧ ox < wout then
      some (evalPePoolPixel hin win kh kw sy sx pt pl kind (fun c y x => (readOpt c y x).getD 0x0000) ch oy ox)
    else none
  let mst1 : MicroProgState := { mst with
    prog := { mst.prog with l2 := poisonRanges mst.prog.l2 srcStage?.toList }
    src1Buf := fun k => if k == t then some readOpt else mst.src1Buf k }
  have hS1 : machineMicroStep ops (.s1 t) mst = .ok mst1 := by
    simp only [machineMicroStep, MicroOp.task, hOps, hRd, allCoords_guarded_false hAll, Bool.false_eq_true, ↓reduceIte, mst1, readOpt]
  have hS2 : machineMicroStep ops (.s2 t) mst1 = .ok mst1 := by
    simp only [machineMicroStep, MicroOp.task, hOps]
  have hPreDisj : dst.target = .l2 → ∀ r ∈ srcStage?.toList,
      r.hi ≤ dst.port.base ∨ dst.port.base + dst.port.extent cout hout wout ≤ r.lo := fun hDt =>
    stage_disj_of_checkIntraTaskL2
      (l1 := (l2AccessOfRegion src cin hin win false).toList)
      (l2 := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent cout hout wout }, isWrite := true } ::
             (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
      (by simpa [poolL2Accesses, l2AccessOfRegion, hDt, List.append_assoc] using hL2)
      (List.mem_cons_self ..)
  obtain ⟨mst3, mst4, hC, hR, hP4⟩ := micro_finish_writeBuf (ops := ops) (t := t) (mst2 := mst1) rfl
    hsDst hcout0 hhout0 hwout0 hDSl2 hPreDisj
    (vMicro := vMicro)
    (fun ch hch oy hoy ox hox => by
      simp only [vMicro, hch, hoy, hox, and_self, ↓reduceIte]
      exact congrArg some (evalPePoolPixel_read_congr (cin := cin) (hCoutEq ▸ hch)
        (fun c hc y hy x hx => by simp only [readOpt, hc, hy, hx, and_self, ↓reduceIte]))) hWr
    (fun hDt => ⟨by simp only [machineMicroStep, MicroOp.task, hOps, mst1, BEq.refl, ↓reduceIte, hDt, vMicro],
                 fun s => by simp only [machineMicroStep, MicroOp.task, hOps, hDt]⟩)
    (fun tgt hDt hNe => ⟨by cases tgt with
        | l2 => exact absurd rfl hNe
        | inputSurf _ _ | outputSurf _ _ | scratch _ =>
          simp only [machineMicroStep, MicroOp.task, hOps, mst1, BEq.refl, ↓reduceIte, hDt, vMicro],
      fun s prog' hRes hW => by cases tgt with
        | l2 => exact absurd rfl hNe
        | inputSurf _ _ | outputSurf _ _ | scratch _ =>
          simp only [machineMicroStep, MicroOp.task, hOps, hDt, hRes, hW]⟩)
  exact ⟨mst4, evalMicroTrace_four hS1 hS2 hC hR, hP4⟩

private theorem stepNePool_eq_decode_and_micro
    {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepNePool info ws st = .ok st') :
    ∃ op, decodeNePoolOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepNePool at hStep; unfold decodeNePoolOp; revert hStep
  refine step_dec_find_unsup ?_
  refine step_dec_bind fun ⟨cin, hin, win, cout, hout, wout⟩ hDims => ?_
  refine step_dec_bind fun ⟨kh, kw, sy, sx, pt, pl⟩ _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_ite_unsup fun _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_ite_unsup fun _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_ite_unsup fun _ => ?_
  refine step_dec_bind fun th _ => ?_
  refine step_dec_src2Cfg ?_
  refine step_dec_bind fun kind _ => ?_
  refine step_dec_bind fun src hSrc => ?_
  refine step_dec_bind fun dst hDst => ?_
  refine step_dec_bind fun ⟨⟩ _ => ?_
  refine step_dec_bind fun srcStage? hSS => ?_
  refine step_dec_bind fun dstStage? hDS => ?_
  refine step_dec_bind fun ⟨⟩ hL2 => ?_
  intro hStep
  have ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, hCoutEq⟩ := decodePePoolDims_pos hDims
  have ⟨hsSrc, hSrcNoOut⟩ := decodeSrcMemPort_props hSrc
  have ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
  have ⟨hSSl2, hSSlt⟩ := decodePoolSrcStage_props hSS
  have ⟨hDSl2, _, hDSlt⟩ := decodeResStage_props hDS
  refine ⟨.nePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage?, rfl,
    ⟨hcin0, hhin0, hwin0, hcout0, hhout0, hwout0, hCoutEq, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt,
      hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg; subst hProg
  obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
  have ⟨hAll, hStep⟩ := ex_ite_err hStep
  obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
  let readOpt (ch y x : Nat) : Option UInt16 :=
    if ch < cin ∧ y < hin ∧ x < win then srcBuf.getD (src.port.offset ch y x / 2) none else none
  let vMicro (ch oy ox : Nat) : Option UInt16 :=
    if ch < cout ∧ oy < hout ∧ ox < wout then
      some (evalNePoolPixel hin win kh kw sy sx pt pl kind (fun c y x => (readOpt c y x).getD 0x0000) ch oy ox)
    else none
  let mst1 : MicroProgState := { mst with
    prog := { mst.prog with l2 := poisonRanges mst.prog.l2 srcStage?.toList }
    src1Buf := fun k => if k == t then some readOpt else mst.src1Buf k }
  have hS1 : machineMicroStep ops (.s1 t) mst = .ok mst1 := by
    simp only [machineMicroStep, MicroOp.task, hOps, hRd, allCoords_guarded_false hAll, Bool.false_eq_true, ↓reduceIte, mst1, readOpt]
  have hS2 : machineMicroStep ops (.s2 t) mst1 = .ok mst1 := by
    simp only [machineMicroStep, MicroOp.task, hOps]
  have hPreDisj : dst.target = .l2 → ∀ r ∈ srcStage?.toList,
      r.hi ≤ dst.port.base ∨ dst.port.base + dst.port.extent cout hout wout ≤ r.lo := fun hDt =>
    stage_disj_of_checkIntraTaskL2
      (l1 := (l2AccessOfRegion src cin hin win false).toList)
      (l2 := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent cout hout wout }, isWrite := true } ::
             (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
      (by simpa [poolL2Accesses, l2AccessOfRegion, hDt, List.append_assoc] using hL2)
      (List.mem_cons_self ..)
  obtain ⟨mst3, mst4, hC, hR, hP4⟩ := micro_finish_writeBuf (ops := ops) (t := t) (mst2 := mst1) rfl
    hsDst hcout0 hhout0 hwout0 hDSl2 hPreDisj
    (vMicro := vMicro)
    (fun ch hch oy hoy ox hox => by
      simp only [vMicro, hch, hoy, hox, and_self, ↓reduceIte]
      exact congrArg some (evalNePoolPixel_read_congr (cin := cin) (hCoutEq ▸ hch)
        (fun c hc y hy x hx => by simp only [readOpt, hc, hy, hx, and_self, ↓reduceIte]))) hWr
    (fun hDt => ⟨by simp only [machineMicroStep, MicroOp.task, hOps, mst1, BEq.refl, ↓reduceIte, hDt, vMicro],
                 fun s => by simp only [machineMicroStep, MicroOp.task, hOps, hDt]⟩)
    (fun tgt hDt hNe => ⟨by cases tgt with
        | l2 => exact absurd rfl hNe
        | inputSurf _ _ | outputSurf _ _ | scratch _ =>
          simp only [machineMicroStep, MicroOp.task, hOps, mst1, BEq.refl, ↓reduceIte, hDt, vMicro],
      fun s prog' hRes hW => by cases tgt with
        | l2 => exact absurd rfl hNe
        | inputSurf _ _ | outputSurf _ _ | scratch _ =>
          simp only [machineMicroStep, MicroOp.task, hOps, hDt, hRes, hW]⟩)
  exact ⟨mst4, evalMicroTrace_four hS1 hS2 hC hR, hP4⟩

private theorem stepPeReduce_eq_decode_and_micro
    {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepPeReduce info ws st = .ok st') :
    ∃ op, decodePeReduceOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepPeReduce at hStep; unfold decodePeReduceOp; revert hStep
  refine step_dec_find_unsup ?_
  refine step_dec_bind fun ⟨sN, sC, sH, sD, w⟩ hDims => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_ite_unsup fun _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_ite_unsup fun _ => ?_
  refine step_dec_bind fun th _ => ?_
  refine step_dec_bind fun peK _ => ?_
  refine step_dec_src2Cfg ?_
  refine step_dec_bind fun kind _ => ?_
  refine step_dec_bind fun src hSrc => ?_
  refine step_dec_bind fun dst hDst => ?_
  refine step_dec_ite2_err ?_
  refine step_dec_bind fun srcStage? hSS => ?_
  refine step_dec_peRed_dstStage fun dstStage? hDSl2 hDSlt => ?_
  refine step_dec_bind fun ⟨⟩ hL2 => ?_
  intro hStep
  have ⟨hsN0, hsC0, hsH0, hsD0, hw0⟩ := decodePeReduceDims_pos hDims
  have ⟨hsSrc, hSrcNoOut⟩ := decodePeRedSrcPort_props hSrc
  have ⟨hsDst, hDstNoIn⟩ := decodePeRedDstPort_props hDst
  have ⟨hSSl2, hSSlt⟩ := decodePeRedSrcStage_props hSS
  refine ⟨.peReduce sN sC sH sD w kind src dst srcStage? dstStage?, rfl,
    ⟨hsN0, hsC0, hsH0, hsD0, hw0, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt, hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg; subst hProg
  obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
  have ⟨hAll, hStep⟩ := ex_ite_err hStep
  obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
  let readOpt (nc hd x : Nat) : Option UInt16 :=
    if nc < sN * sC ∧ hd < sH * sD ∧ x < w then
      srcBuf.getD (src.offset (nc / sC) (nc % sC) (hd / sD) (hd % sD) x / 2) none
    else none
  have hAllEq : (!allCoords (sN * sC) (sH * sD) w (fun nc hd x => (readOpt nc hd x).isSome)) = false := by
    have h5 : (!allCoords (sN * sC) (sH * sD) w (fun nc hd x => (srcBuf.getD (src.offset (nc / sC) (nc % sC) (hd / sD) (hd % sD) x / 2) none).isSome)) = false := by
      rw [← allCoords_5d_eq (f := fun n c h d x => (srcBuf.getD (src.offset n c h d x / 2) none).isSome)]; exact hAll
    exact allCoords_guarded_false h5
  let mst1 : MicroProgState := { mst with
    prog := { mst.prog with l2 := poisonRanges mst.prog.l2 srcStage?.toList }
    src1Buf := fun k => if k == t then some readOpt else mst.src1Buf k }
  have hS1 : machineMicroStep ops (.s1 t) mst = .ok mst1 := by
    simp only [machineMicroStep, MicroOp.task, hOps, hRd, hAllEq, Bool.false_eq_true, ↓reduceIte, mst1, readOpt]
  have hS2 : machineMicroStep ops (.s2 t) mst1 = .ok mst1 := by
    simp only [machineMicroStep, MicroOp.task, hOps]
  let vMicro (n c : Nat) : Option UInt16 :=
    if n < sN ∧ c < sC then
      some (evalPeReduceCell sH sD w kind fun h d x => (readOpt (n * sC + c) (h * sD + d) x).getD 0x0000)
    else none
  have hOutValEq : ∀ n < sN, ∀ c < sC,
      vMicro n c = some (evalPeReduceCell sH sD w kind fun h d x =>
        (srcBuf.getD (src.offset n c h d x / 2) none).getD 0x0000) := by
    intro n hn c hc
    simp only [vMicro, hn, hc, and_self, ↓reduceIte]
    refine congrArg some (evalPeReduceCell_read_congr fun h hh d hd x hx => ?_)
    have hncLt := mul_add_lt_mul hn hc
    have hhdLt := mul_add_lt_mul hh hd
    simp only [readOpt, hncLt, hhdLt, hx, and_self, ↓reduceIte,
      mul_add_div hc, mul_add_mod hc, mul_add_div hd, mul_add_mod hd]
  cases hDt : dst.target with
  | l2 =>
    have hDSnone := hDSl2 hDt
    unfold ProgState.writePeRedBuf at hWr; rw [hDt] at hWr
    simp only [Except.ok.injEq] at hWr; subst hWr
    let mst2 : MicroProgState := { mst1 with
      prog := { mst1.prog with l2 := writePeRedDstRegion mst1.prog.l2 dst sN sC (dst.extent sN sC) vMicro } }
    have hC : machineMicroStep ops (.c t) mst1 = .ok mst2 := by
      simp only [machineMicroStep, MicroOp.task, hOps, mst1, mst2, BEq.refl, ↓reduceIte, hDt, vMicro]
    have hR : machineMicroStep ops (.r t) mst2 = .ok mst2 := by
      simp only [machineMicroStep, MicroOp.task, hOps, hDt]
    refine ⟨mst2, evalMicroTrace_four hS1 hS2 hC hR, ?_⟩
    dsimp only [mst2, mst1]; simp only [hDSnone, Option.toList_none, List.append_nil]
    rw [writePeRedDstRegion_val_congr _ _ _ _ _ hsN0 hsC0 hOutValEq,
        ← writePeRedDstRegion_poisonRanges_comm srcStage?.toList mst.prog.l2 hsDst hsN0 hsC0]
    exact stage_disj_of_checkIntraTaskL2
      (l1 := match src.target with
        | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD w }, isWrite := false }]
        | _ => [])
      (l2 := { range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true } ::
             (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
      (by rw [← hL2]; apply congrArg checkIntraTaskL2; simp only [hDt, List.append_assoc]; rfl)
      (List.mem_cons_self ..)
  | inputSurf a sp | outputSurf a sp | scratch sp =>
    have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
    have hValWr : mst.prog.writePeRedBuf dst sN sC vMicro = .ok st1 := by
      rw [writePeRedBuf_val_congr mst.prog dst sN sC hsN0 hsC0 hOutValEq, hWr]
    have hW2 := writePeRedBuf_with_l2 mst.prog
      (poisonRanges (poisonRanges mst.prog.l2 srcStage?.toList) dstStage?.toList) hNeL2 sN sC vMicro
    rw [hValWr] at hW2; simp only [Except.map] at hW2
    let mst2 : MicroProgState := { mst1 with
      prog := { mst1.prog with l2 := poisonRanges mst1.prog.l2 dstStage?.toList }
      resBuf := fun k => if k == t then some (fun n c _ => vMicro n c) else mst1.resBuf k }
    have hC : machineMicroStep ops (.c t) mst1 = .ok mst2 := by
      simp only [machineMicroStep, MicroOp.task, hOps, mst1, mst2, BEq.refl, ↓reduceIte, hDt, vMicro]
    have hR : machineMicroStep ops (.r t) mst2 = .ok { mst2 with
        prog := { st1 with l2 := poisonRanges (poisonRanges mst.prog.l2 srcStage?.toList) dstStage?.toList } } := by
      simp only [machineMicroStep, MicroOp.task, hOps, hDt, mst2, mst1, BEq.refl, ↓reduceIte, hW2]
    refine ⟨_, evalMicroTrace_four hS1 hS2 hC hR, ?_⟩
    dsimp only; rw [← poisonRanges_append, ← writePeRedBuf_nonL2_l2 hNeL2 hWr]

private theorem stepNeChannelReduce_eq_decode_and_micro
    {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepNeChannelReduce info ws st = .ok st') :
    ∃ op, decodeNeChannelReduceOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepNeChannelReduce at hStep; unfold decodeNeChannelReduceOp; revert hStep
  refine step_dec_find_unsup ?_
  refine step_dec_bind fun ⟨cin, h, w⟩ hDims => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_ite_unsup fun _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_ite_err fun _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_ite_unsup fun _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_bind fun _ _ => ?_
  refine step_dec_ite_unsup fun _ => ?_
  refine step_dec_bind fun th _ => ?_
  refine step_dec_src2Cfg ?_
  refine step_dec_bind fun kind _ => ?_
  refine step_dec_bind fun src hSrc => ?_
  refine step_dec_bind fun dst hDst => ?_
  refine step_dec_bind fun ⟨⟩ _ => ?_
  refine step_dec_bind fun srcStage? hSS => ?_
  refine step_dec_bind fun dstStage? hDS => ?_
  refine step_dec_bind fun ⟨⟩ hL2 => ?_
  intro hStep
  have ⟨hcin0, hh0, hw0⟩ := decodeNeChannelReduceDims_pos hDims
  have ⟨hsSrc, hSrcNoOut⟩ := decodeSrcMemPort_props hSrc
  have ⟨hsDst, hDstNoIn⟩ := decodeResMemPort_props hDst
  have ⟨hSSl2, _, hSSlt⟩ := decodeSrcStage_props hSS
  have ⟨hDSl2, _, hDSlt⟩ := decodeResStage_props hDS
  refine ⟨.neChannelReduce cin h w kind src dst srcStage? dstStage?, rfl,
    ⟨hcin0, hh0, hw0, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt, hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg; subst hProg
  obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
  have ⟨hAll, hStep⟩ := ex_ite_err hStep
  obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
  let readOpt (ch y x : Nat) : Option UInt16 :=
    if ch < cin ∧ y < h ∧ x < w then srcBuf.getD (src.port.offset ch y x / 2) none else none
  let vMicro (ch oy ox : Nat) : Option UInt16 :=
    if ch < 1 ∧ oy < h ∧ ox < w then
      some (evalNeChannelReducePixel cin kind (fun c y x => (readOpt c y x).getD 0x0000) oy ox)
    else none
  let mst1 : MicroProgState := { mst with
    prog := { mst.prog with l2 := poisonRanges mst.prog.l2 srcStage?.toList }
    src1Buf := fun k => if k == t then some readOpt else mst.src1Buf k }
  have hS1 : machineMicroStep ops (.s1 t) mst = .ok mst1 := by
    simp only [machineMicroStep, MicroOp.task, hOps, hRd, allCoords_guarded_false hAll, Bool.false_eq_true, ↓reduceIte, mst1, readOpt]
  have hS2 : machineMicroStep ops (.s2 t) mst1 = .ok mst1 := by
    simp only [machineMicroStep, MicroOp.task, hOps]
  have hPreDisj : dst.target = .l2 → ∀ r ∈ srcStage?.toList,
      r.hi ≤ dst.port.base ∨ dst.port.base + dst.port.extent 1 h w ≤ r.lo := fun hDt =>
    stage_disj_of_checkIntraTaskL2
      (l1 := (l2AccessOfRegion src cin h w false).toList)
      (l2 := { range := { lo := dst.port.base, hi := dst.port.base + dst.port.extent 1 h w }, isWrite := true } ::
             (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
      (by simpa [poolL2Accesses, l2AccessOfRegion, hDt, List.append_assoc] using hL2)
      (List.mem_cons_self ..)
  obtain ⟨mst3, mst4, hC, hR, hP4⟩ := micro_finish_writeBuf (ops := ops) (t := t) (mst2 := mst1) rfl
    hsDst Nat.zero_lt_one hh0 hw0 hDSl2 hPreDisj
    (vMicro := vMicro)
    (fun ch hch oy hoy ox hox => by
      simp only [vMicro, hch, hoy, hox, and_self, ↓reduceIte]
      exact congrArg some (evalNeChannelReducePixel_read_congr
        (fun c hc => by simp only [readOpt, hc, hoy, hox, and_self, ↓reduceIte]))) hWr
    (fun hDt => ⟨by simp only [machineMicroStep, MicroOp.task, hOps, mst1, BEq.refl, ↓reduceIte, hDt, vMicro],
                 fun s => by simp only [machineMicroStep, MicroOp.task, hOps, hDt]⟩)
    (fun tgt hDt hNe => ⟨by cases tgt with
        | l2 => exact absurd rfl hNe
        | inputSurf _ _ | outputSurf _ _ | scratch _ =>
          simp only [machineMicroStep, MicroOp.task, hOps, mst1, BEq.refl, ↓reduceIte, hDt, vMicro],
      fun s prog' hRes hW => by cases tgt with
        | l2 => exact absurd rfl hNe
        | inputSurf _ _ | outputSurf _ _ | scratch _ =>
          simp only [machineMicroStep, MicroOp.task, hOps, hDt, hRes, hW]⟩)
  exact ⟨mst4, evalMicroTrace_four hS1 hS2 hC hR, hP4⟩

private theorem stepNeView_eq_decode_and_micro
    {info : HwxInfo} {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepNeView info ws st = .ok st') :
    ∃ op, decodeNeViewOp info ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepNeView at hStep; unfold decodeNeViewOp; revert hStep
  refine step_dec_find_unsup ?_
  refine step_dec_bind fun ⟨batchN, c, h, w⟩ hDims => ?_
  refine step_dec_bind fun th _ => ?_
  refine step_dec_bind fun ctrl _ => ?_
  refine step_dec_src2Cfg ?_
  refine step_dec_bind fun src hSrc => ?_
  refine step_dec_bind fun dst hDst => ?_
  refine step_dec_bind fun ⟨⟩ _ => ?_
  refine step_dec_bind fun srcStage? hSS => ?_
  refine step_dec_bind fun dstStage? hDS => ?_
  refine step_dec_bind fun ⟨⟩ hL2 => ?_
  intro hStep
  have ⟨hb0, hc0, hh0, hw0⟩ := decodeNeViewDims_pos hDims
  have ⟨hsSrc, hSrcNoOut⟩ := decodeNeViewSrcPort_props hSrc
  have ⟨hsDst, hDstNoIn⟩ := decodeNeViewDstPort_props hDst
  have ⟨hSSl2, hSSlt⟩ := decodeNeViewSrcStage_props hSS
  have ⟨hDSl2, hDSlt⟩ := decodeNeViewDstStage_props hDS
  refine ⟨.neView batchN c h w ctrl.transposeCW src dst srcStage? dstStage?, rfl,
    ⟨hb0, hc0, hh0, hw0, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt, hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg; subst hProg
  obtain ⟨srcBuf, hRd, hStep⟩ := ex_bind_mf hStep
  have ⟨hAll, hStep⟩ := ex_ite_err hStep
  obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
  let readOpt (nc y x : Nat) : Option UInt16 :=
    if nc < batchN * c ∧ y < h ∧ x < w then
      srcBuf.getD (src.offset (nc / c) (nc % c) y x / 2) none
    else none
  have hAllEq : (!allCoords (batchN * c) h w (fun nc y x => (readOpt nc y x).isSome)) = false := by
    have h4 : (!allCoords (batchN * c) h w (fun nc y x => (srcBuf.getD (src.offset (nc / c) (nc % c) y x / 2) none).isSome)) = false := by
      rw [← allCoords_4d_eq batchN c h w (f := fun ni ch y x => (srcBuf.getD (src.offset ni ch y x / 2) none).isSome)]; exact hAll
    exact allCoords_guarded_false h4
  let mst1 : MicroProgState := { mst with
    prog := { mst.prog with l2 := poisonRanges mst.prog.l2 srcStage?.toList }
    src1Buf := fun k => if k == t then some readOpt else mst.src1Buf k }
  have hS1 : machineMicroStep ops (.s1 t) mst = .ok mst1 := by
    simp only [machineMicroStep, MicroOp.task, hOps, hRd, hAllEq, Bool.false_eq_true, ↓reduceIte, mst1, readOpt]
  have hS2 : machineMicroStep ops (.s2 t) mst1 = .ok mst1 := by
    simp only [machineMicroStep, MicroOp.task, hOps]
  let outC := (if ctrl.transposeCW then (w, c) else (c, w)).1
  let outW := (if ctrl.transposeCW then (w, c) else (c, w)).2
  let vMicro (ni oc y ox : Nat) : Option UInt16 :=
    if ni < batchN ∧ oc < outC ∧ y < h ∧ ox < outW then
      let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
      (readOpt (ni * c + ic) y ix).map neNorm
    else none
  have hValRead : ∀ ni < batchN, ∀ oc < outC, ∀ y < h, ∀ ox < outW,
      vMicro ni oc y ox =
        (let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
         (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm) := by
    intro ni hni oc hoc y hy ox hox
    simp only [vMicro, hni, hoc, hy, hox, and_self, ↓reduceIte]
    cases htcw : ctrl.transposeCW <;> simp only [outC, outW, htcw, Bool.false_eq_true, ↓reduceIte] at hoc hox ⊢
    · simp only [readOpt, mul_add_lt_mul hni hoc, hy, hox, and_self, ↓reduceIte, mul_add_div hoc, mul_add_mod hoc]
    · simp only [readOpt, mul_add_lt_mul hni hox, hy, hoc, and_self, ↓reduceIte, mul_add_div hox, mul_add_mod hox]
  cases hDt : dst.target with
  | l2 =>
    have hDSnone := hDSl2 hDt
    simp only [ProgState.writeNeViewBuf, hDt, Except.ok.injEq] at hWr; subst hWr
    let mst2 : MicroProgState := { mst1 with
      prog := { mst1.prog with l2 := writeNeViewDstRegion mst1.prog.l2 dst batchN outC h outW (dst.extent batchN outC h outW) vMicro } }
    have hC : machineMicroStep ops (.c t) mst1 = .ok mst2 := by
      simp only [machineMicroStep, MicroOp.task, hOps, mst1, mst2, BEq.refl, ↓reduceIte, hDt, outC, outW, vMicro]
    have hR : machineMicroStep ops (.r t) mst2 = .ok mst2 := by
      simp only [machineMicroStep, MicroOp.task, hOps, hDt]
    refine ⟨mst2, evalMicroTrace_four hS1 hS2 hC hR, ?_⟩
    dsimp only [mst2, mst1]; simp only [hDSnone, Option.toList_none, List.append_nil]
    have hCong := writeNeViewDstRegion_val_congr (poisonRanges mst.prog.l2 srcStage?.toList) dst batchN outC h outW (dst.extent batchN outC h outW) hValRead
    have hComm := writeNeViewDstRegion_poisonRanges_comm srcStage?.toList mst.prog.l2 hsDst
      (val := fun ni oc y ox => let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox); (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm)
      (stage_disj_of_checkIntraTaskL2
        (l1 := match src.target with
          | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent batchN c h w }, isWrite := false }]
          | _ => [])
        (l2 := { range := { lo := dst.base, hi := dst.base + dst.extent batchN outC h outW }, isWrite := true } ::
               (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
        (by rw [← hL2]; apply congrArg checkIntraTaskL2; simp only [neViewL2Accesses, outC, outW, hDt, List.append_assoc]; rfl)
        (List.mem_cons_self ..))
    dsimp only [outC, outW] at hCong hComm
    exact congrArg (fun l => { mst.prog with l2 := l }) (hCong.trans hComm.symm)
  | inputSurf a sp | outputSurf a sp | scratch sp =>
    have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
    let vOut3 (ni oc y ox : Nat) : Option UInt16 := vMicro ((ni * outC + oc) / outC) ((ni * outC + oc) % outC) y ox
    have hVal3 : ∀ ni < batchN, ∀ oc < outC, ∀ y < h, ∀ ox < outW,
        vOut3 ni oc y ox =
          (let (ic, ix) := if ctrl.transposeCW then (ox, oc) else (oc, ox)
           (srcBuf.getD (src.offset ni ic y ix / 2) none).map neNorm) := by
      intro ni hni oc hoc y hy ox hox
      simp only [vOut3, mul_add_div hoc, mul_add_mod hoc]
      exact hValRead ni hni oc hoc y hy ox hox
    have hValWr : mst.prog.writeNeViewBuf dst batchN outC h outW vOut3 = .ok st1 := by
      rw [writeNeViewBuf_val_congr mst.prog dst batchN outC h outW hVal3]; exact hWr
    have hW2 := writeNeViewBuf_with_l2 mst.prog
      (poisonRanges (poisonRanges mst.prog.l2 srcStage?.toList) dstStage?.toList) hNeL2 batchN outC h outW vOut3
    rw [hValWr] at hW2; simp only [Except.map] at hW2
    let mst2 : MicroProgState := { mst1 with
      prog := { mst1.prog with l2 := poisonRanges mst1.prog.l2 dstStage?.toList }
      resBuf := fun k => if k == t then some (fun noc y ox => vMicro (noc / outC) (noc % outC) y ox) else mst1.resBuf k }
    have hC : machineMicroStep ops (.c t) mst1 = .ok mst2 := by
      simp only [machineMicroStep, MicroOp.task, hOps, mst1, mst2, BEq.refl, ↓reduceIte, hDt, outC, outW, vMicro]
    have hR : machineMicroStep ops (.r t) mst2 = .ok { mst2 with
        prog := { st1 with l2 := poisonRanges (poisonRanges mst.prog.l2 srcStage?.toList) dstStage?.toList } } := by
      simp only [outC, outW, vOut3] at hW2
      simp only [machineMicroStep, MicroOp.task, hOps, hDt, mst2, mst1, BEq.refl, ↓reduceIte, outC, hW2]
    refine ⟨_, evalMicroTrace_four hS1 hS2 hC hR, ?_⟩
    dsimp only; rw [← poisonRanges_append, ← writeNeViewBuf_nonL2_l2 hNeL2 hWr]

private theorem stepNeMatmul_eq_decode_and_micro
    {info : HwxInfo} {totalTasks taskId : Nat}
    {ws : Array DecodedWrite} {st st' : ProgState}
    (hStep : stepNeMatmul info totalTasks taskId ws st = .ok st') :
    ∃ op, decodeNeMatmulOp info totalTasks taskId ws = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepNeMatmul at hStep; unfold decodeNeMatmulOp; revert hStep
  refine step_dec_find_unsup ?_
  refine step_dec_find_reloc ?_
  refine step_dec_bind fun ⟨b, m, k, n⟩ hDims => ?_
  refine step_dec_bind fun ctrl _ => ?_
  refine step_dec_src2Cfg ?_
  refine step_dec_bind fun kern hKern => ?_
  refine step_dec_bind fun src hSrc => ?_
  refine step_dec_bind fun dst hDst => ?_
  refine step_dec_bind fun ⟨⟩ _ => ?_
  refine step_dec_bind fun srcStage? hSS => ?_
  refine step_dec_bind fun dstStage? hDS => ?_
  refine step_dec_bind fun ⟨⟩ hL2 => ?_
  intro hStep
  have ⟨hb0, hm0, hk0, hn0⟩ := decodeNeMatmulDims_pos hDims
  have ⟨hsKern, hKernNoOut⟩ := decodeNeMatmulKernPort_props hKern
  have ⟨hsSrc, hSrcNoOut⟩ := decodeNeMatmulSrcPort_props hSrc
  have ⟨hsDst, hDstNoIn⟩ := decodeNeMatmulDstPort_props hDst
  have ⟨hSSl2, hSSlt⟩ := decodeNeMatmulSrcStage_props hSS
  have ⟨hDSl2, hDSlt⟩ := decodeNeMatmulDstStage_props hDS
  refine ⟨.neMatmul b m k n ctrl.scaleBits kern src dst srcStage? dstStage?, rfl,
    ⟨hb0, hm0, hk0, hn0, hsKern, hsSrc, hsDst, hSSl2, hDSl2, hSSlt, hDSlt,
      hKernNoOut, hSrcNoOut, hDstNoIn, hL2⟩, ?_⟩
  intro ops t mst hOps hProg; subst hProg
  obtain ⟨kernBuf, hRdK, hStep⟩ := ex_bind_mf hStep
  have ⟨hAllA, hStep⟩ := ex_ite_err hStep
  obtain ⟨srcBuf, hRdS, hStep⟩ := ex_bind_mf hStep
  have ⟨hAllB, hStep⟩ := ex_ite_err hStep
  obtain ⟨st1, hWr, hPure⟩ := ex_bind_mf hStep; cases hPure
  let readA (bi mi ki : Nat) : Option UInt16 :=
    if bi < b ∧ mi < m ∧ ki < k then kernBuf.getD (kern.offset bi mi ki / 2) none else none
  let readB (bi ki ni : Nat) : Option UInt16 :=
    if bi < b ∧ ki < k ∧ ni < n then srcBuf.getD (src.offset bi ki ni / 2) none else none
  let mst1 : MicroProgState := { mst with
    prog := { mst.prog with l2 := poisonRanges mst.prog.l2 srcStage?.toList }
    src1Buf := fun idx => if idx == t then some readB else mst.src1Buf idx
    src2Buf := fun idx => if idx == t then some readA else mst.src2Buf idx }
  have hS1 : machineMicroStep ops (.s1 t) mst = .ok mst1 := by
    simp only [machineMicroStep, MicroOp.task, hOps, hRdK, allCoords_guarded_false hAllA, hRdS,
      allCoords_guarded_false hAllB, Bool.false_eq_true, ↓reduceIte, mst1, readA, readB]
  have hS2 : machineMicroStep ops (.s2 t) mst1 = .ok mst1 := by
    simp only [machineMicroStep, MicroOp.task, hOps]
  let vMicro (bi mi ni : Nat) : Option UInt16 :=
    if bi < b ∧ mi < m ∧ ni < n then
      some (evalNeMatmulCell k ctrl.scaleBits
        (fun ki => (readA bi mi ki).getD 0x0000) (fun ki => (readB bi ki ni).getD 0x0000))
    else none
  have hOutValEq : ∀ bi < b, ∀ mi < m, ∀ ni < n,
      vMicro bi mi ni =
        some (evalNeMatmulCell k ctrl.scaleBits
          (fun ki => (kernBuf.getD (kern.offset bi mi ki / 2) none).getD 0x0000)
          (fun ki => (srcBuf.getD (src.offset bi ki ni / 2) none).getD 0x0000)) := by
    intro bi hbi mi hmi ni hni
    simp only [vMicro, hbi, hmi, hni, and_self, ↓reduceIte]
    exact congrArg some (evalNeMatmulCell_read_congr
      (fun ki hki => by simp only [readA, hbi, hmi, hki, and_self, ↓reduceIte])
      (fun ki hki => by simp only [readB, hbi, hki, hni, and_self, ↓reduceIte]))
  cases hDt : dst.target with
  | l2 =>
    have hDSnone := hDSl2 hDt
    simp only [ProgState.writeNeMatmulBuf, hDt, Except.ok.injEq] at hWr; subst hWr
    let mst2 : MicroProgState := { mst1 with
      prog := { mst1.prog with l2 := writeNeMatmulDstRegion mst1.prog.l2 dst b m n (dst.extent b m n) vMicro } }
    have hC : machineMicroStep ops (.c t) mst1 = .ok mst2 := by
      simp only [machineMicroStep, MicroOp.task, hOps, mst1, mst2, BEq.refl, ↓reduceIte, hDt, vMicro]
    have hR : machineMicroStep ops (.r t) mst2 = .ok mst2 := by
      simp only [machineMicroStep, MicroOp.task, hOps, hDt]
    refine ⟨mst2, evalMicroTrace_four hS1 hS2 hC hR, ?_⟩
    dsimp only [mst2, mst1]; simp only [hDSnone, Option.toList_none, List.append_nil]
    rw [writeNeMatmulDstRegion_val_congr _ _ _ _ _ _ hOutValEq,
        ← writeNeMatmulDstRegion_poisonRanges_comm srcStage?.toList mst.prog.l2 hsDst]
    exact stage_disj_of_checkIntraTaskL2
      (l1 := match src.target with
        | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent b k n }, isWrite := false }]
        | _ => [])
      (l2 := { range := { lo := dst.base, hi := dst.base + dst.extent b m n }, isWrite := true } ::
             (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList)
      (by rw [← hL2]; apply congrArg checkIntraTaskL2; simp only [neMatmulL2Accesses, hDt, List.append_assoc]; rfl)
      (List.mem_cons_self ..)
  | inputSurf a sp | outputSurf a sp | scratch sp =>
    have hNeL2 : dst.target ≠ .l2 := by rw [hDt]; intro hc; cases hc
    have hValWr : mst.prog.writeNeMatmulBuf dst b m n vMicro = .ok st1 := by
      rw [writeNeMatmulBuf_val_congr mst.prog dst b m n hOutValEq, hWr]
    have hW2 := writeNeMatmulBuf_with_l2 mst.prog
      (poisonRanges (poisonRanges mst.prog.l2 srcStage?.toList) dstStage?.toList) hNeL2 b m n vMicro
    rw [hValWr] at hW2; simp only [Except.map] at hW2
    let mst2 : MicroProgState := { mst1 with
      prog := { mst1.prog with l2 := poisonRanges mst1.prog.l2 dstStage?.toList }
      resBuf := fun idx => if idx == t then some vMicro else mst1.resBuf idx }
    have hC : machineMicroStep ops (.c t) mst1 = .ok mst2 := by
      simp only [machineMicroStep, MicroOp.task, hOps, mst1, mst2, BEq.refl, ↓reduceIte, hDt, vMicro]
    have hR : machineMicroStep ops (.r t) mst2 = .ok { mst2 with
        prog := { st1 with l2 := poisonRanges (poisonRanges mst.prog.l2 srcStage?.toList) dstStage?.toList } } := by
      simp only [machineMicroStep, MicroOp.task, hOps, hDt, mst2, mst1, BEq.refl, ↓reduceIte, hW2]
    refine ⟨_, evalMicroTrace_four hS1 hS2 hC hR, ?_⟩
    dsimp only; rw [← poisonRanges_append, ← writeNeMatmulBuf_nonL2_l2 hNeL2 hWr]

private theorem stepTask_eq_decode_and_micro
    {hwx : ByteArray} {info : HwxInfo} {totalTasks taskId : Nat}
    {task : DecodedTask} {st st' : ProgState}
    (hStep : stepTask hwx info totalTasks taskId task st = .ok st') :
    ∃ op, decodeTaskOp hwx info totalTasks taskId task = .ok op ∧ DecodedTaskOpWf op ∧
      ∀ (ops : Array DecodedTaskOp) (t : Nat) (mst : MicroProgState),
        ops[t]? = some op → mst.prog = st →
        ∃ mst', evalMicroTrace (machineMicroStep ops) [.s1 t, .s2 t, .c t, .r t] mst = .ok mst' ∧
          mst'.prog = st' := by
  unfold stepTask at hStep; unfold decodeTaskOp; revert hStep
  refine step_dec_ite_err fun _ => ?_
  cases hCl : classifyTask task with
  | neConv => intro hStep; exact stepNeConv_eq_decode_and_micro hStep
  | neView => intro hStep; exact stepNeView_eq_decode_and_micro hStep
  | neMatmul => intro hStep; exact stepNeMatmul_eq_decode_and_micro hStep
  | pePool => intro hStep; exact stepPePool_eq_decode_and_micro hStep
  | peReduce => intro hStep; exact stepPeReduce_eq_decode_and_micro hStep
  | nePool => intro hStep; exact stepNePool_eq_decode_and_micro hStep
  | neChannelReduce => intro hStep; exact stepNeChannelReduce_eq_decode_and_micro hStep
  | unknown => intro hStep; cases hStep
  | neAct =>
    refine step_dec_bind fun _ _ => ?_
    refine step_dec_bind fun _ _ => ?_
    refine step_dec_ite_unsup fun _ => ?_
    refine step_dec_bind fun _ _ => ?_
    refine step_dec_bind fun _ _ => ?_
    refine step_dec_bind fun _ _ => ?_
    refine step_dec_ite_unsup fun _ => ?_
    refine step_dec_bind fun _ _ => ?_
    refine step_dec_bind fun _ _ => ?_
    refine step_dec_ite_unsup fun _ => ?_
    refine step_dec_bind fun _ _ => ?_
    refine step_dec_bind fun noShift _ => ?_
    refine step_dec_bind fun relu _ => ?_
    refine step_dec_bind fun lut _ => ?_
    refine step_dec_ite_unsup fun _ => ?_
    refine step_dec_bind fun _ _ => ?_
    refine step_dec_bind fun neScaleVal _ => ?_
    intro hStep
    split at hStep
    · rename_i h6; rw [ite_eq_left h6]; revert hStep
      refine step_dec_ite_unsup fun _ => ?_
      refine step_dec_ite_unsup fun _ => ?_
      exact stepOneSrc_eq_decode_and_micro
    · rename_i h6; rw [ite_eq_right h6]
      split at hStep
      · rename_i h7; rw [ite_eq_left h7]; revert hStep
        refine step_dec_ite_unsup fun _ => ?_
        refine step_dec_ite_unsup fun _ => ?_
        exact stepOneSrc_eq_decode_and_micro
      · rename_i h7; rw [ite_eq_right h7]
        split at hStep
        · rename_i h8; rw [ite_eq_left h8]; revert hStep
          refine step_dec_ite_unsup fun _ => ?_
          refine step_dec_bind fun tbl _ => ?_
          intro hStep
          split at hStep
          · rename_i hNs1; rw [ite_eq_left hNs1]
            exact stepOneSrc_eq_decode_and_micro hStep
          · rename_i hNs1; rw [ite_eq_right hNs1]; revert hStep
            refine step_dec_bind fun _ _ => ?_
            refine step_dec_bind fun _ _ => ?_
            refine step_dec_ite_unsup fun _ => ?_
            refine step_dec_bind fun _ _ => ?_
            refine step_dec_bind fun _ _ => ?_
            refine step_dec_ite_unsup fun _ => ?_
            exact stepOneSrc_eq_decode_and_micro
        · cases hStep
  | peOp =>
    refine step_dec_bind fun _ _ => ?_
    refine step_dec_bind fun mode _ => ?_
    intro hStep
    split at hStep
    · rename_i h2; rw [ite_eq_left h2]; exact stepTwoSrc_eq_decode_and_micro hStep
    · rename_i h2; rw [ite_eq_right h2]
      split at hStep
      · cases hStep
      · rename_i h1; rw [ite_eq_right h1]
        cases hpo : task.writes.find? (·.byteAddr == regPeOp) with
        | none =>
          simp only [hpo] at hStep ⊢; revert hStep
          refine step_dec_bind fun _ _ => ?_
          refine step_dec_bind fun _ _ => ?_
          refine step_dec_bind fun _ _ => ?_
          refine step_dec_ite_err fun _ => ?_
          exact stepOneSrc_eq_decode_and_micro
        | some w =>
          simp only [hpo] at hStep ⊢
          split at hStep
          · rename_i ha; rw [ite_eq_left ha]; exact stepOneSrc_eq_decode_and_micro hStep
          · rename_i ha; rw [ite_eq_right ha]
            split at hStep
            · rename_i hsq; rw [ite_eq_left hsq]; exact stepOneSrc_eq_decode_and_micro hStep
            · cases hStep

-- ============================================================================
-- 2. Program-Level Sequential Refinement
-- ============================================================================

private theorem evalMicroTrace_append_mf {σ : Type} (sem : MicroOp → σ → Except String σ)
    (tr1 tr2 : List MicroOp) (s : σ) :
    evalMicroTrace sem (tr1 ++ tr2) s = (evalMicroTrace sem tr1 s >>= evalMicroTrace sem tr2) := by
  induction tr1 generalizing s with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.cons_append, evalMicroTrace]
    cases sem m s with
    | error _ => rfl
    | ok s' => exact ih s'

private theorem add_succ_eq_succ_add (a b : Nat) : a + (b + 1) = (a + 1) + b :=
  (Nat.add_assoc a b 1).symm.trans ((Nat.add_right_comm a b 1).trans rfl)

private theorem runTasksFrom_to_decode_and_micro
    (hwx : ByteArray) (info : HwxInfo) (totalTasks : Nat) :
    ∀ (taskId : Nat) (ts : List DecodedTask) (st stFinal : ProgState),
      runTasksFrom hwx info totalTasks taskId ts st = .ok stFinal →
      ∃ (opList : List DecodedTaskOp) (hLen : opList.length = ts.length),
        decodeProgramOpsFrom hwx info totalTasks taskId ts = .ok opList ∧
        (∀ k (hk : k < ts.length),
          decodeTaskOp hwx info totalTasks (taskId + k) ts[k] = .ok (opList[k]'(hLen ▸ hk)) ∧
          DecodedTaskOpWf (opList[k]'(hLen ▸ hk))) ∧
        (∀ (ops : Array DecodedTaskOp) (mst : MicroProgState),
          (∀ k (hk : k < ts.length), ops[taskId + k]? = some (opList[k]'(hLen ▸ hk))) →
          mst.prog = st →
          ∃ mst',
            evalMicroTrace (machineMicroStep ops)
              ((List.range ts.length).flatMap fun k => [.s1 (taskId + k), .s2 (taskId + k), .c (taskId + k), .r (taskId + k)])
              mst = .ok mst' ∧
            mst'.prog = stFinal) := by
  intro taskId ts
  induction ts generalizing taskId with
  | nil =>
    intro st stFinal hRun
    simp only [runTasksFrom, Except.ok.injEq] at hRun; subst hRun
    exact ⟨[], rfl, rfl, (fun _ hk => by cases hk), (fun _ mst _ hProg => ⟨mst, rfl, hProg⟩)⟩
  | cons t rest ih =>
    intro st stFinal hRun
    unfold runTasksFrom at hRun
    obtain ⟨st1, hStep, hRest⟩ := ex_bind_mf hRun
    obtain ⟨op, hDecOp, hWf, hMicro1⟩ := stepTask_eq_decode_and_micro hStep
    obtain ⟨opRest, hLenRest, hDecRest, hEachRest, hMicroRest⟩ := ih (taskId + 1) st1 stFinal hRest
    refine ⟨op :: opRest, congrArg Nat.succ hLenRest, ?_, ?_, ?_⟩
    · unfold decodeProgramOpsFrom; rw [hDecOp]; dsimp only [bind, Except.bind]; rw [hDecRest]; rfl
    · intro k hk
      cases k with
      | zero => exact ⟨hDecOp, hWf⟩
      | succ k' =>
        rw [add_succ_eq_succ_add]
        exact hEachRest k' (Nat.lt_of_succ_lt_succ hk)
    · intro ops mst hOps hProg
      have hOps0 : ops[taskId]? = some op := by simpa using hOps 0 (Nat.zero_lt_succ _)
      obtain ⟨mst1, hM1, hProg1⟩ := hMicro1 ops taskId mst hOps0 hProg
      have hOpsRest : ∀ k (hk : k < rest.length), ops[(taskId + 1) + k]? = some (opRest[k]'(hLenRest ▸ hk)) :=
        fun k hk => by rw [← add_succ_eq_succ_add]; exact hOps (k + 1) (Nat.succ_lt_succ hk)
      obtain ⟨mstFinal, hMRest, hProgFinal⟩ := hMicroRest ops mst1 hOpsRest hProg1
      have hRangeSplit : (List.range (rest.length + 1)).flatMap
          (fun k => ([.s1 (taskId + k), .s2 (taskId + k), .c (taskId + k), .r (taskId + k)] : List MicroOp)) =
          [.s1 taskId, .s2 taskId, .c taskId, .r taskId] ++
          (List.range rest.length).flatMap
            (fun k => ([.s1 ((taskId + 1) + k), .s2 ((taskId + 1) + k), .c ((taskId + 1) + k), .r ((taskId + 1) + k)] : List MicroOp)) := by
        rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
        simp only [Nat.add_zero]
        exact congrArg (_ ++ ·) (congrArg (fun f => (List.range rest.length).flatMap f)
          (funext fun k => by rw [add_succ_eq_succ_add]))
      simp only [List.length_cons, hRangeSplit, evalMicroTrace_append_mf, hM1, bind, Except.bind]
      exact ⟨mstFinal, hMRest, hProgFinal⟩

private theorem seqTrace_eq_flatMap_range (n : Nat) :
    seqTrace n = (List.range n).flatMap (fun k => [.s1 (0 + k), .s2 (0 + k), .c (0 + k), .r (0 + k)]) := by
  unfold seqTrace
  induction n with
  | zero => rfl
  | succ k ih => rw [seqTraceAux, ih, List.range_succ, List.flatMap_append]; simp

/-- Sequential refinement: if `Machine.runProgram` succeeds with `outSurfs`, then
    `decodeProgramOps` succeeds with well-formed ops and `runProgramConcurrent` along
    `seqTrace tasks.size` returns `.ok outSurfs`. -/
theorem evalMicroTrace_seqTrace_eq_runProgram
    {hwx : ByteArray} {info : HwxInfo} {inputs outSurfs : Array (Machine.Surface UInt16)}
    (hRun : Machine.runProgram hwx info inputs = .ok outSurfs) :
    ∃ (text : ByteArray) (tasks : Array DecodedTask) (ops : Array DecodedTaskOp) (hSz : ops.size = tasks.size),
      readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text ∧
      decodeTaskStream info.target text = .ok tasks ∧
      decodeProgramOps hwx info tasks = .ok ops ∧
      (∀ i (hi : i < tasks.size),
        decodeTaskOp hwx info tasks.size i tasks[i] = .ok (ops[i]'(hSz ▸ hi)) ∧
        DecodedTaskOpWf (ops[i]'(hSz ▸ hi))) ∧
      runProgramConcurrent hwx info inputs (seqTrace tasks.size) = .ok outSurfs := by
  unfold Machine.runProgram at hRun
  obtain ⟨text, hText, hRun⟩ := ex_bind_mf hRun
  obtain ⟨tasks, hTasks, hRun⟩ := ex_bind_mf hRun
  have ⟨h1, hRun⟩ := ex_ite_prop_err hRun
  have ⟨h2, hRun⟩ := ex_ite_err hRun
  have ⟨h3, hRun⟩ := ex_ite_err hRun
  have ⟨h4, hRun⟩ := ex_ite_err hRun
  have ⟨h5, hRun⟩ := ex_ite_err hRun
  obtain ⟨stFinal, hTasksRun, hPure⟩ := ex_bind_mf hRun; cases hPure
  obtain ⟨opList, hLen, hDecFrom, hEach, hMicro⟩ :=
    runTasksFrom_to_decode_and_micro hwx info tasks.size 0 tasks.toList _ stFinal hTasksRun
  have hDecOps : decodeProgramOps hwx info tasks = .ok opList.toArray := by
    unfold decodeProgramOps; rw [hDecFrom]; rfl
  have hSz : opList.toArray.size = tasks.size := by simpa using hLen
  have hOpsAt : ∀ k (hk : k < tasks.toList.length),
      opList.toArray[0 + k]? = some (opList[k]'(hLen ▸ hk)) := fun k hk => by
    have hk' : k < opList.length := hLen ▸ hk
    simp [Nat.zero_add, hk']
  obtain ⟨mstFinal, hTraceOk, hProgEq⟩ := hMicro opList.toArray (initMicroProgState _) hOpsAt rfl
  refine ⟨text, tasks, opList.toArray, hSz, hText, hTasks, hDecOps, ?_, ?_⟩
  · intro i hi
    have h := hEach i (by simpa using hi)
    simpa [Nat.zero_add] using h
  · unfold runProgramConcurrent
    rw [hText]; dsimp only [bind, Except.bind]
    rw [hTasks]; dsimp only [bind, Except.bind]
    simp only [h1, h2, h3, h4, h5, Bool.false_eq_true, ↓reduceIte]
    rw [hDecOps]; dsimp only [bind, Except.bind]
    rw [seqTrace_eq_flatMap_range]
    have hLenEq : tasks.size = tasks.toList.length := rfl
    rw [hLenEq, hTraceOk]; dsimp only [bind, Except.bind, pure, Except.pure]
    rw [hProgEq]

end Vane.Proofs
