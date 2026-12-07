module

public import Vane.Proofs.BackendDag.Core
public import Vane.Proofs.BackendDag.Conv
public import Vane.Proofs.BackendDag.Pool
public import Vane.Proofs.BackendDag.Reduce
public import Vane.Proofs.BackendDag.View
public import Vane.Proofs.BackendDag.Matmul
public import Vane.Spec.FrozenBackendDag
public import Vane.Backend.ValidateNeAct
import all Vane.Backend.SyncAndEmit
import all Vane.Backend.ValidateDag
import Vane.Proofs.BackendNeAct
import Vane.Proofs.ProofHelpers

public section

/-!
# Verified Translation Validation soundness for C2 multi-task PE + NE Act + NE View + NE MatMul DAG compilation

Proves `Vane.Proofs.backend_dag_sound : Vane.Spec.S_c2_dag` (and `Vane.Proofs.s_c2_dag_unfolded`)
by composing:
1. `Vane.Proofs.BackendDag.Core`: `MemPort` geometry, `writeRegion` read-after-write / frame lemmas,
   and single-op validators for unary, binary, NE conv, PE/NE pool, PE/NE reduce, and `neView` copy.
2. `Vane.Proofs.BackendDag.View`: `validateDagReshape_sound`, `validateDagTranspose_sound`,
   `validateDagMatmulTr_sound`.
3. `Vane.Proofs.BackendDag.Matmul`: `validateDagNeMatmulRaw_sound`, `validateDagNeMatmulSingle_sound`,
   `validateMatmulSlices_sound`, and multi-slice `.neMatmul` + `.matmulJoin` soundness.
4. Single-step invariant preservation `validateDagStep_sound`, structural/well-founded induction
   `validateDagStepsWithCont_sound` → `validateDagSteps_sound` → `validateDagHwx_sound` /
   `validateMultiDagHwx_sound` → `backend_dag_sound`.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Lut
open Vane.Pe
open Vane.Pool
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Shared Monadic, Geometry, and `LiveStateMatch` Helpers
-- ============================================================================

theorem bind_guard_ok {α : Type} {c : Bool} {msg : String}
    {k : Unit → Except String α} {r : α}
    (h : (guardOk c msg >>= k) = .ok r) : c = true ∧ k () = .ok r := by
  obtain ⟨_, hc, hr⟩ := except_bind_ok_dag h; exact ⟨guardOk_ok_dag hc, hr⟩

theorem bind_guard_beq {α β : Type} [BEq α] [LawfulBEq α] {a b : α} {msg : String}
    {k : Unit → Except String β} {r : β}
    (h : (guardOk (a == b) msg >>= k) = .ok r) : a = b ∧ k () = .ok r := by
  obtain ⟨hc, hr⟩ := bind_guard_ok h; exact ⟨beq_iff_eq.mp hc, hr⟩

theorem bind_guard_decide {α : Type} {p : Prop} [Decidable p] {msg : String}
    {k : Unit → Except String α} {r : α}
    (h : (guardOk (decide p) msg >>= k) = .ok r) : p ∧ k () = .ok r := by
  obtain ⟨hc, hr⟩ := bind_guard_ok h; exact ⟨of_decide_eq_true hc, hr⟩

theorem bind_guard_kind {α : Type} {task : DecodedTask} {kind : TaskKind} {msg : String}
    {k : Unit → Except String α} {r : α}
    (h : (guardOk (classifyTask task == kind) msg >>= k) = .ok r) :
    classifyTask task = kind ∧ k () = .ok r := by
  obtain ⟨hc, hr⟩ := bind_guard_ok h; exact ⟨taskKind_eq_of_beq hc, hr⟩

private theorem bind_guard_layout {α : Type} {l1 l2 : MemLayout} {msg : String}
    {k : Unit → Except String α} {r : α}
    (h : (guardOk (l1 == l2) msg >>= k) = .ok r) : l1 = l2 ∧ k () = .ok r := by
  obtain ⟨hc, hr⟩ := bind_guard_ok h; exact ⟨memLayout_eq_of_beq hc, hr⟩

theorem bind_requireSome_ok {α β : Type} {o : Option α} {msg : String}
    {k : α → Except String β} {r : β}
    (h : (requireSome o msg >>= k) = .ok r) : ∃ x, o = some x ∧ k x = .ok r := by
  obtain ⟨x, hx, hr⟩ := except_bind_ok_dag h; exact ⟨x, requireSome_ok_dag hx, hr⟩

theorem except_ite_bind2_ok {ε α β γ : Type} {c : Bool}
    {m1 : Except ε α} {m2 : Except ε β} {k : Except ε γ} {r : γ}
    (h : (if c = true then (m1 >>= fun _ => m2 >>= fun _ => k) else k) = .ok r) :
    k = .ok r := by
  cases c with
  | false => exact h
  | true => obtain ⟨_, _, h⟩ := except_bind_ok h; obtain ⟨_, _, h⟩ := except_bind_ok h; exact h

theorem domExt_cons {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (outId : ValueId) (outDims : TensorDims) (outT : Tensor UInt16 outDims) (k : ValueId) :
    (lookupDagVal ((outId, ⟨outDims, outT⟩) :: vEnv) k).isSome =
    (lookupShape ((outId, outDims) :: sEnv) k).isSome := by
  unfold lookupDagVal lookupShape; by_cases hk : outId == k <;> simp [hk, hDom k]

private theorem surfPlane_dvd_64 (d : TensorDims) : surfPlane d % 64 = 0 := by
  unfold surfPlane; rw [Nat.mul_mod, show surfRow d % 64 = 0 from alignUp64_dvd _]; simp

theorem surfOffset_even (d : TensorDims) (ch r col : Nat) :
    surfOffset d ch r col % 2 = 0 := by
  have hr2 : surfRow d % 2 = 0 := by have := alignUp64_dvd (2 * d.w); unfold surfRow; omega
  have hp2 : surfPlane d % 2 = 0 := by have := surfPlane_dvd_64 d; omega
  unfold surfOffset
  have h1 : (ch * surfPlane d) % 2 = 0 := mul_mod_zero_of_right hp2
  have h2 : (r * surfRow d) % 2 = 0 := mul_mod_zero_of_right hr2
  omega

private theorem regionValid_base_dvd_64 {reg : MemRegion} {d : TensorDims}
    (hV : RegionValid reg d) (hLay : reg.port.layout = .chw) :
    reg.port.base % 64 = 0 := by
  have h := hV.2.2.2; unfold memPortStridesOk at h; rw [hLay] at h; exact h.1

private theorem regionValid_canonChw {tgt : MemTarget} {base : Nat} {d : TensorDims}
    (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) (hBase64 : base % 64 = 0) :
    RegionValid ⟨tgt, ⟨.chw, base, surfPlane d, surfRow d⟩⟩ d :=
  ⟨hPos.1, hPos.2.1, hPos.2.2,
    ⟨hBase64, alignUp64_dvd _, surfPlane_dvd_64 d, alignUp64_ge _, Nat.le_refl _⟩⟩

private theorem memPort_chw_offset_cShift (base cOff ch r col : Nat) (d : TensorDims) :
    (MemPort.mk .chw base (surfPlane d) (surfRow d)).offset (cOff + ch) r col =
    (MemPort.mk .chw (base + cOff * surfPlane d) (surfPlane d) (surfRow d)).offset ch r col := by
  simp only [MemPort.offset, Nat.add_mul]; omega

private theorem memPort_chw_offset_cSub (base cOff ch r col : Nat) (d : TensorDims) (hge : cOff ≤ ch) :
    (MemPort.mk .chw base (surfPlane d) (surfRow d)).offset ch r col =
    (MemPort.mk .chw (base + cOff * surfPlane d) (surfPlane d) (surfRow d)).offset (ch - cOff) r col := by
  rw [← memPort_chw_offset_cShift, show cOff + (ch - cOff) = ch by omega]

private theorem mem_zip_right_of_len_eq {α β : Type} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) {y : β} (hy : y ∈ ys) :
    ∃ x, (x, y) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have hiZ : i < (xs.zip ys).length := by rw [List.length_zip]; omega
  exact ⟨xs[i]'(by omega), by rw [← List.getElem_zip (h := hiZ)]; exact List.getElem_mem hiZ⟩

private theorem liveStateMatch_frame
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc allLoc : LiveLocMap}
    {st st' : ProgState} {dst : MemRegion} {dstDims : TensorDims}
    {stages : List L2Range} {taskId : Nat}
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hOuts' : ∃ y, st'.outputs = #[(out0, y)])
    (hSub : ∀ e ∈ loc, e ∈ allLoc)
    (hDisj : checkDisjointAll dst dstDims taskId allLoc = .ok ())
    (hStage : checkStageDisjointAll stages taskId allLoc = .ok ())
    (hFrame : ∀ (reg : MemRegion) (d : TensorDims) (t : Tensor UInt16 d),
      RegionValid reg d → RegionMatches st reg d t →
      regionDisjointFromWrite dst dstDims reg d = true →
      (reg.target = .l2 → ∀ r ∈ stages,
        r.disjoint { lo := reg.port.base, hi := reg.port.base + reg.port.extent d.c d.h d.w } = true) →
      RegionMatches st' reg d t) :
    LiveStateMatch out0 vEnv loc st' :=
  ⟨hOuts', fun vk rk dk nk hmk =>
    let ⟨hrv, tk, htk, hrm, hrn⟩ := hInv.2 vk rk dk nk hmk
    let hIn := hSub _ hmk
    ⟨hrv, tk, htk, hFrame rk dk tk hrv hrm (checkDisjointAll_elim hDisj vk rk dk nk hIn)
      (checkStageDisjointAll_elim hStage vk rk dk nk hIn), hrn⟩⟩

private theorem liveStateMatch_cons_fresh
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {outId : ValueId} {reg : MemRegion} {outDims : TensorDims} {outT : Tensor UInt16 outDims}
    {isNormed : Bool}
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hFresh : lookupDagVal vEnv outId = none)
    (hRegV : RegionValid reg outDims)
    (hRegM : RegionMatches st reg outDims outT)
    (hRegN : isNormed = true → TensorNormed outDims outT) :
    LiveStateMatch out0 ((outId, ⟨outDims, outT⟩) :: vEnv)
      ((outId, reg, outDims, isNormed) :: loc) st := by
  refine ⟨hInv.1, fun v r d n hm => ?_⟩
  rcases List.mem_cons.mp hm with heq | hm'
  · cases heq; exact ⟨hRegV, outT, by simp [lookupDagVal], hRegM, hRegN⟩
  · have ⟨hrv, tv, htvLu, hrm, hrn⟩ := hInv.2 v r d n hm'
    have hNe : outId ≠ v := fun hEq => by subst hEq; rw [hFresh] at htvLu; cases htvLu
    exact ⟨hrv, tv, by unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNe, htvLu], hrm, hrn⟩

private theorem liveStateMatch_filter
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    (p : ValueId × MemRegion × TensorDims × Bool → Bool)
    (hInv : LiveStateMatch out0 vEnv loc st) :
    LiveStateMatch out0 vEnv (loc.filter p) st :=
  ⟨hInv.1, fun v r d n hm => hInv.2 v r d n (List.mem_filter.mp hm).1⟩

private theorem evalConcatPixel_cons_lt {h w ch : Nat} {d : TensorDims} {t : Tensor UInt16 d}
    {ts : List ((d : TensorDims) × Tensor UInt16 d)} {r : Fin h} {col : Fin w}
    (hlt : ch < d.c) (hh : d.h = h) (hw : d.w = w) :
    evalConcatPixel h w (⟨d, t⟩ :: ts) ch r col =
    t ⟨ch, hlt⟩ ⟨r.val, hh.symm ▸ r.isLt⟩ ⟨col.val, hw.symm ▸ col.isLt⟩ := by
  unfold evalConcatPixel
  have hc : ch < d.c ∧ h = d.h ∧ w = d.w := ⟨hlt, hh.symm, hw.symm⟩
  simp [hc]

private theorem evalConcatPixel_cons_ge {h w ch : Nat} {d : TensorDims} {t : Tensor UInt16 d}
    {ts : List ((d : TensorDims) × Tensor UInt16 d)} {r : Fin h} {col : Fin w}
    (hge : ¬(ch < d.c)) :
    evalConcatPixel h w (⟨d, t⟩ :: ts) ch r col = evalConcatPixel h w ts (ch - d.c) r col := by
  have hc : ¬(ch < d.c ∧ d.h = h ∧ d.w = w) := fun h => hge h.1
  conv => lhs; unfold evalConcatPixel
  rw [dite_eq_right_of_eq_false (eq_false hc)]

private theorem chw_earlier_chan_preserved
    {st st1 : ProgState} {dst : MemRegion} {d outDims : TensorDims}
    {dstTgt : MemTarget} {dstBase cOff ch' : Nat} {stages : List L2Range}
    {buf0 buf1 : Surface UInt16} {val : Fin outDims.h → Fin outDims.w → UInt16}
    (hNotL2 : dstTgt ≠ .l2)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hDstV : RegionValid dst d)
    (hDstEq : memRegionEquiv d dst {
      target := dstTgt
      port := { layout := .chw, base := dstBase + cOff * surfPlane outDims,
                chanStride := surfPlane outDims, rowStride := surfRow outDims }
    } = true)
    (hRead0 : st.readBuf dstTgt = .ok buf0)
    (hRead1 : st1.readBuf dstTgt = .ok buf1)
    (hFrame : ∀ (reg : MemRegion) (dr : TensorDims) (t : Tensor UInt16 dr),
      RegionValid reg dr → RegionMatches st reg dr t →
      regionDisjointFromWrite dst d reg dr = true →
      (reg.target = .l2 → ∀ r ∈ stages,
        r.disjoint { lo := reg.port.base, hi := reg.port.base + reg.port.extent dr.c dr.h dr.w } = true) →
      RegionMatches st1 reg dr t)
    (hChLt : ch' < cOff)
    (hPrev : ∀ (r : Fin outDims.h) (col : Fin outDims.w),
      buf0.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r.val col.val / 2) none =
        some (val r col)) :
    ∀ (r : Fin outDims.h) (col : Fin outDims.w),
      buf1.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r.val col.val / 2) none =
        some (val r col) := by
  intro r col
  have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
  have hp64 : surfPlane outDims % 64 = 0 := surfPlane_dvd_64 outDims
  have hDstBaseEq : dst.port.base = dstBase + cOff * surfPlane outDims := (memRegionEquiv_elim hDstEq).2.2.1
  have hBase64 : dstBase % 64 = 0 := by
    have h1 : dst.port.base % 64 = 0 := regionValid_base_dvd_64 hDstV (memRegionEquiv_elim hDstEq).2.1
    have h2 : (cOff * surfPlane outDims) % 64 = 0 := by rw [Nat.mul_mod, hp64]; simp
    omega
  let sliceReg : MemRegion := {
    target := dstTgt
    port := { layout := .chw, base := dstBase + ch' * surfPlane outDims,
              chanStride := surfPlane outDims, rowStride := surfRow outDims }
  }
  have hSliceBase64 : (dstBase + ch' * surfPlane outDims) % 64 = 0 := by
    have h2 : (ch' * surfPlane outDims) % 64 = 0 := by rw [Nat.mul_mod, hp64]; simp
    omega
  let sliceD : TensorDims := { c := 1, h := outDims.h, w := outDims.w }
  have hSliceV : RegionValid sliceReg sliceD :=
    ⟨Nat.zero_lt_one, hOutPos.2.1, hOutPos.2.2, ⟨hSliceBase64, hr64, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩
  let sliceT : Tensor UInt16 sliceD := fun _ r' col' => val r' col'
  have hSliceM : RegionMatches st sliceReg sliceD sliceT := by
    refine ⟨buf0, hRead0, fun ch0 r' col' => ?_⟩
    have h0 : ch0.val = 0 := Nat.lt_one_iff.mp ch0.isLt
    simpa only [sliceReg, MemPort.offset, h0, Nat.zero_mul, Nat.add_zero] using hPrev r' col'
  have hSliceDisj : regionDisjointFromWrite dst d sliceReg sliceD = true := by
    unfold regionDisjointFromWrite
    have hExtLe : sliceReg.port.extent 1 outDims.h outDims.w ≤ surfPlane outDims := by
      unfold MemPort.extent
      simp only [sliceReg, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      have hrowGe : 2 * outDims.w ≤ surfRow outDims := alignUp64_ge _
      have hhh := pred_mul_add (s := surfRow outDims) hOutPos.2.1
      exact alignUp64_le_of_le_dvd (by unfold surfPlane; omega) hp64
    have hHiLe : sliceReg.port.base + sliceReg.port.extent 1 outDims.h outDims.w ≤ dst.port.base := by
      rw [hDstBaseEq]
      have hstep : (ch' + 1) * surfPlane outDims ≤ cOff * surfPlane outDims := Nat.mul_le_mul_right _ hChLt
      rw [Nat.add_mul, Nat.one_mul] at hstep
      have hBaseEq : sliceReg.port.base = dstBase + ch' * surfPlane outDims := rfl
      rw [hBaseEq]; omega
    split
    · rfl
    · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hHiLe
  obtain ⟨buf1', hRead1', hElem1'⟩ := hFrame sliceReg sliceD sliceT hSliceV hSliceM hSliceDisj
    (fun hL2 => absurd hL2 hNotL2)
  have hEqBuf : buf1' = buf1 := Except.ok.inj (hRead1'.symm.trans hRead1)
  subst hEqBuf
  simpa only [sliceReg, MemPort.offset, Nat.zero_mul, Nat.add_zero] using hElem1' ⟨0, Nat.zero_lt_one⟩ r col

-- ============================================================================
-- 2. Shared Single-Op Task Soundness & `validateDagStep_sound`
-- ============================================================================

/-- Shared soundness for `.peAbs` and `.peSquare` tasks (used by both unstripped and H-stripped validators). -/
theorem validateDagPeOpTask_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {dims : TensorDims} {totalTasks taskId : Nat}
    {task : DecodedTask} {srcReg dst : MemRegion}
    {stages : List L2Range} {st : ProgState} {t : Tensor UInt16 dims}
    {opVal : UInt32} {uop : UnaryOp} {m1 m3 : String} {m2 : UInt32 → String} {m4 : DecodedWrite → String}
    (hOp : (opVal = peOpAbsValue ∧ uop = .abs) ∨ (opVal = peOpSquareValue ∧ uop = .square))
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hBody :
      (do
        guardOk (classifyTask task == TaskKind.peOp) m1
        let peComW ← Machine.reg task.writes regPeCommon "peCommon"
        let mode ← decodeFieldChecked peCommonLayout peComW "mode"
        guardOk (mode == peCommonOneSrcValue) (m2 mode)
        let wOp ← requireSome (task.writes.find? (fun w : DecodedWrite => w.byteAddr == regPeOp)) m3
        guardOk (wOp.value == opVal) (m4 wOp)
        validateDagOneSrc info out0 task.writes Machine.knownRegs false dims srcReg taskId) = .ok (dst, stages)) :
    ∃ st',
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst dims ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dims (fun ch r col => peF16Unary uop (t ch r col)) ∧
      OutputsPreservedOutside out0 dst dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dims liveReg liveD = true →
        (liveReg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  obtain ⟨hCls, hBody⟩ := bind_guard_kind hBody
  obtain ⟨_, _, hPeComReg, hModeDec, hBody⟩ := except_bind_2 hBody
  obtain ⟨hModeEq, hBody⟩ := bind_guard_beq hBody
  obtain ⟨_, hOpFind, hBody⟩ := bind_requireSome_ok hBody
  obtain ⟨hOpVal, hOne⟩ := bind_guard_beq hBody
  obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
    validateDagOneSrc_sound hPos hOuts hSrcM hOne (peF16Unary uop)
  refine ⟨st', ?_, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
  unfold Machine.stepTask
  rcases hOp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq, hOpFind, hOpVal,
      Bool.not_true, Bool.false_eq_true, bne_self_eq_false, beq_self_eq_true,
      show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
      ↓reduceIte, bind, Except.bind]; exact hStep
  · simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq, hOpFind, hOpVal,
      Bool.not_true, Bool.false_eq_true, bne_self_eq_false, beq_self_eq_true,
      show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
      show (peOpSquareValue == peOpAbsValue) = false from rfl,
      ↓reduceIte, bind, Except.bind]; exact hStep

/-- Shared soundness for `.peChain` tasks (used by both unstripped and H-stripped validators). -/
theorem validateDagPeChainTask_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {dims : TensorDims} {totalTasks taskId : Nat}
    {inScale bias scale : Option UInt16}
    {task : DecodedTask} {srcReg dst : MemRegion}
    {stages : List L2Range} {st : ProgState} {t : Tensor UInt16 dims}
    {m1 m4 : String} {m2 : UInt32 → String} {m3 : DecodedWrite → String}
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hBody :
      (do
        guardOk (classifyTask task == TaskKind.peOp) m1
        let peComW ← Machine.reg task.writes regPeCommon "peCommon"
        let mode ← decodeFieldChecked peCommonLayout peComW "mode"
        guardOk (mode == peCommonOneSrcValue) (m2 mode)
        requireNone (task.writes.find? (fun w : DecodedWrite => w.byteAddr == regPeOp)) m3
        guardOk (inScale.isSome || bias.isSome || scale.isSome) m4
        checkChainReg task.writes regPeInScale inScale "peInScale"
        checkChainReg task.writes regPeBias bias "peBias"
        checkChainReg task.writes regPeScale scale "peScale"
        validateDagOneSrc info out0 task.writes Machine.chainRegs false dims srcReg taskId) = .ok (dst, stages)) :
    ∃ st',
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst dims ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dims (fun ch r col => evalDagUnaryOp (.peChain inScale bias scale) (t ch r col)) ∧
      OutputsPreservedOutside out0 dst dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dims liveReg liveD = true →
        (liveReg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  obtain ⟨hCls, hBody⟩ := bind_guard_kind hBody
  obtain ⟨_, _, hPeComReg, hModeDec, hBody⟩ := except_bind_2 hBody
  obtain ⟨hModeEq, hBody⟩ := bind_guard_beq hBody
  obtain ⟨_, hNoOp, hBody⟩ := except_bind_ok_dag hBody; have hNoOp := requireNone_ok_dag hNoOp
  obtain ⟨hAnyC, hBody⟩ := bind_guard_ok hBody
  obtain ⟨_, _, _, hInS, hBias, hScale, hOne⟩ := except_bind_3 hBody
  have hNotAllNone :
      ((inScale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone &&
       (bias.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone &&
       (scale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)).isNone) = false := by
    cases inScale <;> cases bias <;> cases scale <;> simp at hAnyC ⊢
  obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
    validateDagOneSrc_sound hPos hOuts hSrcM hOne
      (peF16Chain
        (inScale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
        (bias.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h))
        (scale.map fun h => PeScalar.const (α := F16Exact) (f16ToF32Bits h)))
  refine ⟨st', ?_, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
  unfold Machine.stepTask
  simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq, hNoOp,
    checkChainReg_sound_dag hInS, checkChainReg_sound_dag hBias, checkChainReg_sound_dag hScale,
    hNotAllNone, Bool.not_true, Bool.false_eq_true, bne_self_eq_false,
    show (peCommonOneSrcValue == peCommonTwoSrcValue) = false from rfl,
    ↓reduceIte, bind, Except.bind]; exact hStep

/-- Shared soundness for `.neAct` tasks (copy via `.neView` or `.neAct`, `relu`, LUT, and LUT+shift),
    used by both unstripped (`BackendDag`) and H-stripped (`BackendStripDag`) validators. -/
theorem validateDagNeActTask_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {dims : TensorDims} {totalTasks taskId : Nat} {actOp : NeActOpDesc}
    {task : DecodedTask} {srcReg dst : MemRegion}
    {stages : List L2Range} {st : ProgState} {t : Tensor UInt16 dims}
    {k : UInt32 → UInt32 → UInt32 → UInt32 → Except String (MemRegion × List L2Range)}
    {k2 : UInt32 → Option UInt16 → Except String (MemRegion × List L2Range)}
    {expRelu : UInt32}
    {m1 m3 : String} {m2 m4 m6 m10 m11 m12 : UInt32 → String}
    {m5 : UInt32 → UInt32 → UInt32 → String}
    {m7 : UInt32 → UInt32 → String} {m8 m13 : UInt16 → UInt32 → String}
    {m9 : Machine.LutTable → Machine.LutTable → String}
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hPos : 0 < dims.c ∧ 0 < dims.h ∧ 0 < dims.w)
    (hOpV : actOp.Valid)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hSrcM : RegionMatches st srcReg dims t)
    (hCopy : (actOp == .copy && classifyTask task == .neView) = true →
      validateDagNeViewCopy info out0 task.writes dims srcReg taskId = .ok (dst, stages))
    (hMain : (actOp == .copy && classifyTask task == .neView) = false →
      (do
        guardOk (classifyTask task == TaskKind.neAct) m1
        let dwWord ← Machine.reg task.writes regDwGroups "dwGroups"
        let perGroupIn ← decodeFieldChecked dwGroupsLayout dwWord "perGroupIn"
        guardOk (perGroupIn == 1) (m2 perGroupIn)
        let neComWord ← Machine.reg task.writes regNeCommon "neCommon"
        let kind ← decodeFieldChecked neCommonLayout neComWord "kind"
        let wide3x3 ← decodeFieldChecked neCommonLayout neComWord "wide3x3"
        guardOk (kind == 0 && wide3x3 == 0) m3
        let neTileWord ← Machine.reg task.writes regNeTile "neTile"
        let ocg ← decodeFieldChecked neTileLayout neTileWord "ocg"
        guardOk (ocg == 0) (m4 ocg)
        let neOpWord ← Machine.reg task.writes regNeOp "neOp"
        let noShift ← decodeFieldChecked neActOpLayout neOpWord "noShift"
        let relu ← decodeFieldChecked neActOpLayout neOpWord "relu"
        let lut ← decodeFieldChecked neActOpLayout neOpWord "lut"
        let neScaleWord ← Machine.reg task.writes regNeScale "neScale"
        let scaleVal ← decodeFieldChecked neScaleLayout neScaleWord "val"
        k noShift relu lut scaleVal) = .ok (dst, stages))
    (hNone : ∀ noShift relu lut scaleVal, expectedLutConfig? actOp = none →
      k noShift relu lut scaleVal = .ok (dst, stages) →
      (do
        guardOk (noShift == 1 && lut == 0 && relu == expRelu) (m5 noShift lut relu)
        guardOk (scaleVal == fp16OneBits) (m6 scaleVal)
        validateDagOneSrc info out0 task.writes Machine.neActRegs true dims srcReg taskId) = .ok (dst, stages))
    (hLut : ∀ noShift relu lut scaleVal expTbl expPreScale expShift?,
      expectedLutConfig? actOp = some (expTbl, expPreScale, expShift?) →
      k noShift relu lut scaleVal = .ok (dst, stages) →
      (do
        guardOk (lut == 1 && relu == 0) (m7 lut relu)
        guardOk (scaleVal.toUInt16 == expPreScale && Machine.neIsFiniteNorm expPreScale) (m8 expPreScale scaleVal)
        let tbl ← Machine.decodeLutTableAt hwx info task.writes taskId (taskId + 1 == totalTasks)
        guardOk (tbl == expTbl) (m9 tbl expTbl)
        k2 noShift expShift?) = .ok (dst, stages))
    (hLutNone : ∀ noShift, k2 noShift none = .ok (dst, stages) →
      (do
        guardOk (noShift == 1) (m10 noShift)
        validateDagOneSrc info out0 task.writes Machine.neActLutRegs true dims srcReg taskId) = .ok (dst, stages))
    (hLutShift : ∀ noShift expShift, k2 noShift (some expShift) = .ok (dst, stages) →
      (do
        guardOk (noShift == 0) (m11 noShift)
        let shiftEnWord ← Machine.reg task.writes regNeActShiftEn "neActShiftEn"
        let shiftEn ← decodeFieldChecked neActShiftEnLayout shiftEnWord "enable"
        guardOk (shiftEn == 1) (m12 shiftEn)
        let sbWord ← Machine.reg task.writes regScalarBias "scalarBias"
        let sbVal ← decodeFieldChecked scalarBiasLayout sbWord "val"
        guardOk (sbVal.toUInt16 == expShift && Machine.neIsFiniteNorm expShift) (m13 expShift sbVal)
        validateDagOneSrc info out0 task.writes Machine.neActLutShiftRegs true dims srcReg taskId) = .ok (dst, stages))
    (hReluVal : (actOp = .copy → expRelu = 0) ∧ (actOp = .relu → expRelu = 1)) :
    ∃ st',
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst dims ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dims (fun ch r col => actOp.eval (t ch r col)) ∧
      OutputsPreservedOutside out0 dst dims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dims liveReg liveD = true →
        (liveReg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  cases hCV : (actOp == .copy && classifyTask task == .neView) with
  | true =>
    have hBody := hCopy hCV
    simp only [Bool.and_eq_true] at hCV
    have hActCopy : actOp = .copy := by
      cases actOp <;> first | rfl | (exfalso; exact Bool.false_ne_true hCV.1)
    have hCls : classifyTask task = .neView := taskKind_eq_of_beq hCV.2
    subst hActCopy
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeViewCopy_sound hPos hOuts hSrcM hBody
    refine ⟨st', ?_, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
    unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep
  | false =>
    have hBody := hMain hCV
    obtain ⟨hCls, hBody⟩ := bind_guard_kind hBody
    obtain ⟨_, _, hDwReg, hDwDec, hBody⟩ := except_bind_2 hBody
    obtain ⟨hPgi, hBody⟩ := bind_guard_beq hBody
    obtain ⟨_, _, _, hNcReg, hKindDec, hWideDec, hBody⟩ := except_bind_3 hBody
    obtain ⟨hNcOk, hBody⟩ := bind_guard_ok hBody
    simp only [Bool.and_eq_true, beq_iff_eq] at hNcOk
    obtain ⟨_, _, hNtReg, hOcgDec, hBody⟩ := except_bind_2 hBody
    obtain ⟨hOcg, hBody⟩ := bind_guard_beq hBody
    obtain ⟨_, _, _, _, _, _, hOpReg, hNoShDec, hReluDec, hLutDec, hScReg, hScDec, hK⟩ := except_bind_6 hBody
    cases hExp : expectedLutConfig? actOp with
    | none =>
      have hBody := hNone _ _ _ _ hExp hK
      obtain ⟨hBits, hBody⟩ := bind_guard_ok hBody
      simp only [Bool.and_eq_true, beq_iff_eq] at hBits
      rcases hBits with ⟨⟨hNoSh, hLut0⟩, hReluEq⟩
      obtain ⟨hSc, hOne⟩ := bind_guard_beq hBody
      cases hop : actOp with
      | copy =>
        subst hop; rw [hReluVal.1 rfl] at hReluEq
        obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
          validateDagOneSrc_sound hPos hOuts hSrcM hOne neNorm
        refine ⟨st', ?_, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
        unfold Machine.stepTask
        simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
          hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
          hLutDec, hLut0, hReluEq, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
          Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
          show ((0 : UInt32) == 1) = false from rfl, ↓reduceIte, bind, Except.bind]; exact hStep
      | relu =>
        subst hop; rw [hReluVal.2 rfl] at hReluEq
        obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
          validateDagOneSrc_sound hPos hOuts hSrcM hOne neRelu
        refine ⟨st', ?_, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
        unfold Machine.stepTask
        simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
          hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
          hLutDec, hLut0, hReluEq, hScReg, hScDec, hSc, bne_self_eq_false, beq_self_eq_true,
          Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
          show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
          Bool.and_false, ↓reduceIte, bind, Except.bind]; exact hStep
      | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _
      | generalLut _ _ _ =>
        simp [hop, expectedLutConfig?, expectedPwlLut?] at hExp
    | some cfg =>
      rcases cfg with ⟨expTbl, expPreScale, expShift?⟩
      have hBody := hLut _ _ _ _ expTbl expPreScale expShift? hExp hK
      obtain ⟨hBits, hBody⟩ := bind_guard_ok hBody
      simp only [Bool.and_eq_true, beq_iff_eq] at hBits; rcases hBits with ⟨hLut1, hRelu0⟩
      obtain ⟨hSc, hBody⟩ := bind_guard_ok hBody
      simp only [Bool.and_eq_true, beq_iff_eq] at hSc; rcases hSc with ⟨hScEq, hScFin⟩
      obtain ⟨tbl, hLutTbl, hBody⟩ := except_bind_ok_dag hBody
      obtain ⟨hTblEq, hK2⟩ := bind_guard_beq hBody; subst hTblEq
      cases hSh : expShift? with
      | none =>
        have hBodyAfterTbl := hLutNone _ (hSh ▸ hK2)
        obtain ⟨hNoSh, hOne⟩ := bind_guard_beq hBodyAfterTbl
        obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
          validateDagOneSrc_sound hPos hOuts hSrcM hOne (fun u => tbl.eval expPreScale none u false)
        rw [show (fun ch r col => tbl.eval expPreScale none (t ch r col) false) = _ from
          funext fun ch => funext fun r => funext fun col => lutTable_eval_eq_op hOpV (hSh ▸ hExp) (t ch r col)] at hDstM
        refine ⟨st', ?_, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
        unfold Machine.stepTask
        simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
          hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
          hLutDec, hLut1, hRelu0, hScReg, hScDec, hScEq, hScFin, hLutTbl, bne_self_eq_false,
          beq_self_eq_true, Bool.not_true, Bool.or_self, Bool.and_self, Bool.false_eq_true,
          show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
          Bool.false_and, ↓reduceIte, bind, Except.bind]; exact hStep
      | some expShift =>
        have hBodyAfterTbl := hLutShift _ expShift (hSh ▸ hK2)
        obtain ⟨hNoSh, hBodyAfterTbl⟩ := bind_guard_beq hBodyAfterTbl
        obtain ⟨_, _, hSeReg, hSeDec, hBodyAfterTbl⟩ := except_bind_2 hBodyAfterTbl
        obtain ⟨hSe1, hBodyAfterTbl⟩ := bind_guard_beq hBodyAfterTbl
        obtain ⟨_, _, hSbReg, hSbDec, hBodyAfterTbl⟩ := except_bind_2 hBodyAfterTbl
        obtain ⟨hSb, hOne⟩ := bind_guard_ok hBodyAfterTbl
        simp only [Bool.and_eq_true, beq_iff_eq] at hSb; rcases hSb with ⟨hSbEq, hSbFin⟩
        obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
          validateDagOneSrc_sound hPos hOuts hSrcM hOne (fun u => tbl.eval expPreScale (some expShift) u false)
        rw [show (fun ch r col => tbl.eval expPreScale (some expShift) (t ch r col) false) = _ from
          funext fun ch => funext fun r => funext fun col => lutTable_eval_eq_op hOpV (hSh ▸ hExp) (t ch r col)] at hDstM
        refine ⟨st', ?_, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
        unfold Machine.stepTask
        simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hWideDec,
          hNcOk.1, hNcOk.2, hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec,
          hLutDec, hLut1, hRelu0, hScReg, hScDec, hScEq, hScFin, hLutTbl, hSeReg, hSeDec, hSe1,
          hSbReg, hSbDec, hSbEq, hSbFin, bne_self_eq_false, beq_self_eq_true, Bool.not_true,
          Bool.or_self, Bool.and_self, Bool.false_eq_true,
          show ((1 : UInt32) == 0) = false from rfl, show ((0 : UInt32) == 1) = false from rfl,
          Bool.false_and, ↓reduceIte, bind, Except.bind]; exact hStep

/-- Shared soundness for `.binary` PE two-source tasks (used by both unstripped and H-stripped validators). -/
theorem validateDagTwoSrcTask_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {dx dz dout : TensorDims} {binOp : PeBinOp} {rev : Bool}
    {totalTasks taskId : Nat} {task : DecodedTask}
    {xReg zReg dst : MemRegion} {stages : List L2Range} {st : ProgState}
    {tx : Tensor UInt16 dx} {tz : Tensor UInt16 dz}
    {m1 : String} {m2 : UInt32 → String}
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hOutPos : 0 < dout.c ∧ 0 < dout.h ∧ 0 < dout.w)
    (hbx : BcastValid dx dout) (hbz : BcastValid dz dout)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hxM : RegionMatches st xReg dx tx) (hzM : RegionMatches st zReg dz tz)
    (hBody :
      (do
        guardOk (classifyTask task == TaskKind.peOp) m1
        let peComW ← Machine.reg task.writes regPeCommon "peCommon"
        let mode ← decodeFieldChecked peCommonLayout peComW "mode"
        guardOk (mode == peCommonTwoSrcValue) (m2 mode)
        validateDagTwoSrc info out0 task.writes binOp rev dx dz dout xReg zReg taskId) = .ok (dst, stages)) :
    ∃ st',
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      RegionValid dst dout ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dst dout (fun ch r col =>
        let a := tx.bget hbx ch r col; let b := tz.bget hbz ch r col
        if rev then peF16Binary (peBinOpToMachine binOp) b a
        else peF16Binary (peBinOpToMachine binOp) a b) ∧
      OutputsPreservedOutside out0 dst dout st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dst dout liveReg liveD = true →
        (liveReg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  obtain ⟨hCls, hBody⟩ := bind_guard_kind hBody
  obtain ⟨_, _, hPeComReg, hModeDec, hBody⟩ := except_bind_2 hBody
  obtain ⟨hModeEq, hTwo⟩ := bind_guard_beq hBody
  obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
    validateDagTwoSrc_sound hOutPos hbx hbz hOuts hxM hzM hTwo
  refine ⟨st', ?_, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
  unfold Machine.stepTask
  simp only [hNodupB, hCls, hPeComReg, hModeDec, hModeEq,
    Bool.not_true, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, bind, Except.bind]; exact hStep

private theorem validateDagStep_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {lastUse : ValueId → Nat} {nodeIdx taskId : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {task : DecodedTask} {loc loc' : LiveLocMap} {st : ProgState}
    {forbidOutputSurf : Bool}
    (hNdV : nd.Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hVal : validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd task loc
      forbidOutputSurf = .ok loc') :
    ∃ vEnv' st', evalDagNode vEnv nd = some vEnv' ∧
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
      (∀ k, (lookupDagVal vEnv' k).isSome = (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome) ∧
      LiveStateMatch out0 vEnv' loc' st' ∧
      st'.inputs = st.inputs ∧
      (forbidOutputSurf = true → st'.outputs = st.outputs) := by
  unfold validateDagStep at hVal
  obtain ⟨hNodupB, hVal⟩ := bind_guard_ok hVal
  obtain ⟨⟨dst, stages⟩, hBody, hTail0⟩ := except_bind_ok_dag hVal; dsimp only at hTail0
  obtain ⟨hNoOutF, hTail⟩ := guardForbidOutputSurf_ok hTail0
  obtain ⟨_, hDisjAll, hTail2⟩ := except_bind_ok_dag hTail
  obtain ⟨_, hStageAll, hPure⟩ := except_bind_ok_dag hTail2; cases hPure
  have hFinish : ∀ {outT : Tensor UInt16 nd.outDims} {st' : ProgState},
      lookupDagVal vEnv nd.outId = none →
      evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv) →
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' →
      RegionValid dst nd.outDims → (∃ y, st'.outputs = #[(out0, y)]) →
      RegionMatches st' dst nd.outDims outT →
      TensorNormed nd.outDims outT →
      st'.inputs = st.inputs →
      ((∀ a sp, dst.target ≠ .outputSurf a sp) → st'.outputs = st.outputs) →
      (∀ (reg : MemRegion) (d : TensorDims) (t : Tensor UInt16 d),
        RegionValid reg d → RegionMatches st reg d t →
        regionDisjointFromWrite dst nd.outDims reg d = true →
        (reg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := reg.port.base, hi := reg.port.base + reg.port.extent d.c d.h d.w } = true) →
        RegionMatches st' reg d t) →
      ∃ vEnv' st', evalDagNode vEnv nd = some vEnv' ∧
        Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
        (∀ k, (lookupDagVal vEnv' k).isSome = (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome) ∧
        LiveStateMatch out0 vEnv'
          ((nd.outId, dst, nd.outDims, true) :: loc.filter fun e => lastUse e.1 > nodeIdx) st' ∧
        st'.inputs = st.inputs ∧
        (forbidOutputSurf = true → st'.outputs = st.outputs) :=
    fun hFreshV hEval hStep hDstV hOuts' hDstM hNorm hIn hOut hFrame =>
      ⟨_, _, hEval, hStep, domExt_cons hDom nd.outId nd.outDims _,
        liveStateMatch_after_step hInv hFreshV hOuts' hDstV hDstM (fun _ => hNorm) hFrame hDisjAll hStageAll,
        hIn, fun hF => hOut (hNoOutF hF)⟩
  unfold validateDagNodeTask at hBody
  cases nd with
  | unary inId outId dims op =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hOpV⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := bind_requireSome_ok hBody; dsimp only at hBody1
    obtain ⟨hDEq, hBody2⟩ := bind_guard_decide hBody1; subst srcD
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg dims srcNorm (lookupLoc_mem hLocIn)
    have hEval : evalDagNode vEnv (.unary inId outId dims op) =
        some ((outId, ⟨dims, fun ch r col => evalDagUnaryOp op (t ch r col)⟩) :: vEnv) := by
      simp [evalDagNode, htLookup]
    have hOutNorm : TensorNormed dims (fun ch r col => evalDagUnaryOp op (t ch r col)) :=
      fun ch r col => neNorm_evalDagUnaryOp hOpV (t ch r col)
    cases op with
    | peAbs =>
      obtain ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagPeOpTask_sound (Or.inl ⟨rfl, rfl⟩) hNodupB ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hBody2
      exact hFinish hFreshV hEval hStep hDstV hOuts' hDstM hOutNorm hOutPres.1 hOutPres.2.1 hFrame
    | peSquare =>
      obtain ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagPeOpTask_sound (Or.inr ⟨rfl, rfl⟩) hNodupB ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hBody2
      exact hFinish hFreshV hEval hStep hDstV hOuts' hDstM hOutNorm hOutPres.1 hOutPres.2.1 hFrame
    | peChain inScale bias scale =>
      obtain ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagPeChainTask_sound hNodupB ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hBody2
      exact hFinish hFreshV hEval hStep hDstV hOuts' hDstM hOutNorm hOutPres.1 hOutPres.2.1 hFrame
    | neAct actOp =>
      obtain ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagNeActTask_sound hNodupB ⟨hc0, hh0, hw0⟩ hOpV hInv.1 hSrcM
          (fun hCV => by simpa only [hCV, ↓reduceIte] using hBody2)
          (fun hCV => by simpa only [hCV, Bool.false_eq_true, ↓reduceIte] using hBody2)
          (fun _ _ _ _ hE hK => by simp only [hE] at hK; exact hK)
          (fun _ _ _ _ _ _ _ hE hK => by simp only [hE] at hK; exact hK)
          (fun _ hK => hK)
          (fun _ _ hK => hK)
          ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩
      exact hFinish hFreshV hEval hStep hDstV hOuts' hDstM hOutNorm hOutPres.1 hOutPres.2.1 hFrame
  | binary xId zId outId xDims zDims outDims binOp rev =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, houtEq, hbx, hbz⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨xReg, xD, xNorm⟩, hLocX, hBody1⟩ := bind_requireSome_ok hBody; dsimp only at hBody1
    obtain ⟨⟨zReg, zD, zNorm⟩, hLocZ, hBody2⟩ := bind_requireSome_ok hBody1; dsimp only at hBody2
    obtain ⟨⟨hxEq, hzEq⟩, hBody3⟩ := bind_guard_decide hBody2; subst xD zD
    have ⟨_, tx, htxLookup, hxM, _⟩ := hInv.2 xId xReg xDims xNorm (lookupLoc_mem hLocX)
    have ⟨_, tz, htzLookup, hzM, _⟩ := hInv.2 zId zReg zDims zNorm (lookupLoc_mem hLocZ)
    let outT : Tensor UInt16 outDims := fun ch r col =>
      let a := tx.bget hbx ch r col
      let b := tz.bget hbz ch r col
      if rev then peF16Binary (peBinOpToMachine binOp) b a
      else peF16Binary (peBinOpToMachine binOp) a b
    have hEval : evalDagNode vEnv (.binary xId zId outId xDims zDims outDims binOp rev) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      have hcond : xDims = xDims ∧ zDims = zDims ∧ outDims = bcastDims xDims zDims := ⟨rfl, rfl, houtEq⟩
      have hb : BcastValid xDims outDims ∧ BcastValid zDims outDims := ⟨hbx, hbz⟩
      dsimp only [evalDagNode]; rw [htxLookup, htzLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hcond), dite_eq_left_of_eq_true (eq_true hb)]
    have hOutNorm : TensorNormed outDims outT := fun ch r col => by
      dsimp only [outT]; split <;> exact neNorm_peF16Binary _ _ _
    obtain ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagTwoSrcTask_sound hNodupB ⟨hc0, hh0, hw0⟩ hbx hbz hInv.1 hxM hzM hBody3
    exact hFinish hFreshV hEval hStep hDstV hOuts' hDstM hOutNorm hOutPres.1 hOutPres.2.1 hFrame
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, _, hSy, hSx, _, _, _, _, _, _, hDwC, _, _, _, _, hActV, hEffSome⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := bind_requireSome_ok hBody; dsimp only at hBody1
    obtain ⟨hDEq, hBody2⟩ := bind_guard_decide hBody1; subst srcD
    obtain ⟨hCls, hConv⟩ := bind_guard_kind hBody2
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    cases hEff : effectiveConvBias? (outDims.c * (hx * vy)) bias? act with
    | none => simp [hEff] at hEffSome
    | some effBias? =>
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagNeConv_sound ⟨hc0, hh0, hw0⟩ hSy hSx hDwC hActV hEff hInv.1 hSrcM hConv
      exact hFinish hFreshV (by simp only [evalDagNode, htLookup, hEff, ↓reduceDIte]; rfl) (by
        unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep)
        hDstV hOuts' hDstM (fun _ _ _ => neNorm_convActDesc hActV (neNorm_q15ToFp16 _)) hOutPres.1 hOutPres.2.1 hFrame
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, _, hBiasOk, hActV, _⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := bind_requireSome_ok hBody; dsimp only at hBody1
    obtain ⟨hDEq, hBody2⟩ := bind_guard_decide hBody1; subst srcD
    obtain ⟨hCls, hConv⟩ := bind_guard_kind hBody2
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨outT, hEvalQ⟩ := evalNeConvQuantTensor_isSome (inDims := inDims) (outDims := outDims)
      (kh := kh) (kw := kw) (pt := pt) (pl := pl) (act := act) hBiasOk t
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeConvQuant_sound ⟨hc0, hh0, hw0⟩ hActV hEvalQ hInv.1 hSrcM hConv
    exact hFinish hFreshV (by simp only [evalDagNode, htLookup, hEvalQ, ↓reduceDIte]; rfl) (by
      unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep)
      hDstV hOuts' hDstM (neNorm_evalNeConvQuantTensor hActV hEvalQ) hOutPres.1 hOutPres.2.1 hFrame
  | pePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, hCC, _, _, _, _, _, _, hPt, hPl⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := bind_requireSome_ok hBody; dsimp only at hBody1
    obtain ⟨hDEq, hBody2⟩ := bind_guard_decide hBody1; subst srcD
    obtain ⟨hCls, hPool⟩ := bind_guard_kind hBody2
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagPePool_sound ⟨hc0, hh0, hw0⟩ hCC hPt hPl hInv.1 hSrcM hPool
    exact hFinish hFreshV (by simp only [evalDagNode, htLookup, ↓reduceDIte]; rfl) (by
      unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep)
      hDstV hOuts' hDstM (fun _ _ _ => neNorm_evalPePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _) hOutPres.1 hOutPres.2.1 hFrame
  | nePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, hCC, _, _, _, _, _, _, hPt, hPl⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := bind_requireSome_ok hBody; dsimp only at hBody1
    obtain ⟨hDEq, hBody2⟩ := bind_guard_decide hBody1; subst srcD
    obtain ⟨hCls, hPool⟩ := bind_guard_kind hBody2
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNePool_sound ⟨hc0, hh0, hw0⟩ hCC hPt hPl hInv.1 hSrcM hPool
    exact hFinish hFreshV (by simp only [evalDagNode, htLookup, ↓reduceDIte]; rfl) (by
      unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep)
      hDstV hOuts' hDstM (fun _ _ _ => neNorm_evalNePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _) hOutPres.1 hOutPres.2.1 hFrame
  | peReduce inId outId inDims outDims rc rh kind =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, _⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := bind_requireSome_ok hBody; dsimp only at hBody1
    obtain ⟨hDEq, hBody2⟩ := bind_guard_decide hBody1; subst srcD
    obtain ⟨hCls, hRed⟩ := bind_guard_kind hBody2
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagPeReduce_sound ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hRed
    exact hFinish hFreshV (by simp only [evalDagNode, htLookup, ↓reduceDIte]; rfl) (by
      unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep)
      hDstV hOuts' hDstM (fun _ _ _ => neNorm_evalPeReduceCell _ _ _ _ _) hOutPres.1 hOutPres.2.1 hFrame
  | neChannelReduce inId outId inDims outDims kind =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := bind_requireSome_ok hBody; dsimp only at hBody1
    obtain ⟨hDEq, hBody2⟩ := bind_guard_decide hBody1; subst srcD
    obtain ⟨hCls, hRed⟩ := bind_guard_kind hBody2
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeChannelReduce_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hRed
    exact hFinish hFreshV (by simp only [evalDagNode, htLookup, ↓reduceDIte]; rfl) (by
      unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep)
      hDstV hOuts' hDstM (fun _ _ _ => neNorm_evalNeChannelReducePixel _ _ _ _ _) hOutPres.1 hOutPres.2.1 hFrame
  | reshape inId outId inDims outDims applyNorm =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, hCount⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := bind_requireSome_ok hBody; dsimp only at hBody1
    obtain ⟨hDEq, hBody2⟩ := bind_guard_decide hBody1; subst srcD
    have ⟨hNormReq, hBody3⟩ : (applyNorm = false → srcNorm = true) ∧
        (do
          guardOk (classifyTask task == TaskKind.neView)
            s!"DAG validator (task {taskId}): expected NE view task for reshape"
          validateDagReshape info out0 task.writes inDims outDims srcReg taskId) = .ok (dst, stages) := by
      cases applyNorm with
      | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBody2; exact ⟨(fun h => by cases h), hBody2⟩
      | false =>
        simp only [Bool.not_false, ↓reduceIte] at hBody2
        obtain ⟨hN, hRest⟩ := bind_guard_ok hBody2; exact ⟨fun _ => hN, hRest⟩
    obtain ⟨hCls, hResh⟩ := bind_guard_kind hBody3
    have ⟨_, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, hOutNorm, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagReshape_sound (applyNorm := applyNorm) ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ hCount
        (fun hF => hSrcN (hNormReq hF)) hInv.1 hSrcM hResh
    have hEval : evalDagNode vEnv (.reshape inId outId inDims outDims applyNorm) =
        some ((outId, ⟨outDims, fun ch r col =>
          let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
          let inHw := inDims.h * inDims.w
          have hInHwPos : 0 < inHw := Nat.mul_pos hih0 hiw0
          have hFlatLt : flat < inDims.c * inHw := by
            have hA := mul_add_lt_mul ch.isLt r.isLt
            have hB := mul_add_lt_mul hA col.isLt
            have hAssoc : inDims.c * inHw = inDims.c * inDims.h * inDims.w := (Nat.mul_assoc ..).symm
            omega
          let v := t ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
            ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos)⟩
            ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hiw0⟩
          if applyNorm then neNorm v else v⟩) :: vEnv) := by
      have hc : inDims = inDims ∧ 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w ∧
          inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w := ⟨rfl, hic0, hih0, hiw0, hCount⟩
      dsimp only [evalDagNode]; rw [htLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hc)]
    exact hFinish hFreshV hEval (by
      unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep)
      hDstV hOuts' hDstM hOutNorm hOutPres.1 hOutPres.2.1 hFrame
  | transpose inId outId inDims outDims perm =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, _⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := bind_requireSome_ok hBody; dsimp only at hBody1
    obtain ⟨hDEq, hBody2⟩ := bind_guard_decide hBody1; subst srcD
    obtain ⟨hNormOk, hBody3⟩ := bind_guard_ok hBody2
    obtain ⟨hCls, hTr⟩ := bind_guard_kind hBody3
    have ⟨_, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, hOutNorm, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagTranspose_sound ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ (hSrcN hNormOk) hInv.1 hSrcM hTr
    exact hFinish hFreshV (by simp only [evalDagNode, htLookup, ↓reduceDIte]; rfl) (by
      unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep)
      hDstV hOuts' hDstM hOutNorm hOutPres.1 hOutPres.2.1 hFrame
  | matmulTr inId outId heads rows cols =>
    rcases hNdV with ⟨hHPos, hRPos, hCPos, hFreshS, _⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := bind_requireSome_ok hBody; dsimp only at hBody1
    obtain ⟨hDEq, hBody2⟩ := bind_guard_decide hBody1; subst srcD
    obtain ⟨hCls, hMt⟩ := bind_guard_kind hBody2
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg { c := heads * rows, h := 1, w := cols } srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, hOutNorm, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagMatmulTr_sound ⟨hHPos, hRPos, hCPos⟩ hInv.1 hSrcM hMt
    have hEval : evalDagNode vEnv (.matmulTr inId outId heads rows cols) =
        some ((outId, ⟨{ c := heads * cols, h := 1, w := rows }, fun outCh _ outW =>
          let bi := outCh.val / cols
          let ci := outCh.val % cols
          let ri := outW.val
          have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads cols ▸ (outCh.isLt : outCh.val < heads * cols))
          neNorm (t ⟨bi * rows + ri, mul_add_lt_mul hbi outW.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ci, Nat.mod_lt _ hCPos⟩)⟩) :: vEnv) := by
      have hc : ({ c := heads * rows, h := 1, w := cols } : TensorDims) = { c := heads * rows, h := 1, w := cols } ∧
          0 < heads ∧ 0 < rows ∧ 0 < cols := ⟨rfl, hHPos, hRPos, hCPos⟩
      dsimp only [evalDagNode]; rw [htLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hc)]
    exact hFinish hFreshV hEval (by
      unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep)
      hDstV hOuts' hDstM hOutNorm hOutPres.1 hOutPres.2.1 hFrame
  | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
    rcases hNdV with ⟨hHPos, hm1, _, hKPos, hNPos, _, _, hFreshS, _, _⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨hSingleB, hBody0⟩ := bind_guard_ok hBody
    simp only [Bool.and_eq_true, beq_iff_eq] at hSingleB
    rcases hSingleB with ⟨hmEq, hm0Eq⟩; subst totalM m0
    obtain ⟨⟨aReg, aD, aNorm⟩, hLocA, hBody1⟩ := bind_requireSome_ok hBody0; dsimp only at hBody1
    obtain ⟨⟨bReg, bD, bNorm⟩, hLocB, hBody2⟩ := bind_requireSome_ok hBody1; dsimp only at hBody2
    obtain ⟨⟨haDEq, hbDEq⟩, hBody3⟩ := bind_guard_decide hBody2; subst aD bD
    obtain ⟨hCls, hMm⟩ := bind_guard_kind hBody3
    have ⟨_, ta, htaLookup, hAM, _⟩ := hInv.2 aId aReg { c := heads * m, h := 1, w := k } aNorm (lookupLoc_mem hLocA)
    have ⟨_, tb, htbLookup, hBM, _⟩ := hInv.2 bId bReg { c := heads * k, h := 1, w := n } bNorm (lookupLoc_mem hLocB)
    obtain ⟨hDstV, hOutNorm, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeMatmulSingle_sound ⟨hHPos, by omega, hKPos, hNPos⟩ hInv.1 hAM hBM hMm
    have hEval : evalDagNode vEnv (.neMatmul aId bId outId heads m k n 0 m scaleBits) =
        some ((outId, ⟨{ c := heads * m, h := 1, w := n }, fun outCh _ ni =>
          let bi := outCh.val / m
          let mi := outCh.val % m
          have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads m ▸ (outCh.isLt : outCh.val < heads * m))
          have hACh : bi * m + mi < heads * m := mul_add_lt_mul hbi (Nat.mod_lt _ (by omega))
          evalNeMatmulCell k scaleBits
            (fun ki => if hki : ki < k then ta ⟨bi * m + mi, hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
            (fun ki => if hki : ki < k then tb ⟨bi * k + ki, mul_add_lt_mul hbi hki⟩ ⟨0, Nat.zero_lt_one⟩ ni else 0x0000)⟩) :: vEnv) := by
      have hc : ({ c := heads * m, h := 1, w := k } : TensorDims) = { c := heads * m, h := 1, w := k } ∧
          ({ c := heads * k, h := 1, w := n } : TensorDims) = { c := heads * k, h := 1, w := n } ∧
          0 < heads ∧ 0 < m ∧ 0 + m ≤ m := ⟨rfl, rfl, hHPos, by omega, by omega⟩
      dsimp only [evalDagNode]; rw [htaLookup, htbLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hc)]
      congr 1; congr 1; congr 1; congr 1
      funext outCh _ ni
      apply congr (congrArg (evalNeMatmulCell k scaleBits) _) _
      · funext ki; by_cases hki : ki < k <;> simp only [hki, ↓reduceDIte, Nat.zero_add]
      · funext ki; by_cases hki : ki < k <;> simp only [hki, ↓reduceDIte, Fin.eta]
    exact hFinish hFreshV hEval (by
      unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep)
      hDstV hOuts' hDstM hOutNorm hOutPres.1 hOutPres.2.1 hFrame
  | constAnchor inId outId inDims =>
    rcases hNdV with ⟨hic0, hih0, hiw0, hFreshS, _⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := bind_requireSome_ok hBody; dsimp only at hBody1
    obtain ⟨hDEq, hBody2⟩ := bind_guard_decide hBody1; subst srcD
    obtain ⟨hCls, hView⟩ := bind_guard_kind hBody2
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    have hSrcM1 : RegionMatches st srcReg { c := 1, h := 1, w := 1 }
        (fun _ _ _ => t ⟨0, hic0⟩ ⟨0, hih0⟩ ⟨0, hiw0⟩) := by
      rcases hSrcM with ⟨buf, hRd, hElems⟩
      exact ⟨buf, hRd, fun ch r col => by
        rw [Nat.lt_one_iff.mp ch.isLt, Nat.lt_one_iff.mp r.isLt, Nat.lt_one_iff.mp col.isLt]
        exact hElems ⟨0, hic0⟩ ⟨0, hih0⟩ ⟨0, hiw0⟩⟩
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeViewCopy_sound ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one⟩ hInv.1 hSrcM1 hView
    have hEval : evalDagNode vEnv (.constAnchor inId outId inDims) =
        some ((outId, ⟨{ c := 1, h := 1, w := 1 },
          fun _ _ _ => neNorm (t ⟨0, hic0⟩ ⟨0, hih0⟩ ⟨0, hiw0⟩)⟩) :: vEnv) := by
      have hc : inDims = inDims ∧ 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w := ⟨rfl, hic0, hih0, hiw0⟩
      dsimp only [evalDagNode]; rw [htLookup]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hc)]
    exact hFinish hFreshV hEval (by
      unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep)
      hDstV hOuts' hDstM (fun _ _ _ => neNorm_neNorm _) hOutPres.1 hOutPres.2.1 hFrame
  | slice4D inId outId inDims outDims c0 h0 w0 cStep hStep =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, _, _, hCBound, hHBound, hWBound⟩
    have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hBody1⟩ := bind_requireSome_ok hBody; dsimp only at hBody1
    obtain ⟨hDEq, hBody2⟩ := bind_guard_decide hBody1; subst srcD
    obtain ⟨hNormOk, hBody3⟩ := bind_guard_ok hBody2
    obtain ⟨_, _, hBody4⟩ := except_bind_ok_dag hBody3
    obtain ⟨_, _, hBody5⟩ := except_bind_ok_dag hBody4
    obtain ⟨hCanonEq, hBody6⟩ := bind_guard_ok hBody5
    obtain ⟨hCls, hView⟩ := bind_guard_kind hBody6
    have ⟨_, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    have hChB : ∀ ch : Fin outDims.c, c0 + ch.val * cStep < inDims.c := fun ch => by
      have := Nat.mul_le_mul_right cStep (show ch.val ≤ outDims.c - 1 by omega); omega
    have hHrB : ∀ r : Fin outDims.h, h0 + r.val * hStep < inDims.h := fun r => by
      have := Nat.mul_le_mul_right hStep (show r.val ≤ outDims.h - 1 by omega); omega
    let outT : Tensor UInt16 outDims := fun ch r col =>
      t ⟨c0 + ch.val * cStep, hChB ch⟩ ⟨h0 + r.val * hStep, hHrB r⟩ ⟨w0 + col.val, by omega⟩
    let sliceSrcReg : MemRegion := {
      target := srcReg.target
      port := {
        layout := .chw
        base := srcReg.port.base + c0 * surfPlane inDims + h0 * surfRow inDims + 2 * w0
        chanStride := cStep * surfPlane inDims
        rowStride := hStep * surfRow inDims
      }
    }
    have hSliceSrcM : RegionMatches st sliceSrcReg outDims outT := by
      rcases hSrcM with ⟨buf, hRd, hElems⟩
      refine ⟨buf, hRd, fun ch r col => ?_⟩
      have hOffEq : sliceSrcReg.port.offset ch.val r.val col.val =
          srcReg.port.offset (c0 + ch.val * cStep) (h0 + r.val * hStep) (w0 + col.val) := by
        rw [memRegionEquiv_offset hCanonEq (hChB ch) (hHrB r) (x := w0 + col.val)]
        simp only [sliceSrcReg, MemPort.offset, Nat.add_mul, Nat.mul_assoc]; omega
      rw [hOffEq]; exact hElems ⟨c0 + ch.val * cStep, hChB ch⟩ ⟨h0 + r.val * hStep, hHrB r⟩ ⟨w0 + col.val, by omega⟩
    obtain ⟨hDstV, st', hStepNe, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeViewCopy_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSliceSrcM hView
    have hOutNorm : TensorNormed outDims outT := fun _ _ _ => hSrcN hNormOk _ _ _
    rw [show (fun ch r col => neNorm (outT ch r col)) = outT from
      funext fun ch => funext fun r => funext fun col => hOutNorm ch r col] at hDstM
    have hEval : evalDagNode vEnv (.slice4D inId outId inDims outDims c0 h0 w0 cStep hStep) =
        some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
      have hc : inDims = inDims ∧ c0 + (outDims.c - 1) * cStep < inDims.c ∧
          h0 + (outDims.h - 1) * hStep < inDims.h ∧ w0 + outDims.w ≤ inDims.w :=
        ⟨rfl, hCBound, hHBound, hWBound⟩
      dsimp only [evalDagNode]; rw [htLookup]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hc)]
    exact hFinish hFreshV hEval (by
      unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStepNe)
      hDstV hOuts' hDstM hOutNorm hOutPres.1 hOutPres.2.1 hFrame
  | cSlice _ _ _ _ _ | cConcat _ _ _ _ | hwConcat _ _ _ _ _ | matmulJoin _ _ _ _ _ _ => cases hBody

theorem runTasksFrom_append_dag (hwx : ByteArray) (info : HwxInfo) (totalTasks : Nat) :
    ∀ (start : Nat) (ts1 ts2 : List DecodedTask) (st : ProgState),
      Machine.runTasksFrom hwx info totalTasks start (ts1 ++ ts2) st =
      (Machine.runTasksFrom hwx info totalTasks start ts1 st >>=
        Machine.runTasksFrom hwx info totalTasks (start + ts1.length) ts2)
  | start, [], ts2, st => by simp [Machine.runTasksFrom, bind, Except.bind]
  | start, t :: ts1, ts2, st => by
    simp only [List.cons_append, Machine.runTasksFrom, bind, Except.bind]
    cases hStep : Machine.stepTask hwx info totalTasks start t st with
    | error e => rfl
    | ok st' =>
      have ih := runTasksFrom_append_dag hwx info totalTasks (start + 1) ts1 ts2 st'
      have hIdx : start + (t :: ts1).length = start + 1 + ts1.length := by simp; omega
      rw [hIdx]; exact ih

private theorem validateDagCSliceSubview_sound
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {inId : ValueId} {inDims outDims : TensorDims} {cStart taskId : Nat}
    {subReg : MemRegion} {srcNorm : Bool}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hH : outDims.h = inDims.h) (hW : outDims.w = inDims.w) (hCB : cStart + outDims.c ≤ inDims.c)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hVal : validateDagCSliceSubview loc inId inDims outDims cStart taskId = .ok (subReg, srcNorm)) :
    RegionValid subReg outDims ∧
    ∃ t : Tensor UInt16 inDims, lookupDagVal vEnv inId = some ⟨inDims, t⟩ ∧
      let outT : Tensor UInt16 outDims := fun ch r col =>
        t ⟨cStart + ch.val, by omega⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩
      RegionMatches st subReg outDims outT ∧
      (srcNorm = true → TensorNormed outDims outT) := by
  unfold validateDagCSliceSubview at hVal
  obtain ⟨⟨srcReg, srcD, srcNorm'⟩, hLocIn, hVal1⟩ := bind_requireSome_ok hVal; dsimp only at hVal1
  obtain ⟨rfl, hVal2⟩ := bind_guard_decide hVal1
  obtain ⟨hLay, hVal3⟩ := bind_guard_layout hVal2
  obtain ⟨_, _, hVal4⟩ := except_bind_ok_dag hVal3
  obtain ⟨hCanonEq, hPure⟩ := bind_guard_ok hVal4; cases hPure
  have ⟨hSrcV, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 inId srcReg srcD srcNorm (lookupLoc_mem hLocIn)
  have hp64 : surfPlane srcD % 64 = 0 := surfPlane_dvd_64 srcD
  have hBase64 : srcReg.port.base % 64 = 0 := regionValid_base_dvd_64 hSrcV hLay
  have hSubBase64 : (srcReg.port.base + cStart * surfPlane srcD) % 64 = 0 := by
    have h1 : (cStart * surfPlane srcD) % 64 = 0 := by rw [Nat.mul_mod, hp64]; simp
    omega
  have hSubV : RegionValid
      { target := srcReg.target
        port := { layout := .chw, base := srcReg.port.base + cStart * surfPlane srcD,
                  chanStride := surfPlane srcD, rowStride := surfRow srcD } } outDims :=
    ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2,
      ⟨hSubBase64, alignUp64_dvd _, hp64, by rw [hW]; exact alignUp64_ge (2 * srcD.w),
       by unfold surfPlane; rw [hH]; exact Nat.le_refl _⟩⟩
  refine ⟨hSubV, t, htLookup, ?_, fun hN ch r col => hSrcN hN _ _ _⟩
  rcases hSrcM with ⟨buf, hRead, hElem⟩
  refine ⟨buf, hRead, fun ch r col => ?_⟩
  have hOffEq : (MemPort.mk .chw (srcReg.port.base + cStart * surfPlane srcD)
      (surfPlane srcD) (surfRow srcD)).offset ch.val r.val col.val =
      srcReg.port.offset (cStart + ch.val) r.val col.val := by
    rw [memRegionEquiv_offset hCanonEq (show cStart + ch.val < srcD.c by omega) (by omega : r.val < srcD.h) (x := col.val)]
    simp only [MemPort.offset, Nat.add_mul]; omega
  rw [hOffEq]
  exact hElem ⟨cStart + ch.val, by omega⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩

private theorem checkZeroCopyCConcatSlices_sound
    {out0 : ValidatedSurface} {vEnv : DagEnv} {loc : LiveLocMap} {st : ProgState}
    {outDims : TensorDims} {parentTgt : MemTarget} {parentBase taskId : Nat}
    {buf : Surface UInt16}
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hRead : st.readBuf parentTgt = .ok buf) :
    ∀ {cOff : Nat} {inIds : List ValueId} {inDims : List TensorDims}
      {allNorm : Bool},
      inIds.length = inDims.length →
      (∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w) →
      checkZeroCopyCConcatSlices loc outDims parentTgt parentBase taskId cOff inIds inDims = .ok allNorm →
      ∃ ts, lookupDagConcatInputs vEnv outDims.h outDims.w inIds inDims = some ts ∧
        (∀ (ch : Nat) (_hch : ch < cConcatSumC inDims) (r : Fin outDims.h) (col : Fin outDims.w),
          let parentPort : MemPort :=
            { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          buf.getD (parentPort.offset (cOff + ch) r.val col.val / 2) none =
            some (evalConcatPixel outDims.h outDims.w ts ch r col) ∧
          (allNorm = true → neNorm (evalConcatPixel outDims.h outDims.w ts ch r col) =
            evalConcatPixel outDims.h outDims.w ts ch r col))
  | _, [], [], _, _, _, hVal => by
    cases hVal; exact ⟨[], rfl, fun ch hch => by simp [cConcatSumC] at hch⟩
  | _, [], _ :: _, _, hlen, _, _ => by cases hlen
  | _, _ :: _, [], _, hlen, _, _ => by cases hlen
  | cOff, v :: vs, d :: ds, allNorm, hlen, hAllD, hVal => by
    unfold checkZeroCopyCConcatSlices at hVal
    obtain ⟨⟨reg, d', normed⟩, hLocV, hVal1⟩ := bind_requireSome_ok hVal; dsimp only at hVal1
    obtain ⟨hDEq, hVal2⟩ := bind_guard_decide hVal1; rcases hDEq.symm with rfl
    obtain ⟨hRegEq, hVal3⟩ := bind_guard_ok hVal2
    obtain ⟨restNorm, hRestVal, hPure⟩ := except_bind_ok_dag hVal3; cases hPure
    have ⟨_, hhD, hwD⟩ := hAllD d (List.mem_cons_self ..)
    have ⟨_, t, htLookup, hRegM, hRegN⟩ := hInv.2 v reg d normed (lookupLoc_mem hLocV)
    obtain ⟨tsRest, hTsRest, hRestElems⟩ :=
      checkZeroCopyCConcatSlices_sound hInv hRead (by simpa using hlen)
        (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) hRestVal
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hRegEq) hRegM with ⟨buf', hRead', hElem'⟩
    have hBufEq : buf' = buf := Except.ok.inj (hRead'.symm.trans hRead); subst hBufEq
    refine ⟨⟨d, t⟩ :: tsRest, by unfold lookupDagConcatInputs; rw [htLookup, hTsRest]; simp [hhD, hwD], ?_⟩
    intro ch hch r col
    dsimp only [cConcatSumC] at hch
    by_cases hlt : ch < d.c
    · rw [evalConcatPixel_cons_lt hlt hhD hwD]
      dsimp only
      rw [memPort_chw_offset_cShift]
      exact ⟨hElem' ⟨ch, hlt⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩,
        fun hAN => hRegN (Bool.and_eq_true .. |>.mp hAN).1 _ _ _⟩
    · rw [evalConcatPixel_cons_ge hlt, show cOff + ch = (cOff + d.c) + (ch - d.c) by omega]
      have ⟨hE, hN⟩ := hRestElems (ch - d.c) (by omega) r col
      exact ⟨hE, fun hAN => hN (Bool.and_eq_true .. |>.mp hAN).2⟩

private theorem validateDagMatCConcatRest_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap} {outDims : TensorDims}
    {dstTgt : MemTarget} {dstBase : Nat}
    (hNotL2 : dstTgt ≠ .l2)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) :
    ∀ {taskId cOff nextTaskId : Nat} {inIds : List ValueId} {inDims : List TensorDims}
      {tasks restTasks : List DecodedTask} {st : ProgState}
      {buf0 : Surface UInt16} {prevVal : Nat → Fin outDims.h → Fin outDims.w → UInt16},
      inIds.length = inDims.length →
      (∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w) →
      LiveStateMatch out0 vEnv loc st →
      st.readBuf dstTgt = .ok buf0 →
      (∀ ch' < cOff, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
        let parentPort : MemPort :=
          { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf0.getD (parentPort.offset ch' r.val col.val / 2) none = some (prevVal ch' r col)) →
      validateDagMatCConcatRest info out0 loc outDims dstTgt dstBase taskId cOff inIds inDims tasks =
        .ok (nextTaskId, restTasks) →
      ∃ ts tsConsumed stFinal bufF,
        lookupDagConcatInputs vEnv outDims.h outDims.w inIds inDims = some ts ∧
        tasks = tsConsumed ++ restTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnv loc stFinal ∧
        stFinal.readBuf dstTgt = .ok bufF ∧
        (∀ ch' < cOff, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
          let parentPort : MemPort :=
            { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          bufF.getD (parentPort.offset ch' r.val col.val / 2) none = some (prevVal ch' r col)) ∧
        (∀ ch < cConcatSumC inDims, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
          let parentPort : MemPort :=
            { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          bufF.getD (parentPort.offset (cOff + ch) r.val col.val / 2) none =
            some (evalConcatPixel outDims.h outDims.w ts ch r col)) ∧
        (∀ ch (r : Fin outDims.h) (col : Fin outDims.w),
          neNorm (evalConcatPixel outDims.h outDims.w ts ch r col) =
            evalConcatPixel outDims.h outDims.w ts ch r col) ∧
        stFinal.inputs = st.inputs ∧
        ((∀ a sp, dstTgt ≠ .outputSurf a sp) → stFinal.outputs = st.outputs)
  | taskId, cOff, _, [], [], tasks, restTasks, st, buf0, prevVal, _, _, hInv, hRead0, hPrev, hVal => by
    cases hVal
    exact ⟨[], [], st, buf0, rfl, rfl, rfl, rfl, hInv, hRead0, hPrev,
      fun ch hch => by simp [cConcatSumC] at hch, fun _ _ _ => by unfold evalConcatPixel; decide, rfl, fun _ => rfl⟩
  | _, _, _, [], _ :: _, _, _, _, _, _, hlen, _, _, _, _, _ => by cases hlen
  | _, _, _, _ :: _, [], _, _, _, _, _, hlen, _, _, _, _, _ => by cases hlen
  | _, _, _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, hVal => by cases hVal
  | taskId, cOff, nextTaskId, v :: vs, d :: ds, task :: tasks, restTasks, st, buf0, prevVal,
      hlen, hAllD, hInv, hRead0, hPrev, hVal => by
    unfold validateDagMatCConcatRest at hVal
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocV, hVal1⟩ := bind_requireSome_ok hVal; dsimp only at hVal1
    obtain ⟨hDEq, hVal2⟩ := bind_guard_decide hVal1; rcases hDEq.symm with rfl
    obtain ⟨hNormOk, hVal3⟩ := bind_guard_ok hVal2
    obtain ⟨⟨dst, stages⟩, hViewCopy, hVal4⟩ := except_bind_ok_dag hVal3; dsimp only at hVal4
    obtain ⟨hDstEq, hVal5⟩ := bind_guard_ok hVal4
    obtain ⟨_, hDisjAll, hVal6⟩ := except_bind_ok_dag hVal5
    obtain ⟨_, hStageAll, hRestVal⟩ := except_bind_ok_dag hVal6
    have ⟨hcD, hhD, hwD⟩ := hAllD d (List.mem_cons_self ..)
    have ⟨_, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 v srcReg d srcNorm (lookupLoc_mem hLocV)
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
      validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
        ⟨hcD, hhD ▸ hOutPos.2.1, hwD ▸ hOutPos.2.2⟩ (hSrcN hNormOk) hInv.1 hSrcM hViewCopy
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1 with ⟨buf1, hRead1, hElem1⟩
    have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => h) hDisjAll hStageAll hFrame1
    let nextPrev : Nat → Fin outDims.h → Fin outDims.w → UInt16 := fun ch' r col =>
      if ch' < cOff then prevVal ch' r col
      else if h2 : ch' - cOff < d.c then
        t ⟨ch' - cOff, h2⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩
      else 0x0000
    have hNextPrev : ∀ ch' < cOff + d.c, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
        let parentPort : MemPort :=
          { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf1.getD (parentPort.offset ch' r.val col.val / 2) none = some (nextPrev ch' r col) := by
      intro ch' hch' r col
      by_cases hlt : ch' < cOff
      · simp only [nextPrev, hlt, ↓reduceIte]
        exact chw_earlier_chan_preserved hNotL2 hOutPos hDstV hDstEq hRead0 hRead1 hFrame1 hlt (hPrev ch' hlt) r col
      · have hlt2 : ch' - cOff < d.c := by omega
        simp only [nextPrev, hlt, hlt2, ↓reduceIte, ↓reduceDIte]
        rw [memPort_chw_offset_cSub (cOff := cOff) (hge := by omega)]
        exact hElem1 ⟨ch' - cOff, hlt2⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩
    obtain ⟨tsRest, tsConsumedRest, stFinal, bufF, hTsRest, hTasksRest, hNextId, hRunRest, hInvF,
        hReadF, hPrevF, hRestF, hNormRest, hInF, hOutF⟩ :=
      validateDagMatCConcatRest_sound hNotL2 hOutPos (by simpa using hlen)
        (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) hInv1 hRead1 hNextPrev hRestVal
    refine ⟨⟨d, t⟩ :: tsRest, task :: tsConsumedRest, stFinal, bufF,
      by unfold lookupDagConcatInputs; rw [htLookup, hTsRest]; simp [hhD, hwD],
      by simp [hTasksRest], by simp [hNextId]; omega,
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInvF, hReadF,
      fun ch' hch' r col => by simpa [nextPrev, hch'] using hPrevF ch' (by omega) r col,
      ?_, ?_, hInF.trans hOutPres1.1, fun hNoOut =>
        (hOutF hNoOut).trans (hOutPres1.2.1 (fun a sp => (memRegionEquiv_elim hDstEq).1.symm ▸ hNoOut a sp))⟩
    · intro ch hch r col
      dsimp only [cConcatSumC] at hch
      by_cases hlt : ch < d.c
      · rw [evalConcatPixel_cons_lt hlt hhD hwD]
        have h1 := hPrevF (cOff + ch) (by omega) r col
        have hnotLt : ¬(cOff + ch < cOff) := by omega
        have hsub : cOff + ch - cOff = ch := by omega
        simpa [nextPrev, hnotLt, hsub, hlt] using h1
      · rw [evalConcatPixel_cons_ge hlt, show cOff + ch = (cOff + d.c) + (ch - d.c) by omega]
        exact hRestF (ch - d.c) (by omega) r col
    · intro ch r col
      by_cases hlt : ch < d.c
      · rw [evalConcatPixel_cons_lt hlt hhD hwD]; exact hSrcN hNormOk _ _ _
      · rw [evalConcatPixel_cons_ge hlt]; exact hNormRest (ch - d.c) r col

private theorem hwConcat_slice_outside_earlier
    {outDims d : TensorDims} {axis dstBase axOff ch' r' col' : Nat} {dst : MemRegion}
    (hAxis : axis = 2 ∨ axis = 3)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hDPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w)
    (hDC : d.c = outDims.c)
    (hAx2 : axis = 2 → d.w = outDims.w ∧ axOff + d.h ≤ outDims.h)
    (hAx3 : axis = 3 → d.h = outDims.h ∧ axOff % 32 = 0 ∧ axOff + d.w ≤ outDims.w)
    (hBase64 : dstBase % 64 = 0)
    (hSingStr :
      (d.h = 1 → dst.port.rowStride = alignUp (2 * d.w) 64) ∧
      (d.c = 1 → dst.port.chanStride = d.h * dst.port.rowStride))
    (hDstEq : memRegionEquiv d dst {
      target := dst.target
      port := {
        layout := .chw
        base := dstBase + (if axis == 2 then axOff * surfRow outDims else 2 * axOff)
        chanStride := surfPlane outDims
        rowStride := surfRow outDims
      }
    } = true)
    (hCh' : ch' < outDims.c) (hR' : r' < outDims.h) (hCol' : col' < outDims.w)
    (hEarlier : (if axis = 2 then r' else col') < axOff) :
    let parentPort : MemPort :=
      { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
    let b := parentPort.offset ch' r' col'
    b % 2 = 0 ∧
    dst.port.coordOf d.c d.h d.w b = none ∧
    dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := by
  intro parentPort b
  have ⟨_, hDstLay, hDstBase, hDstRowOr, hDstChanOr⟩ := memRegionEquiv_elim hDstEq
  dsimp only at hDstLay hDstBase hDstRowOr hDstChanOr
  have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
  have hp64 : surfPlane outDims % 64 = 0 := surfPlane_dvd_64 outDims
  have hRowGe : 2 * outDims.w ≤ surfRow outDims := alignUp64_ge _
  have hColLt : 2 * col' < surfRow outDims := by omega
  have hbEv : b % 2 = 0 := by
    have h1 : (ch' * surfPlane outDims) % 2 = 0 := by rw [Nat.mul_mod, show surfPlane outDims % 2 = 0 by omega]; simp
    have h2 : (r' * surfRow outDims) % 2 = 0 := by rw [Nat.mul_mod, show surfRow outDims % 2 = 0 by omega]; simp
    dsimp only [b, parentPort, MemPort.offset]; omega
  refine ⟨hbEv, ?_⟩
  have hOfLtBase : b < dst.port.base →
      dst.port.coordOf d.c d.h d.w b = none ∧
      dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := fun hlt =>
    ⟨by unfold MemPort.coordOf; simp [hlt], by unfold MemPort.inWrittenRow; rw [hDstLay]; simp [hlt]⟩
  have hOfYGe : ¬(b < dst.port.base) →
      d.h ≤ (b - dst.port.base) % dst.port.chanStride / dst.port.rowStride →
      dst.port.coordOf d.c d.h d.w b = none ∧
      dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := fun hGeB hYGe => by
    have hNotY : ¬((b - dst.port.base) % dst.port.chanStride / dst.port.rowStride < d.h) := by omega
    refine ⟨by unfold MemPort.coordOf; rw [hDstLay]; simp [hGeB, hNotY], ?_⟩
    unfold MemPort.inWrittenRow; rw [hDstLay]; dsimp only
    split
    · rfl
    · simp [decide_eq_false hNotY]
  have hOfXbGe : ¬(b < dst.port.base) →
      alignUp (2 * d.w) 64 ≤ (b - dst.port.base) % dst.port.chanStride % dst.port.rowStride →
      dst.port.coordOf d.c d.h d.w b = none ∧
      dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := fun hGeB hXbGe => by
    have hRowWGe : 2 * d.w ≤ alignUp (2 * d.w) 64 := alignUp64_ge _
    have hNotX : ¬((b - dst.port.base) % dst.port.chanStride % dst.port.rowStride / 2 < d.w) := by omega
    have hNotRowX : ¬((b - dst.port.base) % dst.port.chanStride % dst.port.rowStride < alignUp (2 * d.w) 64) := by omega
    refine ⟨by unfold MemPort.coordOf; rw [hDstLay]; simp [hGeB, hNotX], ?_⟩
    unfold MemPort.inWrittenRow; rw [hDstLay]; dsimp only
    split
    · rfl
    · simp [decide_eq_false hNotRowX]
  rcases hAxis with rfl | rfl
  · -- axis = 2 (H-concat)
    have ⟨hDW, hAxBound⟩ := hAx2 rfl
    have hrLt : r' < axOff := by simpa using hEarlier
    have hBaseEq : dst.port.base = dstBase + axOff * surfRow outDims := by simpa using hDstBase
    by_cases hCh0 : ch' = 0
    · apply hOfLtBase
      rw [hBaseEq]; dsimp only [b, parentPort, MemPort.offset]; rw [hCh0, Nat.zero_mul, Nat.add_zero]
      have := mul_add_lt_mul hrLt hColLt; omega
    · have hChPos : 0 < ch' := Nat.pos_of_ne_zero hCh0
      have hChanEq : dst.port.chanStride = surfPlane outDims := hDstChanOr.resolve_left (by omega)
      have hRowEq : dst.port.rowStride = surfRow outDims :=
        hDstRowOr.elim (fun hh1 => by rw [hSingStr.1 hh1, hDW]; rfl) id
      have hChMul : ch' * surfPlane outDims = (ch' - 1) * surfPlane outDims + outDims.h * surfRow outDims :=
        (pred_mul_add hChPos).symm
      have hAxLePlane : axOff * surfRow outDims ≤ outDims.h * surfRow outDims :=
        Nat.mul_le_mul_right _ (by omega)
      have hGeB : ¬(b < dst.port.base) := by
        rw [hBaseEq]; dsimp only [b, parentPort, MemPort.offset]; rw [hChMul]; omega
      apply hOfYGe hGeB
      rw [hBaseEq, hChanEq, hRowEq]
      have hRowSub : outDims.h * surfRow outDims + r' * surfRow outDims - axOff * surfRow outDims =
          (outDims.h + r' - axOff) * surfRow outDims := by rw [← Nat.add_mul, ← Nat.sub_mul]
      have hDiff : b - (dstBase + axOff * surfRow outDims) =
          (ch' - 1) * surfPlane outDims + ((outDims.h + r' - axOff) * surfRow outDims + 2 * col') := by
        dsimp only [b, parentPort, MemPort.offset]; rw [hChMul]
        have hA : dstBase + ((ch' - 1) * surfPlane outDims + outDims.h * surfRow outDims) + r' * surfRow outDims + 2 * col' -
            (dstBase + axOff * surfRow outDims) =
            (ch' - 1) * surfPlane outDims + (outDims.h * surfRow outDims + r' * surfRow outDims - axOff * surfRow outDims) + 2 * col' := by omega
        rw [hA, hRowSub]; omega
      have hRemLt : (outDims.h + r' - axOff) * surfRow outDims + 2 * col' < surfPlane outDims :=
        mul_add_lt_mul (by omega) hColLt
      rw [hDiff, (div_mod_linear (a := ch' - 1) hRemLt).2, (div_mod_linear (a := outDims.h + r' - axOff) hColLt).1]; omega
  · -- axis = 3 (W-concat)
    have ⟨hDH, hAxMod, hAxBound⟩ := hAx3 rfl
    have hcolLt : col' < axOff := by simpa using hEarlier
    have hBaseEq : dst.port.base = dstBase + 2 * axOff := by simpa using hDstBase
    have hAlLe : alignUp (2 * d.w) 64 ≤ surfRow outDims - 2 * axOff :=
      alignUp64_le_of_le_dvd (by omega) (by omega)
    let xb := surfRow outDims - 2 * axOff + 2 * col'
    have hXbGe : alignUp (2 * d.w) 64 ≤ xb := by dsimp only [xb]; omega
    have hXbLt : xb < surfRow outDims := by dsimp only [xb]; omega
    by_cases hBoth0 : ch' = 0 ∧ r' = 0
    · apply hOfLtBase
      rw [hBaseEq]; dsimp only [b, parentPort, MemPort.offset]; rw [hBoth0.1, hBoth0.2]; simp; omega
    · by_cases hrPos : 0 < r'
      · have hRowEq : dst.port.rowStride = surfRow outDims := hDstRowOr.resolve_left (by omega)
        have hChanEq : dst.port.chanStride = surfPlane outDims :=
          hDstChanOr.elim (fun hc1 => by rw [hSingStr.2 hc1, hDH, hRowEq]; rfl) id
        have hRMul := (pred_mul_add (s := surfRow outDims) hrPos).symm
        have hGeB : ¬(b < dst.port.base) := by
          rw [hBaseEq]; dsimp only [b, parentPort, MemPort.offset]; rw [hRMul]; omega
        apply hOfXbGe hGeB
        rw [hBaseEq, hChanEq, hRowEq]
        have hDiff : b - (dstBase + 2 * axOff) = ch' * surfPlane outDims + ((r' - 1) * surfRow outDims + xb) := by
          dsimp only [b, parentPort, MemPort.offset, xb]; rw [hRMul]; omega
        have hRemLt : (r' - 1) * surfRow outDims + xb < surfPlane outDims := mul_add_lt_mul (by omega) hXbLt
        rw [hDiff, (div_mod_linear (a := ch') hRemLt).2, (div_mod_linear (a := r' - 1) hXbLt).2]; exact hXbGe
      · have hr0 : r' = 0 := by omega
        have hChPos : 0 < ch' := by omega
        have hChanEq : dst.port.chanStride = surfPlane outDims := hDstChanOr.resolve_left (by omega)
        have hChMul : ch' * surfPlane outDims = (ch' - 1) * surfPlane outDims +
            ((outDims.h - 1) * surfRow outDims + surfRow outDims) := by
          rw [← pred_mul_add hChPos]; unfold surfPlane; rw [← pred_mul_add hOutPos.2.1]
        have hGeB : ¬(b < dst.port.base) := by
          rw [hBaseEq]; dsimp only [b, parentPort, MemPort.offset]; rw [hChMul]; omega
        have hDiff : b - (dstBase + 2 * axOff) =
            (ch' - 1) * surfPlane outDims + ((outDims.h - 1) * surfRow outDims + xb) := by
          dsimp only [b, parentPort, MemPort.offset, xb]; rw [hr0, Nat.zero_mul, Nat.add_zero, hChMul]; omega
        have hRemLt : (outDims.h - 1) * surfRow outDims + xb < surfPlane outDims := mul_add_lt_mul (by omega) hXbLt
        have hmC := (div_mod_linear (a := ch' - 1) hRemLt).2
        by_cases hH1 : d.h = 1
        · apply hOfYGe hGeB
          rw [hBaseEq, hChanEq, hDiff, hmC, hSingStr.1 hH1]
          have hOutH1 : outDims.h = 1 := by omega
          rw [hOutH1, Nat.sub_self, Nat.zero_mul, Nat.zero_add, hH1]
          have hRowWPos : 0 < alignUp (2 * d.w) 64 := Nat.lt_of_lt_of_le (by omega) (alignUp64_ge _)
          exact (Nat.le_div_iff_mul_le hRowWPos).mpr (by simpa using hXbGe)
        · apply hOfXbGe hGeB
          have hRowEq : dst.port.rowStride = surfRow outDims := hDstRowOr.resolve_left hH1
          rw [hBaseEq, hChanEq, hRowEq, hDiff, hmC, (div_mod_linear (a := outDims.h - 1) hXbLt).2]; exact hXbGe

private theorem validateDagMatHwConcatRest_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap} {outDims : TensorDims} {axis : Nat}
    {dstTgt : MemTarget} {dstBase : Nat}
    (hAxis : axis = 2 ∨ axis = 3)
    (hNotL2 : dstTgt ≠ .l2)
    (hBase64 : dstBase % 64 = 0)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) :
    ∀ {taskId axOff nextTaskId : Nat} {inIds : List ValueId} {inDims : List TensorDims}
      {tasks restTasks : List DecodedTask} {st : ProgState}
      {buf0 : Surface UInt16} {prevVal : Fin outDims.c → Fin outDims.h → Fin outDims.w → UInt16},
      inIds.length = inDims.length →
      (∀ d ∈ inDims, 0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ d.c = outDims.c ∧
        (axis = 2 → d.w = outDims.w) ∧ (axis = 3 → d.h = outDims.h)) →
      axOff + hwConcatSumAxis axis inDims ≤ (if axis = 2 then outDims.h else outDims.w) →
      (axis = 3 → wConcatPrefixAligned axOff inDims = true) →
      LiveStateMatch out0 vEnv loc st →
      st.readBuf dstTgt = .ok buf0 →
      (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        (if axis = 2 then r.val else col.val) < axOff →
        let parentPort : MemPort :=
          { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf0.getD (parentPort.offset ch.val r.val col.val / 2) none = some (prevVal ch r col)) →
      validateDagMatHwConcatRest info out0 loc outDims axis dstTgt dstBase taskId axOff inIds inDims tasks =
        .ok (nextTaskId, restTasks) →
      ∃ ts tsConsumed stFinal bufF,
        lookupDagHwConcatInputs vEnv axis outDims inIds inDims = some ts ∧
        tasks = tsConsumed ++ restTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnv loc stFinal ∧
        stFinal.readBuf dstTgt = .ok bufF ∧
        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
          (if axis = 2 then r.val else col.val) < axOff →
          let parentPort : MemPort :=
            { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          bufF.getD (parentPort.offset ch.val r.val col.val / 2) none = some (prevVal ch r col)) ∧
        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
          axOff ≤ (if axis = 2 then r.val else col.val) →
          (if axis = 2 then r.val else col.val) < axOff + hwConcatSumAxis axis inDims →
          let parentPort : MemPort :=
            { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          bufF.getD (parentPort.offset ch.val r.val col.val / 2) none =
            some (evalHwConcatPixel axis outDims ts ch r col ((if axis = 2 then r.val else col.val) - axOff))) ∧
        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) (coord : Nat),
          neNorm (evalHwConcatPixel axis outDims ts ch r col coord) =
            evalHwConcatPixel axis outDims ts ch r col coord) ∧
        stFinal.inputs = st.inputs ∧
        ((∀ a sp, dstTgt ≠ .outputSurf a sp) → stFinal.outputs = st.outputs)
  | taskId, axOff, _, [], [], tasks, restTasks, st, buf0, prevVal, _, _, _, _, hInv, hRead0, hPrev, hVal => by
    cases hVal
    exact ⟨[], [], st, buf0, rfl, rfl, rfl, rfl, hInv, hRead0, hPrev,
      (fun _ _ _ h1 h2 => by simp [hwConcatSumAxis] at h2; omega),
      (fun _ _ _ _ => by unfold evalHwConcatPixel; decide), rfl, fun _ => rfl⟩
  | _, _, _, [], _ :: _, _, _, _, _, _, hlen, _, _, _, _, _, _, _ => by cases hlen
  | _, _, _, _ :: _, [], _, _, _, _, _, hlen, _, _, _, _, _, _, _ => by cases hlen
  | _, _, _, _ :: _, _ :: _, [], _, _, _, _, _, _, _, _, _, _, _, hVal => by cases hVal
  | taskId, axOff, nextTaskId, v :: vs, d :: ds, task :: tasks, restTasks, st, buf0, prevVal,
      hlen, hAllD, hSumLe, hWAlign, hInv, hRead0, hPrev, hVal => by
    unfold validateDagMatHwConcatRest at hVal
    obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocV, hVal1⟩ := bind_requireSome_ok hVal; dsimp only at hVal1
    obtain ⟨hDEq, hVal2⟩ := bind_guard_decide hVal1; rcases hDEq.symm with rfl
    obtain ⟨hNormOk, hVal3⟩ := bind_guard_ok hVal2
    obtain ⟨hNodupB, hVal4⟩ := bind_guard_ok hVal3
    obtain ⟨hCls, hVal5⟩ := bind_guard_kind hVal4
    obtain ⟨⟨dst, stages⟩, hViewCopy, hVal6⟩ := except_bind_ok_dag hVal5; dsimp only at hVal6
    obtain ⟨hDstEq, hVal7⟩ := bind_guard_ok hVal6
    obtain ⟨_, hDisjAll, hVal8⟩ := except_bind_ok_dag hVal7
    obtain ⟨_, hStageAll, hRestVal⟩ := except_bind_ok_dag hVal8
    have ⟨hcD, hhD, hwD, hDC, hDW2, hDH3⟩ := hAllD d (List.mem_cons_self ..)
    have ⟨_, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 v srcReg d srcNorm (lookupLoc_mem hLocV)
    obtain ⟨hDstV, hSingStr, st1, hStepNe, hOuts1, hDstM1, hOutPres1, hTgtPres1, hFrame1⟩ :=
      validateDagNeViewCopy_sound_exact ⟨hcD, hhD, hwD⟩ hInv.1 hSrcM hViewCopy
    rw [show (fun ch r col => neNorm (t ch r col)) = t from
      funext fun ch => funext fun r => funext fun col => hSrcN hNormOk ch r col] at hDstM1
    have hStep1 : Machine.stepTask hwx info totalTasks taskId task st = .ok st1 := by
      unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStepNe
    have hDstTgtEq : dst.target = dstTgt := (memRegionEquiv_elim hDstEq).1
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1 with ⟨buf1, hRead1, hElem1⟩
    have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => h) hDisjAll hStageAll hFrame1
    have hAx2B : axis = 2 → d.w = outDims.w ∧ axOff + d.h ≤ outDims.h := fun h2 => by
      have hSum2 : axOff + (d.h + hwConcatSumAxis 2 ds) ≤ outDims.h := by simpa [h2, hwConcatSumAxis] using hSumLe
      exact ⟨hDW2 h2, by omega⟩
    have hAx3B : axis = 3 → d.h = outDims.h ∧ axOff % 32 = 0 ∧ axOff + d.w ≤ outDims.w := fun h3 => by
      have hSum3 : axOff + (d.w + hwConcatSumAxis 3 ds) ≤ outDims.w := by simpa [h3, hwConcatSumAxis] using hSumLe
      have hWA := hWAlign h3; unfold wConcatPrefixAligned at hWA; simp only [Bool.and_eq_true, beq_iff_eq] at hWA
      exact ⟨hDH3 h3, hWA.1, by omega⟩
    have hPrev1 : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        (if axis = 2 then r.val else col.val) < axOff →
        let parentPort : MemPort :=
          { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf1.getD (parentPort.offset ch.val r.val col.val / 2) none = some (prevVal ch r col) := by
      intro ch r col hEar
      have ⟨hbEv, hCoord, hRow⟩ := hwConcat_slice_outside_earlier hAxis hOutPos ⟨hcD, hhD, hwD⟩ hDC
        hAx2B hAx3B hBase64 (hSingStr (hDstTgtEq.symm ▸ hNotL2))
        (by simpa [hDstTgtEq] using hDstEq) ch.isLt r.isLt col.isLt hEar
      dsimp only
      rw [hTgtPres1 buf0 buf1 (hDstTgtEq.symm ▸ hRead0) (hDstTgtEq.symm ▸ hRead1)
        (hDstTgtEq.symm ▸ hNotL2) _ hbEv hCoord hRow]
      exact hPrev ch r col hEar
    let step := if axis == 2 then d.h else d.w
    let nextPrev : Fin outDims.c → Fin outDims.h → Fin outDims.w → UInt16 := fun ch r col =>
      if (if axis = 2 then r.val else col.val) < axOff then prevVal ch r col
      else if h2 : axis = 2 then
        if hlt : r.val - axOff < d.h then
          t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val - axOff, hlt⟩ ⟨col.val, (hDW2 h2).symm ▸ col.isLt⟩
        else 0x0000
      else
        have h3 : axis = 3 := hAxis.resolve_left h2
        if hlt : col.val - axOff < d.w then
          t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val, (hDH3 h3).symm ▸ r.isLt⟩ ⟨col.val - axOff, hlt⟩
        else 0x0000
    have hNextPrev : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        (if axis = 2 then r.val else col.val) < axOff + step →
        let parentPort : MemPort :=
          { layout := .chw, base := dstBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf1.getD (parentPort.offset ch.val r.val col.val / 2) none = some (nextPrev ch r col) := by
      intro ch r col hLtStep
      by_cases hEar : (if axis = 2 then r.val else col.val) < axOff
      · simp only [nextPrev, hEar, ↓reduceIte]; exact hPrev1 ch r col hEar
      · simp only [nextPrev, hEar, ↓reduceIte]
        rcases hAxis with rfl | rfl
        · simp only [↓reduceDIte, step, beq_self_eq_true, ↓reduceIte] at hEar hLtStep ⊢
          have hlt : r.val - axOff < d.h := by omega
          simp only [hlt, ↓reduceDIte]
          have hOffEq : (MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val =
              (MemPort.mk .chw (dstBase + axOff * surfRow outDims) (surfPlane outDims) (surfRow outDims)).offset
                ch.val (r.val - axOff) col.val := by
            simp only [MemPort.offset]
            have hmul : axOff * surfRow outDims + (r.val - axOff) * surfRow outDims = r.val * surfRow outDims := by
              rw [← Nat.add_mul, Nat.add_sub_cancel' (by omega)]
            omega
          rw [hOffEq]; exact hElem1 ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val - axOff, hlt⟩ ⟨col.val, (hDW2 rfl).symm ▸ col.isLt⟩
        · simp only [show ((3 : Nat) = 2) = False by decide, ↓reduceDIte, step,
            show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hEar hLtStep ⊢
          have hlt : col.val - axOff < d.w := by omega
          simp only [hlt, ↓reduceDIte]
          have hOffEq : (MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val =
              (MemPort.mk .chw (dstBase + 2 * axOff) (surfPlane outDims) (surfRow outDims)).offset
                ch.val r.val (col.val - axOff) := by simp only [MemPort.offset]; omega
          rw [hOffEq]; exact hElem1 ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val, (hDH3 rfl).symm ▸ r.isLt⟩ ⟨col.val - axOff, hlt⟩
    have hSumRest : (axOff + step) + hwConcatSumAxis axis ds ≤ (if axis = 2 then outDims.h else outDims.w) := by
      rcases hAxis with rfl | rfl <;> simp [hwConcatSumAxis, step] at hSumLe ⊢ <;> omega
    have hWAlignRest : axis = 3 → wConcatPrefixAligned (axOff + step) ds = true := fun h3 => by
      have hWA := hWAlign h3; unfold wConcatPrefixAligned at hWA
      simp only [Bool.and_eq_true] at hWA; simpa [step, h3] using hWA.2
    obtain ⟨tsRest, tsConsumedRest, stFinal, bufF, hTsRest, hTasksRest, hNextId, hRunRest, hInvF,
        hReadF, hPrevF, hRestF, hNormRest, hInF, hOutF⟩ :=
      validateDagMatHwConcatRest_sound (hwx := hwx) (totalTasks := totalTasks)
        hAxis hNotL2 hBase64 hOutPos (by simpa using hlen)
        (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) hSumRest hWAlignRest hInv1 hRead1 hNextPrev hRestVal
    have hEvalCur : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) (coord : Nat),
        evalHwConcatPixel axis outDims (⟨d, t⟩ :: tsRest) ch r col coord =
        if h2 : axis = 2 then
          if hlt : coord < d.h then
            t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨coord, hlt⟩ ⟨col.val, (hDW2 h2).symm ▸ col.isLt⟩
          else evalHwConcatPixel axis outDims tsRest ch r col (coord - d.h)
        else
          have h3 : axis = 3 := hAxis.resolve_left h2
          if hlt : coord < d.w then
            t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val, (hDH3 h3).symm ▸ r.isLt⟩ ⟨coord, hlt⟩
          else evalHwConcatPixel axis outDims tsRest ch r col (coord - d.w) := by
      intro ch r col coord
      conv => lhs; unfold evalHwConcatPixel
      rcases hAxis with rfl | rfl
      · simp only [↓reduceIte, ↓reduceDIte]
        by_cases hlt : coord < d.h
        · simp [hlt, hDC, hDW2 rfl]
        · simp [hlt]
      · simp only [↓reduceIte, show ((3 : Nat) = 2) = False by decide, ↓reduceDIte]
        by_cases hlt : coord < d.w
        · simp [hlt, hDC, hDH3 rfl]
        · simp [hlt]
    refine ⟨⟨d, t⟩ :: tsRest, task :: tsConsumedRest, stFinal, bufF, ?_, by simp [hTasksRest],
      by simp [hNextId]; omega,
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInvF, hReadF,
      fun ch r col hEar => by simpa [nextPrev, hEar] using hPrevF ch r col (by omega),
      ?_, ?_, hInF.trans hOutPres1.1, fun hNoOut =>
        (hOutF hNoOut).trans (hOutPres1.2.1 (fun a sp => hDstTgtEq.symm ▸ hNoOut a sp))⟩
    · unfold lookupDagHwConcatInputs; rw [htLookup, hTsRest]
      rcases hAxis with rfl | rfl <;> simp [hDC, hDW2, hDH3]
    · intro ch r col hGe hLt
      rw [hEvalCur]
      by_cases hInCur : (if axis = 2 then r.val else col.val) < axOff + step
      · have h1 := hPrevF ch r col hInCur
        have hNotEar : ¬((if axis = 2 then r.val else col.val) < axOff) := by omega
        rcases hAxis with rfl | rfl
        · simp only [↓reduceDIte, ↓reduceIte, step, beq_self_eq_true] at hGe hInCur hNotEar h1 ⊢
          have hlt : r.val - axOff < d.h := by omega
          simpa [nextPrev, hNotEar, hlt] using h1
        · simp only [show ((3 : Nat) = 2) = False by decide, ↓reduceDIte, step,
            show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hGe hInCur hNotEar h1 ⊢
          have hlt : col.val - axOff < d.w := by omega
          simpa [nextPrev, hNotEar, hlt] using h1
      · have h2 := hRestF ch r col (by omega) (by
          rcases hAxis with rfl | rfl <;> simp [hwConcatSumAxis, step] at hLt ⊢ <;> omega)
        rcases hAxis with rfl | rfl
        · simp only [↓reduceDIte, ↓reduceIte, step, beq_self_eq_true] at hGe hInCur h2 ⊢
          simpa [show ¬(r.val - axOff < d.h) by omega, show r.val - (axOff + d.h) = r.val - axOff - d.h by omega] using h2
        · simp only [show ((3 : Nat) = 2) = False by decide, ↓reduceDIte, step,
            show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hGe hInCur h2 ⊢
          simpa [show ¬(col.val - axOff < d.w) by omega, show col.val - (axOff + d.w) = col.val - axOff - d.w by omega] using h2
    · intro ch r col coord
      rw [hEvalCur]
      rcases hAxis with rfl | rfl
      · simp only [↓reduceDIte]
        split
        · exact hSrcN hNormOk _ _ _
        · exact hNormRest ch r col _
      · simp only [show ((3 : Nat) = 2) = False by decide, ↓reduceDIte]
        split
        · exact hSrcN hNormOk _ _ _
        · exact hNormRest ch r col _

-- ============================================================================
-- 3b. SOK Channel-Split Dense Conv Soundness (Pattern 1A & Pattern 1B)
-- ============================================================================

/-- Every collected SOK output slice `(r, sd, c0)` is valid and matches the corresponding
    channel slice `[c0, c0 + sd.c)` of `fullOutT` in `st`. -/
def SokSlicesMatch (st : ProgState) (outDims : TensorDims) (fullOutT : Tensor UInt16 outDims)
    (slices : List (MemRegion × TensorDims × Nat)) : Prop :=
  ∀ r sd c0, (r, sd, c0) ∈ slices →
    ∃ (hH : sd.h = outDims.h) (hW : sd.w = outDims.w) (_hC : 0 < sd.c) (hBound : c0 + sd.c ≤ outDims.c),
      RegionValid r sd ∧
      RegionMatches st r sd (fun ch row col =>
        fullOutT ⟨c0 + ch.val, by have := ch.isLt; omega⟩
          ⟨row.val, hH ▸ row.isLt⟩
          ⟨col.val, hW ▸ col.isLt⟩)

/-- Contiguous partition of channel interval `[lo, hi)` by a list of SOK slices. -/
def SokPartition : Nat → Nat → List (MemRegion × TensorDims × Nat) → Prop
  | lo, hi, [] => lo = hi
  | lo, hi, (_, sd, c0) :: rest =>
    c0 = lo ∧ 0 < sd.c ∧ c0 + sd.c ≤ hi ∧ SokPartition (c0 + sd.c) hi rest

private theorem array_extract_3d_getD {α : Type} (arr : Array α) (d : α)
    {outC inC taps cOff dc ch ci tp : Nat}
    (hSz : arr.size = outC * inC * taps) (hBound : cOff + dc ≤ outC)
    (hCh : ch < dc) (hCi : ci < inC) (hTp : tp < taps) :
    (arr.extract (cOff * inC * taps) ((cOff + dc) * inC * taps)).getD ((ch * inC + ci) * taps + tp) d =
    arr.getD (((cOff + ch) * inC + ci) * taps + tp) d := by
  have hHi : (cOff + dc) * inC * taps ≤ arr.size := by
    rw [hSz]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hBound)
  have hSub : (cOff + dc) * inC * taps - cOff * inC * taps = dc * inC * taps := by
    have h1 : (cOff + dc) * inC * taps = cOff * inC * taps + dc * inC * taps := by rw [Nat.add_mul, Nat.add_mul]
    omega
  have hIdxLt : (ch * inC + ci) * taps + tp < dc * inC * taps :=
    mul_add_lt_mul (mul_add_lt_mul hCh hCi) hTp
  have hOffEq : cOff * inC * taps + ((ch * inC + ci) * taps + tp) = ((cOff + ch) * inC + ci) * taps + tp := by
    simp only [Nat.add_mul]; omega
  rw [array_extract_getD arr _ _ _ d hHi (by omega), hOffEq]

private theorem sokSlicesMatch_cons_frame
    {st st1 : ProgState} {outDims : TensorDims} {fullOutT : Tensor UInt16 outDims}
    {acc : List (MemRegion × TensorDims × Nat)} {dst : MemRegion} {dc cOff taskId : Nat}
    {stages : List L2Range} {sliceLoc allLoc : LiveLocMap}
    (hDcPos : 0 < dc) (hDcBound : cOff + dc ≤ outDims.c)
    (hDstV : RegionValid dst { outDims with c := dc })
    (hDstM : RegionMatches st1 dst { outDims with c := dc } (fun ch row col =>
      fullOutT ⟨cOff + ch.val, by have hChLt : ch.val < dc := ch.isLt; omega⟩ ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩))
    (hAccM : SokSlicesMatch st outDims fullOutT acc)
    (hSliceLoc : ∀ r sd c0, (r, sd, c0) ∈ acc → (0, r, sd, true) ∈ sliceLoc)
    (hSub : ∀ e ∈ sliceLoc, e ∈ allLoc)
    (hDisj : checkDisjointAll dst { outDims with c := dc } taskId allLoc = .ok ())
    (hStage : checkStageDisjointAll stages taskId allLoc = .ok ())
    (hFrame : ∀ (reg : MemRegion) (dr : TensorDims) (t : Tensor UInt16 dr),
      RegionValid reg dr → RegionMatches st reg dr t →
      regionDisjointFromWrite dst { outDims with c := dc } reg dr = true →
      (reg.target = .l2 → ∀ r ∈ stages,
        r.disjoint { lo := reg.port.base, hi := reg.port.base + reg.port.extent dr.c dr.h dr.w } = true) →
      RegionMatches st1 reg dr t) :
    SokSlicesMatch st1 outDims fullOutT ((dst, { outDims with c := dc }, cOff) :: acc) := by
  intro r sd c0 hm
  rcases List.mem_cons.mp hm with heq | hm'
  · cases heq; exact ⟨rfl, rfl, hDcPos, hDcBound, hDstV, hDstM⟩
  · obtain ⟨hsh, hsw, hsc, hsb, hrv, hrm⟩ := hAccM r sd c0 hm'
    have hInAll := hSub _ (hSliceLoc r sd c0 hm')
    exact ⟨hsh, hsw, hsc, hsb, hrv,
      hFrame r sd _ hrv hrm (checkDisjointAll_elim hDisj 0 r sd true hInAll)
        (checkStageDisjointAll_elim hStage 0 r sd true hInAll)⟩

private theorem sok_done_return
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {outDims : TensorDims} {fullOutT : Tensor UInt16 outDims}
    {vEnv : DagEnv} {baseLoc : LiveLocMap} {forbidOutputSurf : Bool}
    {cOff taskId nextTaskId : Nat} {acc slices : List (MemRegion × TensorDims × Nat)}
    {tasks remTasks : List DecodedTask} {st : ProgState} {errMsg : String}
    (hInv : LiveStateMatch out0 vEnv baseLoc st)
    (hAccM : SokSlicesMatch st outDims fullOutT acc)
    (hPart : SokPartition 0 cOff acc.reverse)
    (hVal : (if (cOff == outDims.c && decide (acc.length ≥ 2)) = true then
      Except.ok (acc.reverse, taskId, tasks) else Except.error errMsg) = Except.ok (slices, nextTaskId, remTasks)) :
    ∃ tsConsumed stFinal,
      tasks = tsConsumed ++ remTasks ∧
      nextTaskId = taskId + tsConsumed.length ∧
      Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
      LiveStateMatch out0 vEnv baseLoc stFinal ∧
      SokSlicesMatch stFinal outDims fullOutT slices ∧
      SokPartition 0 outDims.c slices ∧
      stFinal.inputs = st.inputs ∧
      (forbidOutputSurf = true → stFinal.outputs = st.outputs) := by
  split at hVal
  · rename_i hDone
    simp only [Except.ok.injEq, Prod.mk.injEq] at hVal; rcases hVal with ⟨rfl, rfl, rfl⟩
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hDone
    exact ⟨[], st, rfl, rfl, rfl, hInv, fun r sd c0 hm => hAccM r sd c0 (List.mem_reverse.mp hm),
      hDone.1 ▸ hPart, rfl, fun _ => rfl⟩
  · cases hVal

private theorem sok_recover_src
    {out0 : ValidatedSurface} {vEnv : DagEnv} {baseLoc : LiveLocMap} {st : ProgState}
    {inDims : TensorDims} {srcReg : MemRegion} {t : Tensor UInt16 inDims}
    (hInv : LiveStateMatch out0 vEnv baseLoc st)
    (hSrcInBase : ∃ inId srcNorm, (inId, srcReg, inDims, srcNorm) ∈ baseLoc ∧
      lookupDagVal vEnv inId = some ⟨inDims, t⟩) :
    RegionMatches st srcReg inDims t := by
  rcases hSrcInBase with ⟨inId, srcNorm, hSrcMem, hSrcLu⟩
  have ⟨_, t', ht'Lu, hSrcM', _⟩ := hInv.2 inId srcReg inDims srcNorm hSrcMem
  rw [hSrcLu] at ht'Lu
  have htEq : t = t' := eq_of_heq (Sigma.mk.inj (Option.some.inj ht'Lu)).2
  exact htEq ▸ hSrcM'

private theorem sokPartition_snoc :
    ∀ {lo mid hi : Nat} {xs : List (MemRegion × TensorDims × Nat)} {r : MemRegion} {sd : TensorDims},
      SokPartition lo mid xs → 0 < sd.c → mid + sd.c = hi →
      SokPartition lo hi (xs ++ [(r, sd, mid)])
  | lo, mid, hi, [], _, _, hP, hc, hEq => by
    dsimp only [SokPartition] at hP ⊢; subst hP; exact ⟨rfl, hc, by omega, hEq⟩
  | lo, mid, hi, (r0, sd0, c0) :: rest, r, sd, ⟨h1, h2, h3, hRest⟩, hc, hEq =>
    ⟨h1, h2, by omega, sokPartition_snoc hRest hc hEq⟩

private theorem sokPartition_mem_of_lt :
    ∀ {lo hi : Nat} {xs : List (MemRegion × TensorDims × Nat)} {ch : Nat},
      SokPartition lo hi xs → lo ≤ ch → ch < hi →
      ∃ r sd c0, (r, sd, c0) ∈ xs ∧ c0 ≤ ch ∧ ch < c0 + sd.c
  | _, _, [], _, hP, hLo, hHi => by dsimp only [SokPartition] at hP; omega
  | _, _, (r0, sd0, c0) :: rest, ch, ⟨h1, h2, h3, hRest⟩, hLo, hHi => by
    by_cases hlt : ch < c0 + sd0.c
    · exact ⟨r0, sd0, c0, List.mem_cons_self .., by omega, hlt⟩
    · obtain ⟨r, sd, c, hm, hL, hU⟩ := sokPartition_mem_of_lt hRest (by omega) hHi
      exact ⟨r, sd, c, List.mem_cons_of_mem _ hm, hL, hU⟩

private theorem forIn_except_guard_list {α : Type} (p : α → Bool) (msg : α → String)
    (xs : List α)
    (hOk : forIn xs () (fun x _ => do guardOk (p x) (msg x); pure (ForInStep.yield ())) = .ok ()) :
    ∀ x ∈ xs, p x = true :=
  fun x hm => guardOk_ok_dag (forIn_list_except_unit hOk x hm)

private theorem shiftBiasWordsList?_props {sh : UInt16} :
    ∀ {ws us : List UInt16}, shiftBiasWordsList? sh ws = some us →
      us.length = ws.length ∧
      ∀ i (hi : i < ws.length), shiftBiasWord? sh ws[i] = us[i]?
  | [], _, h => by cases h; exact ⟨rfl, fun _ hi => absurd hi (by simp)⟩
  | w :: ws, us, h => by
    unfold shiftBiasWordsList? at h
    cases hw : shiftBiasWord? sh w with
    | none => simp [hw] at h
    | some u =>
      cases hws : shiftBiasWordsList? sh ws with
      | none => simp [hw, hws] at h
      | some us' =>
        simp only [hw, hws, Option.some.injEq] at h; subst h
        have ⟨hlen, hget⟩ := shiftBiasWordsList?_props hws
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with | zero => exact hw | succ i' => exact hget i' (by simpa using hi)

private theorem shiftBiasWordsList?_of_forall {sh : UInt16} :
    ∀ {ws : List UInt16} {f : Nat → UInt16},
      (∀ i (hi : i < ws.length), shiftBiasWord? sh ws[i] = some (f i)) →
      ∃ us : List UInt16, shiftBiasWordsList? sh ws = some us ∧
        us.length = ws.length ∧
        ∀ i, i < ws.length → us[i]? = some (f i)
  | [], _, _ => ⟨[], rfl, rfl, fun _ hi => absurd hi (by simp)⟩
  | w :: ws, f, hall => by
    have h0 : shiftBiasWord? sh w = some (f 0) := hall 0 (by simp)
    obtain ⟨us', hws, hlen, hget⟩ := shiftBiasWordsList?_of_forall (ws := ws) (f := fun j => f (j + 1))
      fun j hj => hall (j + 1) (by simpa using hj)
    refine ⟨f 0 :: us', by unfold shiftBiasWordsList?; simp [h0, hws], by simp [hlen], fun i hi => ?_⟩
    cases i with | zero => rfl | succ i' => exact hget i' (by simpa using hi)

private theorem effectiveConvBias?_slice {cout cOff dc : Nat}
    {bias? : Option (Array UInt16)} {act : ConvActDesc} {effBias? : Option (Array UInt16)}
    (hEff : effectiveConvBias? cout bias? act = some effBias?)
    (hBSz : ∀ b, bias? = some b → b.size = cout)
    (hBound : cOff + dc ≤ cout) :
    ∃ sliceEffBias?,
      effectiveConvBias? dc (bias?.map fun b => b.extract cOff (cOff + dc)) act = some sliceEffBias? ∧
      ∀ ch, ch < dc →
        (match (generalizing := false) sliceEffBias? with | none => 0x0000 | some b => b.getD ch 0x0000) =
        (match (generalizing := false) effBias? with | none => 0x0000 | some b => b.getD (cOff + ch) 0x0000) := by
  unfold effectiveConvBias? at hEff ⊢
  cases hSh : act.inputShift? with
  | none =>
    simp only [hSh, Option.some.injEq] at hEff ⊢; subst hEff
    refine ⟨bias?.map fun b => b.extract cOff (cOff + dc), rfl, fun ch hch => ?_⟩
    cases hbi : bias? with
    | none => rfl
    | some b =>
      simp only [Option.map_some]
      exact array_extract_getD b cOff (cOff + dc) ch 0x0000 (by have := hBSz b hbi; omega) (by omega)
  | some sh =>
    simp only [hSh] at hEff ⊢
    cases hFin : f16IsFinite sh with
    | false => simp [hFin] at hEff
    | true =>
      simp only [hFin, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEff ⊢
      cases hbi : bias? with
      | none =>
        simp only [hbi, Option.map_none, Option.some.injEq] at hEff ⊢; subst hEff
        refine ⟨some (Array.replicate dc sh), rfl, fun ch hch => ?_⟩
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hch, show cOff + ch < cout by omega, ↓reduceIte]
      | some b =>
        have hBSz' := hBSz b hbi
        simp only [hbi, Option.map_some, hBSz', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hEff ⊢
        cases hList : shiftBiasWordsList? sh b.toList with
        | none => simp [hList] at hEff
        | some fullUs =>
          simp only [hList, Option.map_some, Option.some.injEq] at hEff; subst hEff
          have ⟨hFullLen, hFullGet⟩ := shiftBiasWordsList?_props hList
          let bSlice := b.extract cOff (cOff + dc)
          have hSliceSz : bSlice.size = dc := by dsimp only [bSlice]; rw [Array.size_extract]; omega
          have hSliceLen : bSlice.toList.length = dc := by simpa using hSliceSz
          have hSliceAll : ∀ i (hi : i < bSlice.toList.length),
              shiftBiasWord? sh bSlice.toList[i] = some (fullUs.getD (cOff + i) 0x0000) := by
            intro i hi
            have hElem : bSlice.toList[i] = b.toList[cOff + i]'(by rw [Array.length_toList]; omega) := by
              have h1 : bSlice.getD i 0x0000 = b.getD (cOff + i) 0x0000 :=
                array_extract_getD b cOff (cOff + dc) i 0x0000 (by omega) (by omega)
              simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega : i < bSlice.size),
                Array.getElem?_eq_getElem (by omega : cOff + i < b.size), Option.getD_some] at h1
              exact h1
            rw [hElem]
            have hlt : cOff + i < fullUs.length := by rw [hFullLen, Array.length_toList]; omega
            have hfg := hFullGet (cOff + i) (by rw [Array.length_toList]; omega)
            rw [List.getElem?_eq_getElem hlt] at hfg
            simpa [List.getD_eq_getElem?_getD, hlt] using hfg
          obtain ⟨sliceUs, hSliceList, _, hSliceUsGet⟩ := shiftBiasWordsList?_of_forall hSliceAll
          have hSliceBne : (bSlice.size != dc) = false := by simp [hSliceSz]
          simp only [bSlice] at hSliceBne hSliceList
          simp only [hSliceBne, Bool.false_eq_true, ↓reduceIte, hSliceList, Option.map_some]
          refine ⟨some sliceUs.toArray, rfl, fun ch hch => ?_⟩
          have h2l : cOff + ch < fullUs.length := by rw [hFullLen, Array.length_toList]; omega
          simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray,
            hSliceUsGet ch (by omega), Option.getD_some,
            List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2l]

private theorem collectSokConvSlices_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {effBias? : Option (Array UInt16)}
    {srcReg : MemRegion} {vEnv : DagEnv} {baseLoc : LiveLocMap} {forbidOutputSurf : Bool}
    {t : Tensor UInt16 inDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (_hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hSy : sy = 1 ∨ sy = 2) (hSx : sx = 1 ∨ sx = 2) (hActV : act.Valid)
    (hEff : effectiveConvBias? outDims.c bias? act = some effBias?)
    (hWSz : weights.size = outDims.c * inDims.c * (kh * kw))
    (hBSz : ∀ b, bias? = some b → b.size = outDims.c)
    (hSrcInBase : ∃ inId srcNorm, (inId, srcReg, inDims, srcNorm) ∈ baseLoc ∧
      lookupDagVal vEnv inId = some ⟨inDims, t⟩) :
    let taps := kh * kw
    let readIn (ch y x : Nat) : UInt16 :=
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
      else 0x0000
    let weightAt (oc ci tp : Nat) : UInt16 :=
      weights.getD ((oc * inDims.c + ci) * taps + tp) 0x0000
    let biasAt (oc : Nat) : UInt16 :=
      match (generalizing := false) effBias? with
      | none => 0x0000
      | some b => b.getD oc 0x0000
    let fullOutT : Tensor UInt16 outDims := fun ch row col =>
      act.eval (evalNeConvPixel inDims.h inDims.w inDims.c kh kw sy sx pt pl false
        readIn weightAt biasAt ch.val row.val col.val)
    ∀ (tasks : List DecodedTask) {cOff taskId nextTaskId : Nat}
      {acc slices : List (MemRegion × TensorDims × Nat)}
      {sliceLoc : LiveLocMap} {remTasks : List DecodedTask} {st : ProgState},
      LiveStateMatch out0 vEnv baseLoc st →
      SokSlicesMatch st outDims fullOutT acc →
      SokPartition 0 cOff acc.reverse →
      (∀ r sd c0, (r, sd, c0) ∈ acc → (0, r, sd, true) ∈ sliceLoc) →
      collectSokConvSlices hwx info out0 totalTasks inDims outDims kh kw sy sx pt pl
        weights bias? act srcReg baseLoc cOff taskId tasks acc sliceLoc forbidOutputSurf =
        .ok (slices, nextTaskId, remTasks) →
      ∃ tsConsumed stFinal,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnv baseLoc stFinal ∧
        SokSlicesMatch stFinal outDims fullOutT slices ∧
        SokPartition 0 outDims.c slices ∧
        stFinal.inputs = st.inputs ∧
        (forbidOutputSurf = true → stFinal.outputs = st.outputs) := by
  intro taps readIn weightAt biasAt fullOutT tasks
  induction tasks with
  | nil =>
    intro cOff taskId nextTaskId acc slices sliceLoc remTasks st hInv hAccM hPart _ hVal
    unfold collectSokConvSlices at hVal
    by_cases hGe : cOff ≥ outDims.c
    · simp only [hGe, ↓reduceIte] at hVal; exact sok_done_return hInv hAccM hPart hVal
    · simp only [hGe, ↓reduceIte] at hVal; cases hVal
  | cons task rest ih =>
    intro cOff taskId nextTaskId acc slices sliceLoc remTasks st hInv hAccM hPart hSliceLoc hVal
    unfold collectSokConvSlices at hVal
    by_cases hGe : cOff ≥ outDims.c
    · simp only [hGe, ↓reduceIte] at hVal; exact sok_done_return hInv hAccM hPart hVal
    · simp only [hGe, ↓reduceIte] at hVal
      obtain ⟨hNodupB, hVal1⟩ := bind_guard_ok hVal
      obtain ⟨hCls, hVal2⟩ := bind_guard_kind hVal1
      obtain ⟨⟨_, _, _, dc, _, _⟩, _, hVal3⟩ := except_bind_ok_dag hVal2; dsimp only at hVal3
      obtain ⟨hDcOk, hVal4⟩ := bind_guard_ok hVal3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hDcOk; rcases hDcOk with ⟨hDcPos, hDcBound⟩
      obtain ⟨⟨dst, stages⟩, hConv, hVal5⟩ := except_bind_ok_dag hVal4; dsimp only at hVal5
      let sliceOutDims : TensorDims := { outDims with c := dc }
      obtain ⟨hNoOutF, hVal6⟩ := guardForbidOutputSurf_ok hVal5
      obtain ⟨_, hDisjAll, hVal7⟩ := except_bind_ok_dag hVal6
      obtain ⟨_, hStageAll, hRecVal⟩ := except_bind_ok_dag hVal7
      have hSrcM' := sok_recover_src hInv hSrcInBase
      obtain ⟨sliceEffBias?, hSliceEff, hSliceChEq⟩ := effectiveConvBias?_slice hEff hBSz hDcBound
      obtain ⟨hDstV, st1, hStepNeConv, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
        validateDagNeConv_sound (isDw := false) (outDims := sliceOutDims) (hx := 1) (vy := 1) (edgePad := false)
          ⟨hDcPos, hOutPos.2.1, hOutPos.2.2⟩ hSy hSx (fun hc => by cases hc) hActV
          (by simpa [Nat.mul_one] using hSliceEff) hInv.1 hSrcM' hConv
      have hStep1 : Machine.stepTask hwx info totalTasks taskId task st = .ok st1 := by
        unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStepNeConv
      have hSliceTensorEq :
          (fun (ch : Fin sliceOutDims.c) (row : Fin sliceOutDims.h) (col : Fin sliceOutDims.w) =>
            let qy := row.val / 1; let py := row.val % 1; let qx := col.val / 1; let px := col.val % 1
            let lane := (ch.val * 1 + py) * 1 + px
            act.eval (evalNeConvPixel inDims.h inDims.w (if false then 1 else inDims.c) kh kw sy sx pt pl false
              readIn
              (fun _ ci tp => (weights.extract (cOff * inDims.c * taps) ((cOff + dc) * inDims.c * taps)).getD
                ((lane * (if false then 1 else inDims.c) + ci) * taps + tp) 0x0000)
              (fun _ => match (generalizing := false) sliceEffBias? with | none => 0x0000 | some b => b.getD lane 0x0000)
              ch.val qy qx false)) =
          (fun (ch : Fin sliceOutDims.c) (row : Fin sliceOutDims.h) (col : Fin sliceOutDims.w) =>
            fullOutT ⟨cOff + ch.val, by have hChLt : ch.val < dc := ch.isLt; omega⟩ ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩) := by
        funext ch row col
        dsimp only [fullOutT]
        simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero, Bool.false_eq_true, ↓reduceIte]
        apply congrArg act.eval
        have hShift :
            evalNeConvPixel inDims.h inDims.w inDims.c kh kw sy sx pt pl false
              readIn (fun oc ci tp => weightAt (cOff + oc) ci tp) (fun oc => biasAt (cOff + oc))
              ch.val row.val col.val =
            evalNeConvPixel inDims.h inDims.w inDims.c kh kw sy sx pt pl false
              readIn weightAt biasAt (cOff + ch.val) row.val col.val := rfl
        rw [← hShift]
        apply evalNeConvPixel_congr
        · exact hSliceChEq ch.val ch.isLt
        · intro ci hci tp htp _; dsimp only [weightAt]; rw [array_extract_3d_getD weights 0x0000 hWSz hDcBound ch.isLt hci htp]
        · intro _ _; exact Iff.rfl
        · intro _ _; exact Iff.rfl
        · intro _ _ _ _ _ _; rfl
      have hDstM1' : RegionMatches st1 dst sliceOutDims (fun ch row col =>
          fullOutT ⟨cOff + ch.val, by have hChLt : ch.val < dc := ch.isLt; omega⟩ ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩) := by
        rcases hDstM1 with ⟨buf1, hRead1, hElem1⟩
        exact ⟨buf1, hRead1, fun ch row col =>
          (hElem1 ch row col).trans (congrArg some (congrFun (congrFun (congrFun hSliceTensorEq ch) row) col))⟩
      have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => List.mem_append_right _ h) hDisjAll hStageAll hFrame1
      have hAccM1 := sokSlicesMatch_cons_frame hDcPos hDcBound hDstV hDstM1' hAccM hSliceLoc
        (fun _ h => List.mem_append_left _ h) hDisjAll hStageAll hFrame1
      have hPart1 : SokPartition 0 (cOff + dc) ((dst, sliceOutDims, cOff) :: acc).reverse := by
        rw [List.reverse_cons]; exact sokPartition_snoc hPart hDcPos rfl
      have hSliceLoc1 : ∀ r sd c0, (r, sd, c0) ∈ (dst, sliceOutDims, cOff) :: acc →
          (0, r, sd, true) ∈ (0, dst, sliceOutDims, true) :: sliceLoc := fun r sd c0 hm => by
        rcases List.mem_cons.mp hm with heq | hm'
        · cases heq; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hSliceLoc r sd c0 hm')
      obtain ⟨tsRest, stFinal, hTasksRest, hNextId, hRunRest, hInvF, hSlicesF, hPartF, hInF, hOutF⟩ :=
        ih hInv1 hAccM1 hPart1 hSliceLoc1 hRecVal
      exact ⟨task :: tsRest, stFinal, by simp [hTasksRest], by simp [hNextId]; omega,
        by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
        hInvF, hSlicesF, hPartF, hInF.trans hOutPres1.1,
        fun hF => (hOutF hF).trans (hOutPres1.2.1 (hNoOutF hF))⟩

private theorem foldQuantBiasesExact_size
    {storedScales biasWords : Array UInt16} {scalePexp bShift : Nat}
    {forcedShift? : Option Nat} {folded : Array UInt16}
    (hFold : Vane.Quant.foldQuantBiasesExact storedScales scalePexp biasWords forcedShift? =
      .ok (bShift, folded)) :
    folded.size = biasWords.size := by
  unfold Vane.Quant.foldQuantBiasesExact at hFold
  dsimp only at hFold
  have hRet : ∀ (b : Bool) (n : Nat) (arr : Array (Option UInt16)) (msg : String),
      (if b = true then Except.ok (n, arr.map (·.getD 0x0000)) else Except.error msg) = .ok (bShift, folded) →
      arr.size = biasWords.size → folded.size = biasWords.size := by
    intro b n arr msg hEq hSz
    cases b
    · cases hEq
    · simp only [↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hEq
      rcases hEq with ⟨_, rfl⟩; simp [hSz]
  split at hFold; · cases hFold
  split at hFold; · cases hFold
  split at hFold; · cases hFold
  split at hFold; · cases hFold
  cases forcedShift? with
  | none => dsimp only at hFold; exact hRet _ _ _ _ hFold (by simp)
  | some fs =>
    dsimp only at hFold
    split at hFold; · cases hFold
    exact hRet _ _ _ _ hFold (by simp)

private theorem collectSokQuantConvSlices_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {inDims outDims : TensorDims} {kh kw pt pl : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)}
    {forcedBShift? : Option Nat} {act : ConvActDesc}
    {srcReg : MemRegion} {vEnv : DagEnv} {baseLoc : LiveLocMap} {forbidOutputSurf : Bool}
    {t : Tensor UInt16 inDims} {fullOutT : Tensor UInt16 outDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hActV : act.Valid)
    (hQWValid : qWeights.Valid outDims.c inDims.c (kh * kw))
    (hBSz : ∀ b, bias? = some b → b.size = outDims.c)
    (hEvalQ : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act t = some fullOutT)
    (hForced : match (generalizing := false) qWeights, bias? with
      | .int _ _ storedScales scalePexp _ fbs?, some b =>
        ∃ bShift folded,
          Vane.Quant.foldQuantBiasesExact storedScales scalePexp b fbs? = .ok (bShift, folded) ∧
          forcedBShift? = some bShift
      | _, _ => forcedBShift? = none)
    (hSrcInBase : ∃ inId srcNorm, (inId, srcReg, inDims, srcNorm) ∈ baseLoc ∧
      lookupDagVal vEnv inId = some ⟨inDims, t⟩) :
    ∀ (tasks : List DecodedTask) {cOff taskId nextTaskId : Nat}
      {acc slices : List (MemRegion × TensorDims × Nat)}
      {sliceLoc : LiveLocMap} {remTasks : List DecodedTask} {st : ProgState},
      LiveStateMatch out0 vEnv baseLoc st →
      SokSlicesMatch st outDims fullOutT acc →
      SokPartition 0 cOff acc.reverse →
      (∀ r sd c0, (r, sd, c0) ∈ acc → (0, r, sd, true) ∈ sliceLoc) →
      collectSokQuantConvSlices hwx info out0 totalTasks inDims outDims kh kw pt pl
        qWeights bias? forcedBShift? act srcReg baseLoc cOff taskId tasks acc sliceLoc forbidOutputSurf =
        .ok (slices, nextTaskId, remTasks) →
      ∃ tsConsumed stFinal,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnv baseLoc stFinal ∧
        SokSlicesMatch stFinal outDims fullOutT slices ∧
        SokPartition 0 outDims.c slices ∧
        stFinal.inputs = st.inputs ∧
        (forbidOutputSurf = true → stFinal.outputs = st.outputs) := by
  intro tasks
  induction tasks with
  | nil =>
    intro cOff taskId nextTaskId acc slices sliceLoc remTasks st hInv hAccM hPart _ hVal
    unfold collectSokQuantConvSlices at hVal
    by_cases hGe : cOff ≥ outDims.c
    · simp only [hGe, ↓reduceIte] at hVal; exact sok_done_return hInv hAccM hPart hVal
    · simp only [hGe, ↓reduceIte] at hVal; cases hVal
  | cons task rest ih =>
    intro cOff taskId nextTaskId acc slices sliceLoc remTasks st hInv hAccM hPart hSliceLoc hVal
    unfold collectSokQuantConvSlices at hVal
    by_cases hGe : cOff ≥ outDims.c
    · simp only [hGe, ↓reduceIte] at hVal; exact sok_done_return hInv hAccM hPart hVal
    · simp only [hGe, ↓reduceIte] at hVal
      obtain ⟨hNodupB, hVal1⟩ := bind_guard_ok hVal
      obtain ⟨hCls, hVal2⟩ := bind_guard_kind hVal1
      obtain ⟨⟨_, _, _, dc, _, _⟩, _, hVal3⟩ := except_bind_ok_dag hVal2; dsimp only at hVal3
      obtain ⟨hDcOk, hVal4⟩ := bind_guard_ok hVal3
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hDcOk; rcases hDcOk with ⟨hDcPos, hDcBound⟩
      obtain ⟨⟨dst, stages⟩, hConv, hVal5⟩ := except_bind_ok_dag hVal4; dsimp only at hVal5
      let sliceOutDims : TensorDims := { outDims with c := dc }
      obtain ⟨hNoOutF, hVal6⟩ := guardForbidOutputSurf_ok hVal5
      obtain ⟨_, hDisjAll, hVal7⟩ := except_bind_ok_dag hVal6
      obtain ⟨_, hStageAll, hRecVal⟩ := except_bind_ok_dag hVal7
      have hSrcM' := sok_recover_src hInv hSrcInBase
      let taps := kh * kw
      let qSlice := sliceQuantConvWeights qWeights cOff dc inDims.c taps forcedBShift?
      let bSlice? := bias?.map fun b => b.extract cOff (cOff + dc)
      let sliceOutT : Tensor UInt16 sliceOutDims := fun ch row col =>
        fullOutT ⟨cOff + ch.val, by have hChLt : ch.val < dc := ch.isLt; omega⟩ ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩
      have hSliceEval : evalNeConvQuantTensor inDims sliceOutDims kh kw pt pl qSlice bSlice? act t =
          some sliceOutT := by
        cases hQW : qWeights with
        | pal wWidth pal codes =>
          rw [hQW] at hEvalQ hQWValid
          rcases hQWValid with ⟨_, _, _, hCSz, _⟩
          unfold evalNeConvQuantTensor at hEvalQ ⊢
          simp only [qSlice, sliceQuantConvWeights, bSlice?, hQW, Option.some.injEq] at hEvalQ ⊢
          funext ch row col; dsimp only [sliceOutT]; rw [← hEvalQ]; dsimp only
          have hBiasShift :
              (match Option.map (fun b => b.extract cOff (cOff + dc)) bias? with
               | none => (0x0000 : UInt16) | some b => b.getD ch.val 0x0000) =
              (match (generalizing := false) bias? with
               | none => 0x0000 | some b => b.getD (cOff + ch.val) 0x0000) := by
            cases hbi : bias? with
            | none => rfl
            | some b =>
              have hbLen : b.size = outDims.c := hBSz b hbi
              have hChLt : ch.val < dc := ch.isLt
              simpa [Option.map_some] using array_extract_getD b cOff (cOff + dc) ch.val 0x0000 (by omega) (by omega)
          apply congrArg act.eval
          have hSh :
              evalNeConvPixel inDims.h inDims.w inDims.c kh kw 1 1 pt pl false
                (fun c y x => if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
                (fun oc ci tp => pal.getD (codes.getD (((cOff + oc) * inDims.c + ci) * (kh * kw) + tp) 0).toNat 0x0000)
                (fun oc => match (generalizing := false) bias? with | none => 0x0000 | some b => b.getD (cOff + oc) 0x0000)
                ch.val row.val col.val =
              evalNeConvPixel inDims.h inDims.w inDims.c kh kw 1 1 pt pl false
                (fun c y x => if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
                (fun oc ci tp => pal.getD (codes.getD ((oc * inDims.c + ci) * (kh * kw) + tp) 0).toNat 0x0000)
                (fun oc => match (generalizing := false) bias? with | none => 0x0000 | some b => b.getD oc 0x0000)
                (cOff + ch.val) row.val col.val := rfl
          refine Eq.trans ?_ hSh
          apply evalNeConvPixel_congr
          · exact hBiasShift
          · intro ci hci tp htp _; rw [array_extract_3d_getD codes 0 hCSz hDcBound ch.isLt hci htp]
          · intro _ _; exact Iff.rfl
          · intro _ _; exact Iff.rfl
          · intro _ _ _ _ _ _; rfl
        | int wKind codes storedScales scalePexp zeroPoints? fbs? =>
          rw [hQW] at hEvalQ hQWValid hForced
          rcases hQWValid with ⟨_, hCSz, hScSz, _, _, hZpSz, _⟩
          let scSlice := if storedScales.size > 1 then storedScales.extract cOff (cOff + dc) else storedScales
          have hScAt : ∀ (ch : Fin sliceOutDims.c),
              (if scSlice.size == 1 then scSlice.getD 0 0x3c00 else scSlice.getD ch.val 0x3c00) =
              (if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD (cOff + ch.val) 0x3c00) := by
            intro ch; have hChLt : ch.val < dc := ch.isLt
            rcases hScSz with h1 | hEq
            · have hEqS : scSlice = storedScales := by dsimp only [scSlice]; simp [h1]
              rw [hEqS, h1]; rfl
            · by_cases hgt : storedScales.size > 1
              · have hEx : scSlice = storedScales.extract cOff (cOff + dc) := by dsimp only [scSlice]; simp [hgt]
                have hExSz : scSlice.size = dc := by rw [hEx, Array.size_extract]; omega
                simp only [beq_false_of_ne (show storedScales.size ≠ 1 by omega), Bool.false_eq_true, ↓reduceIte]
                by_cases hdc1 : dc = 1
                · have hch0 : ch.val = 0 := by omega
                  rw [hExSz]; simp only [hdc1, beq_self_eq_true, ↓reduceIte, hEx, hch0, Nat.add_zero]
                  exact array_extract_getD storedScales cOff (cOff + 1) 0 0x3c00 (by omega) (by omega)
                · rw [beq_false_of_ne (show scSlice.size ≠ 1 by omega)]
                  simp only [Bool.false_eq_true, ↓reduceIte, hEx]
                  exact array_extract_getD storedScales cOff (cOff + dc) ch.val 0x3c00 (by omega) (by omega)
              · have h1 : storedScales.size = 1 := by omega
                have hEqS : scSlice = storedScales := by dsimp only [scSlice]; simp [h1]
                rw [hEqS, h1]; rfl
          have hZpAt : ∀ (ch : Fin sliceOutDims.c),
              (match Option.map (fun zps => zps.extract cOff (cOff + dc)) zeroPoints? with
               | none => (0 : UInt8) | some zps => zps.getD ch.val 0) =
              (match (generalizing := false) zeroPoints? with
               | none => 0 | some zps => zps.getD (cOff + ch.val) 0) := by
            intro ch
            cases hzp : zeroPoints? with
            | none => rfl
            | some zps =>
              have hLen : zps.size = outDims.c := hZpSz zps hzp
              have hChLt : ch.val < dc := ch.isLt
              simpa [Option.map_some] using array_extract_getD zps cOff (cOff + dc) ch.val 0 (by omega) (by omega)
          have hHasZP : (zeroPoints?.map fun zps => zps.extract cOff (cOff + dc)).isSome = zeroPoints?.isSome := by
            cases zeroPoints? <;> rfl
          cases hbi : bias? with
          | none =>
            rw [hbi] at hEvalQ; unfold evalNeConvQuantTensor at hEvalQ ⊢
            simp only [qSlice, sliceQuantConvWeights, bSlice?, hQW, hbi, Option.map_none, Option.some.injEq] at hEvalQ ⊢
            funext ch row col; dsimp only [sliceOutT]; rw [← hEvalQ, hHasZP]; dsimp only
            apply congrArg act.eval
            refine Eq.trans ?_ (rfl : evalNeConvQuantIntPixel inDims.h inDims.w inDims.c kh kw pt pl wKind zeroPoints?.isSome false
              scalePexp 0 false
              (fun c y x => if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
              (fun oc ci tp => codes.getD (((cOff + oc) * inDims.c + ci) * (kh * kw) + tp) 0)
              (fun oc => match (generalizing := false) zeroPoints? with | none => 0 | some zps => zps.getD (cOff + oc) 0)
              (fun oc => if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD (cOff + oc) 0x3c00)
              (fun _ => 0x0000) ch.val row.val col.val = _)
            apply evalNeConvQuantIntPixel_congr
            · intro hc; cases hc
            · exact hScAt ch
            · intro _ _ _ _; exact Iff.rfl
            · intro ci hci ky hky kx hkx _ _
              congr 1; congr 1
              · exact array_extract_3d_getD codes 0 hCSz hDcBound ch.isLt hci (mul_add_lt_mul hky hkx)
              · exact hZpAt ch
          | some b =>
            rw [hbi] at hEvalQ hForced; rcases hForced with ⟨bShift, folded, hFold, hFbsEq⟩
            have hbLen : b.size = outDims.c := hBSz b hbi
            have hFoldSl := foldQuantBiasesExact_slice hFold hDcPos (by omega : cOff + dc ≤ b.size)
            have hFoldedSz : folded.size = outDims.c := by rw [foldQuantBiasesExact_size hFold, hbLen]
            unfold evalNeConvQuantTensor at hEvalQ ⊢
            simp only [qSlice, sliceQuantConvWeights, bSlice?, hQW, hbi, Option.map_some, hFold, hFbsEq] at hEvalQ ⊢
            rw [hFoldSl]; simp only [Option.some.injEq] at hEvalQ ⊢
            funext ch row col; dsimp only [sliceOutT]; rw [← hEvalQ, hHasZP]; dsimp only
            apply congrArg act.eval
            refine Eq.trans ?_ (rfl : evalNeConvQuantIntPixel inDims.h inDims.w inDims.c kh kw pt pl wKind zeroPoints?.isSome true
              scalePexp bShift false
              (fun c y x => if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
              (fun oc ci tp => codes.getD (((cOff + oc) * inDims.c + ci) * (kh * kw) + tp) 0)
              (fun oc => match (generalizing := false) zeroPoints? with | none => 0 | some zps => zps.getD (cOff + oc) 0)
              (fun oc => if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD (cOff + oc) 0x3c00)
              (fun oc => folded.getD (cOff + oc) 0x0000) ch.val row.val col.val = _)
            apply evalNeConvQuantIntPixel_congr
            · intro _; have hChLt : ch.val < dc := ch.isLt
              exact array_extract_getD folded cOff (cOff + dc) ch.val 0x0000 (by omega) (by omega)
            · exact hScAt ch
            · intro _ _ _ _; exact Iff.rfl
            · intro ci hci ky hky kx hkx _ _
              congr 1; congr 1
              · exact array_extract_3d_getD codes 0 hCSz hDcBound ch.isLt hci (mul_add_lt_mul hky hkx)
              · exact hZpAt ch
      obtain ⟨hDstV, st1, hStepNeConv, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
        validateDagNeConvQuant_sound (outDims := sliceOutDims)
          ⟨hDcPos, hOutPos.2.1, hOutPos.2.2⟩ hActV hSliceEval hInv.1 hSrcM' hConv
      have hStep1 : Machine.stepTask hwx info totalTasks taskId task st = .ok st1 := by
        unfold Machine.stepTask; simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStepNeConv
      have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => List.mem_append_right _ h) hDisjAll hStageAll hFrame1
      have hAccM1 := sokSlicesMatch_cons_frame hDcPos hDcBound hDstV hDstM1 hAccM hSliceLoc
        (fun _ h => List.mem_append_left _ h) hDisjAll hStageAll hFrame1
      have hPart1 : SokPartition 0 (cOff + dc) ((dst, sliceOutDims, cOff) :: acc).reverse := by
        rw [List.reverse_cons]; exact sokPartition_snoc hPart hDcPos rfl
      have hSliceLoc1 : ∀ r sd c0, (r, sd, c0) ∈ (dst, sliceOutDims, cOff) :: acc →
          (0, r, sd, true) ∈ (0, dst, sliceOutDims, true) :: sliceLoc := fun r sd c0 hm => by
        rcases List.mem_cons.mp hm with heq | hm'
        · cases heq; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (hSliceLoc r sd c0 hm')
      obtain ⟨tsRest, stFinal, hTasksRest, hNextId, hRunRest, hInvF, hSlicesF, hPartF, hInF, hOutF⟩ :=
        ih hInv1 hAccM1 hPart1 hSliceLoc1 hRecVal
      exact ⟨task :: tsRest, stFinal, by simp [hTasksRest], by simp [hNextId]; omega,
        by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
        hInvF, hSlicesF, hPartF, hInF.trans hOutPres1.1,
        fun hF => (hOutF hF).trans (hOutPres1.2.1 (hNoOutF hF))⟩

private theorem checkSokZeroCopy_sound
    {st : ProgState} {outDims : TensorDims} {fullOutT : Tensor UInt16 outDims}
    {taskId : Nat} {slices : List (MemRegion × TensorDims × Nat)} {parentReg : MemRegion}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hSlicesM : SokSlicesMatch st outDims fullOutT slices)
    (hPart : SokPartition 0 outDims.c slices)
    (hVal : checkSokZeroCopy outDims taskId slices = .ok parentReg) :
    RegionValid parentReg outDims ∧ RegionMatches st parentReg outDims fullOutT := by
  unfold checkSokZeroCopy at hVal
  cases slices with
  | nil => cases hVal
  | cons s0 rest =>
    rcases s0 with ⟨dst0, d0, c0⟩
    obtain ⟨hc0, hVal1⟩ := bind_guard_beq hVal; subst hc0
    obtain ⟨hLay0, hVal2⟩ := bind_guard_layout hVal1
    obtain ⟨_, _, hVal3⟩ := except_bind_ok_dag hVal2
    obtain ⟨hEq0, hVal4⟩ := bind_guard_ok hVal3
    obtain ⟨_, hFor, hPure⟩ := except_bind_ok_dag hVal4
    simp only [pure, Except.pure, Except.ok.injEq] at hPure; subst hPure
    have hAllRest := forIn_except_guard_list
      (fun x : MemRegion × TensorDims × Nat =>
        memRegionEquiv x.2.1 x.1 {
          target := dst0.target
          port := { layout := .chw, base := dst0.port.base + x.2.2 * surfPlane outDims,
                    chanStride := surfPlane outDims, rowStride := surfRow outDims }
        })
      (fun x => s!"DAG validator (task {taskId}): SOK zero-copy slice at c={x.2.2} region mismatch")
      rest hFor
    obtain ⟨_, _, _, _, hDst0V, ⟨buf, hRead0, _⟩⟩ := hSlicesM dst0 d0 0 (List.mem_cons_self ..)
    refine ⟨regionValid_canonChw hOutPos (regionValid_base_dvd_64 hDst0V hLay0),
      ⟨buf, hRead0, fun ch row col => ?_⟩⟩
    obtain ⟨r, sd, cJ, hm, hcLo, hcHi⟩ := sokPartition_mem_of_lt hPart (Nat.zero_le ch.val) ch.isLt
    obtain ⟨hsdh, hsdw, _, _, _, hSliceM⟩ := hSlicesM r sd cJ hm
    have hEqJ : memRegionEquiv sd r {
        target := dst0.target
        port := { layout := .chw, base := dst0.port.base + cJ * surfPlane outDims,
                  chanStride := surfPlane outDims, rowStride := surfRow outDims }
      } = true := by
      rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; simpa using hEq0
      · exact hAllRest (r, sd, cJ) hm'
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hEqJ) hSliceM with ⟨buf', hRead', hElem'⟩
    have hBufEq : buf' = buf := Except.ok.inj (hRead'.symm.trans hRead0); subst hBufEq
    have hChAdd : cJ + (ch.val - cJ) = ch.val := by omega
    rw [← hChAdd, memPort_chw_offset_cShift]
    have h1 := hElem' ⟨ch.val - cJ, by omega⟩ ⟨row.val, hsdh.symm ▸ row.isLt⟩ ⟨col.val, hsdw.symm ▸ col.isLt⟩
    have hChEq : (⟨cJ + (ch.val - cJ), by omega⟩ : Fin outDims.c) = ch := Fin.ext hChAdd
    simpa [hChEq] using h1

private theorem sokMatCopy_slices_frame
    {st st1 : ProgState} {outDims : TensorDims} {fullOutT : Tensor UInt16 outDims}
    {restSlices : List (MemRegion × TensorDims × Nat)} {dst : MemRegion} {d : TensorDims}
    {stages : List L2Range} {taskId : Nat} {baseLoc : LiveLocMap}
    (hSlicesM : ∀ r sd cJ, (r, sd, cJ) ∈ restSlices →
      ∃ (hH : sd.h = outDims.h) (hW : sd.w = outDims.w) (_hC : 0 < sd.c) (hBound : cJ + sd.c ≤ outDims.c),
        RegionValid r sd ∧
        RegionMatches st r sd (fun ch row col =>
          fullOutT ⟨cJ + ch.val, by have := ch.isLt; omega⟩ ⟨row.val, hH ▸ row.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩))
    (hDisj : checkDisjointAll dst d taskId ((restSlices.map fun (r, sd, _) => (0, r, sd, true)) ++ baseLoc) = .ok ())
    (hStage : checkStageDisjointAll stages taskId ((restSlices.map fun (r, sd, _) => (0, r, sd, true)) ++ baseLoc) = .ok ())
    (hFrame : ∀ (reg : MemRegion) (dr : TensorDims) (t : Tensor UInt16 dr),
      RegionValid reg dr → RegionMatches st reg dr t →
      regionDisjointFromWrite dst d reg dr = true →
      (reg.target = .l2 → ∀ r ∈ stages,
        r.disjoint { lo := reg.port.base, hi := reg.port.base + reg.port.extent dr.c dr.h dr.w } = true) →
      RegionMatches st1 reg dr t) :
    SokSlicesMatch st1 outDims fullOutT restSlices := by
  intro r sd cJ hm
  obtain ⟨hsh, hsw, hsc, hsb, hrv, hrm⟩ := hSlicesM r sd cJ hm
  have hInAll : (0, r, sd, true) ∈ (restSlices.map fun (r, sd, _) => (0, r, sd, true)) ++ baseLoc :=
    List.mem_append_left _ (List.mem_map.mpr ⟨(r, sd, cJ), hm, rfl⟩)
  exact ⟨hsh, hsw, hsc, hsb, hrv,
    hFrame r sd _ hrv hrm (checkDisjointAll_elim hDisj 0 r sd true hInAll)
      (checkStageDisjointAll_elim hStage 0 r sd true hInAll)⟩

private theorem validateSokMatCopiesRest_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {baseLoc : LiveLocMap} {outDims : TensorDims}
    {parentTgt : MemTarget} {parentBase : Nat} {forbidOutputSurf : Bool}
    {fullOutT : Tensor UInt16 outDims}
    (hNotL2 : parentTgt ≠ .l2)
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hFullNorm : TensorNormed outDims fullOutT) :
    ∀ {taskId cOff nextTaskId : Nat}
      {slices : List (MemRegion × TensorDims × Nat)}
      {tasks remTasks : List DecodedTask} {st : ProgState} {buf0 : Surface UInt16},
      LiveStateMatch out0 vEnv baseLoc st →
      SokSlicesMatch st outDims fullOutT slices →
      SokPartition cOff outDims.c slices →
      st.readBuf parentTgt = .ok buf0 →
      (∀ ch' (_hch' : ch' < cOff) (hcLt : ch' < outDims.c) (row : Fin outDims.h) (col : Fin outDims.w),
        let parentPort : MemPort :=
          { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf0.getD (parentPort.offset ch' row.val col.val / 2) none =
          some (fullOutT ⟨ch', hcLt⟩ row col)) →
      validateSokMatCopiesRest info out0 baseLoc outDims parentTgt parentBase
        taskId slices tasks forbidOutputSurf = .ok (nextTaskId, remTasks) →
      ∃ tsConsumed stFinal bufF,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnv baseLoc stFinal ∧
        stFinal.readBuf parentTgt = .ok bufF ∧
        (∀ (ch : Fin outDims.c) (row : Fin outDims.h) (col : Fin outDims.w),
          let parentPort : MemPort :=
            { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          bufF.getD (parentPort.offset ch.val row.val col.val / 2) none =
            some (fullOutT ch row col)) ∧
        stFinal.inputs = st.inputs ∧
        (forbidOutputSurf = true → stFinal.outputs = st.outputs)
  | taskId, cOff, _, [], tasks, remTasks, st, buf0, hInv, _, hPart, hRead0, hPrev, hVal => by
    cases hVal
    dsimp only [SokPartition] at hPart
    exact ⟨[], st, buf0, rfl, rfl, rfl, hInv, hRead0,
      fun ch row col => hPrev ch.val (hPart ▸ ch.isLt) ch.isLt row col, rfl, fun _ => rfl⟩
  | _, _, _, _ :: _, [], _, _, _, _, _, _, _, _, hVal => by cases hVal
  | taskId, cOff, nextTaskId, (srcReg, d, c0) :: restSlices, task :: restTasks, remTasks, st, buf0,
      hInv, hSlicesM, ⟨hc0Eq, hdcPos, hdcBound, hPartRest⟩, hRead0, hPrev, hVal => by
    subst hc0Eq
    unfold validateSokMatCopiesRest at hVal
    obtain ⟨⟨dst, stages⟩, hViewCopy, hVal1⟩ := except_bind_ok_dag hVal; dsimp only at hVal1
    obtain ⟨hNoOutF, hVal2⟩ := guardForbidOutputSurf_ok hVal1
    obtain ⟨hDstEq, hVal3⟩ := bind_guard_ok hVal2
    obtain ⟨_, hDisjAll, hVal4⟩ := except_bind_ok_dag hVal3
    obtain ⟨_, hStageAll, hRestVal⟩ := except_bind_ok_dag hVal4
    obtain ⟨hdh, hdw, _, _, _, hSrcM⟩ := hSlicesM srcReg d c0 (List.mem_cons_self ..)
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
      validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
        ⟨hdcPos, hdh ▸ hOutPos.2.1, hdw ▸ hOutPos.2.2⟩ (fun _ _ _ => hFullNorm _ _ _) hInv.1 hSrcM hViewCopy
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1 with ⟨buf1, hRead1, hElem1⟩
    have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => List.mem_append_right _ h) hDisjAll hStageAll hFrame1
    have hSlicesM1 := sokMatCopy_slices_frame (fun r sd cJ hm => hSlicesM r sd cJ (List.mem_cons_of_mem _ hm))
      hDisjAll hStageAll hFrame1
    have hPrev1 : ∀ ch' (hch' : ch' < c0 + d.c) (hcLt : ch' < outDims.c)
        (row : Fin outDims.h) (col : Fin outDims.w),
        let parentPort : MemPort :=
          { layout := .chw, base := parentBase, chanStride := surfPlane outDims, rowStride := surfRow outDims }
        buf1.getD (parentPort.offset ch' row.val col.val / 2) none = some (fullOutT ⟨ch', hcLt⟩ row col) := by
      intro ch' hch' hcLt row col
      by_cases hlt : ch' < c0
      · exact chw_earlier_chan_preserved hNotL2 hOutPos hDstV hDstEq hRead0 hRead1 hFrame1 hlt
          (hPrev ch' hlt hcLt) row col
      · have hChAdd : c0 + (ch' - c0) = ch' := by omega
        dsimp only; rw [memPort_chw_offset_cSub (cOff := c0) (hge := by omega)]
        have h1 := hElem1 ⟨ch' - c0, by omega⟩ ⟨row.val, hdh.symm ▸ row.isLt⟩ ⟨col.val, hdw.symm ▸ col.isLt⟩
        have hChEq : (⟨c0 + (ch' - c0), by omega⟩ : Fin outDims.c) = ⟨ch', hcLt⟩ := Fin.ext hChAdd
        simpa [hChEq] using h1
    obtain ⟨tsConsumedRest, stFinal, bufF, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hElemF,
        hInF, hOutF⟩ :=
      validateSokMatCopiesRest_sound hNotL2 hOutPos hFullNorm hInv1 hSlicesM1 hPartRest hRead1 hPrev1 hRestVal
    exact ⟨task :: tsConsumedRest, stFinal, bufF, by simp [hTasksRest], by simp [hNextId]; omega,
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInvF, hReadF, hElemF, hInF.trans hOutPres1.1,
      fun hF => (hOutF hF).trans (hOutPres1.2.1 (hNoOutF hF))⟩

private theorem validateSokMatCopies_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {baseLoc : LiveLocMap} {outDims : TensorDims}
    {slices : List (MemRegion × TensorDims × Nat)}
    {taskId nextTaskId : Nat} {tasks remTasks : List DecodedTask}
    {st : ProgState} {parentReg : MemRegion} {forbidOutputSurf : Bool}
    {fullOutT : Tensor UInt16 outDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hFullNorm : TensorNormed outDims fullOutT)
    (hInv : LiveStateMatch out0 vEnv baseLoc st)
    (hSlicesM : SokSlicesMatch st outDims fullOutT slices)
    (hPart : SokPartition 0 outDims.c slices)
    (hVal : validateSokMatCopies info out0 baseLoc outDims slices taskId tasks forbidOutputSurf =
      .ok (parentReg, nextTaskId, remTasks)) :
    RegionValid parentReg outDims ∧
    ∃ tsConsumed stFinal,
      tasks = tsConsumed ++ remTasks ∧
      nextTaskId = taskId + tsConsumed.length ∧
      Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
      LiveStateMatch out0 vEnv baseLoc stFinal ∧
      RegionMatches stFinal parentReg outDims fullOutT ∧
      stFinal.inputs = st.inputs ∧
      (forbidOutputSurf = true → stFinal.outputs = st.outputs) := by
  unfold validateSokMatCopies at hVal
  cases slices with
  | nil => cases hVal
  | cons s0 restSlices =>
    rcases s0 with ⟨srcReg0, d0, c0⟩
    cases tasks with
    | nil => cases hVal
    | cons task0 restTasks =>
      obtain ⟨hc0, hVal1⟩ := bind_guard_beq hVal; subst hc0
      obtain ⟨⟨dst0, stages0⟩, hView0, hVal2⟩ := except_bind_ok_dag hVal1; dsimp only at hVal2
      obtain ⟨hNoOutF, hVal3⟩ := guardForbidOutputSurf_ok hVal2
      obtain ⟨hLay0, hVal4⟩ := bind_guard_layout hVal3
      obtain ⟨hNotL2B, hVal5⟩ := bind_guard_ok hVal4
      have hNotL2 : dst0.target ≠ .l2 := fun hEq => by rw [hEq] at hNotL2B; cases hNotL2B
      obtain ⟨hDst0Eq, hVal6⟩ := bind_guard_ok hVal5
      obtain ⟨_, hDisj0, hVal7⟩ := except_bind_ok_dag hVal6
      obtain ⟨_, hStage0, hVal8⟩ := except_bind_ok_dag hVal7
      obtain ⟨⟨nextTaskId', remTasks'⟩, hRestMat, hPure⟩ := except_bind_ok_dag hVal8
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
      rcases hPure with ⟨hParentEq, rfl, rfl⟩
      rcases hPart with ⟨_, hd0Pos, _, hPartRest⟩
      obtain ⟨hd0h, hd0w, _, _, _, hSrcM0⟩ := hSlicesM srcReg0 d0 0 (List.mem_cons_self ..)
      obtain ⟨hDst0V, st1, hStep0, hOuts1, hDstM0, hOutPres0, hFrame0⟩ :=
        validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
          ⟨hd0Pos, hd0h ▸ hOutPos.2.1, hd0w ▸ hOutPos.2.2⟩ (fun _ _ _ => hFullNorm _ _ _) hInv.1 hSrcM0 hView0
      rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDst0Eq) hDstM0 with ⟨buf1, hRead1, hElem0⟩
      have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => List.mem_append_right _ h) hDisj0 hStage0 hFrame0
      have hSlicesM1 := sokMatCopy_slices_frame (fun r sd cJ hm => hSlicesM r sd cJ (List.mem_cons_of_mem _ hm))
        hDisj0 hStage0 hFrame0
      have hPrev0 : ∀ ch' (hch' : ch' < 0 + d0.c) (hcLt : ch' < outDims.c)
          (row : Fin outDims.h) (col : Fin outDims.w),
          let parentPort : MemPort :=
            { layout := .chw, base := dst0.port.base, chanStride := surfPlane outDims, rowStride := surfRow outDims }
          buf1.getD (parentPort.offset ch' row.val col.val / 2) none = some (fullOutT ⟨ch', hcLt⟩ row col) :=
        fun ch' hch' _ row col => by
          simpa using hElem0 ⟨ch', by omega⟩ ⟨row.val, hd0h.symm ▸ row.isLt⟩ ⟨col.val, hd0w.symm ▸ col.isLt⟩
      obtain ⟨tsConsumedRest, stFinal, bufF, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hElemF,
          hInF, hOutF⟩ :=
        validateSokMatCopiesRest_sound hNotL2 hOutPos hFullNorm hInv1 hSlicesM1 hPartRest hRead1 hPrev0 hRestMat
      refine ⟨hParentEq ▸ regionValid_canonChw hOutPos (regionValid_base_dvd_64 hDst0V hLay0),
        task0 :: tsConsumedRest, stFinal, by simp [hTasksRest], by simp [hNextId]; omega,
        by simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]; exact hRunRest,
        hInvF, hParentEq ▸ ⟨bufF, hReadF, hElemF⟩, hInF.trans hOutPres0.1,
        fun hF => (hOutF hF).trans (hOutPres0.2.1 (hNoOutF hF))⟩

/-- General continuation-passing soundness of `validateDagStepsWithCont` (supporting zero-copy and
    materialized `cSlice`/`cConcat`, Pattern 1A/1B SOK channel-split dense `.neConv`, and
    `forbidOutputSurf` preservation of `stFinal.outputs = st.outputs`). -/
theorem validateDagStepsWithCont_sound {α : Type}
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {lastUse : ValueId → Nat}
    {finish : Nat → List DecodedTask → LiveLocMap → Except String α}
    {forbidOutputSurf : Bool} :
    ∀ {nodeIdx taskId : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
      {nodes : List DagAneNode} {tasks : List DecodedTask}
      {loc : LiveLocMap} {st : ProgState} {res : α},
      DagNodesValid sEnv nodes sEnvOut →
      (∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) →
      LiveStateMatch out0 vEnv loc st →
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
        nodeIdx taskId nodes tasks loc forbidOutputSurf = .ok res →
      ∃ vEnvFinal stFinal tsConsumed remTasks nextTaskId locFinal,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        evalDagNodes vEnv nodes = some vEnvFinal ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnvFinal locFinal stFinal ∧
        finish nextTaskId remTasks locFinal = .ok res ∧
        stFinal.inputs = st.inputs ∧
        (forbidOutputSurf = true → stFinal.outputs = st.outputs)
  | _, taskId, _, _, vEnv, [], tasks, loc, st, _, _, _, hInv, hVal => by
    unfold validateDagStepsWithCont at hVal
    exact ⟨vEnv, st, [], tasks, taskId, loc, rfl, rfl, rfl, rfl, hInv, hVal, rfl, fun _ => rfl⟩
  | nodeIdx, taskId, sEnv, sEnvOut, vEnv, nd :: nds, tasks, loc, st, res,
      ⟨hndV, hrestV⟩, hDom, hInv, hVal => by
    have hSingleStep : ∀ {t0 : DecodedTask} {ts0 : List DecodedTask},
        tasks = t0 :: ts0 →
        (do
          let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd t0 loc forbidOutputSurf
          validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
            (nodeIdx + 1) (taskId + 1) nds ts0 loc' forbidOutputSurf) = .ok res →
        ∃ vEnvFinal stFinal tsConsumed remTasks nextTaskId locFinal,
          tasks = tsConsumed ++ remTasks ∧
          nextTaskId = taskId + tsConsumed.length ∧
          evalDagNodes vEnv (nd :: nds) = some vEnvFinal ∧
          Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
          LiveStateMatch out0 vEnvFinal locFinal stFinal ∧
          finish nextTaskId remTasks locFinal = .ok res ∧
          stFinal.inputs = st.inputs ∧
          (forbidOutputSurf = true → stFinal.outputs = st.outputs) := by
      intro t0 ts0 hTasksEq hDo
      obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hDo
      obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ :=
        validateDagStep_sound hndV hDom hInv hStepVal
      obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
          hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
        validateDagStepsWithCont_sound hrestV hDom' hInv' hRestVal
      exact ⟨vEnvF, stF, t0 :: tsRest, remTasks, nextTaskId, locF,
        by simp [hTasksEq, hTasksR], by simp [hNextId]; omega,
        by simp [evalDagNodes, hEv1, hEvRest],
        by simp [Machine.runTasksFrom, hRun1, hRunRest, bind, Except.bind],
        hInvF, hFin, hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
    have hSokFinish : ∀ {fullOutT : Tensor UInt16 nd.outDims}
        {tsConv afterConvTasks : List DecodedTask} {stConv : ProgState} {afterConvId : Nat}
        {slices : List (MemRegion × TensorDims × Nat)},
        0 < nd.outDims.c ∧ 0 < nd.outDims.h ∧ 0 < nd.outDims.w →
        lookupDagVal vEnv nd.outId = none →
        evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, fullOutT⟩) :: vEnv) →
        TensorNormed nd.outDims fullOutT →
        tasks = tsConv ++ afterConvTasks →
        afterConvId = taskId + tsConv.length →
        Machine.runTasksFrom hwx info totalTasks taskId tsConv st = .ok stConv →
        LiveStateMatch out0 vEnv loc stConv →
        SokSlicesMatch stConv nd.outDims fullOutT slices →
        SokPartition 0 nd.outDims.c slices →
        stConv.inputs = st.inputs →
        (forbidOutputSurf = true → stConv.outputs = st.outputs) →
        let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
        (match (do
            let parentReg ← checkSokZeroCopy nd.outDims taskId slices
            validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
              (nodeIdx + 1) afterConvId nds afterConvTasks
              ((nd.outId, parentReg, nd.outDims, true) :: pruned) forbidOutputSurf) with
          | Except.ok r => Except.ok r
          | Except.error _ => do
            let (parentReg, afterJoinId, afterJoinTasks) ←
              validateSokMatCopies info out0 pruned nd.outDims slices afterConvId afterConvTasks forbidOutputSurf
            validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
              (nodeIdx + 1) afterJoinId nds afterJoinTasks
              ((nd.outId, parentReg, nd.outDims, true) :: pruned) forbidOutputSurf) = .ok res →
        ∃ vEnvFinal stFinal tsConsumed remTasks nextTaskId locFinal,
          tasks = tsConsumed ++ remTasks ∧
          nextTaskId = taskId + tsConsumed.length ∧
          evalDagNodes vEnv (nd :: nds) = some vEnvFinal ∧
          Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
          LiveStateMatch out0 vEnvFinal locFinal stFinal ∧
          finish nextTaskId remTasks locFinal = .ok res ∧
          stFinal.inputs = st.inputs ∧
          (forbidOutputSurf = true → stFinal.outputs = st.outputs) := by
      intro fullOutT tsConv afterConvTasks stConv afterConvId slices
        hOutPos hFreshV hEval1 hFullNorm hTasksConv hAfterConvId hRunConv
        hInvConv hSlicesM hPart hInConv hOutConv pruned hMatch
      have hInvPruned := liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInvConv
      split at hMatch
      · rename_i r1A h1A; cases hMatch
        obtain ⟨parentReg, hZc, hRestVal⟩ := except_bind_ok_dag h1A
        obtain ⟨hParentV, hParentM⟩ := checkSokZeroCopy_sound hOutPos hSlicesM hPart hZc
        have hInvNext := liveStateMatch_cons_fresh (isNormed := true) hInvPruned hFreshV hParentV hParentM (fun _ => hFullNorm)
        obtain ⟨vEnvF, stF, tsAfter, remTasks, nextTaskIdF, locF, hTasksAfter, hNextIdF, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV (domExt_cons hDom _ _ fullOutT) hInvNext hRestVal
        refine ⟨vEnvF, stF, tsConv ++ tsAfter, remTasks, nextTaskIdF, locF,
          by rw [hTasksConv, hTasksAfter, List.append_assoc], by simp [hNextIdF, hAfterConvId]; omega,
          by simp [evalDagNodes, hEval1, hEvRest], ?_, hInvF, hFin,
          hInF.trans hInConv, fun hF => (hOutF hF).trans (hOutConv hF)⟩
        rw [runTasksFrom_append_dag, hRunConv]; simp only [bind, Except.bind, ← hAfterConvId]; exact hRunRest
      · obtain ⟨⟨parentReg, afterJoinId, afterJoinTasks⟩, hMatSok, hRestVal⟩ := except_bind_ok_dag hMatch
        dsimp only at hRestVal
        obtain ⟨hParentV, tsJoin, stJoin, hTasksJoin, hAfterJoinId, hRunJoin, hInvJoin,
            hParentM, hInJoin, hOutJoin⟩ :=
          validateSokMatCopies_sound hOutPos hFullNorm hInvPruned hSlicesM hPart hMatSok
        have hInvNext := liveStateMatch_cons_fresh (isNormed := true) hInvJoin hFreshV hParentV hParentM (fun _ => hFullNorm)
        obtain ⟨vEnvF, stF, tsAfter, remTasks, nextTaskIdF, locF, hTasksAfter, hNextIdF, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV (domExt_cons hDom _ _ fullOutT) hInvNext hRestVal
        refine ⟨vEnvF, stF, tsConv ++ (tsJoin ++ tsAfter), remTasks, nextTaskIdF, locF,
          by rw [hTasksConv, hTasksJoin, hTasksAfter, List.append_assoc, List.append_assoc],
          by simp [hNextIdF, hAfterJoinId, hAfterConvId]; omega,
          by simp [evalDagNodes, hEval1, hEvRest], ?_, hInvF, hFin,
          hInF.trans (hInJoin.trans hInConv),
          fun hF => (hOutF hF).trans ((hOutJoin hF).trans (hOutConv hF))⟩
        rw [runTasksFrom_append_dag, hRunConv]; simp only [bind, Except.bind, ← hAfterConvId]
        rw [runTasksFrom_append_dag, hRunJoin]; simp only [bind, Except.bind, ← hAfterJoinId]; exact hRunRest
    cases nd with
    | cSlice inId outId inDims outDims cStart =>
      rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, hH, hW, hCB⟩
      have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      split at hVal
      · rename_i rMat hMat; cases hVal
        obtain ⟨⟨subReg, srcNorm⟩, hSubVal, hMat1⟩ := except_bind_ok_dag hMat; dsimp only at hMat1
        obtain ⟨hNormOk, hMat2⟩ := bind_guard_ok hMat1
        cases tasks with
        | nil => cases hMat2
        | cons task restTasks =>
          obtain ⟨⟨dst, stages⟩, hViewCopy, hMat3⟩ := except_bind_ok_dag hMat2; dsimp only at hMat3
          obtain ⟨hNoOutF, hMat4⟩ := guardForbidOutputSurf_ok hMat3
          obtain ⟨_, hDisjAll, hMat5⟩ := except_bind_ok_dag hMat4
          obtain ⟨_, hStageAll, hRestVal⟩ := except_bind_ok_dag hMat5
          obtain ⟨_, t, htLookup, hSubM, hSubN⟩ :=
            validateDagCSliceSubview_sound ⟨hc0, hh0, hw0⟩ hH hW hCB hInv hSubVal
          let outT : Tensor UInt16 outDims := fun ch r col =>
            t ⟨cStart + ch.val, by omega⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩
          have hEval1 : evalDagNode vEnv (.cSlice inId outId inDims outDims cStart) =
              some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
            have hc : inDims = inDims ∧ outDims.h = inDims.h ∧ outDims.w = inDims.w ∧ cStart + outDims.c ≤ inDims.c :=
              ⟨rfl, hH, hW, hCB⟩
            dsimp only [evalDagNode]; rw [htLookup]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hc)]
          obtain ⟨hDstV, st', hStep1, hOuts', hDstM, hOutPres1, hFrame⟩ :=
            validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
              ⟨hc0, hh0, hw0⟩ (hSubN hNormOk) hInv.1 hSubM hViewCopy
          have hInv' := liveStateMatch_after_step (lastUse := lastUse) (nodeIdx := nodeIdx) (isNormed := true)
            hInv hFreshV hOuts' hDstV hDstM (fun _ => hSubN hNormOk) hFrame hDisjAll hStageAll
          obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
              hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
            validateDagStepsWithCont_sound hrestV (domExt_cons hDom outId outDims outT) hInv' hRestVal
          exact ⟨vEnvF, stF, task :: tsRest, remTasks, nextTaskId, locF,
            by simp [hTasksR], by simp [hNextId]; omega,
            by simp [evalDagNodes, hEval1, hEvRest],
            by simp [Machine.runTasksFrom, hStep1, hRunRest, bind, Except.bind],
            hInvF, hFin, hInF.trans hOutPres1.1, fun hF => (hOutF hF).trans (hOutPres1.2.1 (hNoOutF hF))⟩
      · obtain ⟨⟨subReg, srcNorm⟩, hSubVal, hRestVal⟩ := except_bind_ok_dag hVal; dsimp only at hRestVal
        obtain ⟨hSubV, t, htLookup, hSubM, hSubN⟩ :=
          validateDagCSliceSubview_sound ⟨hc0, hh0, hw0⟩ hH hW hCB hInv hSubVal
        let outT : Tensor UInt16 outDims := fun ch r col =>
          t ⟨cStart + ch.val, by omega⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩
        have hEval1 : evalDagNode vEnv (.cSlice inId outId inDims outDims cStart) =
            some ((outId, ⟨outDims, outT⟩) :: vEnv) := by
          have hc : inDims = inDims ∧ outDims.h = inDims.h ∧ outDims.w = inDims.w ∧ cStart + outDims.c ≤ inDims.c :=
            ⟨rfl, hH, hW, hCB⟩
          dsimp only [evalDagNode]; rw [htLookup]; dsimp only; rw [dite_eq_left_of_eq_true (eq_true hc)]
        have hInv' := liveStateMatch_cons_fresh (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInv)
          hFreshV hSubV hSubM hSubN
        obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
            hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
          validateDagStepsWithCont_sound hrestV (domExt_cons hDom outId outDims outT) hInv' hRestVal
        exact ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId,
          by simp [evalDagNodes, hEval1, hEvRest], hRunRest, hInvF, hFin, hInF, hOutF⟩
    | cConcat inIds outId inDims outDims =>
      rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, hLenEq, hAllZip, hSumC⟩
      have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
      have hAllD : ∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w := fun d hd => by
        obtain ⟨x, hm⟩ := mem_zip_right_of_len_eq hLenEq hd; exact (hAllZip _ hm).2
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      split at hVal
      · rename_i rZc hZc; cases hVal
        obtain ⟨⟨parentReg, allNorm⟩, hZcVal, hRestVal⟩ := except_bind_ok_dag hZc; dsimp only at hRestVal
        unfold validateDagZeroCopyCConcat at hZcVal
        cases hInIds : inIds with
        | nil => simp [hInIds] at hZcVal
        | cons v0 vs =>
          cases hInDims : inDims with
          | nil => simp [hInIds, hInDims] at hZcVal
          | cons d0 ds =>
            simp only [hInIds, hInDims] at hZcVal
            obtain ⟨⟨reg0, d0', norm0⟩, hLoc0, hZc1⟩ := bind_requireSome_ok hZcVal; dsimp only at hZc1
            obtain ⟨hD0Eq, hZc2⟩ := bind_guard_decide hZc1; rcases hD0Eq.symm with rfl
            obtain ⟨hLay0, hZc3⟩ := bind_guard_layout hZc2
            obtain ⟨_, _, hZc4⟩ := except_bind_ok_dag hZc3
            obtain ⟨allNorm', hSlices, hPure⟩ := except_bind_ok_dag hZc4
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
            rcases hPure with ⟨hParentEq, rfl⟩
            have ⟨hReg0V, _, _, ⟨buf, hRead0, _⟩, _⟩ := hInv.2 v0 reg0 d0 norm0 (lookupLoc_mem hLoc0)
            have hParentV : RegionValid parentReg outDims :=
              hParentEq ▸ regionValid_canonChw ⟨hc0, hh0, hw0⟩ (regionValid_base_dvd_64 hReg0V hLay0)
            obtain ⟨ts, hTsLookup, hElems⟩ :=
              checkZeroCopyCConcatSlices_sound hInv hRead0
                (by simpa [hInIds, hInDims] using hLenEq) (by simpa [hInDims] using hAllD) hSlices
            let outT : Tensor UInt16 outDims := fun ch r col => evalConcatPixel outDims.h outDims.w ts ch.val r col
            have hEval1 : evalDagNode vEnv (.cConcat (v0 :: vs) outId (d0 :: ds) outDims) =
                some ((outId, ⟨outDims, outT⟩) :: vEnv) := by simp only [evalDagNode, hTsLookup]; rfl
            have hSumC' : cConcatSumC (d0 :: ds) = outDims.c := by simpa [hInDims] using hSumC
            have hParentM : RegionMatches st parentReg outDims outT := by
              rw [← hParentEq]
              exact ⟨buf, hRead0, fun ch r col => by simpa [Nat.zero_add] using (hElems ch.val (by omega) r col).1⟩
            have hParentN : allNorm' = true → TensorNormed outDims outT := fun hAN ch r col =>
              (hElems ch.val (by omega) r col).2 hAN
            have hInv' := liveStateMatch_cons_fresh (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInv)
              hFreshV hParentV hParentM hParentN
            obtain ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId, hEvRest,
                hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
              validateDagStepsWithCont_sound hrestV (domExt_cons hDom outId outDims outT) hInv' hRestVal
            exact ⟨vEnvF, stF, tsRest, remTasks, nextTaskId, locF, hTasksR, hNextId,
              by simp [evalDagNodes, hEval1, hEvRest], hRunRest, hInvF, hFin, hInF, hOutF⟩
      · obtain ⟨⟨parentReg, nextTaskId0, restTasks0⟩, hMatVal, hValAfterMat⟩ := except_bind_ok_dag hVal
        dsimp only at hValAfterMat
        obtain ⟨hNoOutParent, hRestVal⟩ := guardForbidOutputSurf_ok hValAfterMat
        unfold validateDagMatCConcat at hMatVal
        cases hInIds : inIds with
        | nil => simp [hInIds] at hMatVal
        | cons v0 vs =>
          cases hInDims : inDims with
          | nil => simp [hInIds, hInDims] at hMatVal
          | cons d0 ds =>
            cases tasks with
            | nil => simp [hInIds, hInDims] at hMatVal
            | cons task0 tasks0 =>
              simp only [hInIds, hInDims] at hMatVal
              obtain ⟨⟨srcReg0, srcD0, srcNorm0⟩, hLoc0, hM1⟩ := bind_requireSome_ok hMatVal; dsimp only at hM1
              obtain ⟨hD0Eq, hM2⟩ := bind_guard_decide hM1; rcases hD0Eq.symm with rfl
              obtain ⟨hNorm0Ok, hM3⟩ := bind_guard_ok hM2
              obtain ⟨⟨dst0, stages0⟩, hView0, hM4⟩ := except_bind_ok_dag hM3; dsimp only at hM4
              obtain ⟨hLay0, hM5⟩ := bind_guard_layout hM4
              obtain ⟨hNotL2B, hM6⟩ := bind_guard_ok hM5
              have hNotL2 : dst0.target ≠ .l2 := fun hEq => by rw [hEq] at hNotL2B; cases hNotL2B
              obtain ⟨hDst0Eq, hM7⟩ := bind_guard_ok hM6
              obtain ⟨_, hDisj0, hM8⟩ := except_bind_ok_dag hM7
              obtain ⟨_, hStage0, hM9⟩ := except_bind_ok_dag hM8
              obtain ⟨⟨nextTaskId', restTasks'⟩, hRestMat, hPure⟩ := except_bind_ok_dag hM9
              simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
              rcases hPure with ⟨hParentEq, rfl, rfl⟩
              have hNoOutDst0 : forbidOutputSurf = true → ∀ a sp, dst0.target ≠ .outputSurf a sp :=
                fun hF a sp hEq => hNoOutParent hF a sp (by rw [← hParentEq]; exact hEq)
              have hAllD' : ∀ d ∈ d0 :: ds, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w := by simpa [hInDims] using hAllD
              have ⟨hcD0, hhD0, hwD0⟩ := hAllD' d0 (List.mem_cons_self ..)
              have ⟨_, t0, ht0Lookup, hSrcM0, hSrcN0⟩ := hInv.2 v0 srcReg0 d0 srcNorm0 (lookupLoc_mem hLoc0)
              obtain ⟨hDst0V, st1, hStep0, hOuts1, hDstM0, hOutPres0, hFrame0⟩ :=
                validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
                  ⟨hcD0, hhD0 ▸ hh0, hwD0 ▸ hw0⟩ (hSrcN0 hNorm0Ok) hInv.1 hSrcM0 hView0
              rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDst0Eq) hDstM0 with ⟨buf1, hRead1, hElem0⟩
              have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => h) hDisj0 hStage0 hFrame0
              let prev0 : Nat → Fin outDims.h → Fin outDims.w → UInt16 := fun ch' r col =>
                if h : ch' < d0.c then t0 ⟨ch', h⟩ ⟨r.val, hhD0.symm ▸ r.isLt⟩ ⟨col.val, hwD0.symm ▸ col.isLt⟩
                else 0x0000
              have hPrev0 : ∀ ch' < d0.c, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
                  buf1.getD ((MemPort.mk .chw dst0.port.base (surfPlane outDims)
                    (surfRow outDims)).offset ch' r.val col.val / 2) none = some (prev0 ch' r col) :=
                fun ch' hch' r col => by
                  simp only [prev0, hch', ↓reduceDIte]
                  exact hElem0 ⟨ch', hch'⟩ ⟨r.val, hhD0.symm ▸ r.isLt⟩ ⟨col.val, hwD0.symm ▸ col.isLt⟩
              obtain ⟨tsRest, tsConsumedRest, stMid, bufMid, hTsRest, hTasksRest, hNextIdMid, hRunMid,
                  hInvMid, hReadMid, hPrevMid, hRestMid, hNormRest, hInMid, hOutMid⟩ :=
                validateDagMatCConcatRest_sound (hwx := hwx) (totalTasks := totalTasks)
                  hNotL2 ⟨hc0, hh0, hw0⟩ (by simpa [hInIds, hInDims] using hLenEq)
                  (fun x hx => hAllD' x (List.mem_cons_of_mem _ hx)) hInv1 hRead1 hPrev0 hRestMat
              let tsAll := ⟨d0, t0⟩ :: tsRest
              have hTsAll : lookupDagConcatInputs vEnv outDims.h outDims.w (v0 :: vs) (d0 :: ds) = some tsAll := by
                unfold lookupDagConcatInputs; rw [ht0Lookup, hTsRest]; simp [hhD0, hwD0, tsAll]
              let outT : Tensor UInt16 outDims := fun ch r col => evalConcatPixel outDims.h outDims.w tsAll ch.val r col
              have hEval1 : evalDagNode vEnv (.cConcat (v0 :: vs) outId (d0 :: ds) outDims) =
                  some ((outId, ⟨outDims, outT⟩) :: vEnv) := by simp only [evalDagNode, hTsAll]; rfl
              have hParentV : RegionValid parentReg outDims :=
                hParentEq ▸ regionValid_canonChw ⟨hc0, hh0, hw0⟩ (regionValid_base_dvd_64 hDst0V hLay0)
              have hSumC' : d0.c + cConcatSumC ds = outDims.c := by simpa [hInDims, cConcatSumC] using hSumC
              have hParentM : RegionMatches stMid parentReg outDims outT := by
                rw [← hParentEq]
                refine ⟨bufMid, hReadMid, fun ch r col => ?_⟩
                by_cases hlt : ch.val < d0.c
                · dsimp only [outT, tsAll]; rw [evalConcatPixel_cons_lt hlt hhD0 hwD0]
                  simpa [prev0, hlt] using hPrevMid ch.val hlt r col
                · dsimp only [outT, tsAll]; rw [evalConcatPixel_cons_ge hlt]
                  simpa [show d0.c + (ch.val - d0.c) = ch.val by omega] using hRestMid (ch.val - d0.c) (by omega) r col
              have hOutNorm : TensorNormed outDims outT := fun ch r col => by
                dsimp only [outT, tsAll]
                by_cases hlt : ch.val < d0.c
                · rw [evalConcatPixel_cons_lt hlt hhD0 hwD0]; exact hSrcN0 hNorm0Ok _ _ _
                · rw [evalConcatPixel_cons_ge hlt]; exact hNormRest (ch.val - d0.c) r col
              have hInvMid' := liveStateMatch_cons_fresh (isNormed := true) (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInvMid)
                hFreshV hParentV hParentM (fun _ => hOutNorm)
              obtain ⟨vEnvF, stF, tsAfter, remTasks, nextTaskIdF, locF, hTasksAfter, hNextIdF, hEvRest,
                  hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
                validateDagStepsWithCont_sound hrestV (domExt_cons hDom outId outDims outT) hInvMid' hRestVal
              refine ⟨vEnvF, stF, task0 :: (tsConsumedRest ++ tsAfter), remTasks, nextTaskIdF, locF,
                by simp [hTasksRest, hTasksAfter, List.append_assoc], by simp [hNextIdF, hNextIdMid]; omega,
                by simp [evalDagNodes, hEval1, hEvRest], ?_, hInvF, hFin,
                hInF.trans (hInMid.trans hOutPres0.1),
                fun hF => (hOutF hF).trans ((hOutMid (hNoOutDst0 hF)).trans (hOutPres0.2.1 (hNoOutDst0 hF)))⟩
              simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]
              rw [runTasksFrom_append_dag, hRunMid]; simp only [bind, Except.bind, ← hNextIdMid]; exact hRunRest
    | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
      by_cases hStd : isDw = false ∧ hx = 1 ∧ vy = 1 ∧ edgePad = false
      · rcases hStd with ⟨rfl, rfl, rfl, rfl⟩
        unfold validateDagStepsWithCont at hVal; dsimp only at hVal
        cases tasks with
        | nil => cases hVal
        | cons task0 rest0 =>
          obtain ⟨_, _, hVal1⟩ := except_bind_ok_dag hVal
          obtain ⟨⟨_, _, _, dc0, _, _⟩, _, hVal2⟩ := except_bind_ok_dag hVal1; dsimp only at hVal2
          by_cases hDcEq : (dc0 == outDims.c) = true
          · simp only [hDcEq, ↓reduceIte] at hVal2; exact hSingleStep rfl hVal2
          · simp only [hDcEq, Bool.false_eq_true, ↓reduceIte] at hVal2
            rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, hInC, hInH, hInW, _, _, _, _,
              hSy, hSx, _, _, _, _, _, _, _, _, _, hWSz, hBSz, hActV, hEffSome⟩
            simp only [Nat.mul_one] at hWSz hBSz hEffSome
            cases hEff : effectiveConvBias? outDims.c bias? act with
            | none => simp [hEff] at hEffSome
            | some effBias? =>
            have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
            obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hVal3⟩ := bind_requireSome_ok hVal2; dsimp only at hVal3
            obtain ⟨hDimsEq, hVal4⟩ := bind_guard_decide hVal3; rcases hDimsEq.symm with rfl
            obtain ⟨⟨slices, afterConvId, afterConvTasks⟩, hCollect, hVal5⟩ := except_bind_ok_dag hVal4
            dsimp only at hVal5
            have ⟨_, t, htLookup, _, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
            let taps := kh * kw
            let readIn (ch y x : Nat) : UInt16 :=
              if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
            let weightAt (oc ci tp : Nat) : UInt16 := weights.getD ((oc * inDims.c + ci) * taps + tp) 0x0000
            let biasAt (oc : Nat) : UInt16 := match (generalizing := false) effBias? with | none => 0x0000 | some b => b.getD oc 0x0000
            let fullOutT : Tensor UInt16 outDims := fun ch row col =>
              act.eval (evalNeConvPixel inDims.h inDims.w inDims.c kh kw sy sx pt pl false readIn weightAt biasAt ch.val row.val col.val)
            have hEval1 : evalDagNode vEnv
                (.neConv inId outId inDims outDims kh kw sy sx pt pl false weights bias? act 1 1 false) =
                some ((outId, ⟨outDims, fullOutT⟩) :: vEnv) := by
              simp only [evalDagNode, htLookup, Nat.mul_one, hEff, ↓reduceDIte, Nat.div_one, Nat.mod_one, Nat.add_zero]; rfl
            obtain ⟨tsConv, stConv, hTasksConv, hAfterConvId, hRunConv, hInvConv, hSlicesM, hPart, hInConv, hOutConv⟩ :=
              collectSokConvSlices_sound ⟨hc0, hh0, hw0⟩ ⟨hInC, hInH, hInW⟩ hSy hSx hActV hEff
                (by simpa using hWSz) hBSz ⟨inId, srcNorm, lookupLoc_mem hLocIn, htLookup⟩
                (task0 :: rest0) (cOff := 0) (acc := []) hInv (fun _ _ _ hm => by cases hm) rfl
                (fun _ _ _ hm => by cases hm) hCollect
            exact hSokFinish ⟨hc0, hh0, hw0⟩ hFreshV hEval1 (fun _ _ _ => neNorm_convActDesc hActV (neNorm_q15ToFp16 _))
              hTasksConv hAfterConvId hRunConv hInvConv hSlicesM hPart hInConv hOutConv hVal5
      · have hVal' : (match tasks with
          | task :: restTasks => do
              let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId
                (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad) task loc forbidOutputSurf
              validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) (taskId + 1) nds restTasks loc' forbidOutputSurf
          | [] => Except.error s!"DAG validator (task {taskId}): ran out of decoded tasks at node {nodeIdx}") = .ok res := by
          unfold validateDagStepsWithCont at hVal
          rcases isDw with _ | _ <;> rcases hx with _ | _ | _ <;> rcases vy with _ | _ | _ <;> rcases edgePad with _ | _ <;>
            first | exact absurd ⟨rfl, rfl, rfl, rfl⟩ hStd | exact hVal
        cases tasks with | nil => cases hVal' | cons task restTasks => exact hSingleStep rfl hVal'
    | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with
      | nil => cases hVal
      | cons task0 rest0 =>
        obtain ⟨_, _, hVal1⟩ := except_bind_ok_dag hVal
        obtain ⟨⟨_, _, _, dc0, _, _⟩, _, hVal2⟩ := except_bind_ok_dag hVal1; dsimp only at hVal2
        by_cases hDcEq : (dc0 == outDims.c) = true
        · simp only [hDcEq, ↓reduceIte] at hVal2; exact hSingleStep rfl hVal2
        · simp only [hDcEq, Bool.false_eq_true, ↓reduceIte] at hVal2
          rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, hQWValid, hBiasOk, hActV, _⟩
          have hBSz : ∀ b, bias? = some b → b.size = outDims.c := by
            intro b hb; subst hb; unfold neConvQuantBiasOk at hBiasOk
            simp only [Bool.and_eq_true, beq_iff_eq] at hBiasOk; exact hBiasOk.1.1
          have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
          obtain ⟨⟨srcReg, srcD, srcNorm⟩, hLocIn, hVal3⟩ := bind_requireSome_ok hVal2; dsimp only at hVal3
          obtain ⟨hDimsEq, hVal4⟩ := bind_guard_decide hVal3; rcases hDimsEq.symm with rfl
          have hForcedAndRest : ∃ (forcedBShift? : Option Nat),
              (match (generalizing := false) qWeights, bias? with
                | .int _ _ storedScales scalePexp _ fbs?, some b =>
                  ∃ bShift folded,
                    Vane.Quant.foldQuantBiasesExact storedScales scalePexp b fbs? = .ok (bShift, folded) ∧
                    forcedBShift? = some bShift
                | _, _ => forcedBShift? = none) ∧
              (do
                let (slices, afterConvId, afterConvTasks) ←
                  collectSokQuantConvSlices hwx info out0 totalTasks inDims outDims kh kw pt pl
                    qWeights bias? forcedBShift? act srcReg loc 0 taskId (task0 :: rest0) [] [] forbidOutputSurf
                let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
                match (do
                  let parentReg ← checkSokZeroCopy outDims taskId slices
                  validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
                    (nodeIdx + 1) afterConvId nds afterConvTasks ((outId, parentReg, outDims, true) :: pruned) forbidOutputSurf) with
                | .ok r => .ok r
                | .error _ =>
                  let (parentReg, afterJoinId, afterJoinTasks) ←
                    validateSokMatCopies info out0 pruned outDims slices afterConvId afterConvTasks forbidOutputSurf
                  validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
                    (nodeIdx + 1) afterJoinId nds afterJoinTasks ((outId, parentReg, outDims, true) :: pruned) forbidOutputSurf) =
                .ok res := by
            cases hQW : qWeights <;> cases hbi : bias? <;> simp only [hQW, hbi] at hVal4 ⊢
            · exact ⟨none, rfl, by simp only [pure, Except.pure, bind, Except.bind] at hVal4 ⊢; exact hVal4⟩
            · exact ⟨none, rfl, by simp only [pure, Except.pure, bind, Except.bind] at hVal4 ⊢; exact hVal4⟩
            · exact ⟨none, rfl, by simp only [pure, Except.pure, bind, Except.bind] at hVal4 ⊢; exact hVal4⟩
            · obtain ⟨⟨bShift, folded⟩, hFold, hVal4'⟩ := except_bind_ok_dag hVal4
              exact ⟨some bShift, ⟨bShift, folded, hFold, rfl⟩,
                by simp only [pure, Except.pure, bind, Except.bind] at hVal4' ⊢; exact hVal4'⟩
          rcases hForcedAndRest with ⟨forcedBShift?, hForcedProp, hVal4b⟩
          obtain ⟨⟨slices, afterConvId, afterConvTasks⟩, hCollect, hVal5⟩ := except_bind_ok_dag hVal4b
          dsimp only at hVal5
          have ⟨_, t, htLookup, _, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
          obtain ⟨fullOutT, hEvalQ⟩ := evalNeConvQuantTensor_isSome (inDims := inDims) (outDims := outDims)
            (kh := kh) (kw := kw) (pt := pt) (pl := pl) (act := act) hBiasOk t
          have hEval1 : evalDagNode vEnv (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act) =
              some ((outId, ⟨outDims, fullOutT⟩) :: vEnv) := by simp only [evalDagNode, htLookup, hEvalQ, ↓reduceDIte]
          obtain ⟨tsConv, stConv, hTasksConv, hAfterConvId, hRunConv, hInvConv, hSlicesM, hPart, hInConv, hOutConv⟩ :=
            collectSokQuantConvSlices_sound ⟨hc0, hh0, hw0⟩ hActV hQWValid hBSz hEvalQ hForcedProp
              ⟨inId, srcNorm, lookupLoc_mem hLocIn, htLookup⟩
              (task0 :: rest0) (cOff := 0) (acc := []) hInv (fun _ _ _ hm => by cases hm) rfl
              (fun _ _ _ hm => by cases hm) hCollect
          exact hSokFinish ⟨hc0, hh0, hw0⟩ hFreshV hEval1 (neNorm_evalNeConvQuantTensor hActV hEvalQ)
            hTasksConv hAfterConvId hRunConv hInvConv hSlicesM hPart hInConv hOutConv hVal5
    | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _
    | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ | reshape _ _ _ _ _ | transpose _ _ _ _ _
    | matmulTr _ _ _ _ _ | constAnchor _ _ _ | slice4D _ _ _ _ _ _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      cases tasks with | nil => cases hVal | cons task restTasks => exact hSingleStep rfl hVal
    | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      by_cases hSingle : (m == totalM && m0 == 0) = true
      · simp only [hSingle, ↓reduceIte] at hVal
        cases tasks with | nil => cases hVal | cons task restTasks => exact hSingleStep rfl hVal
      · simp only [hSingle, Bool.false_eq_true, ↓reduceIte] at hVal
        split at hVal
        · cases hVal
        · rename_i slices joinOutId remNds hSplit
          obtain ⟨hLastUseB, hVal1⟩ := bind_guard_ok hVal
          have hLastUse : ∀ s ∈ slices, lastUse s.1 = nodeIdx + slices.length :=
            fun s hs => beq_iff_eq.mp (List.all_eq_true.mp hLastUseB s hs)
          obtain ⟨⟨aReg, aD, aNorm⟩, hLocA, hVal2⟩ := bind_requireSome_ok hVal1; dsimp only at hVal2
          obtain ⟨⟨bReg, bD, bNorm⟩, hLocB, hVal3⟩ := bind_requireSome_ok hVal2; dsimp only at hVal3
          obtain ⟨⟨haDEq, hbDEq⟩, hVal4⟩ := bind_guard_decide hVal3; subst aD bD
          obtain ⟨⟨parentReg, afterMmId, afterMmTasks⟩, hMmVal, hRestVal⟩ := except_bind_ok_dag hVal4
          dsimp only at hRestVal
          have ⟨hHPos, hm1, _, hKPos, hNPos, hmBound, _, _, _, _⟩ := hndV
          have hTotPos : 0 < totalM := by omega
          have ⟨suf, hSufEq, _, hPart, hNdsEq⟩ := splitMatmulSliceGroup_props
            (acc := []) (expM0 := 0) (by dsimp [MatmulSlicePartition]) hSplit
          simp only [List.reverse_nil, List.nil_append] at hSufEq; subst hSufEq
          let sliceNodes := slices.map fun s =>
            DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits
          let joinNode := DagAneNode.matmulJoin (slices.map (·.1)) joinOutId heads totalM n (slices.map (·.2.2))
          have hNdsEq' : DagAneNode.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: nds =
              (sliceNodes ++ [joinNode]) ++ remNds := by rw [hNdsEq, List.append_assoc]; rfl
          have hSplitV : ∀ {l1 l2 : List DagAneNode} {se0 se2 : List (ValueId × TensorDims)},
              DagNodesValid se0 (l1 ++ l2) se2 → ∃ se1, DagNodesValid se0 l1 se1 ∧ DagNodesValid se1 l2 se2 := by
            intro l1; induction l1 with
            | nil => intro _ se0 _ h; exact ⟨se0, rfl, h⟩
            | cons x xs ih => intro l2 se0 se2 ⟨hx, hr⟩; obtain ⟨se1, h1, h2⟩ := ih hr; exact ⟨se1, ⟨hx, h1⟩, h2⟩
          have hAllV : DagNodesValid sEnv ((sliceNodes ++ [joinNode]) ++ remNds) sEnvOut := by
            rw [← hNdsEq']; exact ⟨hndV, hrestV⟩
          obtain ⟨sEnvAfterJoin, hGroupV, hRemV⟩ := hSplitV hAllV
          obtain ⟨sEnvMid, hSlV, hJoinV, _⟩ := hSplitV hGroupV
          have hJoinFreshS : lookupShape sEnvMid joinOutId = none := hJoinV.2.2.2.1
          have ⟨hAV, ta, htaLu, hAM, _⟩ := hInv.2 aId aReg { c := heads * totalM, h := 1, w := k } aNorm (lookupLoc_mem hLocA)
          have ⟨hBV, tb, htbLu, hBM, _⟩ := hInv.2 bId bReg { c := heads * k, h := 1, w := n } bNorm (lookupLoc_mem hLocB)
          have hAMem : (aReg, { c := heads * totalM, h := 1, w := k }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)) :=
            List.mem_map.mpr ⟨(aId, aReg, { c := heads * totalM, h := 1, w := k }, aNorm), lookupLoc_mem hLocA, rfl⟩
          have hBMem : (bReg, { c := heads * k, h := 1, w := n }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)) :=
            List.mem_map.mpr ⟨(bId, bReg, { c := heads * k, h := 1, w := n }, bNorm), lookupLoc_mem hLocB, rfl⟩
          obtain ⟨hParentV, hOutNorm, tsMm, stMm, hTasksMm, hAfterMmId, hRunMm, hInvMm, hParentM, hInMm, hOutMm⟩ :=
            validateMatmulSlices_sound (hwx := hwx) ⟨hHPos, hTotPos, hKPos, hNPos⟩
              hInv hAM hBM hAV hBV hAMem hBMem hPart hMmVal
          obtain ⟨vEnvMid, hEvGroup, hDomAfterJoin, hPresGroup⟩ :=
            evalDagNodes_matmulSliceGroup ⟨hHPos, hTotPos, hKPos, hNPos⟩ hGroupV hDom htaLu htbLu hPart
          have hShapeMono : ∀ {l : List DagAneNode} {se0 se1 : List (ValueId × TensorDims)} {v : ValueId},
              DagNodesValid se0 l se1 → (lookupShape se0 v).isSome = true → (lookupShape se1 v).isSome = true := by
            intro l; induction l with
            | nil => intro _ _ _ h hs; subst h; exact hs
            | cons x xs ih =>
              intro se0 se1 v ⟨_, hr⟩ hs; apply ih hr
              unfold lookupShape; by_cases hv : x.outId == v <;> simp [hv, hs]
          let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
          let fullOutT : Tensor UInt16 outDims := fun outCh _ ni =>
            let bi := outCh.val / totalM; let row := outCh.val % totalM
            have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads totalM ▸ (outCh.isLt : outCh.val < heads * totalM))
            evalNeMatmulCell k scaleBits
              (fun ki => if hki : ki < k then ta ⟨bi * totalM + row, mul_add_lt_mul hbi (Nat.mod_lt _ hTotPos)⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
              (fun ki => if hki : ki < k then tb ⟨bi * k + ki, mul_add_lt_mul hbi hki⟩ ⟨0, Nat.zero_lt_one⟩ ni else 0x0000)
          have hInvAfterJoin : LiveStateMatch out0 ((joinOutId, ⟨outDims, fullOutT⟩) :: vEnvMid)
              ((joinOutId, parentReg, outDims, true) :: loc.filter (fun e => lastUse e.1 > nodeIdx + slices.length)) stMm := by
            refine ⟨hInvMm.1, fun v r d nm hm => ?_⟩
            rcases List.mem_cons.mp hm with heq | hm'
            · cases heq; exact ⟨hParentV, fullOutT, by simp [lookupDagVal], hParentM, fun _ => hOutNorm⟩
            · have ⟨hmLoc, hGt⟩ := List.mem_filter.mp hm'
              have hGt : lastUse v > nodeIdx + slices.length := of_decide_eq_true hGt
              have ⟨hrv, tv, htvLu, hrm, hrn⟩ := hInvMm.2 v r d nm hmLoc
              have hNotSl : ∀ s ∈ slices, s.1 ≠ v := fun s hs hEq => by subst hEq; have := hLastUse s hs; omega
              have hNeJoin : joinOutId ≠ v := fun hEq => by
                subst hEq
                have hSomeMid := hShapeMono hSlV (by rw [← hDom joinOutId, htvLu]; rfl)
                rw [hJoinFreshS] at hSomeMid; cases hSomeMid
              exact ⟨hrv, tv, by rw [hPresGroup v hNotSl hNeJoin]; exact htvLu, hrm, hrn⟩
          have _hlt : remNds.length < (DagAneNode.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: nds).length := by
            have := congrArg List.length hNdsEq'; simp at this ⊢; omega
          obtain ⟨vEnvF, stF, tsAfter, remTasks, nextTaskIdF, locF, hTasksAfter, hNextIdF, hEvRest,
              hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
            validateDagStepsWithCont_sound hRemV hDomAfterJoin hInvAfterJoin hRestVal
          have hEvalAppend : ∀ {l1 l2 : List DagAneNode} {ve0 ve1 : DagEnv},
              evalDagNodes ve0 l1 = some ve1 → evalDagNodes ve0 (l1 ++ l2) = evalDagNodes ve1 l2 := by
            intro l1; induction l1 with
            | nil => intro _ _ _ h; cases h; rfl
            | cons x xs ih =>
              intro l2 ve0 ve1 h; unfold evalDagNodes at h
              cases hx : evalDagNode ve0 x with
              | none => simp [hx] at h
              | some ve' =>
                simp only [hx] at h; rw [List.cons_append]
                change (match evalDagNode ve0 x with | none => none | some env' => evalDagNodes env' (xs ++ l2)) = _
                rw [hx]; exact ih (l2 := l2) h
          refine ⟨vEnvF, stF, tsMm ++ tsAfter, remTasks, nextTaskIdF, locF,
            by rw [hTasksMm, hTasksAfter, List.append_assoc], by simp [hNextIdF, hAfterMmId]; omega,
            by rw [hNdsEq', hEvalAppend hEvGroup]; exact hEvRest, ?_, hInvF, hFin,
            hInF.trans hInMm, fun hF => (hOutF hF).trans (hOutMm hF)⟩
          rw [runTasksFrom_append_dag, hRunMm]; simp only [bind, Except.bind, ← hAfterMmId]; exact hRunRest
    | matmulJoin _ _ _ _ _ _ =>
      unfold validateDagStepsWithCont at hVal; cases hVal
    | hwConcat inIds outId inDims outDims axis =>
      rcases hndV with ⟨hc0, hh0, hw0, hFreshS, hAxis, _, hLenEq, hAllZip, hSumAx, hWAlign⟩
      have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
      have hAllD' : ∀ d ∈ inDims, 0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ d.c = outDims.c ∧
          (axis = 2 → d.w = outDims.w) ∧ (axis = 3 → d.h = outDims.h) := fun d hd => by
        obtain ⟨x, hm⟩ := mem_zip_right_of_len_eq hLenEq hd; exact (hAllZip _ hm).2
      unfold validateDagStepsWithCont at hVal; dsimp only at hVal
      obtain ⟨⟨parentReg, nextTaskIdMid, remAfterMat⟩, hMat, hTail0⟩ := except_bind_ok_dag hVal; dsimp only at hTail0
      obtain ⟨hNoOutP, hRestVal⟩ := guardForbidOutputSurf_ok hTail0
      unfold validateDagMatHwConcat at hMat
      cases hInIds : inIds with
      | nil => simp [hInIds] at hMat
      | cons v0 vs =>
        cases hInDims : inDims with
        | nil => simp [hInIds, hInDims] at hMat
        | cons d0 ds =>
          cases tasks with
          | nil => simp [hInIds, hInDims] at hMat
          | cons task0 tasks0 =>
            simp only [hInIds, hInDims] at hMat
            obtain ⟨⟨srcReg0, srcD0, srcNorm0⟩, hLoc0, hM1⟩ := bind_requireSome_ok hMat; dsimp only at hM1
            obtain ⟨hD0Eq, hM2⟩ := bind_guard_decide hM1; rcases hD0Eq.symm with rfl
            obtain ⟨hNorm0Ok, hM3⟩ := bind_guard_ok hM2
            obtain ⟨hNodup0, hM4⟩ := bind_guard_ok hM3
            obtain ⟨hCls0, hM5⟩ := bind_guard_kind hM4
            obtain ⟨⟨dst0, stages0⟩, hView0, hM6⟩ := except_bind_ok_dag hM5; dsimp only at hM6
            obtain ⟨hLay0, hM7⟩ := bind_guard_layout hM6
            obtain ⟨hNotL2B, hM8⟩ := bind_guard_ok hM7
            have hNotL2 : dst0.target ≠ .l2 := fun hEq => by rw [hEq] at hNotL2B; cases hNotL2B
            obtain ⟨hDst0Eq, hM9⟩ := bind_guard_ok hM8
            obtain ⟨_, _, hM10⟩ := except_bind_ok_dag hM9
            obtain ⟨_, hDisj0, hM11⟩ := except_bind_ok_dag hM10
            obtain ⟨_, hStage0, hM12⟩ := except_bind_ok_dag hM11
            obtain ⟨⟨nextId', rem'⟩, hRestMat, hPure⟩ := except_bind_ok_dag hM12
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
            rcases hPure with ⟨hParentEq, rfl, rfl⟩
            have hNoOutDst0 : forbidOutputSurf = true → ∀ a sp, dst0.target ≠ .outputSurf a sp :=
              fun hF a sp hEq => hNoOutP hF a sp (by rw [← hParentEq]; exact hEq)
            have ⟨hcD0, hhD0, hwD0, hDC0, hDW02, hDH03⟩ := hAllD' d0 (by simp [hInDims])
            have ⟨_, t0, ht0Lookup, hSrcM0, hSrcN0⟩ := hInv.2 v0 srcReg0 d0 srcNorm0 (lookupLoc_mem hLoc0)
            obtain ⟨hDst0V, _, st1, hStep0Ne, hOuts1, hDstM0, hOutPres0, _, hFrame0⟩ :=
              validateDagNeViewCopy_sound_exact ⟨hcD0, hhD0, hwD0⟩ hInv.1 hSrcM0 hView0
            rw [show (fun ch r col => neNorm (t0 ch r col)) = t0 from
              funext fun ch => funext fun r => funext fun col => hSrcN0 hNorm0Ok ch r col] at hDstM0
            have hStep0 : Machine.stepTask hwx info totalTasks taskId task0 st = .ok st1 := by
              unfold Machine.stepTask; simp only [hNodup0, hCls0, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hStep0Ne
            rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDst0Eq) hDstM0 with ⟨buf1, hRead1, hElem0⟩
            have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => h) hDisj0 hStage0 hFrame0
            have hBase64 : dst0.port.base % 64 = 0 := regionValid_base_dvd_64 hDst0V hLay0
            let step0 := if axis == 2 then d0.h else d0.w
            let prev0 : Fin outDims.c → Fin outDims.h → Fin outDims.w → UInt16 := fun ch r col =>
              if h2 : axis = 2 then
                if hlt : r.val < d0.h then t0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, hlt⟩ ⟨col.val, (hDW02 h2).symm ▸ col.isLt⟩
                else 0x0000
              else
                have h3 : axis = 3 := hAxis.resolve_left h2
                if hlt : col.val < d0.w then t0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, (hDH03 h3).symm ▸ r.isLt⟩ ⟨col.val, hlt⟩
                else 0x0000
            have hPrev0 : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
                (if axis = 2 then r.val else col.val) < step0 →
                let parentPort : MemPort :=
                  { layout := .chw, base := dst0.port.base, chanStride := surfPlane outDims, rowStride := surfRow outDims }
                buf1.getD (parentPort.offset ch.val r.val col.val / 2) none = some (prev0 ch r col) := by
              intro ch r col hlt
              rcases hAxis with rfl | rfl
              · simp only [step0, beq_self_eq_true, ↓reduceIte] at hlt; simp only [prev0, ↓reduceDIte, hlt]
                exact hElem0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, hlt⟩ ⟨col.val, (hDW02 rfl).symm ▸ col.isLt⟩
              · simp only [step0, show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                  show ((3 : Nat) = 2) = False by decide] at hlt
                simp only [prev0, show ((3 : Nat) = 2) = False by decide, ↓reduceDIte, hlt]
                exact hElem0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, (hDH03 rfl).symm ▸ r.isLt⟩ ⟨col.val, hlt⟩
            have hSumRest : step0 + hwConcatSumAxis axis ds ≤ (if axis = 2 then outDims.h else outDims.w) := by
              rcases hAxis with rfl | rfl <;> simp [hInDims, hwConcatSumAxis, step0] at hSumAx ⊢ <;> omega
            have hWAlignRest : axis = 3 → wConcatPrefixAligned step0 ds = true := fun h3 => by
              have hWA := hWAlign h3; rw [hInDims] at hWA; unfold wConcatPrefixAligned at hWA
              simp only [Bool.and_eq_true, Nat.zero_add] at hWA; simpa [step0, h3] using hWA.2
            obtain ⟨tsRest, tsConsumedRest, stMid, bufMid, hTsRest, hTasksRest, hNextIdMid, hRunMid,
                hInvMid, hReadMid, hPrevMid, hRestMid, hNormRest, hInMid, hOutMid⟩ :=
              validateDagMatHwConcatRest_sound (hwx := hwx) (totalTasks := totalTasks)
                hAxis hNotL2 hBase64 ⟨hc0, hh0, hw0⟩ (by simpa [hInIds, hInDims] using hLenEq)
                (fun x hx => hAllD' x (by simp [hInDims, hx])) hSumRest hWAlignRest hInv1 hRead1 hPrev0 hRestMat
            let tsAll := ⟨d0, t0⟩ :: tsRest
            have hTsAll : lookupDagHwConcatInputs vEnv axis outDims (v0 :: vs) (d0 :: ds) = some tsAll := by
              unfold lookupDagHwConcatInputs; rw [ht0Lookup, hTsRest]
              rcases hAxis with rfl | rfl <;> simp [hDC0, hDW02, hDH03, tsAll]
            let outT : Tensor UInt16 outDims := fun ch r col =>
              evalHwConcatPixel axis outDims tsAll ch r col (if axis == 2 then r.val else col.val)
            have hEval1 : evalDagNode vEnv (.hwConcat (v0 :: vs) outId (d0 :: ds) outDims axis) =
                some ((outId, ⟨outDims, outT⟩) :: vEnv) := by simp only [evalDagNode, hTsAll]; rfl
            have hParentV : RegionValid parentReg outDims := hParentEq ▸ regionValid_canonChw ⟨hc0, hh0, hw0⟩ hBase64
            have hParentM : RegionMatches stMid parentReg outDims outT := by
              rw [← hParentEq]
              refine ⟨bufMid, hReadMid, fun ch r col => ?_⟩
              rcases hAxis with rfl | rfl
              · simp only [outT, tsAll, beq_self_eq_true, ↓reduceIte]; unfold evalHwConcatPixel; simp only [↓reduceIte]
                by_cases hlt : r.val < d0.h
                · simp only [hlt, hDC0, hDW02 rfl, and_self, ↓reduceDIte]
                  simpa [prev0, hlt] using hPrevMid ch r col (by simpa [step0] using hlt)
                · simp only [hlt, false_and, ↓reduceDIte]
                  have hSum2 : d0.h + hwConcatSumAxis 2 ds = outDims.h := by simpa [hInDims, hwConcatSumAxis] using hSumAx
                  simpa [step0] using hRestMid ch r col (by simpa [step0] using Nat.le_of_not_lt hlt) (by simp [step0, hSum2])
              · simp only [outT, tsAll, show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                unfold evalHwConcatPixel
                by_cases hlt : col.val < d0.w
                · simp only [hlt, hDC0, hDH03 rfl, and_self, ↓reduceDIte]
                  simpa [prev0, hlt] using hPrevMid ch r col (by simpa [step0] using hlt)
                · simp only [hlt, false_and, ↓reduceDIte]
                  have hSum3 : d0.w + hwConcatSumAxis 3 ds = outDims.w := by simpa [hInDims, hwConcatSumAxis] using hSumAx
                  simpa [step0] using hRestMid ch r col (by simpa [step0] using Nat.le_of_not_lt hlt) (by simp [step0, hSum3])
            have hOutNorm : TensorNormed outDims outT := fun ch r col => by
              rcases hAxis with rfl | rfl
              · simp only [outT, tsAll, beq_self_eq_true, ↓reduceIte]; unfold evalHwConcatPixel; simp only [↓reduceIte]
                split
                · exact hSrcN0 hNorm0Ok _ _ _
                · exact hNormRest ch r col _
              · simp only [outT, tsAll, show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                unfold evalHwConcatPixel; simp only [show ((3 : Nat) = 2) = False by decide, ↓reduceIte]
                split
                · exact hSrcN0 hNorm0Ok _ _ _
                · exact hNormRest ch r col _
            have hInvMid' := liveStateMatch_cons_fresh (isNormed := true) (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInvMid)
              hFreshV hParentV hParentM (fun _ => hOutNorm)
            obtain ⟨vEnvF, stF, tsAfter, remTasks, nextTaskIdF, locF, hTasksAfter, hNextIdF, hEvRest,
                hRunRest, hInvF, hFin, hInF, hOutF⟩ :=
              validateDagStepsWithCont_sound hrestV (domExt_cons hDom outId outDims outT) hInvMid' hRestVal
            refine ⟨vEnvF, stF, task0 :: (tsConsumedRest ++ tsAfter), remTasks, nextTaskIdF, locF,
              by simp [hTasksRest, hTasksAfter, List.append_assoc], by simp [hNextIdF, hNextIdMid]; omega,
              by simp [evalDagNodes, hEval1, hEvRest], ?_, hInvF, hFin,
              hInF.trans (hInMid.trans hOutPres0.1),
              fun hF => (hOutF hF).trans ((hOutMid (hNoOutDst0 hF)).trans (hOutPres0.2.1 (hNoOutDst0 hF)))⟩
            simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]
            rw [runTasksFrom_append_dag, hRunMid]; simp only [bind, Except.bind, ← hNextIdMid]; exact hRunRest
termination_by _ _ _ _ _ nodes _ _ _ _ _ _ _ _ => nodes.length

private theorem validateDagSteps_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {lastUse : ValueId → Nat}
    {nodeIdx taskId : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nodes : List DagAneNode} {tasks : List DecodedTask}
    {loc locFinal : LiveLocMap} {st : ProgState}
    (hNodesV : DagNodesValid sEnv nodes sEnvOut)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hVal : validateDagSteps hwx info out0 totalTasks lastUse nodeIdx taskId nodes tasks loc = .ok locFinal) :
    ∃ vEnvFinal stFinal, evalDagNodes vEnv nodes = some vEnvFinal ∧
      Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
      LiveStateMatch out0 vEnvFinal locFinal stFinal := by
  unfold validateDagSteps at hVal
  obtain ⟨vEnvF, stF, tsConsumed, remTasks, _, locF, hTasks, _, hEv, hRun, hInvF, hFin, _, _⟩ :=
    validateDagStepsWithCont_sound hNodesV hDom hInv hVal
  cases remTasks with
  | nil =>
    cases hFin
    rw [List.append_nil] at hTasks
    subst hTasks
    exact ⟨vEnvF, stF, hEv, hRun, hInvF⟩
  | cons _ _ => cases hFin

-- ============================================================================
-- 4. Initial Input State, `validateDagHwx_sound`, and End-to-End `S_c2_dag`
-- ============================================================================

private theorem inputSurfRegion_stridesOk (s : ValidatedSurface) (d : TensorDims) :
    memPortStridesOk (inputSurfRegion s d).port d.c d.h d.w :=
  ⟨rfl, alignUp64_dvd _, surfPlane_dvd_64 d, alignUp64_ge _, Nat.le_refl _⟩

theorem surfaceOf_getD_inputPort (d : TensorDims) (t : Tensor UInt16 d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    (surfaceOf d t).getD
      (({ layout := .chw, base := 0, chanStride := surfPlane d, rowStride := surfRow d } : MemPort).offset
        ch.val r.val col.val / 2) none = some (t ch r col) := by
  have hrow : 2 * d.w ≤ surfRow d := alignUp64_ge _
  have hr64 : surfRow d % 64 = 0 := alignUp64_dvd _
  have hp64 : surfPlane d % 64 = 0 := surfPlane_dvd_64 d
  have hr2 : surfRow d % 2 = 0 := by omega
  have hp2 : surfPlane d % 2 = 0 := by omega
  have hspEv : surfSpan d % 2 = 0 := by unfold surfSpan; rw [Nat.mul_mod, hp2]; simp
  have hrc : r.val * surfRow d + 2 * col.val < surfPlane d := mul_add_lt_mul r.isLt (by omega)
  have hlt : surfOffset d ch.val r.val col.val < surfSpan d := by
    unfold surfOffset surfSpan; have := mul_add_lt_mul ch.isLt hrc; omega
  have hev : surfOffset d ch.val r.val col.val % 2 = 0 := surfOffset_even d ch.val r.val col.val
  have hOffEq : ({ layout := .chw, base := 0, chanStride := surfPlane d, rowStride := surfRow d } : MemPort).offset
      ch.val r.val col.val = surfOffset d ch.val r.val col.val := by simp [MemPort.offset, surfOffset]
  have ⟨hdP, hmP⟩ := div_mod_linear (a := ch.val) hrc
  have ⟨hdR, hmR⟩ := div_mod_linear (a := r.val) (show 2 * col.val < surfRow d by omega)
  have hAssoc : surfOffset d ch.val r.val col.val = ch.val * surfPlane d + (r.val * surfRow d + 2 * col.val) := by
    unfold surfOffset; omega
  have hdivP : surfOffset d ch.val r.val col.val / surfPlane d = ch.val := by rw [hAssoc]; exact hdP
  have hmodP : surfOffset d ch.val r.val col.val % surfPlane d = r.val * surfRow d + 2 * col.val := by rw [hAssoc]; exact hmP
  have hIdxLt : surfOffset d ch.val r.val col.val / 2 < surfSpan d / 2 := by omega
  have hMul : 2 * (surfOffset d ch.val r.val col.val / 2) = surfOffset d ch.val r.val col.val := by omega
  rw [hOffEq, Array.getD_eq_getD_getElem?]
  simp only [surfaceOf, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some, hMul,
    hdivP, hmodP, hdR, hmR, ch.isLt, r.isLt, show 2 * col.val / 2 = col.val by omega, col.isLt, and_self]

theorem find_zip_nodup {α β : Type} {f : α → UInt64} :
    ∀ {xs : List α} {ys : List β} {a : α} {b : β},
      (xs.map f).Nodup → (a, b) ∈ xs.zip ys →
      (xs.zip ys).find? (fun p => f p.1 == f a) = some (a, b)
  | [], _, _, _, _, hm => by simp at hm
  | _ :: _, [], _, _, _, hm => by simp at hm
  | x :: xs, y :: ys, a, b, hnd, hm => by
    rcases List.nodup_cons.mp hnd with ⟨hNotMem, hndRest⟩
    rcases List.mem_cons.mp hm with heq | hmRest
    · cases heq; simp
    · have hne : f x ≠ f a := fun hEq => hNotMem (List.mem_map.mpr ⟨a, (List.of_mem_zip hmRest).1, hEq.symm⟩)
      simp [beq_eq_false_iff_ne.mpr hne, find_zip_nodup hndRest hmRest]

private theorem initDagLoc_props {inputsNormed : Bool} :
    ∀ {ss : List ValidatedSurface} {inps : List DagAneInput} {loc0 : LiveLocMap},
      initDagLoc inputsNormed ss inps = .ok loc0 →
      (∀ (s : ValidatedSurface) (inp : DagAneInput), (s, inp) ∈ ss.zip inps → s.span.toNat = surfSpan inp.dims) ∧
      (∀ v reg d normed, (v, reg, d, normed) ∈ loc0 →
        ∃ s, (s, { id := v, dims := d : DagAneInput }) ∈ ss.zip inps ∧ reg = inputSurfRegion s d ∧ normed = inputsNormed)
  | [], [], _, h => by cases h; exact ⟨fun _ _ hm => by simp at hm, fun _ _ _ _ hm => by simp at hm⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | s :: ss, inp :: inps, _, h => by
    unfold initDagLoc at h
    obtain ⟨hSpan, h⟩ := bind_guard_beq h
    obtain ⟨rest, hRest, hPure⟩ := except_bind_ok_dag h; cases hPure
    have ⟨hSpRest, hLocRest⟩ := initDagLoc_props hRest
    refine ⟨fun s' inp' hm => ?_, fun v reg d normed hm => ?_⟩
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact hSpan
      · exact hSpRest s' inp' hm'
    · rcases List.mem_cons.mp hm with heq | hm'
      · cases heq; exact ⟨s, List.mem_cons_self .., rfl, rfl⟩
      · obtain ⟨s', hm', hr', hn'⟩ := hLocRest v reg d normed hm'; exact ⟨s', List.mem_cons_of_mem _ hm', hr', hn'⟩

theorem mem_zip_ofFn_find {n : Nat} (ss : List ValidatedSurface)
    (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims) (hlen : ss.length = n) :
    ∀ {s : ValidatedSurface} {v : ValueId} {d : TensorDims},
      (s, { id := v, dims := d : DagAneInput }) ∈ ss.zip (List.ofFn f) →
      ∃ (i : Fin n), (f i).dims = d ∧ (f i).id = v ∧
        (s, surfaceOf (f i).dims (g i)) ∈ ss.zip (List.ofFn fun j : Fin n => surfaceOf (f j).dims (g j)) ∧
        ((f i).id, (⟨(f i).dims, g i⟩ : DagVal)) ∈
          List.ofFn (fun j : Fin n => ((f j).id, (⟨(f j).dims, g j⟩ : DagVal))) := by
  induction n generalizing ss with
  | zero => intro _ _ _ hm; simp [List.ofFn] at hm
  | succ k ih =>
    cases ss with
    | nil => simp at hlen
    | cons s0 srest =>
      intro s v d hm; rw [List.ofFn_succ] at hm
      rcases List.mem_cons.mp hm with heq | hmRest
      · obtain ⟨hs, hf⟩ := Prod.mk.inj heq; subst hs
        exact ⟨0, congrArg DagAneInput.dims hf.symm, congrArg DagAneInput.id hf.symm,
          by rw [List.ofFn_succ]; exact List.mem_cons_self ..,
          by rw [List.ofFn_succ]; exact List.mem_cons_self ..⟩
      · obtain ⟨i, hd, hid, hSurf, hEnv⟩ :=
          ih srest (fun j => f j.succ) (fun j => g j.succ) (by simpa using hlen) hmRest
        exact ⟨i.succ, hd, hid,
          by rw [List.ofFn_succ]; exact List.mem_cons_of_mem _ hSurf,
          by rw [List.ofFn_succ]; exact List.mem_cons_of_mem _ hEnv⟩

theorem lookupDagVal_of_mem_nodup :
    ∀ {env : DagEnv} {v : ValueId} {val : DagVal},
      (env.map Prod.fst).Nodup → (v, val) ∈ env → lookupDagVal env v = some val
  | [], _, _, _, hm => by cases hm
  | (k, _) :: rest, v, val, hnd, hm => by
    rcases List.nodup_cons.mp hnd with ⟨hNotMem, hndRest⟩
    rcases List.mem_cons.mp hm with heq | hmRest
    · cases heq; simp [lookupDagVal]
    · have hne : k ≠ v := fun hEq => by subst hEq; exact hNotMem (List.mem_map.mpr ⟨(k, val), hmRest, rfl⟩)
      unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hne, lookupDagVal_of_mem_nodup hndRest hmRest]

private theorem initEnv_dom_aux {n : Nat} (f : Fin n → DagAneInput)
    (g : (i : Fin n) → Tensor UInt16 (f i).dims) (k : ValueId) :
    (lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) k).isSome =
    (lookupShape (dagInputShapeEnv (List.ofFn f)) k).isSome := by
  induction n with
  | zero => simp [List.ofFn, lookupDagVal, dagInputShapeEnv, lookupShape]
  | succ _ ih =>
    rw [List.ofFn_succ, List.ofFn_succ, dagInputShapeEnv, lookupDagVal, lookupShape]
    by_cases hEq : (f 0).id == k
    · simp [hEq]
    · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ih (fun i => f i.succ) (fun i => g i.succ)

theorem initDagEnv_dom (desc : DagAneDesc) (xs : desc.Inputs) (k : ValueId) :
    (lookupDagVal (initDagEnv desc xs) k).isSome =
    (lookupShape (dagInputShapeEnv desc.inputs.toList) k).isSome := by
  have hToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  rw [hToList]; exact initEnv_dom_aux (fun i => desc.inputs[i]) xs k

theorem initMultiDagEnv_dom (desc : MultiDagAneDesc) (xs : desc.Inputs) (k : ValueId) :
    (lookupDagVal (initMultiDagEnv desc xs) k).isSome =
    (lookupShape (dagInputShapeEnv desc.inputs.toList) k).isSome := by
  have hToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  rw [hToList]; exact initEnv_dom_aux (fun i => desc.inputs[i]) xs k

theorem initMultiDagEnv_shapesMatch (desc : MultiDagAneDesc) (xs : desc.Inputs) :
    EnvShapesMatch (dagInputShapeEnv desc.inputs.toList) (initMultiDagEnv desc xs) := by
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput) (g : (i : Fin n) → Tensor UInt16 (f i).dims)
      (v : ValueId) (d : TensorDims),
      lookupShape (dagInputShapeEnv (List.ofFn f)) v = some d →
      ∃ t : Tensor UInt16 d,
        lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) v = some ⟨d, t⟩ := by
    intro n; induction n with
    | zero => intro _ _ _ _ hl; simp [List.ofFn, dagInputShapeEnv, lookupShape] at hl
    | succ _ ih =>
      intro f g v d hl
      rw [List.ofFn_succ, dagInputShapeEnv, lookupShape] at hl; rw [List.ofFn_succ, lookupDagVal]
      by_cases hEq : (f 0).id == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢; subst hl; exact ⟨g 0, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢; exact ih (fun i => f i.succ) (fun i => g i.succ) v d hl
  intro v d hl
  rw [show desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) from
    List.ext_getElem (by simp) (by simp)] at hl
  exact hAux (fun i => desc.inputs[i]) xs v d hl

theorem all_inputSurf_size_eq
    {info : HwxInfo} {inputs : Array DagAneInput}
    {xs : (i : Fin inputs.size) → Tensor UInt16 inputs[i].dims}
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = inputs.size)
    (hSpans : ∀ s inp, (s, inp) ∈ (info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList →
      s.span.toNat = surfSpan inp.dims) :
    ((info.surfaces.filter (·.direction == .input)).zip
      (Array.ofFn fun i : Fin inputs.size => surfaceOf inputs[i].dims (xs i))).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true := by
  rw [Array.all_eq_true]; intro idx hidx
  have hidx1 : idx < (info.surfaces.filter (·.direction == .input)).size := by simp at hidx; omega
  have hlenZ : idx < ((info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList).length := by
    rw [List.length_zip, Array.length_toList, Array.length_toList]; omega
  have hMem : ((info.surfaces.filter (·.direction == .input))[idx], inputs[idx]'(by omega)) ∈
      (info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList := by
    simpa only [List.getElem_zip, Array.getElem_toList] using List.getElem_mem hlenZ
  simp [surfaceOf, hSpans _ _ hMem]

theorem init_inputSurf_lookup
    {info : HwxInfo} {inputs : Array DagAneInput}
    {xs : (i : Fin inputs.size) → Tensor UInt16 inputs[i].dims}
    {outs0 : Array (ValidatedSurface × Machine.Surface UInt16)}
    {s : ValidatedSurface} {v : ValueId} {d : TensorDims}
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = inputs.size)
    (hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hsMem : (s, { id := v, dims := d : DagAneInput }) ∈
      (info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList) :
    ∃ i : Fin inputs.size,
      inputs[i].dims = d ∧
      inputs[i].id = v ∧
      lookupDagVal
        (List.ofFn fun j : Fin inputs.size => (inputs[j].id, (⟨inputs[j].dims, xs j⟩ : DagVal)))
        inputs[i].id = some ⟨inputs[i].dims, xs i⟩ ∧
      ProgState.readBuf
        { inputs := (info.surfaces.filter (·.direction == .input)).zip
            (Array.ofFn fun j : Fin inputs.size => surfaceOf inputs[j].dims (xs j))
          outputs := outs0, l2 := #[], scratch := #[] }
        (.inputSurf s.sect.addr s.span.toNat) = .ok (surfaceOf inputs[i].dims (xs i)) := by
  let surfs := Array.ofFn fun j : Fin inputs.size => surfaceOf inputs[j].dims (xs j)
  have hSurfToList : surfs.toList = List.ofFn (fun j : Fin inputs.size => surfaceOf inputs[j].dims (xs j)) := by
    apply List.ext_getElem <;> simp [surfs]
  have hInpToList : inputs.toList = List.ofFn (fun j : Fin inputs.size => inputs[j]) := by
    apply List.ext_getElem <;> simp
  rw [hInpToList] at hsMem
  obtain ⟨i, hd, hid, hSurfMem, hEnvMem⟩ :=
    mem_zip_ofFn_find (info.surfaces.filter (·.direction == .input)).toList
      (fun j => inputs[j]) xs (by rw [Array.length_toList]; exact hInSz) hsMem
  have hEnvNd : ((List.ofFn fun j : Fin inputs.size => (inputs[j].id, (⟨inputs[j].dims, xs j⟩ : DagVal))).map Prod.fst).Nodup := by
    have hmap : (List.ofFn fun j : Fin inputs.size => (inputs[j].id, (⟨inputs[j].dims, xs j⟩ : DagVal))).map Prod.fst =
        inputs.toList.map (·.id) := by apply List.ext_getElem <;> simp
    rw [hmap]; exact hIdNd
  have hReadBuf : ProgState.readBuf
      { inputs := (info.surfaces.filter (·.direction == .input)).zip surfs
        outputs := outs0, l2 := #[], scratch := #[] }
      (.inputSurf s.sect.addr s.span.toNat) = .ok (surfaceOf inputs[i].dims (xs i)) := by
    have hZip : ((info.surfaces.filter (·.direction == .input)).zip surfs).toList =
        (info.surfaces.filter (·.direction == .input)).toList.zip surfs.toList := by
      apply List.ext_getElem <;> simp
    have hFind : ∀ {α : Type} (a : Array α) (p : α → Bool), a.find? p = a.toList.find? p := fun a _ => by cases a; simp
    dsimp only [ProgState.readBuf]
    rw [hFind, hZip, hSurfToList, find_zip_nodup (f := fun s : ValidatedSurface => s.sect.addr) hInNdList hSurfMem]
  exact ⟨i, hd, hid, lookupDagVal_of_mem_nodup hEnvNd hEnvMem, hReadBuf⟩

private theorem init_dag_progState
    {info : HwxInfo} {out0 : ValidatedSurface} {inputs : Array DagAneInput}
    {inputsNormed : Bool} {loc0 : LiveLocMap}
    (xs : (i : Fin inputs.size) → Tensor UInt16 inputs[i].dims)
    (hInSz : (info.surfaces.filter (·.direction == .input)).size = inputs.size)
    (hOutEq : info.surfaces.filter (·.direction == .output) = #[out0])
    (hInNdB : decide ((info.surfaces.filter (·.direction == .input)).map (·.sect.addr)).toList.Nodup = true)
    (hIdNd : (inputs.toList.map (·.id)).Nodup)
    (hInPos : ∀ inp ∈ inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w)
    (hLoc0 : initDagLoc inputsNormed (info.surfaces.filter (·.direction == .input)).toList inputs.toList = .ok loc0)
    (hNorm : inputsNormed = true → ∀ (i : Fin inputs.size), TensorNormed inputs[i].dims (xs i)) :
    let surfs := Array.ofFn fun i : Fin inputs.size => surfaceOf inputs[i].dims (xs i)
    let st0 : ProgState := {
      inputs := (info.surfaces.filter (·.direction == .input)).zip surfs
      outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
      l2 := #[], scratch := #[]
    }
    ((info.surfaces.filter (·.direction == .input)).zip surfs).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true ∧
    LiveStateMatch out0
      (List.ofFn fun i : Fin inputs.size => (inputs[i].id, (⟨inputs[i].dims, xs i⟩ : DagVal)))
      loc0 st0 := by
  intro surfs st0
  have ⟨hSpans, hLoc0Mem⟩ := initDagLoc_props hLoc0
  have hInNdList : ((info.surfaces.filter (·.direction == .input)).toList.map (·.sect.addr)).Nodup := by
    simpa using of_decide_eq_true hInNdB
  refine ⟨all_inputSurf_size_eq hInSz hSpans, ⟨Array.replicate (out0.span.toNat / 2) none, by simp [st0, hOutEq]⟩, ?_⟩
  intro v reg d normed hm
  obtain ⟨s, hsMem, rfl, rfl⟩ := hLoc0Mem v reg d normed hm
  obtain ⟨i, hd, hid, hValLu, hReadBuf⟩ := init_inputSurf_lookup hInSz hInNdList hIdNd hsMem
  have hPosI := hInPos inputs[i] (Array.getElem_mem_toList i.isLt)
  subst hd; subst hid
  exact ⟨⟨hPosI.1, hPosI.2.1, hPosI.2.2, inputSurfRegion_stridesOk s inputs[i].dims⟩,
    xs i, hValLu,
    ⟨surfaceOf inputs[i].dims (xs i), hReadBuf,
      fun ch r col => surfaceOf_getD_inputPort inputs[i].dims (xs i) ch r col⟩,
    fun hc => hNorm hc i⟩

theorem runProgram_of_tasks
    {hwx : ByteArray} {info : HwxInfo} {text : ByteArray} {tasks : Array DecodedTask}
    {surfs : Array (Surface UInt16)} {out0 : ValidatedSurface} {stFinal : ProgState} {y : Surface UInt16}
    (hSlice : readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat = .ok text)
    (hDecode : decodeTaskStream info.target text = .ok tasks)
    (hTGe : 1 ≤ tasks.size)
    (hInNdB : decide ((info.surfaces.filter (·.direction == .input)).map (·.sect.addr)).toList.Nodup = true)
    (hOutNdB : decide ((info.surfaces.filter (·.direction == .output)).map (·.sect.addr)).toList.Nodup = true)
    (hInSurfSz : surfs.size = (info.surfaces.filter (·.direction == .input)).size)
    (hAllSurfSize : ((info.surfaces.filter (·.direction == .input)).zip surfs).all
      (fun p => p.2.size == p.1.span.toNat / 2) = true)
    (hRunTasks : Machine.runTasksFrom hwx info tasks.size 0 tasks.toList
      { inputs := (info.surfaces.filter (·.direction == .input)).zip surfs
        outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
        l2 := #[], scratch := #[] } = .ok stFinal)
    (hyEq : stFinal.outputs = #[(out0, y)]) :
    Machine.runProgram hwx info surfs = .ok #[y] := by
  unfold Machine.runProgram
  simp only [hSlice, hDecode, show ¬(tasks.size < 1) by omega, hInNdB, hOutNdB, hInSurfSz,
    hAllSurfSize, bne_self_eq_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    bind, Except.bind, pure, Except.pure]
  rw [hRunTasks]; simp [hyEq]

private theorem validateDagHwx_sound_desc
    (aneIn : AneProgram) (hwx : ByteArray) (info : HwxInfo) (strict : Bool)
    (desc : DagAneDesc) (hValid : desc.Valid)
    (hDesc : extractDagAne? aneIn = some desc)
    (hVal : validateDagHwx aneIn hwx info strict = .ok ())
    (xs : desc.Inputs) :
    ∃ y, Machine.runProgram hwx info (desc.inputSurfaces xs) = .ok #[y] ∧
      ∀ (ch : Fin desc.outDims.c) (r : Fin desc.outDims.h) (col : Fin desc.outDims.w),
        elem desc.outDims y ch r col = some (desc.eval hValid xs ch r col) := by
  unfold validateDagHwx at hVal; rw [hDesc] at hVal
  obtain ⟨text, hSlice, hv1⟩ := except_bind_ok_dag hVal; clear hVal
  obtain ⟨tasks, hDecode, hv2⟩ := except_bind_ok_dag hv1; clear hv1
  obtain ⟨hTGe, hv3⟩ := bind_guard_ok hv2; clear hv2
  have hTGe : 1 ≤ tasks.size := by simpa using hTGe
  dsimp only at hv3
  have hAfterVar :
      (do
        let ins := info.surfaces.filter (fun s : ValidatedSurface => s.direction == SurfaceDirection.input)
        let outs := info.surfaces.filter (fun s : ValidatedSurface => s.direction == SurfaceDirection.output)
        guardOk (ins.size == desc.inputs.size)
          s!"DAG validator: expected {desc.inputs.size} input surface(s), got {ins.size}"
        guardOk (outs.size == 1)
          s!"DAG validator: expected 1 output surface, got {outs.size}"
        guardOk (decide (ins.map (fun s : ValidatedSurface => s.sect.addr)).toList.Nodup)
          "DAG validator: duplicate input surface VM address"
        guardOk (decide (outs.map (fun s : ValidatedSurface => s.sect.addr)).toList.Nodup)
          "DAG validator: duplicate output surface VM address"
        let out0 ← requireSome outs[0]? "DAG validator: missing output surface 0"
        let loc0 ← initDagLoc false ins.toList desc.inputs.toList
        let lastUse := lastUseOf desc.nodes.toList desc.outId desc.nodes.size
        let locFinal ← validateDagSteps hwx info out0 tasks.size lastUse 0 0
          desc.nodes.toList tasks.toList loc0
        let (outReg, outDims, _) ← requireSome (lookupLoc locFinal desc.outId)
          s!"DAG validator: output value {desc.outId} missing from final live map"
        guardOk (decide (outDims = desc.outDims))
          s!"DAG validator: final output dims {repr outDims} != expected {repr desc.outDims}"
        guardOk (memRegionEquiv desc.outDims outReg (outputSurfRegion out0 desc.outDims))
          "DAG validator: final output region does not match output surface 0"
        guardOk (out0.span.toNat == surfSpan desc.outDims)
          s!"DAG validator: output surface span {out0.span.toNat} != expected {surfSpan desc.outDims}") = .ok () := by
    split at hv3
    · obtain ⟨_, _, hv4⟩ := except_bind_ok_dag hv3; exact hv4
    · exact hv3
  clear hv3
  obtain ⟨hInSz, hv4⟩ := bind_guard_beq hAfterVar; clear hAfterVar
  obtain ⟨hOutSz, hv5⟩ := bind_guard_beq hv4; clear hv4
  obtain ⟨hInNdB, hv6⟩ := bind_guard_ok hv5; clear hv5
  obtain ⟨hOutNdB, hv7⟩ := bind_guard_ok hv6; clear hv6
  obtain ⟨out0, hOut0, hv8⟩ := bind_requireSome_ok hv7; clear hv7
  obtain ⟨loc0, hLoc0, hv9⟩ := except_bind_ok_dag hv8; clear hv8
  obtain ⟨locFinal, hSteps, hv10⟩ := except_bind_ok_dag hv9; clear hv9
  obtain ⟨⟨outReg, outDims, outNorm⟩, hOutLoc, hVal1⟩ := bind_requireSome_ok hv10; clear hv10; dsimp only at hVal1
  obtain ⟨hOutDimsEq, hVal2⟩ := bind_guard_decide hVal1; clear hVal1; rcases hOutDimsEq with rfl
  obtain ⟨hOutRegEq, _⟩ := bind_guard_ok hVal2; clear hVal2
  have hOutsEq := array_eq_singleton_of_size_one hOutSz hOut0
  rcases hValid with ⟨hI1, hI3, hN1, hIdNd, hInPos, envFinal, hNodesV, hOutNone0, hOutShape⟩
  obtain ⟨hAllSurfSize, hInv0⟩ :=
    init_dag_progState xs hInSz hOutsEq hInNdB hIdNd hInPos hLoc0 (fun hc => by cases hc)
  obtain ⟨vEnvFinal, stFinal, hEvNodes, hRunTasks, hInvFinal⟩ :=
    validateDagSteps_sound hNodesV (initDagEnv_dom desc xs) hInv0 hSteps
  rcases hInvFinal.1 with ⟨y, hyEq⟩
  have ⟨_, tOut, htOutLookup, hOutM0, _⟩ := hInvFinal.2 desc.outId outReg desc.outDims outNorm (lookupLoc_mem hOutLoc)
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hOutRegEq) hOutM0 with ⟨bufOut, hReadOut, hElemOut⟩
  simp only [outputSurfRegion, ProgState.readBuf, hyEq, beq_self_eq_true, Array.find?_singleton,
    ↓reduceIte, Except.ok.injEq] at hReadOut; subst hReadOut
  have hEvalGet : desc.eval ⟨hI1, hI3, hN1, hIdNd, hInPos, envFinal, hNodesV, hOutNone0, hOutShape⟩ xs = tOut := by
    unfold DagAneDesc.eval; simp [DagAneDesc.evalTensor, hEvNodes, htOutLookup]
  refine ⟨y, runProgram_of_tasks hSlice hDecode hTGe hInNdB hOutNdB
    (by simp [DagAneDesc.inputSurfaces, hInSz]) hAllSurfSize hRunTasks hyEq, fun ch r col => ?_⟩
  rw [hEvalGet]
  have hOffEq : (outputSurfRegion out0 desc.outDims).port.offset ch.val r.val col.val =
      surfOffset desc.outDims ch.val r.val col.val := by simp [outputSurfRegion, MemPort.offset, surfOffset]
  unfold elem; rw [← hOffEq]; exact hElemOut ch r col

/-- Reusable Translation Validator soundness theorem for multi-task DAGs (any `strict : Bool`). -/
theorem validateDagHwx_sound
    (aneIn : AneProgram) (hwx : ByteArray) (info : HwxInfo) (strict : Bool := false)
    (hVal : validateDagHwx aneIn hwx info strict = .ok ())
    (h : DagAneProgram aneIn) (xs : DagAneInputs aneIn h) :
    ∃ y, Machine.runProgram hwx info (dagAneInputSurfaces aneIn h xs) = .ok #[y] ∧
      ∀ (ch : Fin (dagAneOutDims aneIn h).c) (r : Fin (dagAneOutDims aneIn h).h)
        (col : Fin (dagAneOutDims aneIn h).w),
        elem (dagAneOutDims aneIn h) y ch r col = some (dagAneSem aneIn h xs ch r col) :=
  validateDagHwx_sound_desc aneIn hwx info strict (dagAneDesc aneIn h) (dagAneDesc_valid aneIn h)
    (Option.some_get h).symm hVal xs

/-- When `validateDagHwx` succeeds with `strict = true`, `aneIn` is guaranteed to be a `DagAneProgram`. -/
theorem validateDagHwx_strict_extract
    {aneIn : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hVal : validateDagHwx aneIn hwx info true = .ok ()) :
    DagAneProgram aneIn := by
  unfold validateDagHwx at hVal
  cases hExt : extractDagAne? aneIn with
  | none => simp [hExt] at hVal
  | some _ => simp [DagAneProgram, hExt]

-- ============================================================================
-- 4b. Multi-Output Packed Surface Soundness (`validatePackedOutputs_sound`, `validateMultiDagHwx_sound`)
-- ============================================================================

theorem surfSpan_dvd_64 (d : TensorDims) : surfSpan d % 64 = 0 := by
  unfold surfSpan; rw [Nat.mul_mod, surfPlane_dvd_64]; simp

theorem packedOutOffset_dvd_64 (outs : Array DagAneOutput) (oi : Nat) :
    packedOutOffset outs oi % 64 = 0 := by
  have hGo : ∀ (rem j acc : Nat), rem = min oi outs.size - j → acc % 64 = 0 →
      packedOutOffset.go outs oi j acc % 64 = 0 := by
    intro rem; induction rem with
    | zero =>
      intro j acc hrem hacc; unfold packedOutOffset.go
      simp only [show ¬ j < min oi outs.size by omega, ↓reduceDIte]; exact hacc
    | succ r ih =>
      intro j acc hrem hacc; unfold packedOutOffset.go
      simp only [show j < min oi outs.size by omega, ↓reduceDIte]
      have hSp := surfSpan_dvd_64 outs[j].dims
      exact ih (j + 1) (acc + surfSpan outs[j].dims) (by omega) (by omega)
  exact hGo (min oi outs.size) 0 0 (by omega) rfl

theorem packedOutOffset_zero (outs : Array DagAneOutput) :
    packedOutOffset outs 0 = 0 := by
  unfold packedOutOffset packedOutOffset.go; simp

theorem elemAt_zero_eq_elem (d : TensorDims) (y : Surface UInt16)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    elemAt d 0 y ch r col = elem d y ch r col := by
  unfold elemAt elem; simp

/-- Every already-packed logical output `j < oi` lives at `outputSurfRegionAt out0 d slotOff`
    in `st` and is recorded in `packedSlots`. -/
def PackedSlotsMatch (out0 : ValidatedSurface) (allOuts : Array DagAneOutput)
    (vEnv : DagEnv) (st : ProgState) (oi : Nat)
    (packedSlots : List (MemRegion × TensorDims)) : Prop :=
  ∀ j (hj : j < oi) (hjSz : j < allOuts.size),
    let spec := allOuts[j]
    let expReg := outputSurfRegionAt out0 spec.dims (packedOutOffset allOuts j)
    (expReg, spec.dims) ∈ packedSlots ∧
    RegionValid expReg spec.dims ∧
    ∃ t : Tensor UInt16 spec.dims,
      lookupDagVal vEnv spec.id = some ⟨spec.dims, t⟩ ∧
      RegionMatches st expReg spec.dims t

/-- Soundness of trailing packed multi-output stores (`validatePackedOutputs`). -/
theorem validatePackedOutputs_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
    {totalTasks : Nat} {allOuts : Array DagAneOutput} {vEnv : DagEnv} :
    ∀ {oi taskId : Nat} {remOuts : List DagAneOutput} {tasks : List DecodedTask}
      {loc : LiveLocMap} {packedSlots : List (MemRegion × TensorDims)} {st : ProgState}
      (_hLen : oi + remOuts.length = allOuts.size),
      (∀ k (hk : k < remOuts.length), remOuts[k] = allOuts[oi + k]'(by omega)) →
      LiveStateMatch out0 vEnv loc st →
      PackedSlotsMatch out0 allOuts vEnv st oi packedSlots →
      validatePackedOutputs info out0 allOuts oi remOuts taskId tasks loc packedSlots = .ok () →
      ∃ stFinal y,
        Machine.runTasksFrom hwx info totalTasks taskId tasks st = .ok stFinal ∧
        stFinal.outputs = #[(out0, y)] ∧
        ∀ (idx : Fin allOuts.size),
          ∃ t : Tensor UInt16 allOuts[idx].dims,
            lookupDagVal vEnv allOuts[idx].id = some ⟨allOuts[idx].dims, t⟩ ∧
            RegionMatches stFinal
              (outputSurfRegionAt out0 allOuts[idx].dims (packedOutOffset allOuts idx.val))
              allOuts[idx].dims t
  | oi, taskId, [], tasks, loc, packedSlots, st, hLen, _, hInv, hPacked, hVal => by
    unfold validatePackedOutputs at hVal
    have hEmpty := guardOk_ok_dag hVal
    cases tasks with
    | cons _ _ => simp at hEmpty
    | nil =>
      rcases hInv.1 with ⟨y, hy⟩
      have hOiEq : oi = allOuts.size := by simp at hLen; exact hLen
      exact ⟨st, y, rfl, hy, fun idx =>
        let ⟨_, _, t, hLu, hM⟩ := hPacked idx.val (hOiEq ▸ idx.isLt) idx.isLt
        ⟨t, hLu, hM⟩⟩
  | oi, taskId, outSpec :: restOuts, tasks, loc, packedSlots, st, hLen, hIdxEq, hInv, hPacked, hVal => by
    unfold validatePackedOutputs at hVal
    obtain ⟨⟨curReg, curDims, curNorm⟩, hLocOut, hVal1⟩ := bind_requireSome_ok hVal; dsimp only at hVal1
    obtain ⟨hDimsEq, hVal2⟩ := bind_guard_decide hVal1; rcases hDimsEq.symm with rfl
    have hOiLt : oi < allOuts.size := by simp at hLen; omega
    have hSpecEq : outSpec = allOuts[oi] := by
      have h := hIdxEq 0 (Nat.zero_lt_succ _); simp only [Nat.add_zero] at h; exact h
    have ⟨hCurV, tOut, htOutLu, hCurM, hCurN⟩ := hInv.2 outSpec.id curReg outSpec.dims curNorm (lookupLoc_mem hLocOut)
    let slotOff := packedOutOffset allOuts oi
    let expReg := outputSurfRegionAt out0 outSpec.dims slotOff
    have hExpV : RegionValid expReg outSpec.dims :=
      regionValid_canonChw ⟨hCurV.1, hCurV.2.1, hCurV.2.2.1⟩ (packedOutOffset_dvd_64 allOuts oi)
    have hLenRest : oi + 1 + restOuts.length = allOuts.size := by simp at hLen; omega
    have hIdxRest : ∀ k (hk : k < restOuts.length), restOuts[k] = allOuts[oi + 1 + k]'(by omega) := fun k hk => by
      have h := hIdxEq (k + 1) (Nat.succ_lt_succ hk)
      simp only [show oi + (k + 1) = oi + 1 + k by omega] at h; exact h
    let loc' := if restOuts.any (·.id == outSpec.id) then loc else loc.filter fun e => e.1 != outSpec.id
    have hLoc'Sub : ∀ e ∈ loc', e ∈ loc := fun e he => by
      dsimp only [loc'] at he
      split at he
      · exact he
      · exact (List.mem_filter.mp he).1
    by_cases hDirect : memRegionEquiv outSpec.dims curReg expReg = true
    · simp only [expReg, slotOff] at hDirect; simp only [hDirect, ↓reduceIte] at hVal2
      obtain ⟨_, _, hRestVal⟩ := except_bind_ok_dag hVal2
      have hInv' : LiveStateMatch out0 vEnv loc' st := ⟨hInv.1, fun v r d n hm => hInv.2 v r d n (hLoc'Sub _ hm)⟩
      have hPacked' : PackedSlotsMatch out0 allOuts vEnv st (oi + 1) ((expReg, outSpec.dims) :: packedSlots) := by
        intro j hj hjSz
        by_cases hjeq : j = oi
        · subst hjeq; rw [← hSpecEq]
          exact ⟨List.mem_cons_self .., hExpV, tOut, htOutLu,
            memRegionEquiv_regionMatches (memRegionEquiv_symm hDirect) hCurM⟩
        · obtain ⟨hMem, hV, tj, hLu, hM⟩ := hPacked j (by omega) hjSz
          exact ⟨List.mem_cons_of_mem _ hMem, hV, tj, hLu, hM⟩
      exact validatePackedOutputs_sound hLenRest hIdxRest hInv' hPacked' hRestVal
    · simp only [expReg, slotOff] at hDirect; simp only [hDirect, Bool.false_eq_true, ↓reduceIte] at hVal2
      obtain ⟨hNormOk, hVal3⟩ := bind_guard_ok hVal2
      cases tasks with
      | nil => cases hVal3
      | cons task restTasks =>
        obtain ⟨⟨dst, stages⟩, hViewCopy, hVal4⟩ := except_bind_ok_dag hVal3; dsimp only at hVal4
        obtain ⟨hDstEq, hVal5⟩ := bind_guard_ok hVal4
        obtain ⟨_, hDisjAll, hVal6⟩ := except_bind_ok_dag hVal5
        obtain ⟨_, hStageAll, hRestVal⟩ := except_bind_ok_dag hVal6
        obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, _, hFrame1⟩ :=
          validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
            ⟨hCurV.1, hCurV.2.1, hCurV.2.2.1⟩ (hCurN hNormOk) hInv.1 hCurM hViewCopy
        let packedLoc : LiveLocMap := packedSlots.map fun (r, pd) => (0, r, pd, true)
        have hInv1 : LiveStateMatch out0 vEnv loc' st1 :=
          ⟨hOuts1, fun v r d n hm =>
            let hmLoc := hLoc'Sub _ hm
            let ⟨hrv, tv, htvLu, hrm, hrn⟩ := hInv.2 v r d n hmLoc
            ⟨hrv, tv, htvLu,
              hFrame1 r d tv hrv hrm (checkDisjointAll_elim hDisjAll v r d n (List.mem_append_right _ hmLoc))
                (checkStageDisjointAll_elim hStageAll v r d n hmLoc), hrn⟩⟩
        have hPacked1 : PackedSlotsMatch out0 allOuts vEnv st1 (oi + 1) ((expReg, outSpec.dims) :: packedSlots) := by
          intro j hj hjSz
          by_cases hjeq : j = oi
          · subst hjeq; rw [← hSpecEq]
            exact ⟨List.mem_cons_self .., hExpV, tOut, htOutLu,
              memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1⟩
          · obtain ⟨hMem, hV, tj, hLu, hM⟩ := hPacked j (by omega) hjSz
            have hInAll : (0, outputSurfRegionAt out0 allOuts[j].dims (packedOutOffset allOuts j),
                allOuts[j].dims, true) ∈ packedLoc ++ loc :=
              List.mem_append_left loc (List.mem_map.mpr ⟨_, hMem, rfl⟩)
            exact ⟨List.mem_cons_of_mem _ hMem, hV, tj, hLu,
              hFrame1 _ _ tj hV hM (checkDisjointAll_elim hDisjAll _ _ _ _ hInAll)
                (fun hL2 => by simp [outputSurfRegionAt] at hL2)⟩
        obtain ⟨stFinal, y, hRunRest, hyEq, hOutAll⟩ :=
          validatePackedOutputs_sound hLenRest hIdxRest hInv1 hPacked1 hRestVal
        exact ⟨stFinal, y, by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest, hyEq, hOutAll⟩

/-- Reusable Translation Validator soundness theorem for multi-output (`K ≥ 1`) unstripped DAGs
    (`validateMultiDagHwx`), supporting SOK channel-split dense convs, `cSlice`/`cConcat`, and
    ABI v3 packed multi-output surfaces. -/
theorem validateMultiDagHwx_sound
    (prog : AneProgram) (hwx : ByteArray) (info : HwxInfo) (strict : Bool := false)
    (desc : MultiDagAneDesc)
    (hDesc : extractMultiDagAne? prog = some desc)
    (hVal : validateMultiDagHwx prog hwx info strict = .ok ())
    (xs : desc.Inputs)
    (hInputsNorm : desc.needsInputNeNorm = true →
      ∀ (ii : Fin desc.inputs.size)
        (ch : Fin desc.inputs[ii].dims.c) (r : Fin desc.inputs[ii].dims.h)
        (col : Fin desc.inputs[ii].dims.w),
        neNorm (xs ii ch r col) = xs ii ch r col) :
    ∃ y, Machine.runProgram hwx info (desc.inputSurfaces xs) = .ok #[y] ∧
      ∀ (oi : Fin desc.outputs.size)
        (ch : Fin desc.outputs[oi].dims.c) (r : Fin desc.outputs[oi].dims.h)
        (col : Fin desc.outputs[oi].dims.w),
        elemAt desc.outputs[oi].dims (packedOutOffset desc.outputs oi.val) y ch r col =
          some (desc.eval (extractMultiDagAne_valid hDesc) xs oi ch r col) := by
  have hValid := extractMultiDagAne_valid hDesc
  unfold validateMultiDagHwx at hVal; rw [hDesc] at hVal
  obtain ⟨text, hSlice, hv1⟩ := except_bind_ok_dag hVal; clear hVal
  obtain ⟨tasks, hDecode, hv2⟩ := except_bind_ok_dag hv1; clear hv1
  obtain ⟨hTGe, hv3⟩ := bind_guard_ok hv2; clear hv2; have hTGe : 1 ≤ tasks.size := by simpa using hTGe
  obtain ⟨hInSz, hv4⟩ := bind_guard_beq hv3; clear hv3
  obtain ⟨hOutSz, hv5⟩ := bind_guard_beq hv4; clear hv4
  obtain ⟨hInNdB, hv6⟩ := bind_guard_ok hv5; clear hv5
  obtain ⟨hOutNdB, hv7⟩ := bind_guard_ok hv6; clear hv6
  obtain ⟨out0, hOut0, hv8⟩ := bind_requireSome_ok hv7; clear hv7
  have hAfterSpan :
      (do
        let loc0 ← initDagLoc desc.needsInputNeNorm (info.surfaces.filter (fun s : ValidatedSurface => s.direction == SurfaceDirection.input)).toList desc.inputs.toList
        let lastUse := lastUseOfMulti desc.nodes.toList desc.outputs desc.nodes.size
        validateDagStepsWithCont hwx info out0 tasks.size lastUse
          (fun tid remTasks locF =>
            validatePackedOutputs info out0 desc.outputs 0 desc.outputs.toList tid remTasks locF [])
          0 0 desc.nodes.toList tasks.toList loc0) = .ok () := by
    dsimp only at hv8
    split at hv8 <;> (obtain ⟨_, _, hRest⟩ := except_bind_ok_dag hv8; exact hRest)
  clear hv8
  obtain ⟨loc0, hLoc0, hSteps⟩ := except_bind_ok_dag hAfterSpan; clear hAfterSpan
  have hOutsEq := array_eq_singleton_of_size_one hOutSz hOut0
  rcases hValid with ⟨_, _, _, _, hIdNd, hInPos, _, hNodesV, _⟩
  obtain ⟨hAllSurfSize, hInv0⟩ :=
    init_dag_progState xs hInSz hOutsEq hInNdB hIdNd hInPos hLoc0 (fun hc i ch r col => hInputsNorm hc i ch r col)
  obtain ⟨vEnvMid, stMid, tsCompute, remTasks, afterComputeId, locMid,
      hTasksSplit, hAfterComputeId, hEvNodes, hRunCompute, hInvMid, hPackVal, _, _⟩ :=
    validateDagStepsWithCont_sound hNodesV (initMultiDagEnv_dom desc xs) hInv0 hSteps
  obtain ⟨stFinal, y, hRunPack, hyEq, hOutAll⟩ :=
    validatePackedOutputs_sound (hwx := hwx) (totalTasks := tasks.size)
      (by simp) (fun _ _ => by simp) hInvMid (fun _ hj _ => by omega) hPackVal
  have hRunAll : Machine.runTasksFrom hwx info tasks.size 0 tasks.toList
      { inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
        outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
        l2 := #[], scratch := #[] } = .ok stFinal := by
    dsimp only [MultiDagAneDesc.inputSurfaces]
    rw [hTasksSplit, runTasksFrom_append_dag, hRunCompute]
    simp only [bind, Except.bind]
    have hIdEq : 0 + tsCompute.length = afterComputeId := hAfterComputeId.symm
    rw [hIdEq]; exact hRunPack
  refine ⟨y, runProgram_of_tasks hSlice hDecode hTGe hInNdB hOutNdB
    (by simp [MultiDagAneDesc.inputSurfaces, hInSz]) hAllSurfSize hRunAll hyEq, fun oi ch r col => ?_⟩
  clear hSteps hInv0 hInvMid hPackVal hRunCompute hRunPack hRunAll
  obtain ⟨tOut, htOutLu, ⟨bufOut, hReadOut, hElemOut⟩⟩ := hOutAll oi
  simp only [outputSurfRegionAt, ProgState.readBuf, hyEq, beq_self_eq_true, Array.find?_singleton,
    ↓reduceIte, Except.ok.injEq] at hReadOut; subst hReadOut
  have hEvalEq : desc.evalTensor xs oi = some tOut := by
    unfold MultiDagAneDesc.evalTensor; rw [hEvNodes]; dsimp only; rw [htOutLu]; simp
  have hEvalGet : desc.eval (extractMultiDagAne_valid hDesc) xs oi = tOut := by
    unfold MultiDagAneDesc.eval; simp [hEvalEq]
  rw [hEvalGet]
  have hElemOut' := hElemOut ch r col
  simp only [outputSurfRegionAt, MemPort.offset, Nat.add_assoc] at hElemOut'
  simpa only [elemAt, surfOffset, Nat.add_assoc] using hElemOut'

/-- When `validateMultiDagHwx` succeeds with `strict = true`, `prog` is guaranteed to be a
    `MultiDagAneProgram`. -/
theorem validateMultiDagHwx_strict_extract
    {prog : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hVal : validateMultiDagHwx prog hwx info true = .ok ()) :
    MultiDagAneProgram prog := by
  unfold validateMultiDagHwx at hVal
  cases hExt : extractMultiDagAne? prog with
  | none => simp [hExt] at hVal
  | some _ => simp [MultiDagAneProgram, hExt]

-- ============================================================================
-- 5. `compileAneProgram` Validation Gate & End-to-End `S_c2_dag`
-- ============================================================================

private theorem extractDagAne_to_multi {prog : AneProgram} {desc : DagAneDesc}
    (h : extractDagAne? prog = some desc) :
    extractMultiDagAne? prog = some {
      inputs := desc.inputs
      nodes := desc.nodes
      outputs := #[{ id := desc.outId, dims := desc.outDims }]
    } ∧
    ({ inputs := desc.inputs, nodes := desc.nodes,
       outputs := #[{ id := desc.outId, dims := desc.outDims }] } : MultiDagAneDesc).needsInputNeNorm = false := by
  unfold extractDagAne? at h; unfold extractMultiDagAne?
  split at h; · cases h
  split at h; · cases h
  rename_i _ hSz
  cases hOuts : prog.graph.outputs.toList with
  | nil => rw [hOuts] at h; cases h
  | cons outId tl =>
    cases tl with
    | cons _ _ => rw [hOuts] at h; cases h
    | nil =>
      rw [hOuts] at h
      have hOutSz : prog.graph.outputs.size = 1 := by simpa using congrArg List.length hOuts
      have hCond : (prog.graph.nodes.size < 1 || prog.graph.inputs.size < 1 ||
          prog.graph.inputs.size > 3 || prog.graph.outputs.size < 1) = false := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hSz
        simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
      simp only [hCond, Bool.false_eq_true, ↓reduceIte]
      cases hIn : extractDagInputs prog.graph.inputs.toList with
      | none => rw [hIn] at h; cases h
      | some inps =>
        rw [hIn] at h; dsimp only at h ⊢
        cases hNd : extractDagNodes (dagInputShapeEnv inps) prog.graph.nodes.toList with
        | none => rw [hNd] at h; cases h
        | some pair =>
          rcases pair with ⟨dNodes, envFinal⟩; rw [hNd] at h; dsimp only at h ⊢
          split at h; · cases h
          rename_i hNorm
          have hNormF : dagNeedsInputNeNorm dNodes [outId] = false := by
            cases hbn : dagNeedsInputNeNorm dNodes [outId] with
            | false => rfl | true => exact absurd hbn hNorm
          split at h; · cases h
          rename_i hNotIn0
          cases hLu : lookupShape envFinal outId with
          | none => rw [hLu] at h; cases h
          | some outDims =>
            rw [hLu] at h; cases h
            exact ⟨by simp [extractDagOutputs, hNotIn0, hLu], by simpa [MultiDagAneDesc.needsInputNeNorm] using hNormF⟩

/-- Project a multi-output packed HWX soundness witness back to the single-output `DagAneProgram` form. -/
theorem multiDag_sound_to_single {aneIn : AneProgram} {hwx : ByteArray} {info : HwxInfo}
    (hDag : DagAneProgram aneIn) (xs : DagAneInputs aneIn hDag)
    (hMulti :
      let mdesc : MultiDagAneDesc := {
        inputs := (dagAneDesc aneIn hDag).inputs
        nodes := (dagAneDesc aneIn hDag).nodes
        outputs := #[{ id := (dagAneDesc aneIn hDag).outId, dims := (dagAneDesc aneIn hDag).outDims }]
      }
      ∀ (hExtM : extractMultiDagAne? aneIn = some mdesc),
        mdesc.needsInputNeNorm = false →
        ∃ y, Machine.runProgram hwx info (mdesc.inputSurfaces xs) = .ok #[y] ∧
          ∀ (oi : Fin mdesc.outputs.size)
            (ch : Fin mdesc.outputs[oi].dims.c) (r : Fin mdesc.outputs[oi].dims.h)
            (col : Fin mdesc.outputs[oi].dims.w),
            elemAt mdesc.outputs[oi].dims (packedOutOffset mdesc.outputs oi.val) y ch r col =
              some (mdesc.eval (extractMultiDagAne_valid hExtM) xs oi ch r col)) :
    ∃ y, Machine.runProgram hwx info (dagAneInputSurfaces aneIn hDag xs) = .ok #[y] ∧
      ∀ (ch : Fin (dagAneOutDims aneIn hDag).c) (r : Fin (dagAneOutDims aneIn hDag).h)
        (col : Fin (dagAneOutDims aneIn hDag).w),
        elem (dagAneOutDims aneIn hDag) y ch r col = some (dagAneSem aneIn hDag xs ch r col) := by
  have hExt : extractDagAne? aneIn = some (dagAneDesc aneIn hDag) := (Option.some_get hDag).symm
  let mdesc : MultiDagAneDesc := {
    inputs := (dagAneDesc aneIn hDag).inputs
    nodes := (dagAneDesc aneIn hDag).nodes
    outputs := #[{ id := (dagAneDesc aneIn hDag).outId, dims := (dagAneDesc aneIn hDag).outDims }]
  }
  obtain ⟨hExtM, hNoNorm⟩ := extractDagAne_to_multi hExt
  obtain ⟨y, hRun, hOut⟩ := hMulti hExtM hNoNorm
  refine ⟨y, hRun, fun ch r col => ?_⟩
  have h0 := hOut ⟨0, by simp⟩ ch r col
  rw [packedOutOffset_zero] at h0
  have hEvalEq : mdesc.eval (extractMultiDagAne_valid hExtM) xs ⟨0, by simp [mdesc]⟩ ch r col =
      dagAneSem aneIn hDag xs ch r col := by
    unfold MultiDagAneDesc.eval MultiDagAneDesc.evalTensor dagAneSem DagAneDesc.eval DagAneDesc.evalTensor
    simp [mdesc, initMultiDagEnv, initDagEnv]
  rw [hEvalEq] at h0
  simpa [elemAt, elem, dagAneOutDims, mdesc] using h0

/-- Every `.ok (aneOut, cm)` returned by `compileAneProgram` passes through `finalizeAneCompile`. -/
theorem compileAneProgram_finalize_elim
    {aneIn aneOut : AneProgram} {stripMode : StripMode} {allowW : Bool} {cm : CompiledMachineProgram}
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm)) :
    ∃ a c, finalizeAneCompile aneIn a c = .ok (aneOut, cm) := by
  unfold compileAneProgram at h
  obtain ⟨aneSplit, _, h⟩ := except_bind_ok_dag h
  have hTail : ∀ {r : Except String Vane.Machine.MachineProgram},
      (do let mp ← r; let cm' ← syncAndEmit mp; finalizeAneCompile aneIn aneSplit cm') = .ok (aneOut, cm) →
      ∃ a c, finalizeAneCompile aneIn a c = .ok (aneOut, cm) := fun ht => by
    obtain ⟨_, _, _, _, ht⟩ := except_bind_2 ht; exact ⟨_, _, ht⟩
  cases stripMode with
  | off => exact hTail h
  | fixed hOut =>
    obtain ⟨_, _, _, _, _, _, h⟩ := except_bind_3 h
    exact ⟨_, _, h⟩
  | auto =>
    dsimp only at h
    split at h
    split at h
    · obtain ⟨_, _, h⟩ := except_bind_ok_dag h; exact ⟨_, _, h⟩
    all_goals
      split at h
      · split at h
        · split at h
          · obtain ⟨_, _, h⟩ := except_bind_ok_dag h
            split at h
            · split at h
              · cases h; exact ⟨_, _, ‹_›⟩
              · exact hTail h
            · exact hTail h
          · exact hTail h
        · exact hTail h
      · split at h
        · split at h
          · split at h
            · split at h
              · split at h
                · split at h
                  · cases h; exact ⟨_, _, ‹_›⟩
                  · exact hTail h
                · exact hTail h
              · exact hTail h
            · exact hTail h
          · exact hTail h
        · exact hTail h

private theorem finalizeAneCompile_multi_dag_sound
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = aneIn.graph.nodes.size) :
    validateMultiDagHwx aneIn cm.hwx cm.info true = .ok () := by
  unfold finalizeAneCompile at h
  have h := except_ite_bind2_ok h
  obtain ⟨_, _, _, _, _, _, h⟩ := except_bind_3 h
  split at h
  · obtain ⟨_, hVal, hPure⟩ := except_bind_ok_dag h; cases hPure; exact hVal
  · split at h
    · rename_i h2; obtain ⟨_, _, hPure⟩ := except_bind_ok_dag h; cases hPure
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2; omega
    · split at h
      · rename_i h3; obtain ⟨_, _, hPure⟩ := except_bind_ok_dag h; cases hPure
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h3; omega
      · obtain ⟨_, hE, _⟩ := except_bind_ok_dag h; cases hE

/-- Every unstripped `.ok (aneOut, cm)` returned by `compileAneProgram aneIn`
    (`cm.verifySummary.total = aneIn.graph.nodes.size`) has passed `validateMultiDagHwx ... true`. -/
theorem compileAneProgram_multi_dag_validated
    (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm))
    (htot : cm.verifySummary.total = aneIn.graph.nodes.size) :
    validateMultiDagHwx aneIn cm.hwx cm.info true = .ok () :=
  let ⟨_, _, hFin⟩ := compileAneProgram_finalize_elim h
  finalizeAneCompile_multi_dag_sound hFin htot

/-- End-to-end soundness of C2's `compileAneProgram` for multi-task PE + NE Act DAGs. -/
theorem backend_dag_sound : Vane.Spec.S_c2_dag := by
  intro aneIn stripMode allowW aneOut cm hComp htot hDag xs
  have hVal := compileAneProgram_multi_dag_validated aneIn stripMode allowW aneOut cm hComp htot
  exact multiDag_sound_to_single hDag xs fun hExtM hNoNorm =>
    validateMultiDagHwx_sound aneIn cm.hwx cm.info true _ hExtM hVal xs
      (fun hT => absurd (hNoNorm.symm.trans hT) (by decide))

/-- Unfolded form of `backend_dag_sound` (registered in `Test/Audit.lean`). -/
theorem s_c2_dag_unfolded :
    ∀ (aneIn : AneProgram) (stripMode : StripMode) (allowW : Bool)
      (aneOut : AneProgram) (cm : CompiledMachineProgram),
      compileAneProgram aneIn stripMode allowW = .ok (aneOut, cm) →
      cm.verifySummary.total = aneIn.graph.nodes.size →
      (h : DagAneProgram aneIn) →
      ∀ (xs : DagAneInputs aneIn h),
        ∃ y, Machine.runProgram cm.hwx cm.info (dagAneInputSurfaces aneIn h xs) = .ok #[y] ∧
          ∀ (ch : Fin (dagAneOutDims aneIn h).c) (r : Fin (dagAneOutDims aneIn h).h)
            (col : Fin (dagAneOutDims aneIn h).w),
            elem (dagAneOutDims aneIn h) y ch r col = some (dagAneSem aneIn h xs ch r col) :=
  backend_dag_sound

end Vane.Proofs