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

open Vane.Binary Vane.Float16 Vane.TaskStream Vane.Hwx Vane.Register Vane.Verify
open Vane.Lut Vane.Pe Vane.Pool Vane.IR Vane.Ane Vane.Spec Vane.Spec.Machine
open Vane.Backend.ValidatePe Vane.Backend.ValidateNeAct Vane.Backend.ValidateDag Vane.Backend.SyncAndEmit
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Shared Monadic, Arithmetic, Geometry, `stepTask`, and `LiveStateMatch` Helpers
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

private theorem except_ite_bind_unit_ok {ε α β : Type} {c : Bool}
    {m : Except ε α} {k : Except ε β} {r : β}
    (h : (if c = true then (m >>= fun _ => k) else k) = .ok r) : k = .ok r := by
  cases c with | false => exact h | true => obtain ⟨_, _, h⟩ := except_bind_ok h; exact h

private theorem except_ite_either_bind_ok {ε α β γ : Type} {c : Bool}
    {m1 : Except ε α} {m2 : Except ε β} {k : Except ε γ} {r : γ}
    (h : (if c = true then (m1 >>= fun _ => k) else (m2 >>= fun _ => k)) = .ok r) : k = .ok r := by
  cases c <;> (obtain ⟨_, _, h⟩ := except_bind_ok h; exact h)

private theorem except_ite_ok_error {ε α : Type} {c : Bool} {a b : α} {e : ε}
    (h : (if c = true then Except.ok a else Except.error e) = .ok b) : c = true ∧ a = b := by
  cases c with | false => cases h | true => exact ⟨rfl, Except.ok.inj h⟩

private theorem bind_guard_not_l2 {α : Type} {t : MemTarget} {msg : String}
    {k : Unit → Except String α} {r : α}
    (h : (guardOk (match t with | .l2 => false | _ => true) msg >>= k) = .ok r) :
    t ≠ .l2 ∧ k () = .ok r := by
  obtain ⟨hc, hr⟩ := bind_guard_ok h
  exact ⟨fun hEq => (by rw [hEq] at hc; cases hc), hr⟩

private theorem bind_disj_stage {α : Type} {dst : MemRegion} {d : TensorDims}
    {stages : List L2Range} {tid : Nat} {loc1 loc2 : LiveLocMap}
    {k : Unit → Except String α} {r : α}
    (h : (checkDisjointAll dst d tid loc1 >>= fun _ =>
          checkStageDisjointAll stages tid loc2 >>= k) = .ok r) :
    checkDisjointAll dst d tid loc1 = .ok () ∧
    checkStageDisjointAll stages tid loc2 = .ok () ∧
    k () = .ok r := by
  obtain ⟨_, h1, h⟩ := except_bind_ok h
  obtain ⟨_, h2, hr⟩ := except_bind_ok h
  exact ⟨h1, h2, hr⟩

theorem domExt_cons {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (outId : ValueId) (outDims : TensorDims) (outT : Tensor UInt16 outDims) (k : ValueId) :
    (lookupDagVal ((outId, ⟨outDims, outT⟩) :: vEnv) k).isSome =
    (lookupShape ((outId, outDims) :: sEnv) k).isSome := by
  unfold lookupDagVal lookupShape; by_cases hk : outId == k <;> simp [hk, hDom k]

private theorem mod_eq_zero_of_dvd_mod {x d k : Nat} (hk : d % k = 0) (hx : x % d = 0) :
    x % k = 0 := by
  have hdm := Nat.div_add_mod x d; rw [hx, Nat.add_zero] at hdm
  rw [← hdm, Nat.mul_comm]; exact mul_mod_zero_of_right hk

private theorem surfRow_dvd_64 (d : TensorDims) : surfRow d % 64 = 0 := alignUp64_dvd _

private theorem surfPlane_dvd_64 (d : TensorDims) : surfPlane d % 64 = 0 :=
  mul_mod_zero_of_right (surfRow_dvd_64 d)

private theorem surfRow_dvd_2 (d : TensorDims) : surfRow d % 2 = 0 :=
  mod_eq_zero_of_dvd_mod (d := 64) rfl (surfRow_dvd_64 d)

private theorem surfPlane_dvd_2 (d : TensorDims) : surfPlane d % 2 = 0 :=
  mod_eq_zero_of_dvd_mod (d := 64) rfl (surfPlane_dvd_64 d)

private theorem two_mul_div_two {x : Nat} (h : x % 2 = 0) : 2 * (x / 2) = x := by
  have hdm := Nat.div_add_mod x 2; rwa [h, Nat.add_zero] at hdm

private theorem div2_lt_div2_of_even {a b : Nat} (hb : b % 2 = 0) (hlt : a < b) :
    a / 2 < b / 2 :=
  (Nat.div_lt_iff_lt_mul Nat.two_pos).mpr (by rw [Nat.mul_comm, two_mul_div_two hb]; exact hlt)

private theorem add_lt_of_lt_bound {a b c n : Nat} (hb : b < c) (h : a + c ≤ n) : a + b < n :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb a) h

private theorem add_mul_lt_of_pred_lt {a b s n m : Nat} (ha : a < n) (h : b + (n - 1) * s < m) :
    b + a * s < m :=
  Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul_right s (Nat.le_sub_one_of_lt ha)) b) h

private theorem base_add_mul_dvd_64 {base k m : Nat} (hb : base % 64 = 0) (hm : m % 64 = 0) :
    (base + k * m) % 64 = 0 :=
  add_mod_zero_of_both hb (mul_mod_zero_of_right hm)

private theorem base_dvd_64_of_add {base k m : Nat} (hsum : (base + k * m) % 64 = 0)
    (hm : m % 64 = 0) : base % 64 = 0 := by
  rw [Nat.add_mod, mul_mod_zero_of_right hm, Nat.add_zero, Nat.mod_mod] at hsum; exact hsum

private theorem sub_dvd_64_of_both {a b : Nat} (ha : a % 64 = 0) (hb : b % 64 = 0) (hle : b ≤ a) :
    (a - b) % 64 = 0 :=
  base_dvd_64_of_add (k := 1) (by rw [Nat.one_mul, Nat.sub_add_cancel hle]; exact ha) hb

private theorem add_succ_comm (a n : Nat) : a + (n + 1) = a + 1 + n := by
  rw [Nat.add_assoc, Nat.add_comm 1 n, ← Nat.add_assoc]

private theorem add_len_cons {α : Type} (a : Nat) (x : α) (xs : List α) :
    a + (x :: xs).length = a + 1 + xs.length := add_succ_comm a xs.length

private theorem add_len_append {α : Type} (a : Nat) (xs ys : List α) :
    a + (xs ++ ys).length = a + xs.length + ys.length := by
  rw [List.length_append, Nat.add_assoc]

private theorem array_extract_add_size {α : Type} (a : Array α) {off len : Nat}
    (h : off + len ≤ a.size) : (a.extract off (off + len)).size = len := by
  rw [Array.size_extract, Nat.min_eq_left h, Nat.add_sub_cancel_left]

private theorem array_extract_add_getD {α : Type} (a : Array α) {off len i : Nat} (d : α)
    (h : off + len ≤ a.size) (hi : i < len) :
    (a.extract off (off + len)).getD i d = a.getD (off + i) d :=
  array_extract_getD a off (off + len) i d h (by rw [Nat.add_sub_cancel_left]; exact hi)

private theorem three_ne_two : (3 : Nat) ≠ 2 := fun h => by cases h

private theorem neNorm_zero : neNorm (0x0000 : UInt16) = 0x0000 := rfl

theorem surfOffset_even (d : TensorDims) (ch r col : Nat) :
    surfOffset d ch r col % 2 = 0 :=
  add_mod_zero_of_both
    (add_mod_zero_of_both (mul_mod_zero_of_right (surfPlane_dvd_2 d))
      (mul_mod_zero_of_right (surfRow_dvd_2 d)))
    (Nat.mul_mod_right 2 col)

private theorem regionValid_base_dvd_64 {reg : MemRegion} {d : TensorDims}
    (hV : RegionValid reg d) (hLay : reg.port.layout = .chw) :
    reg.port.base % 64 = 0 := by
  have h := hV.2.2.2; unfold memPortStridesOk at h; rw [hLay] at h; exact h.1

private theorem regionValid_canonChw {tgt : MemTarget} {base : Nat} {d : TensorDims}
    (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) (hBase64 : base % 64 = 0) :
    RegionValid ⟨tgt, ⟨.chw, base, surfPlane d, surfRow d⟩⟩ d :=
  ⟨hPos.1, hPos.2.1, hPos.2.2,
    ⟨hBase64, surfRow_dvd_64 d, surfPlane_dvd_64 d, alignUp64_ge _, Nat.le_refl _⟩⟩

private theorem memPort_chw_offset_cShift (base cOff ch r col : Nat) (d : TensorDims) :
    (MemPort.mk .chw base (surfPlane d) (surfRow d)).offset (cOff + ch) r col =
    (MemPort.mk .chw (base + cOff * surfPlane d) (surfPlane d) (surfRow d)).offset ch r col := by
  simp only [MemPort.offset, Nat.add_mul, Nat.add_assoc]

private theorem memPort_chw_offset_cSub (base cOff ch r col : Nat) (d : TensorDims) (hge : cOff ≤ ch) :
    (MemPort.mk .chw base (surfPlane d) (surfRow d)).offset ch r col =
    (MemPort.mk .chw (base + cOff * surfPlane d) (surfPlane d) (surfRow d)).offset (ch - cOff) r col := by
  rw [← memPort_chw_offset_cShift, Nat.add_sub_cancel' hge]

private theorem mem_zip_right_of_len_eq {α β : Type} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length) {y : β} (hy : y ∈ ys) :
    ∃ x, (x, y) ∈ xs.zip ys := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have hiX : i < xs.length := hlen.symm ▸ hi
  have hiZ : i < (xs.zip ys).length := by rw [List.length_zip, hlen, Nat.min_self]; exact hi
  exact ⟨xs[i]'hiX, by rw [← List.getElem_zip (h := hiZ)]; exact List.getElem_mem hiZ⟩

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
    (hNotL2 : dstTgt ≠ .l2) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hDstV : RegionValid dst d)
    (hDstEq : memRegionEquiv d dst ⟨dstTgt, ⟨.chw, dstBase + cOff * surfPlane outDims, surfPlane outDims, surfRow outDims⟩⟩ = true)
    (hRead0 : st.readBuf dstTgt = .ok buf0) (hRead1 : st1.readBuf dstTgt = .ok buf1)
    (hFrame : ∀ reg dr t, RegionValid reg dr → RegionMatches st reg dr t →
      regionDisjointFromWrite dst d reg dr = true →
      (reg.target = .l2 → ∀ r ∈ stages, r.disjoint { lo := reg.port.base, hi := reg.port.base + reg.port.extent dr.c dr.h dr.w } = true) →
      RegionMatches st1 reg dr t)
    (hChLt : ch' < cOff)
    (hPrev : ∀ (r : Fin outDims.h) (col : Fin outDims.w),
      buf0.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r.val col.val / 2) none = some (val r col)) :
    ∀ (r : Fin outDims.h) (col : Fin outDims.w),
      buf1.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r.val col.val / 2) none = some (val r col) := by
  intro r col
  have hp64 := surfPlane_dvd_64 outDims
  have hDstBaseEq : dst.port.base = dstBase + cOff * surfPlane outDims := (memRegionEquiv_elim hDstEq).2.2.1
  have hBase64 := base_dvd_64_of_add (hDstBaseEq ▸ regionValid_base_dvd_64 hDstV (memRegionEquiv_elim hDstEq).2.1) hp64
  let sliceReg : MemRegion := ⟨dstTgt, ⟨.chw, dstBase + ch' * surfPlane outDims, surfPlane outDims, surfRow outDims⟩⟩
  let sliceD : TensorDims := { c := 1, h := outDims.h, w := outDims.w }
  have hSliceDisj : regionDisjointFromWrite dst d sliceReg sliceD = true := by
    unfold regionDisjointFromWrite
    have hExtLe : sliceReg.port.extent 1 outDims.h outDims.w ≤ surfPlane outDims := by
      unfold MemPort.extent; simp only [sliceReg, Nat.sub_self, Nat.zero_mul, Nat.add_zero]
      exact alignUp64_le_of_le_dvd
        (by unfold surfPlane; rw [← add_pred_mul (s := surfRow outDims) hOutPos.2.1]; exact Nat.add_le_add_right (alignUp64_ge _) _) hp64
    have hHiLe : sliceReg.port.base + sliceReg.port.extent 1 outDims.h outDims.w ≤ dst.port.base := by
      rw [hDstBaseEq]
      have hstep : (ch' + 1) * surfPlane outDims ≤ cOff * surfPlane outDims := Nat.mul_le_mul_right _ hChLt
      rw [Nat.add_mul, Nat.one_mul] at hstep
      exact Nat.le_trans (Nat.add_le_add_left hExtLe _) (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hstep dstBase)
    split; · rfl
    · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Or.inr hHiLe
  obtain ⟨buf1', hRead1', hElem1'⟩ := hFrame sliceReg sliceD (fun _ r' col' => val r' col')
    ⟨Nat.zero_lt_one, hOutPos.2.1, hOutPos.2.2, ⟨base_add_mul_dvd_64 hBase64 hp64, surfRow_dvd_64 outDims, hp64, alignUp64_ge _, Nat.le_refl _⟩⟩
    ⟨buf0, hRead0, fun ch0 r' col' => by simpa only [sliceReg, MemPort.offset, Nat.lt_one_iff.mp ch0.isLt, Nat.zero_mul, Nat.add_zero] using hPrev r' col'⟩
    hSliceDisj (fun hL2 => absurd hL2 hNotL2)
  have hBufEq := ok_eq_of_eq_ok hRead1' hRead1; subst hBufEq
  simpa only [sliceReg, MemPort.offset, Nat.zero_mul, Nat.add_zero] using hElem1' ⟨0, Nat.zero_lt_one⟩ r col

private theorem stepTask_of_nodup {hwx : ByteArray} {info : HwxInfo} {totalTasks taskId : Nat}
    {task : DecodedTask} {st : ProgState}
    (hNodup : decide (task.writes.map (·.byteAddr)).toList.Nodup = true) :
    Machine.stepTask hwx info totalTasks taskId task st =
      match classifyTask task with
      | .neView => Machine.stepNeView info task.writes st
      | .neConv => Machine.stepNeConv hwx info totalTasks taskId task.writes st
      | .pePool => Machine.stepPePool info task.writes st
      | .nePool => Machine.stepNePool info task.writes st
      | .peReduce => Machine.stepPeReduce info task.writes st
      | .neChannelReduce => Machine.stepNeChannelReduce info task.writes st
      | .neMatmul => Machine.stepNeMatmul info totalTasks taskId task.writes st
      | _ => Machine.stepTask hwx info totalTasks taskId task st := by
  cases h : classifyTask task <;>
    first
    | rfl
    | (unfold Machine.stepTask; simp only [hNodup, h, Bool.not_true, Bool.false_eq_true, ↓reduceIte])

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
      cases actOp <;> first | rfl | exact absurd hCV.1 Bool.false_ne_true
    subst hActCopy
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeViewCopy_sound hPos hOuts hSrcM hBody
    have hClsV := taskKind_eq_of_beq hCV.2
    exact ⟨st', by rw [stepTask_of_nodup hNodupB, hClsV]; exact hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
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
      | copy | relu =>
        subst hop
        have hReluVal' : expRelu = 0 ∨ expRelu = 1 := by
          first | exact Or.inl (hReluVal.1 rfl) | exact Or.inr (hReluVal.2 rfl)
        obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
          validateDagOneSrc_sound hPos hOuts hSrcM hOne _
        refine ⟨st', ?_, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
        unfold Machine.stepTask
        simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hNcOk.1, hWideDec, hNcOk.2,
          hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec, hReluEq, hLutDec, hLut0, hScReg, hScDec, hSc,
          hReluVal.1, hReluVal.2, beq_self_eq_true, bne_self_eq_false, Bool.not_true, Bool.or_self, Bool.and_self,
          show ((0 : UInt32) == 1) = false from rfl, show ((1 : UInt32) == 0) = false from rfl,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]; exact hStep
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
        obtain ⟨hNoSh, hOne⟩ := bind_guard_beq (hLutNone _ (hSh ▸ hK2))
        obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
          validateDagOneSrc_sound hPos hOuts hSrcM hOne (fun u => tbl.eval expPreScale none u false)
        rw [show (fun ch r col => tbl.eval expPreScale none (t ch r col) false) = _ from
          funext fun ch => funext fun r => funext fun col => lutTable_eval_eq_op hOpV (hSh ▸ hExp) (t ch r col)] at hDstM
        refine ⟨st', ?_, hDstV, hOuts', hDstM, hOutPres, hFrame⟩
        unfold Machine.stepTask
        simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hNcOk.1, hWideDec, hNcOk.2,
          hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec, hRelu0, hLutDec, hLut1, hScReg, hScDec,
          hScEq, hScFin, hLutTbl, beq_self_eq_true, bne_self_eq_false, Bool.not_true, Bool.or_self, Bool.and_self,
          show ((0 : UInt32) == 1) = false from rfl, show ((1 : UInt32) == 0) = false from rfl,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]; exact hStep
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
        simp only [hNodupB, hCls, hDwReg, hDwDec, hPgi, hNcReg, hKindDec, hNcOk.1, hWideDec, hNcOk.2,
          hNtReg, hOcgDec, hOcg, hOpReg, hNoShDec, hNoSh, hReluDec, hRelu0, hLutDec, hLut1, hScReg, hScDec,
          hScEq, hScFin, hLutTbl, hSeReg, hSeDec, hSe1, hSbReg, hSbDec, hSbEq, hSbFin,
          beq_self_eq_true, bne_self_eq_false, Bool.not_true, Bool.or_self, Bool.and_self,
          show ((0 : UInt32) == 1) = false from rfl, show ((1 : UInt32) == 0) = false from rfl,
          Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind, Except.bind]; exact hStep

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
  obtain ⟨hDisjAll, hStageAll, hPure⟩ := bind_disj_stage hTail; cases hPure
  have hFinish : ∀ {outT : Tensor UInt16 nd.outDims} {st' : ProgState},
      lookupShape sEnv nd.outId = none →
      evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, outT⟩) :: vEnv) →
      Machine.stepTask hwx info totalTasks taskId task st = .ok st' →
      RegionValid dst nd.outDims → (∃ y, st'.outputs = #[(out0, y)]) →
      RegionMatches st' dst nd.outDims outT → TensorNormed nd.outDims outT →
      OutputsPreservedOutside out0 dst nd.outDims st st' →
      (∀ reg d t, RegionValid reg d → RegionMatches st reg d t →
        regionDisjointFromWrite dst nd.outDims reg d = true →
        (reg.target = .l2 → ∀ r ∈ stages,
          r.disjoint { lo := reg.port.base, hi := reg.port.base + reg.port.extent d.c d.h d.w } = true) →
        RegionMatches st' reg d t) →
      ∃ vEnv' st', evalDagNode vEnv nd = some vEnv' ∧
        Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
        (∀ k, (lookupDagVal vEnv' k).isSome = (lookupShape ((nd.outId, nd.outDims) :: sEnv) k).isSome) ∧
        LiveStateMatch out0 vEnv'
          ((nd.outId, dst, nd.outDims, true) :: loc.filter fun e => lastUse e.1 > nodeIdx) st' ∧
        st'.inputs = st.inputs ∧ (forbidOutputSurf = true → st'.outputs = st.outputs) :=
    fun hFreshS hEval hStep hDstV hOuts' hDstM hNorm hOutPres hFrame =>
      ⟨_, _, hEval, hStep, domExt_cons hDom nd.outId nd.outDims _,
        liveStateMatch_after_step hInv (lookupDagVal_none_of_shape_none hDom hFreshS)
          hOuts' hDstV hDstM (fun _ => hNorm) hFrame hDisjAll hStageAll,
        hOutPres.1, fun hF => hOutPres.2.1 (hNoOutF hF)⟩
  unfold validateDagNodeTask at hBody
  cases nd with
  | unary inId outId dims op =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hOpV⟩
    obtain ⟨⟨srcReg, d_, srcNorm⟩, hLocIn, hB1⟩ := bind_requireSome_ok hBody; dsimp only at hB1; obtain ⟨hDEq_, hBody2⟩ := bind_guard_decide hB1; subst d_; clear hB1
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg dims srcNorm (lookupLoc_mem hLocIn)
    have hEval : evalDagNode vEnv (.unary inId outId dims op) =
        some ((outId, ⟨dims, fun ch r col => evalDagUnaryOp op (t ch r col)⟩) :: vEnv) := by
      simp [evalDagNode, htLookup]
    have hOutNorm : TensorNormed dims (fun ch r col => evalDagUnaryOp op (t ch r col)) :=
      fun ch r col => neNorm_evalDagUnaryOp hOpV (t ch r col)
    obtain ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩ :
        ∃ st', Machine.stepTask hwx info totalTasks taskId task st = .ok st' ∧
          RegionValid dst dims ∧ (∃ y', st'.outputs = #[(out0, y')]) ∧
          RegionMatches st' dst dims (fun ch r col => evalDagUnaryOp op (t ch r col)) ∧
          OutputsPreservedOutside out0 dst dims st st' ∧
          (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
            regionDisjointFromWrite dst dims liveReg liveD = true →
            (liveReg.target = .l2 → ∀ r ∈ stages,
              r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
            RegionMatches st' liveReg liveD liveT) := by
      cases op with
      | peAbs => exact validateDagPeOpTask_sound (Or.inl ⟨rfl, rfl⟩) hNodupB ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hBody2
      | peSquare => exact validateDagPeOpTask_sound (Or.inr ⟨rfl, rfl⟩) hNodupB ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hBody2
      | peChain _ _ _ => exact validateDagPeChainTask_sound hNodupB ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hBody2
      | neAct _ =>
        exact validateDagNeActTask_sound hNodupB ⟨hc0, hh0, hw0⟩ hOpV hInv.1 hSrcM
          (fun hCV => by simpa only [hCV, ↓reduceIte] using hBody2)
          (fun hCV => by simpa only [hCV, Bool.false_eq_true, ↓reduceIte] using hBody2)
          (fun _ _ _ _ hE hK => by simp only [hE] at hK; exact hK)
          (fun _ _ _ _ _ _ _ hE hK => by simp only [hE] at hK; exact hK)
          (fun _ hK => hK) (fun _ _ hK => hK) ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩
    exact hFinish hFreshS hEval hStep hDstV hOuts' hDstM hOutNorm hOutPres hFrame
  | binary xId zId outId xDims zDims outDims binOp rev =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, houtEq, hbx, hbz⟩
    obtain ⟨⟨xReg, xD, xNorm⟩, hLocX, hBody1⟩ := bind_requireSome_ok hBody; dsimp only at hBody1
    obtain ⟨⟨zReg, zD, zNorm⟩, hLocZ, hBody2⟩ := bind_requireSome_ok hBody1; dsimp only at hBody2
    obtain ⟨⟨_, _⟩, hBody3⟩ := bind_guard_decide hBody2; subst xD zD
    have ⟨_, tx, htxLookup, hxM, _⟩ := hInv.2 xId xReg xDims xNorm (lookupLoc_mem hLocX)
    have ⟨_, tz, htzLookup, hzM, _⟩ := hInv.2 zId zReg zDims zNorm (lookupLoc_mem hLocZ)
    obtain ⟨st', hStep, hDstV, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagTwoSrcTask_sound hNodupB ⟨hc0, hh0, hw0⟩ hbx hbz hInv.1 hxM hzM hBody3
    exact hFinish hFreshS
      (by dsimp only [evalDagNode]; rw [htxLookup, htzLookup]; dsimp only
          rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl, houtEq⟩), dite_eq_left_of_eq_true (eq_true ⟨hbx, hbz⟩)]; rfl)
      hStep hDstV hOuts' hDstM (fun _ _ _ => by dsimp only; split <;> exact neNorm_peF16Binary _ _ _) hOutPres hFrame
  | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, _, hSy, hSx, _, _, _, _, _, _, hDwC, _, _, _, _, hActV, hEffSome⟩
    obtain ⟨⟨srcReg, d_, srcNorm⟩, hLocIn, hB1⟩ := bind_requireSome_ok hBody; dsimp only at hB1; obtain ⟨hDEq_, hBody2⟩ := bind_guard_decide hB1; subst d_; clear hB1; obtain ⟨hCls, hConv⟩ := bind_guard_kind hBody2
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    cases hEff : effectiveConvBias? (outDims.c * (hx * vy)) bias? act with
    | none => simp [hEff] at hEffSome
    | some effBias? =>
      obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
        validateDagNeConv_sound ⟨hc0, hh0, hw0⟩ hSy hSx hDwC hActV hEff hInv.1 hSrcM hConv
      exact hFinish hFreshS (by simp only [evalDagNode, htLookup, hEff, ↓reduceDIte]; rfl)
        (by rw [stepTask_of_nodup hNodupB, hCls]; exact hStep) hDstV hOuts' hDstM
        (fun _ _ _ => neNorm_convActDesc hActV (neNorm_q15ToFp16 _)) hOutPres hFrame
  | neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, _, hBiasOk, hActV, _⟩
    obtain ⟨⟨srcReg, d_, srcNorm⟩, hLocIn, hB1⟩ := bind_requireSome_ok hBody; dsimp only at hB1; obtain ⟨hDEq_, hBody2⟩ := bind_guard_decide hB1; subst d_; clear hB1; obtain ⟨hCls, hConv⟩ := bind_guard_kind hBody2
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨outT, hEvalQ⟩ := evalNeConvQuantTensor_isSome (inDims := inDims) (outDims := outDims)
      (kh := kh) (kw := kw) (pt := pt) (pl := pl) (act := act) hBiasOk t
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeConvQuant_sound ⟨hc0, hh0, hw0⟩ hActV hEvalQ hInv.1 hSrcM hConv
    exact hFinish hFreshS (by simp only [evalDagNode, htLookup, hEvalQ, ↓reduceDIte]; rfl)
      (by rw [stepTask_of_nodup hNodupB, hCls]; exact hStep) hDstV hOuts' hDstM (neNorm_evalNeConvQuantTensor hActV hEvalQ) hOutPres hFrame
  | pePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, hCC, _, _, _, _, _, _, hPt, hPl⟩
    obtain ⟨⟨srcReg, d_, srcNorm⟩, hLocIn, hB1⟩ := bind_requireSome_ok hBody; dsimp only at hB1; obtain ⟨hDEq_, hBody2⟩ := bind_guard_decide hB1; subst d_; clear hB1; obtain ⟨hCls, hPool⟩ := bind_guard_kind hBody2
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagPePool_sound ⟨hc0, hh0, hw0⟩ hCC hPt hPl hInv.1 hSrcM hPool
    exact hFinish hFreshS (by simp only [evalDagNode, htLookup, ↓reduceDIte]; rfl)
      (by rw [stepTask_of_nodup hNodupB, hCls]; exact hStep) hDstV hOuts' hDstM
      (fun _ _ _ => neNorm_evalPePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _) hOutPres hFrame
  | nePool inId outId inDims outDims kh kw sy sx pt pl kind =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, hCC, _, _, _, _, _, _, hPt, hPl⟩
    obtain ⟨⟨srcReg, d_, srcNorm⟩, hLocIn, hB1⟩ := bind_requireSome_ok hBody; dsimp only at hB1; obtain ⟨hDEq_, hBody2⟩ := bind_guard_decide hB1; subst d_; clear hB1; obtain ⟨hCls, hPool⟩ := bind_guard_kind hBody2
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNePool_sound ⟨hc0, hh0, hw0⟩ hCC hPt hPl hInv.1 hSrcM hPool
    exact hFinish hFreshS (by simp only [evalDagNode, htLookup, ↓reduceDIte]; rfl)
      (by rw [stepTask_of_nodup hNodupB, hCls]; exact hStep) hDstV hOuts' hDstM
      (fun _ _ _ => neNorm_evalNePoolPixel _ _ _ _ _ _ _ _ _ _ _ _ _) hOutPres hFrame
  | peReduce inId outId inDims outDims rc rh kind =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, _⟩
    obtain ⟨⟨srcReg, d_, srcNorm⟩, hLocIn, hB1⟩ := bind_requireSome_ok hBody; dsimp only at hB1; obtain ⟨hDEq_, hBody2⟩ := bind_guard_decide hB1; subst d_; clear hB1; obtain ⟨hCls, hRed⟩ := bind_guard_kind hBody2
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagPeReduce_sound ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hRed
    exact hFinish hFreshS (by simp only [evalDagNode, htLookup, ↓reduceDIte]; rfl)
      (by rw [stepTask_of_nodup hNodupB, hCls]; exact hStep) hDstV hOuts' hDstM
      (fun _ _ _ => neNorm_evalPeReduceCell _ _ _ _ _) hOutPres hFrame
  | neChannelReduce inId outId inDims outDims kind =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _⟩
    obtain ⟨⟨srcReg, d_, srcNorm⟩, hLocIn, hB1⟩ := bind_requireSome_ok hBody; dsimp only at hB1; obtain ⟨hDEq_, hBody2⟩ := bind_guard_decide hB1; subst d_; clear hB1; obtain ⟨hCls, hRed⟩ := bind_guard_kind hBody2
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeChannelReduce_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSrcM hRed
    exact hFinish hFreshS (by simp only [evalDagNode, htLookup, ↓reduceDIte]; rfl)
      (by rw [stepTask_of_nodup hNodupB, hCls]; exact hStep) hDstV hOuts' hDstM
      (fun _ _ _ => neNorm_evalNeChannelReducePixel _ _ _ _ _) hOutPres hFrame
  | reshape inId outId inDims outDims applyNorm =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, hCount⟩
    obtain ⟨⟨srcReg, d_, srcNorm⟩, hLocIn, hB1⟩ := bind_requireSome_ok hBody; dsimp only at hB1; obtain ⟨hDEq_, hBody2⟩ := bind_guard_decide hB1; subst d_; clear hB1
    have ⟨hNormReq, hBody3⟩ : (applyNorm = false → srcNorm = true) ∧
        (do guardOk (classifyTask task == TaskKind.neView)
              s!"DAG validator (task {taskId}): expected NE view task for reshape"
            validateDagReshape info out0 task.writes inDims outDims srcReg taskId) = .ok (dst, stages) := by
      cases applyNorm with
      | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hBody2; exact ⟨(fun h => by cases h), hBody2⟩
      | false => simp only [Bool.not_false, ↓reduceIte] at hBody2; obtain ⟨hN, hR⟩ := bind_guard_ok hBody2; exact ⟨fun _ => hN, hR⟩
    obtain ⟨hCls, hResh⟩ := bind_guard_kind hBody3
    have ⟨_, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, hOutNorm, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagReshape_sound (applyNorm := applyNorm) ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ hCount
        (fun hF => hSrcN (hNormReq hF)) hInv.1 hSrcM hResh
    exact hFinish hFreshS
      (by dsimp only [evalDagNode]; rw [htLookup]; dsimp only
          rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hic0, hih0, hiw0, hCount⟩)]; rfl)
      (by rw [stepTask_of_nodup hNodupB, hCls]; exact hStep) hDstV hOuts' hDstM hOutNorm hOutPres hFrame
  | transpose inId outId inDims outDims perm =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, hic0, hih0, hiw0, _⟩
    obtain ⟨⟨srcReg, d_, srcNorm⟩, hLocIn, hB1⟩ := bind_requireSome_ok hBody; dsimp only at hB1; obtain ⟨hDEq_, hBody2⟩ := bind_guard_decide hB1; subst d_; clear hB1
    obtain ⟨hNormOk, hBody3⟩ := bind_guard_ok hBody2; obtain ⟨hCls, hTr⟩ := bind_guard_kind hBody3
    have ⟨_, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, hOutNorm, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagTranspose_sound ⟨hic0, hih0, hiw0⟩ ⟨hc0, hh0, hw0⟩ (hSrcN hNormOk) hInv.1 hSrcM hTr
    exact hFinish hFreshS (by simp only [evalDagNode, htLookup, ↓reduceDIte]; rfl)
      (by rw [stepTask_of_nodup hNodupB, hCls]; exact hStep) hDstV hOuts' hDstM hOutNorm hOutPres hFrame
  | matmulTr inId outId heads rows cols =>
    rcases hNdV with ⟨hHPos, hRPos, hCPos, hFreshS, _⟩
    obtain ⟨⟨srcReg, d_, srcNorm⟩, hLocIn, hB1⟩ := bind_requireSome_ok hBody; dsimp only at hB1; obtain ⟨hDEq_, hBody2⟩ := bind_guard_decide hB1; subst d_; clear hB1; obtain ⟨hCls, hMt⟩ := bind_guard_kind hBody2
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg { c := heads * rows, h := 1, w := cols } srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨hDstV, hOutNorm, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagMatmulTr_sound ⟨hHPos, hRPos, hCPos⟩ hInv.1 hSrcM hMt
    exact hFinish hFreshS
      (by dsimp only [evalDagNode]; rw [htLookup]; dsimp only
          rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hHPos, hRPos, hCPos⟩)]; rfl)
      (by rw [stepTask_of_nodup hNodupB, hCls]; exact hStep) hDstV hOuts' hDstM hOutNorm hOutPres hFrame
  | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
    rcases hNdV with ⟨hHPos, hm1, _, hKPos, hNPos, _, _, hFreshS, _, _⟩
    have hmPos : 0 < m := Nat.lt_of_lt_of_le Nat.zero_lt_one hm1
    obtain ⟨hSingleB, hBody0⟩ := bind_guard_ok hBody
    simp only [Bool.and_eq_true, beq_iff_eq] at hSingleB; rcases hSingleB with ⟨hmEq, hm0Eq⟩; subst totalM m0
    obtain ⟨⟨aReg, aD, aNorm⟩, hLocA, hBody1⟩ := bind_requireSome_ok hBody0; dsimp only at hBody1
    obtain ⟨⟨bReg, bD, bNorm⟩, hLocB, hBody2⟩ := bind_requireSome_ok hBody1; dsimp only at hBody2
    obtain ⟨⟨_, _⟩, hBody3⟩ := bind_guard_decide hBody2; subst aD bD
    obtain ⟨hCls, hMm⟩ := bind_guard_kind hBody3
    have ⟨_, ta, htaLookup, hAM, _⟩ := hInv.2 aId aReg { c := heads * m, h := 1, w := k } aNorm (lookupLoc_mem hLocA)
    have ⟨_, tb, htbLookup, hBM, _⟩ := hInv.2 bId bReg { c := heads * k, h := 1, w := n } bNorm (lookupLoc_mem hLocB)
    obtain ⟨hDstV, hOutNorm, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeMatmulSingle_sound ⟨hHPos, hmPos, hKPos, hNPos⟩ hInv.1 hAM hBM hMm
    have hEval : evalDagNode vEnv (.neMatmul aId bId outId heads m k n 0 m scaleBits) =
        some ((outId, ⟨{ c := heads * m, h := 1, w := n }, fun outCh _ ni =>
          let bi := outCh.val / m; let mi := outCh.val % m
          have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads m ▸ (outCh.isLt : outCh.val < heads * m))
          evalNeMatmulCell k scaleBits
            (fun ki => if hki : ki < k then ta ⟨bi * m + mi, mul_add_lt_mul hbi (Nat.mod_lt _ hmPos)⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
            (fun ki => if hki : ki < k then tb ⟨bi * k + ki, mul_add_lt_mul hbi hki⟩ ⟨0, Nat.zero_lt_one⟩ ni else 0x0000)⟩) :: vEnv) := by
      dsimp only [evalDagNode]; rw [htaLookup, htbLookup]; dsimp only
      rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, rfl, hHPos, hmPos, Nat.le_of_eq (Nat.zero_add m)⟩)]
      congr 1; congr 1; congr 1; congr 1; funext outCh _ ni
      apply congr (congrArg (evalNeMatmulCell k scaleBits) _) _
      · funext ki; by_cases hki : ki < k <;> simp only [hki, ↓reduceDIte, Nat.zero_add]
      · funext ki; by_cases hki : ki < k <;> simp only [hki, ↓reduceDIte, Fin.eta]
    exact hFinish hFreshS hEval (by rw [stepTask_of_nodup hNodupB, hCls]; exact hStep) hDstV hOuts' hDstM hOutNorm hOutPres hFrame
  | constAnchor inId outId inDims =>
    rcases hNdV with ⟨hic0, hih0, hiw0, hFreshS, _⟩
    obtain ⟨⟨srcReg, d_, srcNorm⟩, hLocIn, hB1⟩ := bind_requireSome_ok hBody; dsimp only at hB1; obtain ⟨hDEq_, hBody2⟩ := bind_guard_decide hB1; subst d_; clear hB1; obtain ⟨hCls, hView⟩ := bind_guard_kind hBody2
    have ⟨_, t, htLookup, hSrcM, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    have hSrcM1 : RegionMatches st srcReg { c := 1, h := 1, w := 1 } (fun _ _ _ => t ⟨0, hic0⟩ ⟨0, hih0⟩ ⟨0, hiw0⟩) := by
      rcases hSrcM with ⟨buf, hRd, hElems⟩
      exact ⟨buf, hRd, fun ch r col => by
        rw [Nat.lt_one_iff.mp ch.isLt, Nat.lt_one_iff.mp r.isLt, Nat.lt_one_iff.mp col.isLt]
        exact hElems ⟨0, hic0⟩ ⟨0, hih0⟩ ⟨0, hiw0⟩⟩
    obtain ⟨hDstV, st', hStep, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeViewCopy_sound ⟨Nat.zero_lt_one, Nat.zero_lt_one, Nat.zero_lt_one⟩ hInv.1 hSrcM1 hView
    exact hFinish hFreshS
      (by dsimp only [evalDagNode]; rw [htLookup]; dsimp only
          rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hic0, hih0, hiw0⟩)]; rfl)
      (by rw [stepTask_of_nodup hNodupB, hCls]; exact hStep) hDstV hOuts' hDstM (fun _ _ _ => neNorm_neNorm _) hOutPres hFrame
  | slice4D inId outId inDims outDims c0 h0 w0 cStep hStep =>
    rcases hNdV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, _, _, hCBound, hHBound, hWBound⟩
    obtain ⟨⟨srcReg, d_, srcNorm⟩, hLocIn, hB1⟩ := bind_requireSome_ok hBody; dsimp only at hB1; obtain ⟨hDEq_, hBody2⟩ := bind_guard_decide hB1; subst d_; clear hB1
    obtain ⟨hNormOk, hBody3⟩ := bind_guard_ok hBody2
    obtain ⟨_, _, _, _, hBody5⟩ := except_bind_2 hBody3
    obtain ⟨hCanonEq, hBody6⟩ := bind_guard_ok hBody5; obtain ⟨hCls, hView⟩ := bind_guard_kind hBody6
    have ⟨_, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    let outT : Tensor UInt16 outDims := fun ch r col =>
      t ⟨c0 + ch.val * cStep, add_mul_lt_of_pred_lt ch.isLt hCBound⟩
        ⟨h0 + r.val * hStep, add_mul_lt_of_pred_lt r.isLt hHBound⟩
        ⟨w0 + col.val, add_lt_of_lt_bound col.isLt hWBound⟩
    let sliceSrcReg : MemRegion := {
      target := srcReg.target
      port := { layout := .chw, base := srcReg.port.base + c0 * surfPlane inDims + h0 * surfRow inDims + 2 * w0,
                chanStride := cStep * surfPlane inDims, rowStride := hStep * surfRow inDims }
    }
    have hSliceSrcM : RegionMatches st sliceSrcReg outDims outT := by
      rcases hSrcM with ⟨buf, hRd, hElems⟩
      refine ⟨buf, hRd, fun ch r col => ?_⟩
      have hOffEq : sliceSrcReg.port.offset ch.val r.val col.val =
          srcReg.port.offset (c0 + ch.val * cStep) (h0 + r.val * hStep) (w0 + col.val) := by
        rw [memRegionEquiv_offset hCanonEq (add_mul_lt_of_pred_lt ch.isLt hCBound)
          (add_mul_lt_of_pred_lt r.isLt hHBound) (x := w0 + col.val)]
        simp only [sliceSrcReg, MemPort.offset, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
        rw [Nat.add_left_comm (2 * w0) (ch.val * (cStep * surfPlane inDims)),
            Nat.add_left_comm (h0 * surfRow inDims) (ch.val * (cStep * surfPlane inDims)),
            Nat.add_left_comm (2 * w0) (r.val * (hStep * surfRow inDims))]
      rw [hOffEq]
      exact hElems ⟨c0 + ch.val * cStep, add_mul_lt_of_pred_lt ch.isLt hCBound⟩
        ⟨h0 + r.val * hStep, add_mul_lt_of_pred_lt r.isLt hHBound⟩ ⟨w0 + col.val, add_lt_of_lt_bound col.isLt hWBound⟩
    obtain ⟨hDstV, st', hStepNe, hOuts', hDstM, hOutPres, hFrame⟩ :=
      validateDagNeViewCopy_sound ⟨hc0, hh0, hw0⟩ hInv.1 hSliceSrcM hView
    have hOutNorm : TensorNormed outDims outT := fun _ _ _ => hSrcN hNormOk _ _ _
    rw [show (fun ch r col => neNorm (outT ch r col)) = outT from
      funext fun ch => funext fun r => funext fun col => hOutNorm ch r col] at hDstM
    exact hFinish hFreshS
      (by dsimp only [evalDagNode]; rw [htLookup]; dsimp only
          rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hCBound, hHBound, hWBound⟩)]; rfl)
      (by rw [stepTask_of_nodup hNodupB, hCls]; exact hStepNe) hDstV hOuts' hDstM hOutNorm hOutPres hFrame
  | cSlice _ _ _ _ _ | cConcat _ _ _ _ | hwConcat _ _ _ _ _ | matmulJoin _ _ _ _ _ _ => cases hBody

theorem runTasksFrom_append_dag (hwx : ByteArray) (info : HwxInfo) (totalTasks : Nat) :
    ∀ (start : Nat) (ts1 ts2 : List DecodedTask) (st : ProgState),
      Machine.runTasksFrom hwx info totalTasks start (ts1 ++ ts2) st =
      (Machine.runTasksFrom hwx info totalTasks start ts1 st >>=
        Machine.runTasksFrom hwx info totalTasks (start + ts1.length) ts2)
  | start, [], ts2, st => by simp [Machine.runTasksFrom, bind, Except.bind]
  | start, t :: ts1, ts2, st => by
    simp only [List.cons_append, Machine.runTasksFrom, bind, Except.bind]
    cases Machine.stepTask hwx info totalTasks start t st with
    | error _ => rfl
    | ok st' =>
      rw [add_len_cons]; exact runTasksFrom_append_dag hwx info totalTasks (start + 1) ts1 ts2 st'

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
        t ⟨cStart + ch.val, add_lt_of_lt_bound ch.isLt hCB⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩
      RegionMatches st subReg outDims outT ∧
      (srcNorm = true → TensorNormed outDims outT) := by
  unfold validateDagCSliceSubview at hVal
  obtain ⟨⟨srcReg, d_, srcNorm'⟩, hLocIn, hV1⟩ := bind_requireSome_ok hVal; dsimp only at hV1; obtain ⟨hDEq_, hVal2⟩ := bind_guard_decide hV1; subst d_; clear hV1
  obtain ⟨hLay, hVal3⟩ := bind_guard_layout hVal2
  obtain ⟨_, _, hVal4⟩ := except_bind_ok_dag hVal3
  obtain ⟨hCanonEq, hPure⟩ := bind_guard_ok hVal4; cases hPure
  have ⟨hSrcV, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
  have hp64 : surfPlane inDims % 64 = 0 := surfPlane_dvd_64 inDims
  have hSubV : RegionValid
      { target := srcReg.target
        port := { layout := .chw, base := srcReg.port.base + cStart * surfPlane inDims,
                  chanStride := surfPlane inDims, rowStride := surfRow inDims } } outDims :=
    ⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2,
      ⟨base_add_mul_dvd_64 (regionValid_base_dvd_64 hSrcV hLay) hp64,
       surfRow_dvd_64 inDims, hp64, hW ▸ alignUp64_ge (2 * inDims.w),
       by unfold surfPlane; rw [hH]; exact Nat.le_refl _⟩⟩
  refine ⟨hSubV, t, htLookup, ?_, fun hN ch r col => hSrcN hN _ _ _⟩
  rcases hSrcM with ⟨buf, hRead, hElem⟩
  refine ⟨buf, hRead, fun ch r col => ?_⟩
  have hOffEq : (MemPort.mk .chw (srcReg.port.base + cStart * surfPlane inDims)
      (surfPlane inDims) (surfRow inDims)).offset ch.val r.val col.val =
      srcReg.port.offset (cStart + ch.val) r.val col.val := by
    rw [memRegionEquiv_offset hCanonEq (add_lt_of_lt_bound ch.isLt hCB) (hH ▸ r.isLt) (x := col.val)]
    exact (memPort_chw_offset_cShift srcReg.port.base cStart ch.val r.val col.val inDims).symm
  rw [hOffEq]
  exact hElem ⟨cStart + ch.val, add_lt_of_lt_bound ch.isLt hCB⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩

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
    obtain ⟨⟨reg, d_, normed⟩, hLocV, hV1⟩ := bind_requireSome_ok hVal; dsimp only at hV1; obtain ⟨hDEq_, hVal2⟩ := bind_guard_decide hV1; subst d_; clear hV1
    obtain ⟨hRegEq, hVal3⟩ := bind_guard_ok hVal2
    obtain ⟨restNorm, hRestVal, hPure⟩ := except_bind_ok_dag hVal3; cases hPure
    have ⟨_, hhD, hwD⟩ := hAllD d (List.mem_cons_self ..)
    have ⟨_, t, htLookup, hRegM, hRegN⟩ := hInv.2 v reg d normed (lookupLoc_mem hLocV)
    obtain ⟨tsRest, hTsRest, hRestElems⟩ :=
      checkZeroCopyCConcatSlices_sound hInv hRead (Nat.succ.inj hlen)
        (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) hRestVal
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hRegEq) hRegM with ⟨buf', hRead', hElem'⟩
    have hBufEq := ok_eq_of_eq_ok hRead' hRead; subst hBufEq
    refine ⟨⟨d, t⟩ :: tsRest, by unfold lookupDagConcatInputs; rw [htLookup, hTsRest]; simp [hhD, hwD], ?_⟩
    intro ch hch r col
    dsimp only [cConcatSumC] at hch
    by_cases hlt : ch < d.c
    · rw [evalConcatPixel_cons_lt hlt hhD hwD]
      dsimp only; rw [memPort_chw_offset_cShift]
      exact ⟨hElem' ⟨ch, hlt⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩,
        fun hAN => hRegN (Bool.and_eq_true .. |>.mp hAN).1 _ _ _⟩
    · have hge := Nat.le_of_not_lt hlt
      rw [evalConcatPixel_cons_ge hlt]
      have ⟨hE, hN⟩ := hRestElems (ch - d.c) (Nat.sub_lt_left_of_lt_add hge hch) r col
      rw [Nat.add_assoc, Nat.add_sub_cancel' hge] at hE
      exact ⟨hE, fun hAN => hN (Bool.and_eq_true .. |>.mp hAN).2⟩

private theorem validateDagMatCConcatRest_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap} {outDims : TensorDims}
    {dstTgt : MemTarget} {dstBase : Nat}
    (hNotL2 : dstTgt ≠ .l2) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) :
    ∀ {inIds : List ValueId} {inDims : List TensorDims} {taskId cOff nextTaskId : Nat}
      {tasks restTasks : List DecodedTask} {st : ProgState}
      {buf0 : Surface UInt16} {prevVal : Nat → Fin outDims.h → Fin outDims.w → UInt16},
      inIds.length = inDims.length →
      (∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w) →
      LiveStateMatch out0 vEnv loc st → st.readBuf dstTgt = .ok buf0 →
      (∀ ch' < cOff, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
        buf0.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r.val col.val / 2) none =
          some (prevVal ch' r col)) →
      validateDagMatCConcatRest info out0 loc outDims dstTgt dstBase taskId cOff inIds inDims tasks =
        .ok (nextTaskId, restTasks) →
      ∃ ts tsConsumed stFinal bufF,
        lookupDagConcatInputs vEnv outDims.h outDims.w inIds inDims = some ts ∧
        tasks = tsConsumed ++ restTasks ∧ nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnv loc stFinal ∧ stFinal.readBuf dstTgt = .ok bufF ∧
        (∀ ch' < cOff, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
          bufF.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r.val col.val / 2) none =
            some (prevVal ch' r col)) ∧
        (∀ ch < cConcatSumC inDims, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
          bufF.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset (cOff + ch) r.val col.val / 2) none =
            some (evalConcatPixel outDims.h outDims.w ts ch r col)) ∧
        (∀ ch (r : Fin outDims.h) (col : Fin outDims.w),
          neNorm (evalConcatPixel outDims.h outDims.w ts ch r col) = evalConcatPixel outDims.h outDims.w ts ch r col) ∧
        stFinal.inputs = st.inputs ∧ ((∀ a sp, dstTgt ≠ .outputSurf a sp) → stFinal.outputs = st.outputs) := by
  intro inIds
  induction inIds with
  | nil =>
    intro inDims taskId cOff nextTaskId tasks restTasks st buf0 prevVal hlen _ hInv hRead0 hPrev hVal
    cases inDims with
    | cons _ _ => cases hlen
    | nil =>
      cases hVal
      exact ⟨[], [], st, buf0, rfl, rfl, rfl, rfl, hInv, hRead0, hPrev,
        fun _ hch => by simp [cConcatSumC] at hch, fun _ _ _ => neNorm_zero, rfl, fun _ => rfl⟩
  | cons v vs ih =>
    intro inDims taskId cOff nextTaskId tasks restTasks st buf0 prevVal hlen hAllD hInv hRead0 hPrev hVal
    cases inDims with | nil => cases hlen | cons d ds =>
    cases tasks with | nil => cases hVal | cons task tasks =>
    unfold validateDagMatCConcatRest at hVal
    obtain ⟨⟨srcReg, d_, srcNorm⟩, hLocV, hV1⟩ := bind_requireSome_ok hVal; dsimp only at hV1; obtain ⟨hDEq_, hVal2⟩ := bind_guard_decide hV1; subst d_; clear hV1
    obtain ⟨hNormOk, hVal3⟩ := bind_guard_ok hVal2
    obtain ⟨⟨dst, stages⟩, hViewCopy, hVal4⟩ := except_bind_ok_dag hVal3; dsimp only at hVal4
    obtain ⟨hDstEq, hVal5⟩ := bind_guard_ok hVal4
    obtain ⟨hDisjAll, hStageAll, hRestVal⟩ := bind_disj_stage hVal5
    have ⟨hcD, hhD, hwD⟩ := hAllD d (List.mem_cons_self ..)
    have ⟨_, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 v srcReg d srcNorm (lookupLoc_mem hLocV)
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
      validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
        ⟨hcD, hhD ▸ hOutPos.2.1, hwD ▸ hOutPos.2.2⟩ (hSrcN hNormOk) hInv.1 hSrcM hViewCopy
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1 with ⟨buf1, hRead1, hElem1⟩
    have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => h) hDisjAll hStageAll hFrame1
    let nextPrev : Nat → Fin outDims.h → Fin outDims.w → UInt16 := fun ch' r col =>
      if ch' < cOff then prevVal ch' r col
      else if h2 : ch' - cOff < d.c then t ⟨ch' - cOff, h2⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩
      else 0x0000
    have hNextPrev : ∀ ch' < cOff + d.c, ∀ (r : Fin outDims.h) (col : Fin outDims.w),
        buf1.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r.val col.val / 2) none =
          some (nextPrev ch' r col) := fun ch' hch' r col => by
      by_cases hlt : ch' < cOff
      · simp only [nextPrev, hlt, ↓reduceIte]
        exact chw_earlier_chan_preserved hNotL2 hOutPos hDstV hDstEq hRead0 hRead1 hFrame1 hlt (hPrev ch' hlt) r col
      · have hge := Nat.le_of_not_lt hlt; have hlt2 := Nat.sub_lt_left_of_lt_add hge hch'
        simp only [nextPrev, hlt, hlt2, ↓reduceIte, ↓reduceDIte]
        rw [memPort_chw_offset_cSub (cOff := cOff) (hge := hge)]
        exact hElem1 ⟨ch' - cOff, hlt2⟩ ⟨r.val, hhD.symm ▸ r.isLt⟩ ⟨col.val, hwD.symm ▸ col.isLt⟩
    obtain ⟨tsRest, tsConsumedRest, stFinal, bufF, hTsRest, hTasksRest, hNextId, hRunRest, hInvF,
        hReadF, hPrevF, hRestF, hNormRest, hInF, hOutF⟩ :=
      ih (Nat.succ.inj hlen) (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) hInv1 hRead1 hNextPrev hRestVal
    refine ⟨⟨d, t⟩ :: tsRest, task :: tsConsumedRest, stFinal, bufF,
      by unfold lookupDagConcatInputs; rw [htLookup, hTsRest]; simp [hhD, hwD],
      by rw [hTasksRest]; rfl, by rw [hNextId, add_len_cons],
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInvF, hReadF,
      fun ch' hch' r col => by simpa [nextPrev, hch'] using hPrevF ch' (Nat.lt_of_lt_of_le hch' (Nat.le_add_right _ _)) r col,
      ?_, ?_, hInF.trans hOutPres1.1, fun hNoOut =>
        (hOutF hNoOut).trans (hOutPres1.2.1 (fun a sp => (memRegionEquiv_elim hDstEq).1.symm ▸ hNoOut a sp))⟩
    · intro ch hch r col; dsimp only [cConcatSumC] at hch
      by_cases hlt : ch < d.c
      · rw [evalConcatPixel_cons_lt hlt hhD hwD]
        simpa [nextPrev, Nat.not_lt.mpr (Nat.le_add_right cOff ch), Nat.add_sub_cancel_left, hlt] using
          hPrevF (cOff + ch) (Nat.add_lt_add_left hlt cOff) r col
      · have hge := Nat.le_of_not_lt hlt; rw [evalConcatPixel_cons_ge hlt]
        have h1 := hRestF (ch - d.c) (Nat.sub_lt_left_of_lt_add hge hch) r col
        rwa [Nat.add_assoc, Nat.add_sub_cancel' hge] at h1
    · intro ch r col; by_cases hlt : ch < d.c
      · rw [evalConcatPixel_cons_lt hlt hhD hwD]; exact hSrcN hNormOk _ _ _
      · rw [evalConcatPixel_cons_ge hlt]; exact hNormRest (ch - d.c) r col

private theorem evalHwConcatPixel_cons_step {axis : Nat} {outDims d : TensorDims}
    {t : Tensor UInt16 d} {ts : List ((d : TensorDims) × Tensor UInt16 d)}
    (hAxis : axis = 2 ∨ axis = 3) (hDC : d.c = outDims.c)
    (hDW2 : axis = 2 → d.w = outDims.w) (hDH3 : axis = 3 → d.h = outDims.h)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) (coord : Nat) :
    evalHwConcatPixel axis outDims (⟨d, t⟩ :: ts) ch r col coord =
    if h2 : axis = 2 then
      if hlt : coord < d.h then
        t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨coord, hlt⟩ ⟨col.val, (hDW2 h2).symm ▸ col.isLt⟩
      else evalHwConcatPixel axis outDims ts ch r col (coord - d.h)
    else
      have h3 : axis = 3 := hAxis.resolve_left h2
      if hlt : coord < d.w then
        t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val, (hDH3 h3).symm ▸ r.isLt⟩ ⟨coord, hlt⟩
      else evalHwConcatPixel axis outDims ts ch r col (coord - d.w) := by
  conv => lhs; unfold evalHwConcatPixel
  rcases hAxis with rfl | rfl
  · simp only [↓reduceIte, ↓reduceDIte]
    by_cases hlt : coord < d.h <;> simp [hlt, hDC, hDW2 rfl]
  · simp only [↓reduceIte, eq_false three_ne_two, ↓reduceDIte]
    by_cases hlt : coord < d.w <;> simp [hlt, hDC, hDH3 rfl]

private theorem hwConcat_slice_outside_earlier
    {outDims d : TensorDims} {axis dstBase axOff ch' r' col' : Nat} {dst : MemRegion}
    (hAxis : axis = 2 ∨ axis = 3) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hDPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) (hDC : d.c = outDims.c)
    (hAx2 : axis = 2 → d.w = outDims.w ∧ axOff + d.h ≤ outDims.h)
    (hAx3 : axis = 3 → d.h = outDims.h ∧ axOff % 32 = 0 ∧ axOff + d.w ≤ outDims.w)
    (hBase64 : dstBase % 64 = 0)
    (hSingStr : (d.h = 1 → dst.port.rowStride = alignUp (2 * d.w) 64) ∧
      (d.c = 1 → dst.port.chanStride = d.h * dst.port.rowStride))
    (hDstEq : memRegionEquiv d dst ⟨dst.target, ⟨.chw, dstBase + (if axis == 2 then axOff * surfRow outDims else 2 * axOff),
      surfPlane outDims, surfRow outDims⟩⟩ = true)
    (hCh' : ch' < outDims.c) (hR' : r' < outDims.h) (hCol' : col' < outDims.w)
    (hEarlier : (if axis = 2 then r' else col') < axOff) :
    let b := (MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch' r' col'
    b % 2 = 0 ∧ dst.port.coordOf d.c d.h d.w b = none ∧
    dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := by
  intro b
  have ⟨_, hDstLay, hDstBase, hDstRowOr, hDstChanOr⟩ := memRegionEquiv_elim hDstEq
  dsimp only at hDstLay hDstBase hDstRowOr hDstChanOr
  have hRowGe : 2 * outDims.w ≤ surfRow outDims := alignUp64_ge _
  have hColLt : 2 * col' < surfRow outDims := Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hCol' Nat.two_pos) hRowGe
  refine ⟨add_mod_zero_of_both (add_mod_zero_of_both (add_mod_zero_of_both (mod_eq_zero_of_dvd_mod (d := 64) rfl hBase64)
    (mul_mod_zero_of_right (surfPlane_dvd_2 outDims))) (mul_mod_zero_of_right (surfRow_dvd_2 outDims))) (Nat.mul_mod_right 2 col'), ?_⟩
  have hOfLtBase : b < dst.port.base → dst.port.coordOf d.c d.h d.w b = none ∧
      dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := fun hlt =>
    ⟨by unfold MemPort.coordOf; simp [hlt], by unfold MemPort.inWrittenRow; rw [hDstLay]; simp [hlt]⟩
  have hOfYGe : ¬(b < dst.port.base) → d.h ≤ (b - dst.port.base) % dst.port.chanStride / dst.port.rowStride →
      dst.port.coordOf d.c d.h d.w b = none ∧
      dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := fun hGeB hYGe => by
    have hNotY := Nat.not_lt.mpr hYGe
    refine ⟨by unfold MemPort.coordOf; rw [hDstLay]; simp [hGeB, hNotY], ?_⟩
    unfold MemPort.inWrittenRow; rw [hDstLay]; dsimp only; split; · rfl
    · simp [decide_eq_false hNotY]
  have hOfXbGe : ¬(b < dst.port.base) → alignUp (2 * d.w) 64 ≤ (b - dst.port.base) % dst.port.chanStride % dst.port.rowStride →
      dst.port.coordOf d.c d.h d.w b = none ∧
      dst.port.inWrittenRow d.c d.h d.w (dst.port.extent d.c d.h d.w) b = false := fun hGeB hXbGe => by
    have hNotX : ¬((b - dst.port.base) % dst.port.chanStride % dst.port.rowStride / 2 < d.w) :=
      Nat.not_lt.mpr ((Nat.le_div_iff_mul_le Nat.two_pos).mpr (by rw [Nat.mul_comm]; exact Nat.le_trans (alignUp64_ge _) hXbGe))
    refine ⟨by unfold MemPort.coordOf; rw [hDstLay]; simp [hGeB, hNotX], ?_⟩
    unfold MemPort.inWrittenRow; rw [hDstLay]; dsimp only; split; · rfl
    · simp [decide_eq_false (Nat.not_lt.mpr hXbGe)]
  rcases hAxis with rfl | rfl
  · have ⟨hDW, hAxBound⟩ := hAx2 rfl
    have hrLt : r' < axOff := by simpa using hEarlier
    have hBaseEq : dst.port.base = dstBase + axOff * surfRow outDims := by simpa using hDstBase
    by_cases hCh0 : ch' = 0
    · apply hOfLtBase; rw [hBaseEq]; dsimp only [b, MemPort.offset]; rw [hCh0, Nat.zero_mul, Nat.add_zero, Nat.add_assoc]
      exact Nat.add_lt_add_left (mul_add_lt_mul hrLt hColLt) dstBase
    · have hChPos := Nat.pos_of_ne_zero hCh0
      have hChanEq := hDstChanOr.resolve_left (fun hc1 => hCh0 (Nat.lt_one_iff.mp (hc1 ▸ hDC.symm ▸ hCh')))
      have hRowEq := hDstRowOr.elim (fun hh1 => by rw [hSingStr.1 hh1, hDW]; rfl) id
      have hChMul : ch' * surfPlane outDims = (ch' - 1) * surfPlane outDims + outDims.h * surfRow outDims := (pred_mul_add hChPos).symm
      have hAxLeOutH := Nat.le_trans (Nat.le_add_right axOff d.h) hAxBound
      have hBDecomp : b = (dstBase + axOff * surfRow outDims) +
          ((ch' - 1) * surfPlane outDims + ((outDims.h + r' - axOff) * surfRow outDims + 2 * col')) := by
        have hmul : axOff * surfRow outDims + (outDims.h + r' - axOff) * surfRow outDims =
            outDims.h * surfRow outDims + r' * surfRow outDims := by
          rw [← Nat.add_mul, Nat.add_sub_cancel' (Nat.le_trans hAxLeOutH (Nat.le_add_right _ _)), Nat.add_mul]
        dsimp only [b, MemPort.offset]; rw [hChMul]
        simp only [Nat.add_assoc, ← hmul]; rw [Nat.add_left_comm (axOff * surfRow outDims) ((ch' - 1) * surfPlane outDims)]
      apply hOfYGe (Nat.not_lt.mpr (by rw [hBaseEq, hBDecomp]; exact Nat.le_add_right _ _))
      rw [hBaseEq, hChanEq, hRowEq, hBDecomp, Nat.add_sub_cancel_left]
      have hRowLt := Nat.sub_lt_left_of_lt_add (Nat.le_trans hAxLeOutH (Nat.le_add_right _ _))
        (by rw [Nat.add_comm]; exact Nat.add_lt_add_right hrLt outDims.h)
      have hRemLt : (outDims.h + r' - axOff) * surfRow outDims + 2 * col' < surfPlane outDims := mul_add_lt_mul hRowLt hColLt
      rw [(div_mod_linear (a := ch' - 1) hRemLt).2, (div_mod_linear (a := outDims.h + r' - axOff) hColLt).1]
      exact Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_comm d.h axOff ▸ hAxBound) (Nat.le_add_right _ _))
  · have ⟨hDH, hAxMod, hAxBound⟩ := hAx3 rfl
    have hcolLt : col' < axOff := by simpa using hEarlier
    have hBaseEq : dst.port.base = dstBase + 2 * axOff := by simpa using hDstBase
    have h2AxMod64 : (2 * axOff) % 64 = 0 := by
      have hdm := Nat.div_add_mod axOff 32; rw [hAxMod, Nat.add_zero] at hdm
      rw [← hdm, ← Nat.mul_assoc]; exact Nat.mul_mod_right 64 _
    have h2AxLeRow := Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.le_trans (Nat.le_add_right axOff d.w) hAxBound)) hRowGe
    let xb := surfRow outDims - 2 * axOff + 2 * col'
    have hXbGe : alignUp (2 * d.w) 64 ≤ xb := Nat.le_trans (alignUp64_le_of_le_dvd
      (Nat.le_sub_of_add_le (by rw [← Nat.mul_add, Nat.add_comm d.w axOff]; exact Nat.le_trans (Nat.mul_le_mul_left 2 hAxBound) hRowGe))
      (sub_dvd_64_of_both (surfRow_dvd_64 outDims) h2AxMod64 h2AxLeRow)) (Nat.le_add_right _ _)
    have h2AxXb : 2 * axOff + xb = surfRow outDims + 2 * col' := by dsimp only [xb]; rw [← Nat.add_assoc, Nat.add_sub_cancel' h2AxLeRow]
    have hXbLt : xb < surfRow outDims := Nat.lt_of_add_lt_add_left (n := 2 * axOff)
      (by rw [h2AxXb, Nat.add_comm (2 * axOff)]; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hcolLt Nat.two_pos) _)
    by_cases hBoth0 : ch' = 0 ∧ r' = 0
    · apply hOfLtBase; rw [hBaseEq]; dsimp only [b, MemPort.offset]; rw [hBoth0.1, hBoth0.2]
      simp only [Nat.zero_mul, Nat.add_zero]; exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hcolLt Nat.two_pos) dstBase
    · by_cases hrPos : 0 < r'
      · have hRowEq := hDstRowOr.resolve_left (fun hh1 => Nat.ne_of_gt hrPos (Nat.lt_one_iff.mp (by rw [← hDH, hh1] at hR'; exact hR')))
        have hChanEq := hDstChanOr.elim (fun hc1 => by rw [hSingStr.2 hc1, hDH, hRowEq]; rfl) id
        have hBDecomp : b = (dstBase + 2 * axOff) + (ch' * surfPlane outDims + ((r' - 1) * surfRow outDims + xb)) := by
          dsimp only [b, MemPort.offset]; rw [(pred_mul_add (s := surfRow outDims) hrPos).symm]
          simp only [Nat.add_assoc, ← h2AxXb]
          rw [Nat.add_left_comm ((r' - 1) * surfRow outDims) (2 * axOff), Nat.add_left_comm (ch' * surfPlane outDims) (2 * axOff), ← Nat.add_assoc]
        apply hOfXbGe (Nat.not_lt.mpr (by rw [hBaseEq, hBDecomp]; exact Nat.le_add_right _ _))
        rw [hBaseEq, hChanEq, hRowEq, hBDecomp, Nat.add_sub_cancel_left]
        have hRemLt : (r' - 1) * surfRow outDims + xb < surfPlane outDims :=
          mul_add_lt_mul (Nat.lt_of_lt_of_le (Nat.sub_lt hrPos Nat.zero_lt_one) (Nat.le_of_lt hR')) hXbLt
        rw [(div_mod_linear (a := ch') hRemLt).2, (div_mod_linear (a := r' - 1) hXbLt).2]; exact hXbGe
      · have hr0 := Nat.eq_zero_of_not_pos hrPos
        have hChPos := Nat.pos_of_ne_zero (fun hc0 => hBoth0 ⟨hc0, hr0⟩)
        have hChanEq := hDstChanOr.resolve_left (fun hc1 => Nat.ne_of_gt hChPos (Nat.lt_one_iff.mp (hc1 ▸ hDC.symm ▸ hCh')))
        have hChMul : ch' * surfPlane outDims = (ch' - 1) * surfPlane outDims + ((outDims.h - 1) * surfRow outDims + surfRow outDims) := by
          rw [← pred_mul_add hChPos]; unfold surfPlane; rw [← pred_mul_add hOutPos.2.1]
        have hBDecomp : b = (dstBase + 2 * axOff) + ((ch' - 1) * surfPlane outDims + ((outDims.h - 1) * surfRow outDims + xb)) := by
          dsimp only [b, MemPort.offset]; rw [hr0, Nat.zero_mul, Nat.add_zero, hChMul]
          simp only [Nat.add_assoc, ← h2AxXb]
          rw [Nat.add_left_comm ((outDims.h - 1) * surfRow outDims) (2 * axOff), Nat.add_left_comm ((ch' - 1) * surfPlane outDims) (2 * axOff), ← Nat.add_assoc]
        have hGeB : ¬(b < dst.port.base) := Nat.not_lt.mpr (by rw [hBaseEq, hBDecomp]; exact Nat.le_add_right _ _)
        have hRemLt : (outDims.h - 1) * surfRow outDims + xb < surfPlane outDims :=
          mul_add_lt_mul (Nat.sub_lt hOutPos.2.1 Nat.zero_lt_one) hXbLt
        have hmC := (div_mod_linear (a := ch' - 1) hRemLt).2
        by_cases hH1 : d.h = 1
        · apply hOfYGe hGeB; rw [hBaseEq, hChanEq, hBDecomp, Nat.add_sub_cancel_left, hmC, hSingStr.1 hH1, ← hDH, hH1, Nat.sub_self, Nat.zero_mul, Nat.zero_add]
          exact (Nat.le_div_iff_mul_le (Nat.lt_of_lt_of_le (Nat.mul_pos Nat.two_pos hDPos.2.2) (alignUp64_ge _))).mpr (by rw [Nat.one_mul]; exact hXbGe)
        · apply hOfXbGe hGeB
          rw [hBaseEq, hChanEq, hDstRowOr.resolve_left hH1, hBDecomp, Nat.add_sub_cancel_left, hmC, (div_mod_linear (a := outDims.h - 1) hXbLt).2]
          exact hXbGe

private theorem validateDagMatHwConcatRest_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap} {outDims : TensorDims} {axis : Nat}
    {dstTgt : MemTarget} {dstBase : Nat}
    (hAxis : axis = 2 ∨ axis = 3) (hNotL2 : dstTgt ≠ .l2)
    (hBase64 : dstBase % 64 = 0) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) :
    ∀ {inIds : List ValueId} {inDims : List TensorDims} {taskId axOff nextTaskId : Nat}
      {tasks restTasks : List DecodedTask} {st : ProgState}
      {buf0 : Surface UInt16} {prevVal : Fin outDims.c → Fin outDims.h → Fin outDims.w → UInt16},
      inIds.length = inDims.length →
      (∀ d ∈ inDims, 0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ d.c = outDims.c ∧
        (axis = 2 → d.w = outDims.w) ∧ (axis = 3 → d.h = outDims.h)) →
      axOff + hwConcatSumAxis axis inDims ≤ (if axis = 2 then outDims.h else outDims.w) →
      (axis = 3 → wConcatPrefixAligned axOff inDims = true) →
      LiveStateMatch out0 vEnv loc st → st.readBuf dstTgt = .ok buf0 →
      (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        (if axis = 2 then r.val else col.val) < axOff →
        buf0.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val / 2) none =
          some (prevVal ch r col)) →
      validateDagMatHwConcatRest info out0 loc outDims axis dstTgt dstBase taskId axOff inIds inDims tasks =
        .ok (nextTaskId, restTasks) →
      ∃ ts tsConsumed stFinal bufF,
        lookupDagHwConcatInputs vEnv axis outDims inIds inDims = some ts ∧
        tasks = tsConsumed ++ restTasks ∧ nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnv loc stFinal ∧ stFinal.readBuf dstTgt = .ok bufF ∧
        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
          (if axis = 2 then r.val else col.val) < axOff →
          bufF.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val / 2) none =
            some (prevVal ch r col)) ∧
        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
          axOff ≤ (if axis = 2 then r.val else col.val) →
          (if axis = 2 then r.val else col.val) < axOff + hwConcatSumAxis axis inDims →
          bufF.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val / 2) none =
            some (evalHwConcatPixel axis outDims ts ch r col ((if axis = 2 then r.val else col.val) - axOff))) ∧
        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) (coord : Nat),
          neNorm (evalHwConcatPixel axis outDims ts ch r col coord) = evalHwConcatPixel axis outDims ts ch r col coord) ∧
        stFinal.inputs = st.inputs ∧ ((∀ a sp, dstTgt ≠ .outputSurf a sp) → stFinal.outputs = st.outputs) := by
  intro inIds
  induction inIds with
  | nil =>
    intro inDims taskId axOff nextTaskId tasks restTasks st buf0 prevVal hlen _ _ _ hInv hRead0 hPrev hVal
    cases inDims with
    | cons _ _ => cases hlen
    | nil =>
      cases hVal
      exact ⟨[], [], st, buf0, rfl, rfl, rfl, rfl, hInv, hRead0, hPrev,
        fun _ _ _ h1 h2 => absurd (Nat.lt_of_le_of_lt h1 (by simpa [hwConcatSumAxis] using h2)) (Nat.lt_irrefl _),
        fun _ _ _ _ => neNorm_zero, rfl, fun _ => rfl⟩
  | cons v vs ih =>
    intro inDims taskId axOff nextTaskId tasks restTasks st buf0 prevVal
      hlen hAllD hSumLe hWAlign hInv hRead0 hPrev hVal
    cases inDims with | nil => cases hlen | cons d ds =>
    cases tasks with | nil => cases hVal | cons task tasks =>
    unfold validateDagMatHwConcatRest at hVal
    obtain ⟨⟨srcReg, d_, srcNorm⟩, hLocV, hV1⟩ := bind_requireSome_ok hVal; dsimp only at hV1; obtain ⟨hDEq_, hVal2⟩ := bind_guard_decide hV1; subst d_; clear hV1
    obtain ⟨hNormOk, hVal3⟩ := bind_guard_ok hVal2
    obtain ⟨hNodupB, hVal4⟩ := bind_guard_ok hVal3
    obtain ⟨hCls, hVal5⟩ := bind_guard_kind hVal4
    obtain ⟨⟨dst, stages⟩, hViewCopy, hVal6⟩ := except_bind_ok_dag hVal5; dsimp only at hVal6
    obtain ⟨hDstEq, hVal7⟩ := bind_guard_ok hVal6
    obtain ⟨hDisjAll, hStageAll, hRestVal⟩ := bind_disj_stage hVal7
    have ⟨hcD, hhD, hwD, hDC, hDW2, hDH3⟩ := hAllD d (List.mem_cons_self ..)
    have ⟨_, t, htLookup, hSrcM, hSrcN⟩ := hInv.2 v srcReg d srcNorm (lookupLoc_mem hLocV)
    obtain ⟨hDstV, hSingStr, st1, hStepNe, hOuts1, hDstM1, hOutPres1, hTgtPres1, hFrame1⟩ :=
      validateDagNeViewCopy_sound_exact ⟨hcD, hhD, hwD⟩ hInv.1 hSrcM hViewCopy
    rw [show (fun ch r col => neNorm (t ch r col)) = t from
      funext fun ch => funext fun r => funext fun col => hSrcN hNormOk ch r col] at hDstM1
    have hStep1 : Machine.stepTask hwx info totalTasks taskId task st = .ok st1 := by rw [stepTask_of_nodup hNodupB, hCls]; exact hStepNe
    have hDstTgtEq : dst.target = dstTgt := (memRegionEquiv_elim hDstEq).1
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1 with ⟨buf1, hRead1, hElem1⟩
    have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => h) hDisjAll hStageAll hFrame1
    have hAx2B : axis = 2 → d.w = outDims.w ∧ axOff + d.h ≤ outDims.h := fun h2 =>
      ⟨hDW2 h2, Nat.le_trans (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; simpa [h2, hwConcatSumAxis] using hSumLe)⟩
    have hAx3B : axis = 3 → d.h = outDims.h ∧ axOff % 32 = 0 ∧ axOff + d.w ≤ outDims.w := fun h3 => by
      have hWA := hWAlign h3; unfold wConcatPrefixAligned at hWA; simp only [Bool.and_eq_true, beq_iff_eq] at hWA
      exact ⟨hDH3 h3, hWA.1, Nat.le_trans (Nat.le_add_right _ _) (by rw [Nat.add_assoc]; simpa [h3, hwConcatSumAxis] using hSumLe)⟩
    let step := if axis == 2 then d.h else d.w
    let nextPrev : Fin outDims.c → Fin outDims.h → Fin outDims.w → UInt16 := fun ch r col =>
      if (if axis = 2 then r.val else col.val) < axOff then prevVal ch r col
      else if h2 : axis = 2 then
        if hlt : r.val - axOff < d.h then t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val - axOff, hlt⟩ ⟨col.val, (hDW2 h2).symm ▸ col.isLt⟩ else 0x0000
      else
        if hlt : col.val - axOff < d.w then t ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val, (hDH3 (hAxis.resolve_left h2)).symm ▸ r.isLt⟩ ⟨col.val - axOff, hlt⟩ else 0x0000
    have hNextPrev : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        (if axis = 2 then r.val else col.val) < axOff + step →
        buf1.getD ((MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val / 2) none =
          some (nextPrev ch r col) := fun ch r col hLtStep => by
      by_cases hEar : (if axis = 2 then r.val else col.val) < axOff
      · simp only [nextPrev, hEar, ↓reduceIte]
        have ⟨hbEv, hCoord, hRow⟩ := hwConcat_slice_outside_earlier hAxis hOutPos ⟨hcD, hhD, hwD⟩ hDC
          hAx2B hAx3B hBase64 (hSingStr (hDstTgtEq.symm ▸ hNotL2)) (by simpa [hDstTgtEq] using hDstEq) ch.isLt r.isLt col.isLt hEar
        rw [hTgtPres1 buf0 buf1 (hDstTgtEq.symm ▸ hRead0) (hDstTgtEq.symm ▸ hRead1) (hDstTgtEq.symm ▸ hNotL2) _ hbEv hCoord hRow]
        exact hPrev ch r col hEar
      · simp only [nextPrev, hEar, ↓reduceIte]
        rcases hAxis with rfl | rfl
        · simp only [↓reduceDIte, step, beq_self_eq_true, ↓reduceIte] at hEar hLtStep ⊢
          have hge := Nat.le_of_not_lt hEar; have hlt := Nat.sub_lt_left_of_lt_add hge hLtStep
          simp only [hlt, ↓reduceDIte]
          have hOffEq : (MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val =
              (MemPort.mk .chw (dstBase + axOff * surfRow outDims) (surfPlane outDims) (surfRow outDims)).offset ch.val (r.val - axOff) col.val := by
            simp only [MemPort.offset, Nat.add_assoc]
            rw [Nat.add_left_comm (axOff * surfRow outDims) (ch.val * surfPlane outDims),
                ← Nat.add_assoc (axOff * surfRow outDims), ← Nat.add_mul, Nat.add_sub_cancel' hge]
          rw [hOffEq]; exact hElem1 ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val - axOff, hlt⟩ ⟨col.val, (hDW2 rfl).symm ▸ col.isLt⟩
        · simp only [eq_false three_ne_two, ↓reduceDIte, step, show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hEar hLtStep ⊢
          have hge := Nat.le_of_not_lt hEar; have hlt := Nat.sub_lt_left_of_lt_add hge hLtStep
          simp only [hlt, ↓reduceDIte]
          have hOffEq : (MemPort.mk .chw dstBase (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val =
              (MemPort.mk .chw (dstBase + 2 * axOff) (surfPlane outDims) (surfRow outDims)).offset ch.val r.val (col.val - axOff) := by
            simp only [MemPort.offset, Nat.add_assoc]
            rw [Nat.add_left_comm (2 * axOff) (ch.val * surfPlane outDims),
                Nat.add_left_comm (2 * axOff) (r.val * surfRow outDims), ← Nat.mul_add, Nat.add_sub_cancel' hge]
          rw [hOffEq]; exact hElem1 ⟨ch.val, hDC.symm ▸ ch.isLt⟩ ⟨r.val, (hDH3 rfl).symm ▸ r.isLt⟩ ⟨col.val - axOff, hlt⟩
    have hSumEq : axOff + hwConcatSumAxis axis (d :: ds) = axOff + step + hwConcatSumAxis axis ds := by
      rcases hAxis with rfl | rfl <;> simp [hwConcatSumAxis, step, Nat.add_assoc]
    have hWAlignRest : axis = 3 → wConcatPrefixAligned (axOff + step) ds = true := fun h3 => by
      have hWA := hWAlign h3; unfold wConcatPrefixAligned at hWA; simp only [Bool.and_eq_true] at hWA; simpa [step, h3] using hWA.2
    obtain ⟨tsRest, tsConsumedRest, stFinal, bufF, hTsRest, hTasksRest, hNextId, hRunRest, hInvF,
        hReadF, hPrevF, hRestF, hNormRest, hInF, hOutF⟩ :=
      ih (Nat.succ.inj hlen) (fun x hx => hAllD x (List.mem_cons_of_mem _ hx)) (hSumEq ▸ hSumLe) hWAlignRest hInv1 hRead1 hNextPrev hRestVal
    refine ⟨⟨d, t⟩ :: tsRest, task :: tsConsumedRest, stFinal, bufF, ?_, by rw [hTasksRest]; rfl,
      by rw [hNextId, add_len_cons], by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInvF, hReadF,
      fun ch r col hEar => by simpa [nextPrev, hEar] using hPrevF ch r col (Nat.lt_of_lt_of_le hEar (Nat.le_add_right _ _)),
      ?_, ?_, hInF.trans hOutPres1.1, fun hNoOut => (hOutF hNoOut).trans (hOutPres1.2.1 (fun a sp => hDstTgtEq.symm ▸ hNoOut a sp))⟩
    · unfold lookupDagHwConcatInputs; rw [htLookup, hTsRest]; rcases hAxis with rfl | rfl <;> simp [hDC, hDW2, hDH3]
    · intro ch r col hGe hLt; rw [evalHwConcatPixel_cons_step hAxis hDC hDW2 hDH3]
      by_cases hInCur : (if axis = 2 then r.val else col.val) < axOff + step
      · have h1 := hPrevF ch r col hInCur; have hNotEar := Nat.not_lt.mpr hGe
        rcases hAxis with rfl | rfl
        · simp only [↓reduceDIte, ↓reduceIte, step, beq_self_eq_true] at hGe hInCur hNotEar h1 ⊢
          simpa [nextPrev, hNotEar, Nat.sub_lt_left_of_lt_add hGe hInCur] using h1
        · simp only [eq_false three_ne_two, ↓reduceDIte, step, show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hGe hInCur hNotEar h1 ⊢
          simpa [nextPrev, hNotEar, Nat.sub_lt_left_of_lt_add hGe hInCur] using h1
      · have h2 := hRestF ch r col (Nat.le_of_not_lt hInCur) (hSumEq ▸ hLt)
        rcases hAxis with rfl | rfl
        · simp only [↓reduceDIte, ↓reduceIte, step, beq_self_eq_true] at hGe hInCur h2 ⊢
          simpa [Nat.not_lt.mpr (Nat.le_sub_of_add_le (Nat.add_comm d.h axOff ▸ Nat.le_of_not_lt hInCur)), Nat.sub_sub] using h2
        · simp only [eq_false three_ne_two, ↓reduceDIte, step, show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hGe hInCur h2 ⊢
          simpa [Nat.not_lt.mpr (Nat.le_sub_of_add_le (Nat.add_comm d.w axOff ▸ Nat.le_of_not_lt hInCur)), Nat.sub_sub] using h2
    · intro ch r col coord; rw [evalHwConcatPixel_cons_step hAxis hDC hDW2 hDH3]
      rcases hAxis with rfl | rfl
      · simp only [↓reduceDIte]; split
        · exact hSrcN hNormOk _ _ _
        · exact hNormRest ch r col _
      · simp only [eq_false three_ne_two, ↓reduceDIte]; split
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
  have hAdd : (cOff + dc) * inC * taps = cOff * inC * taps + dc * inC * taps := by
    rw [Nat.add_mul, Nat.add_mul]
  have hOffEq : cOff * inC * taps + ((ch * inC + ci) * taps + tp) = ((cOff + ch) * inC + ci) * taps + tp := by
    simp only [Nat.add_mul, Nat.add_assoc]
  rw [hAdd, array_extract_add_getD arr d (hAdd ▸ hHi) (mul_add_lt_mul (mul_add_lt_mul hCh hCi) hTp), hOffEq]

private theorem sokSlicesMatch_cons_frame
    {st st1 : ProgState} {outDims : TensorDims} {fullOutT : Tensor UInt16 outDims}
    {acc : List (MemRegion × TensorDims × Nat)} {dst : MemRegion} {dc cOff taskId : Nat}
    {stages : List L2Range} {sliceLoc allLoc : LiveLocMap}
    (hDcPos : 0 < dc) (hDcBound : cOff + dc ≤ outDims.c)
    (hDstV : RegionValid dst { outDims with c := dc })
    (hDstM : RegionMatches st1 dst { outDims with c := dc } (fun ch row col =>
      fullOutT ⟨cOff + ch.val, add_lt_of_lt_bound ch.isLt hDcBound⟩ ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩))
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

private abbrev SokCollectPost (hwx : ByteArray) (info : HwxInfo) (out0 : ValidatedSurface)
    (totalTasks : Nat) (outDims : TensorDims) (fullOutT : Tensor UInt16 outDims)
    (vEnv : DagEnv) (baseLoc : LiveLocMap) (forbidOutputSurf : Bool)
    (taskId nextTaskId : Nat) (tasks remTasks : List DecodedTask)
    (slices : List (MemRegion × TensorDims × Nat)) (st : ProgState) : Prop :=
  ∃ tsConsumed stFinal,
    tasks = tsConsumed ++ remTasks ∧ nextTaskId = taskId + tsConsumed.length ∧
    Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
    LiveStateMatch out0 vEnv baseLoc stFinal ∧ SokSlicesMatch stFinal outDims fullOutT slices ∧
    SokPartition 0 outDims.c slices ∧ stFinal.inputs = st.inputs ∧
    (forbidOutputSurf = true → stFinal.outputs = st.outputs)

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
    SokCollectPost hwx info out0 totalTasks outDims fullOutT vEnv baseLoc forbidOutputSurf
      taskId nextTaskId tasks remTasks slices st := by
  obtain ⟨hDone, hEq⟩ := except_ite_ok_error hVal
  rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩; rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hDone
  exact ⟨[], st, rfl, rfl, rfl, hInv, fun r sd c0 hm => hAccM r sd c0 (List.mem_reverse.mp hm),
    hDone.1 ▸ hPart, rfl, fun _ => rfl⟩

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
  exact (eq_of_heq (Sigma.mk.inj (Option.some.inj ht'Lu)).2) ▸ hSrcM'

private theorem sokPartition_snoc :
    ∀ {lo mid hi : Nat} {xs : List (MemRegion × TensorDims × Nat)} {r : MemRegion} {sd : TensorDims},
      SokPartition lo mid xs → 0 < sd.c → mid + sd.c = hi →
      SokPartition lo hi (xs ++ [(r, sd, mid)])
  | _, _, _, [], _, _, hP, hc, hEq => by
    dsimp only [SokPartition] at hP ⊢; subst hP; exact ⟨rfl, hc, Nat.le_of_eq hEq, hEq⟩
  | _, _, _, (_, _, _) :: _, _, _, ⟨h1, h2, h3, hRest⟩, hc, hEq =>
    ⟨h1, h2, Nat.le_trans h3 (hEq ▸ Nat.le_add_right _ _), sokPartition_snoc hRest hc hEq⟩

private theorem sokPartition_mem_of_lt :
    ∀ {lo hi : Nat} {xs : List (MemRegion × TensorDims × Nat)} {ch : Nat},
      SokPartition lo hi xs → lo ≤ ch → ch < hi →
      ∃ r sd c0, (r, sd, c0) ∈ xs ∧ c0 ≤ ch ∧ ch < c0 + sd.c
  | _, _, [], _, hP, hLo, hHi => by
    dsimp only [SokPartition] at hP; exact absurd (Nat.lt_of_le_of_lt hLo (hP ▸ hHi)) (Nat.lt_irrefl _)
  | _, _, (r0, sd0, c0) :: _, ch, ⟨h1, _, _, hRest⟩, hLo, hHi => by
    by_cases hlt : ch < c0 + sd0.c
    · exact ⟨r0, sd0, c0, List.mem_cons_self .., h1.symm ▸ hLo, hlt⟩
    · obtain ⟨r, sd, c, hm, hL, hU⟩ := sokPartition_mem_of_lt hRest (Nat.le_of_not_lt hlt) hHi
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
  | [], _, h => by cases h; exact ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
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
        cases i with | zero => exact hw | succ i' => exact hget i' (Nat.lt_of_succ_lt_succ hi)

private theorem shiftBiasWordsList?_of_forall {sh : UInt16} :
    ∀ {ws : List UInt16} {f : Nat → UInt16},
      (∀ i (hi : i < ws.length), shiftBiasWord? sh ws[i] = some (f i)) →
      ∃ us : List UInt16, shiftBiasWordsList? sh ws = some us ∧
        us.length = ws.length ∧
        ∀ i, i < ws.length → us[i]? = some (f i)
  | [], _, _ => ⟨[], rfl, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | w :: ws, f, hall => by
    have h0 : shiftBiasWord? sh w = some (f 0) := hall 0 (Nat.zero_lt_succ _)
    obtain ⟨us', hws, hlen, hget⟩ := shiftBiasWordsList?_of_forall (ws := ws) (f := fun j => f (j + 1))
      fun j hj => hall (j + 1) (Nat.succ_lt_succ hj)
    refine ⟨f 0 :: us', by unfold shiftBiasWordsList?; simp [h0, hws], by simp [hlen], fun i hi => ?_⟩
    cases i with | zero => rfl | succ i' => exact hget i' (Nat.lt_of_succ_lt_succ hi)

private theorem effectiveConvBias?_slice {cout cOff dc : Nat}
    {bias? : Option (Array UInt16)} {act : ConvActDesc} {effBias? : Option (Array UInt16)}
    (hEff : effectiveConvBias? cout bias? act = some effBias?)
    (hBSz : ∀ b, bias? = some b → b.size = cout) (hBound : cOff + dc ≤ cout) :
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
    | some b => simp only [Option.map_some]; exact array_extract_add_getD b 0x0000 ((hBSz b hbi).symm ▸ hBound) hch
  | some sh =>
    simp only [hSh] at hEff ⊢
    cases hFin : f16IsFinite sh with | false => simp [hFin] at hEff | true =>
    simp only [hFin, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEff ⊢
    cases hbi : bias? with
    | none =>
      simp only [hbi, Option.map_none, Option.some.injEq] at hEff ⊢; subst hEff
      exact ⟨some (Array.replicate dc sh), rfl, fun ch hch => by
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_replicate, hch, add_lt_of_lt_bound hch hBound, ↓reduceIte]⟩
    | some b =>
      have hBSz' := hBSz b hbi; have hBoundB : cOff + dc ≤ b.size := hBSz'.symm ▸ hBound
      simp only [hbi, Option.map_some, hBSz', bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hEff ⊢
      cases hList : shiftBiasWordsList? sh b.toList with | none => simp [hList] at hEff | some fullUs =>
      simp only [hList, Option.map_some, Option.some.injEq] at hEff; subst hEff
      have ⟨hFullLen, hFullGet⟩ := shiftBiasWordsList?_props hList
      let bSlice := b.extract cOff (cOff + dc)
      have hSliceSz : bSlice.size = dc := array_extract_add_size b hBoundB
      have hSliceLen : bSlice.toList.length = dc := by rw [Array.length_toList]; exact hSliceSz
      have hSliceAll : ∀ i (hi : i < bSlice.toList.length), shiftBiasWord? sh bSlice.toList[i] = some (fullUs.getD (cOff + i) 0x0000) := by
        intro i hi; have hiDc : i < dc := hSliceLen ▸ hi; have hiB := add_lt_of_lt_bound hiDc hBoundB
        have h1 : bSlice.getD i 0x0000 = b.getD (cOff + i) 0x0000 := array_extract_add_getD b 0x0000 hBoundB hiDc
        simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hSliceSz.symm ▸ hiDc),
          Array.getElem?_eq_getElem hiB, Option.getD_some] at h1
        have hlt : cOff + i < fullUs.length := hFullLen.symm ▸ Array.length_toList ▸ hiB
        have hfg := hFullGet (cOff + i) (Array.length_toList ▸ hiB); rw [List.getElem?_eq_getElem hlt] at hfg
        rw [show bSlice.toList[i] = b.toList[cOff + i]'(Array.length_toList ▸ hiB) by simpa only [Array.getElem_toList] using h1]
        simpa [List.getD_eq_getElem?_getD, hlt] using hfg
      obtain ⟨sliceUs, hSliceList, _, hSliceUsGet⟩ := shiftBiasWordsList?_of_forall hSliceAll
      have hSliceBne : (bSlice.size != dc) = false := by simp [hSliceSz]
      simp only [bSlice] at hSliceBne hSliceList
      simp only [hSliceBne, Bool.false_eq_true, ↓reduceIte, hSliceList, Option.map_some]
      exact ⟨some sliceUs.toArray, rfl, fun ch hch => by
        have h2l : cOff + ch < fullUs.length := hFullLen.symm ▸ Array.length_toList ▸ add_lt_of_lt_bound hch hBoundB
        simp only [Array.getD_eq_getD_getElem?, List.getElem?_toArray, hSliceUsGet ch (hSliceLen.symm ▸ hch),
          Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2l]⟩

private theorem evalNeConvPixel_shift_oc
    {hin win cinW kh kw sy sx pt pl cOff oc oy ox : Nat}
    {readIn : Nat → Nat → Nat → UInt16}
    {w1 w2 : Nat → Nat → Nat → UInt16} {b1 b2 : Nat → UInt16}
    (hB : b1 oc = b2 (cOff + oc))
    (hW : ∀ ci < cinW, ∀ tp < kh * kw, ∀ x : UInt16,
      macProd x (w1 oc ci tp) = macProd x (w2 (cOff + oc) ci tp)) :
    evalNeConvPixel hin win cinW kh kw sy sx pt pl false readIn w1 b1 oc oy ox =
    evalNeConvPixel hin win cinW kh kw sy sx pt pl false readIn w2 b2 (cOff + oc) oy ox :=
  evalNeConvPixel_congr (weightAt2 := fun o ci tp => w2 (cOff + o) ci tp) (biasAt2 := fun o => b2 (cOff + o))
    hB hW (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ _ _ _ _ => rfl)

/-- Shared step glue for SOK conv slice collection (dense fp16 and quantized). -/
private theorem sok_collect_step_glue
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {outDims : TensorDims} {fullOutT : Tensor UInt16 outDims}
    {vEnv : DagEnv} {baseLoc sliceLoc : LiveLocMap} {forbidOutputSurf : Bool}
    {cOff dc taskId nextTaskId : Nat} {task : DecodedTask} {rest remTasks : List DecodedTask}
    {dst : MemRegion} {stages : List L2Range}
    {acc slices : List (MemRegion × TensorDims × Nat)} {st st1 : ProgState}
    (hDcPos : 0 < dc) (hDcBound : cOff + dc ≤ outDims.c)
    (hStep1 : Machine.stepTask hwx info totalTasks taskId task st = .ok st1)
    (hDstV : RegionValid dst { outDims with c := dc })
    (hOuts1 : ∃ y, st1.outputs = #[(out0, y)])
    (hDstM1 : RegionMatches st1 dst { outDims with c := dc } (fun ch row col =>
      fullOutT ⟨cOff + ch.val, add_lt_of_lt_bound ch.isLt hDcBound⟩ ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩))
    (hOutPres1 : OutputsPreservedOutside out0 dst { outDims with c := dc } st st1)
    (hFrame1 : ∀ reg dr t, RegionValid reg dr → RegionMatches st reg dr t →
      regionDisjointFromWrite dst { outDims with c := dc } reg dr = true →
      (reg.target = .l2 → ∀ r ∈ stages,
        r.disjoint { lo := reg.port.base, hi := reg.port.base + reg.port.extent dr.c dr.h dr.w } = true) →
      RegionMatches st1 reg dr t)
    (hNoOutF : forbidOutputSurf = true → ∀ a sp, dst.target ≠ .outputSurf a sp)
    (hDisjAll : checkDisjointAll dst { outDims with c := dc } taskId (sliceLoc ++ baseLoc) = .ok ())
    (hStageAll : checkStageDisjointAll stages taskId (sliceLoc ++ baseLoc) = .ok ())
    (hInv : LiveStateMatch out0 vEnv baseLoc st)
    (hAccM : SokSlicesMatch st outDims fullOutT acc)
    (hPart : SokPartition 0 cOff acc.reverse)
    (hSliceLoc : ∀ r sd c0, (r, sd, c0) ∈ acc → (0, r, sd, true) ∈ sliceLoc)
    (hRec :
      LiveStateMatch out0 vEnv baseLoc st1 →
      SokSlicesMatch st1 outDims fullOutT ((dst, { outDims with c := dc }, cOff) :: acc) →
      SokPartition 0 (cOff + dc) ((dst, { outDims with c := dc }, cOff) :: acc).reverse →
      (∀ r sd c0, (r, sd, c0) ∈ (dst, { outDims with c := dc }, cOff) :: acc →
        (0, r, sd, true) ∈ (0, dst, { outDims with c := dc }, true) :: sliceLoc) →
      SokCollectPost hwx info out0 totalTasks outDims fullOutT vEnv baseLoc forbidOutputSurf
        (taskId + 1) nextTaskId rest remTasks slices st1) :
    SokCollectPost hwx info out0 totalTasks outDims fullOutT vEnv baseLoc forbidOutputSurf
      taskId nextTaskId (task :: rest) remTasks slices st := by
  have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => List.mem_append_right _ h) hDisjAll hStageAll hFrame1
  have hAccM1 := sokSlicesMatch_cons_frame hDcPos hDcBound hDstV hDstM1 hAccM hSliceLoc
    (fun _ h => List.mem_append_left _ h) hDisjAll hStageAll hFrame1
  have hPart1 : SokPartition 0 (cOff + dc) ((dst, { outDims with c := dc }, cOff) :: acc).reverse := by
    rw [List.reverse_cons]; exact sokPartition_snoc hPart hDcPos rfl
  have hSliceLoc1 : ∀ r sd c0, (r, sd, c0) ∈ (dst, { outDims with c := dc }, cOff) :: acc →
      (0, r, sd, true) ∈ (0, dst, { outDims with c := dc }, true) :: sliceLoc := fun r sd c0 hm => by
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (hSliceLoc r sd c0 hm')
  obtain ⟨tsRest, stFinal, hTasksRest, hNextId, hRunRest, hInvF, hSlicesF, hPartF, hInF, hOutF⟩ :=
    hRec hInv1 hAccM1 hPart1 hSliceLoc1
  exact ⟨task :: tsRest, stFinal, by rw [hTasksRest]; rfl, by rw [hNextId, add_len_cons],
    by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
    hInvF, hSlicesF, hPartF, hInF.trans hOutPres1.1, fun hF => (hOutF hF).trans (hOutPres1.2.1 (hNoOutF hF))⟩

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
      if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then t ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000
    let weightAt (oc ci tp : Nat) : UInt16 := weights.getD ((oc * inDims.c + ci) * taps + tp) 0x0000
    let biasAt (oc : Nat) : UInt16 := match (generalizing := false) effBias? with | none => 0x0000 | some b => b.getD oc 0x0000
    let fullOutT : Tensor UInt16 outDims := fun ch row col =>
      act.eval (evalNeConvPixel inDims.h inDims.w inDims.c kh kw sy sx pt pl false readIn weightAt biasAt ch.val row.val col.val)
    ∀ (tasks : List DecodedTask) {cOff taskId nextTaskId : Nat}
      {acc slices : List (MemRegion × TensorDims × Nat)}
      {sliceLoc : LiveLocMap} {remTasks : List DecodedTask} {st : ProgState},
      LiveStateMatch out0 vEnv baseLoc st → SokSlicesMatch st outDims fullOutT acc →
      SokPartition 0 cOff acc.reverse → (∀ r sd c0, (r, sd, c0) ∈ acc → (0, r, sd, true) ∈ sliceLoc) →
      collectSokConvSlices hwx info out0 totalTasks inDims outDims kh kw sy sx pt pl
        weights bias? act srcReg baseLoc cOff taskId tasks acc sliceLoc forbidOutputSurf =
        .ok (slices, nextTaskId, remTasks) →
      SokCollectPost hwx info out0 totalTasks outDims fullOutT vEnv baseLoc forbidOutputSurf
        taskId nextTaskId tasks remTasks slices st := by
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
      obtain ⟨hNoOutF, hVal6⟩ := guardForbidOutputSurf_ok hVal5
      obtain ⟨hDisjAll, hStageAll, hRecVal⟩ := bind_disj_stage hVal6
      obtain ⟨sliceEffBias?, hSliceEff, hSliceChEq⟩ := effectiveConvBias?_slice hEff hBSz hDcBound
      obtain ⟨hDstV, st1, hStepNeConv, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
        validateDagNeConv_sound (isDw := false) (outDims := { outDims with c := dc }) (hx := 1) (vy := 1) (edgePad := false)
          ⟨hDcPos, hOutPos.2.1, hOutPos.2.2⟩ hSy hSx (fun hc => by cases hc) hActV
          (by simpa [Nat.mul_one] using hSliceEff) hInv.1 (sok_recover_src hInv hSrcInBase) hConv
      have hDstM1' : RegionMatches st1 dst { outDims with c := dc } (fun ch row col =>
          fullOutT ⟨cOff + ch.val, add_lt_of_lt_bound ch.isLt hDcBound⟩ ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩) := by
        rcases hDstM1 with ⟨buf1, hRead1, hElem1⟩
        refine ⟨buf1, hRead1, fun ch row col => (hElem1 ch row col).trans (congrArg some ?_)⟩
        dsimp only [fullOutT]
        simp only [Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero, Bool.false_eq_true, ↓reduceIte]
        exact congrArg act.eval (evalNeConvPixel_shift_oc (cOff := cOff) (hSliceChEq ch.val ch.isLt) fun ci hci tp htp _ => by
          dsimp only [weightAt]; rw [array_extract_3d_getD weights 0x0000 hWSz hDcBound ch.isLt hci htp])
      exact sok_collect_step_glue hDcPos hDcBound (by rw [stepTask_of_nodup hNodupB, hCls]; exact hStepNeConv)
        hDstV hOuts1 hDstM1' hOutPres1 hFrame1 hNoOutF hDisjAll hStageAll hInv hAccM hPart hSliceLoc
        (fun hInv1 hAccM1 hPart1 hSliceLoc1 => ih hInv1 hAccM1 hPart1 hSliceLoc1 hRecVal)

private theorem foldQuantBiasesExact_size
    {storedScales biasWords : Array UInt16} {scalePexp bShift : Nat}
    {forcedShift? : Option Nat} {folded : Array UInt16}
    (hFold : Vane.Quant.foldQuantBiasesExact storedScales scalePexp biasWords forcedShift? =
      .ok (bShift, folded)) :
    folded.size = biasWords.size := by
  unfold Vane.Quant.foldQuantBiasesExact at hFold
  have hFold := (except_ite_error_ok hFold).2
  have hFold := (except_ite_prop_error_ok hFold).2
  have hFold := (except_ite_error_ok hFold).2
  have hFold := (except_ite_error_ok hFold).2
  cases forcedShift? with
  | none =>
    have ⟨_, hEq⟩ := except_ite_ok_error hFold
    cases (Prod.mk.inj hEq).2; simp only [Array.size_map, Array.size_ofFn]
  | some fs =>
    dsimp only at hFold
    split at hFold
    · cases hFold
    · have ⟨_, hEq⟩ := except_ite_ok_error hFold
      cases (Prod.mk.inj hEq).2; simp only [Array.size_map, Array.size_ofFn]

private theorem evalNeConvQuantIntPixel_shift_oc
    {hin win cin kh kw pt pl : Nat} {wKind : UInt32} {hasZP biasInKernel : Bool}
    {scalePexp biasShift cOff oc oy ox : Nat} {relu : Bool}
    {readIn : Nat → Nat → Nat → UInt16}
    {code1 code2 : Nat → Nat → Nat → UInt8} {zp1 zp2 : Nat → UInt8}
    {sc1 sc2 bias1 bias2 : Nat → UInt16}
    (hBias : biasInKernel = true → bias1 oc = bias2 (cOff + oc))
    (hSc : sc1 oc = sc2 (cOff + oc))
    (hCode : ∀ ci < cin, ∀ ky < kh, ∀ kx < kw, code1 oc ci (ky * kw + kx) = code2 (cOff + oc) ci (ky * kw + kx))
    (hZp : zp1 oc = zp2 (cOff + oc)) :
    evalNeConvQuantIntPixel hin win cin kh kw pt pl wKind hasZP biasInKernel scalePexp biasShift relu
      readIn code1 zp1 sc1 bias1 oc oy ox =
    evalNeConvQuantIntPixel hin win cin kh kw pt pl wKind hasZP biasInKernel scalePexp biasShift relu
      readIn code2 zp2 sc2 bias2 (cOff + oc) oy ox :=
  evalNeConvQuantIntPixel_congr
    (code2 := fun o ci tp => code2 (cOff + o) ci tp) (zp2 := fun o => zp2 (cOff + o))
    (sc2 := fun o => sc2 (cOff + o)) (bias2 := fun o => bias2 (cOff + o))
    hBias hSc (fun _ _ _ _ => Iff.rfl)
    (fun ci hci ky hky kx hkx _ _ => by rw [hCode ci hci ky hky kx hkx, hZp])

private theorem evalNeConvQuantTensor_slice
    {inDims outDims : TensorDims} {kh kw pt pl cOff dc : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)}
    {forcedBShift? : Option Nat} {act : ConvActDesc}
    {t : Tensor UInt16 inDims} {fullOutT : Tensor UInt16 outDims}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hDcPos : 0 < dc) (hDcBound : cOff + dc ≤ outDims.c)
    (hQWValid : qWeights.Valid outDims.c inDims.c (kh * kw))
    (hBSz : ∀ b, bias? = some b → b.size = outDims.c)
    (hEvalQ : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bias? act t = some fullOutT)
    (hForced : match (generalizing := false) qWeights, bias? with
      | .int _ _ storedScales scalePexp _ fbs?, some b =>
        ∃ bShift folded,
          Vane.Quant.foldQuantBiasesExact storedScales scalePexp b fbs? = .ok (bShift, folded) ∧
          forcedBShift? = some bShift
      | _, _ => forcedBShift? = none) :
    evalNeConvQuantTensor inDims { outDims with c := dc } kh kw pt pl
      (sliceQuantConvWeights qWeights cOff dc inDims.c (kh * kw) forcedBShift?)
      (bias?.map fun b => b.extract cOff (cOff + dc)) act t =
    some (fun ch row col =>
      fullOutT ⟨cOff + ch.val, add_lt_of_lt_bound ch.isLt hDcBound⟩ ⟨row.val, row.isLt⟩ ⟨col.val, col.isLt⟩) := by
  let sliceOutDims : TensorDims := { outDims with c := dc }
  cases hQW : qWeights with
  | pal wWidth pal codes =>
    rw [hQW] at hEvalQ hQWValid
    rcases hQWValid with ⟨_, _, _, hCSz, _⟩
    unfold evalNeConvQuantTensor at hEvalQ ⊢
    simp only [sliceQuantConvWeights, Option.some.injEq] at hEvalQ ⊢
    funext ch row col; rw [← hEvalQ]; dsimp only
    apply congrArg act.eval
    refine evalNeConvPixel_shift_oc (cOff := cOff) ?_ fun ci hci tp htp _ => by
      rw [array_extract_3d_getD codes 0 hCSz hDcBound ch.isLt hci htp]
    cases hbi : bias? with
    | none => rfl
    | some b =>
      simpa [Option.map_some] using array_extract_add_getD b 0x0000 ((hBSz b hbi).symm ▸ hDcBound) ch.isLt
  | int wKind codes storedScales scalePexp zeroPoints? fbs? =>
    rw [hQW] at hEvalQ hQWValid hForced
    rcases hQWValid with ⟨_, hCSz, hScSz, _, _, hZpSz, _⟩
    let scSlice := if storedScales.size > 1 then storedScales.extract cOff (cOff + dc) else storedScales
    have hScAt : ∀ (ch : Fin sliceOutDims.c),
        (if scSlice.size == 1 then scSlice.getD 0 0x3c00 else scSlice.getD ch.val 0x3c00) =
        (if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD (cOff + ch.val) 0x3c00) := by
      intro ch
      rcases hScSz with h1 | hEq
      · have hEqS : scSlice = storedScales := by dsimp only [scSlice]; simp [h1]
        rw [hEqS, h1]; rfl
      · by_cases hgt : storedScales.size > 1
        · have hEx : scSlice = storedScales.extract cOff (cOff + dc) := by dsimp only [scSlice]; simp [hgt]
          have hBoundSc : cOff + dc ≤ storedScales.size := hEq.symm ▸ hDcBound
          have hExSz : scSlice.size = dc := hEx ▸ array_extract_add_size storedScales hBoundSc
          simp only [beq_false_of_ne (Nat.ne_of_gt hgt), Bool.false_eq_true, ↓reduceIte]
          by_cases hdc1 : dc = 1
          · have hch0 : ch.val = 0 := Nat.lt_one_iff.mp (hdc1 ▸ ch.isLt)
            rw [hExSz]; simp only [hdc1, beq_self_eq_true, ↓reduceIte, hEx, hch0, Nat.add_zero]
            exact array_extract_add_getD storedScales 0x3c00 (hdc1 ▸ hBoundSc) Nat.zero_lt_one
          · rw [beq_false_of_ne (hExSz.symm ▸ hdc1)]
            simp only [Bool.false_eq_true, ↓reduceIte, hEx]
            exact array_extract_add_getD storedScales 0x3c00 hBoundSc ch.isLt
        · have h1 : storedScales.size = 1 :=
            Nat.le_antisymm (Nat.le_of_not_lt hgt) (hEq.symm ▸ hOutPos.1)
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
        simpa [Option.map_some] using array_extract_add_getD zps 0 ((hZpSz zps hzp).symm ▸ hDcBound) ch.isLt
    have hHasZP : (zeroPoints?.map fun zps => zps.extract cOff (cOff + dc)).isSome = zeroPoints?.isSome := by
      cases zeroPoints? <;> rfl
    cases hbi : bias? with
    | none =>
      rw [hbi] at hEvalQ; unfold evalNeConvQuantTensor at hEvalQ ⊢
      simp only [sliceQuantConvWeights, Option.map_none, Option.some.injEq] at hEvalQ ⊢
      funext ch row col; rw [← hEvalQ, hHasZP]; dsimp only
      apply congrArg act.eval
      exact evalNeConvQuantIntPixel_shift_oc (cOff := cOff) (fun hc => by cases hc) (hScAt ch)
        (fun ci hci ky hky kx hkx => array_extract_3d_getD codes 0 hCSz hDcBound ch.isLt hci (mul_add_lt_mul hky hkx))
        (hZpAt ch)
    | some b =>
      rw [hbi] at hEvalQ hForced; rcases hForced with ⟨bShift, folded, hFold, hFbsEq⟩
      have hbLen : b.size = outDims.c := hBSz b hbi
      have hFoldSl := foldQuantBiasesExact_slice hFold hDcPos (hbLen.symm ▸ hDcBound)
      have hFoldedSz : folded.size = outDims.c := (foldQuantBiasesExact_size hFold).trans hbLen
      unfold evalNeConvQuantTensor at hEvalQ ⊢
      simp only [sliceQuantConvWeights, Option.map_some, hFold, hFbsEq] at hEvalQ ⊢
      rw [hFoldSl]; simp only [Option.some.injEq] at hEvalQ ⊢
      funext ch row col; rw [← hEvalQ, hHasZP]; dsimp only
      apply congrArg act.eval
      exact evalNeConvQuantIntPixel_shift_oc (cOff := cOff)
        (fun _ => array_extract_add_getD folded 0x0000 (hFoldedSz.symm ▸ hDcBound) ch.isLt) (hScAt ch)
        (fun ci hci ky hky kx hkx => array_extract_3d_getD codes 0 hCSz hDcBound ch.isLt hci (mul_add_lt_mul hky hkx))
        (hZpAt ch)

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
      SokCollectPost hwx info out0 totalTasks outDims fullOutT vEnv baseLoc forbidOutputSurf
        taskId nextTaskId tasks remTasks slices st := by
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
      obtain ⟨hNoOutF, hVal6⟩ := guardForbidOutputSurf_ok hVal5
      obtain ⟨hDisjAll, hStageAll, hRecVal⟩ := bind_disj_stage hVal6
      have hSliceEval := evalNeConvQuantTensor_slice hOutPos hDcPos hDcBound hQWValid hBSz hEvalQ hForced
      obtain ⟨hDstV, st1, hStepNeConv, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
        validateDagNeConvQuant_sound (outDims := { outDims with c := dc })
          ⟨hDcPos, hOutPos.2.1, hOutPos.2.2⟩ hActV hSliceEval hInv.1 (sok_recover_src hInv hSrcInBase) hConv
      exact sok_collect_step_glue hDcPos hDcBound (by rw [stepTask_of_nodup hNodupB, hCls]; exact hStepNeConv)
        hDstV hOuts1 hDstM1 hOutPres1 hFrame1 hNoOutF hDisjAll hStageAll hInv hAccM hPart hSliceLoc
        (fun hInv1 hAccM1 hPart1 hSliceLoc1 => ih hInv1 hAccM1 hPart1 hSliceLoc1 hRecVal)

private theorem checkSokZeroCopy_sound
    {st : ProgState} {outDims : TensorDims} {fullOutT : Tensor UInt16 outDims}
    {taskId : Nat} {slices : List (MemRegion × TensorDims × Nat)} {parentReg : MemRegion}
    (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hSlicesM : SokSlicesMatch st outDims fullOutT slices)
    (hPart : SokPartition 0 outDims.c slices)
    (hVal : checkSokZeroCopy outDims taskId slices = .ok parentReg) :
    RegionValid parentReg outDims ∧ RegionMatches st parentReg outDims fullOutT := by
  unfold checkSokZeroCopy at hVal
  cases slices with | nil => cases hVal | cons s0 rest =>
  rcases s0 with ⟨dst0, d0, c0⟩
  obtain ⟨hc0, hVal1⟩ := bind_guard_beq hVal; subst hc0
  obtain ⟨hLay0, hVal2⟩ := bind_guard_layout hVal1
  obtain ⟨_, _, hVal3⟩ := except_bind_ok_dag hVal2
  obtain ⟨hEq0, hVal4⟩ := bind_guard_ok hVal3
  obtain ⟨_, hFor, hPure⟩ := except_bind_ok_dag hVal4
  simp only [pure, Except.pure, Except.ok.injEq] at hPure; subst hPure
  have hAllRest := forIn_except_guard_list
    (fun x : MemRegion × TensorDims × Nat =>
      memRegionEquiv x.2.1 x.1 ⟨dst0.target, ⟨.chw, dst0.port.base + x.2.2 * surfPlane outDims, surfPlane outDims, surfRow outDims⟩⟩)
    (fun x => s!"DAG validator (task {taskId}): SOK zero-copy slice at c={x.2.2} region mismatch") rest hFor
  obtain ⟨_, _, _, _, hDst0V, ⟨buf, hRead0, _⟩⟩ := hSlicesM dst0 d0 0 (List.mem_cons_self ..)
  refine ⟨regionValid_canonChw hOutPos (regionValid_base_dvd_64 hDst0V hLay0), ⟨buf, hRead0, fun ch row col => ?_⟩⟩
  obtain ⟨r, sd, cJ, hm, hcLo, hcHi⟩ := sokPartition_mem_of_lt hPart (Nat.zero_le ch.val) ch.isLt
  obtain ⟨hsdh, hsdw, _, _, _, hSliceM⟩ := hSlicesM r sd cJ hm
  have hEqJ : memRegionEquiv sd r ⟨dst0.target, ⟨.chw, dst0.port.base + cJ * surfPlane outDims, surfPlane outDims, surfRow outDims⟩⟩ = true := by
    rcases List.mem_cons.mp hm with heq | hm'
    · cases heq; simpa using hEq0
    · exact hAllRest (r, sd, cJ) hm'
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hEqJ) hSliceM with ⟨buf', hRead', hElem'⟩
  have hBufEq := ok_eq_of_eq_ok hRead' hRead0; subst hBufEq
  have hChAdd : cJ + (ch.val - cJ) = ch.val := Nat.add_sub_cancel' hcLo
  rw [← hChAdd, memPort_chw_offset_cShift]
  have h1 := hElem' ⟨ch.val - cJ, Nat.sub_lt_left_of_lt_add hcLo hcHi⟩ ⟨row.val, hsdh.symm ▸ row.isLt⟩ ⟨col.val, hsdw.symm ▸ col.isLt⟩
  have hChEq : (⟨cJ + (ch.val - cJ), hChAdd.symm ▸ ch.isLt⟩ : Fin outDims.c) = ch := Fin.ext hChAdd
  simpa [hChEq] using h1

private theorem sokMatCopy_slices_frame
    {st st1 : ProgState} {outDims : TensorDims} {fullOutT : Tensor UInt16 outDims}
    {restSlices : List (MemRegion × TensorDims × Nat)} {dst : MemRegion} {d : TensorDims}
    {stages : List L2Range} {taskId : Nat} {baseLoc : LiveLocMap}
    (hSlicesM : ∀ r sd cJ, (r, sd, cJ) ∈ restSlices →
      ∃ (hH : sd.h = outDims.h) (hW : sd.w = outDims.w) (_hC : 0 < sd.c) (hBound : cJ + sd.c ≤ outDims.c),
        RegionValid r sd ∧
        RegionMatches st r sd (fun ch row col =>
          fullOutT ⟨cJ + ch.val, add_lt_of_lt_bound ch.isLt hBound⟩ ⟨row.val, hH ▸ row.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩))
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
    (hNotL2 : parentTgt ≠ .l2) (hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hFullNorm : TensorNormed outDims fullOutT) :
    ∀ {slices : List (MemRegion × TensorDims × Nat)} {taskId cOff nextTaskId : Nat}
      {tasks remTasks : List DecodedTask} {st : ProgState} {buf0 : Surface UInt16},
      LiveStateMatch out0 vEnv baseLoc st → SokSlicesMatch st outDims fullOutT slices →
      SokPartition cOff outDims.c slices → st.readBuf parentTgt = .ok buf0 →
      (∀ ch' (_hch' : ch' < cOff) (hcLt : ch' < outDims.c) (row : Fin outDims.h) (col : Fin outDims.w),
        buf0.getD ((MemPort.mk .chw parentBase (surfPlane outDims) (surfRow outDims)).offset ch' row.val col.val / 2) none =
          some (fullOutT ⟨ch', hcLt⟩ row col)) →
      validateSokMatCopiesRest info out0 baseLoc outDims parentTgt parentBase
        taskId slices tasks forbidOutputSurf = .ok (nextTaskId, remTasks) →
      ∃ tsConsumed stFinal bufF,
        tasks = tsConsumed ++ remTasks ∧ nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnv baseLoc stFinal ∧ stFinal.readBuf parentTgt = .ok bufF ∧
        (∀ (ch : Fin outDims.c) (row : Fin outDims.h) (col : Fin outDims.w),
          bufF.getD ((MemPort.mk .chw parentBase (surfPlane outDims) (surfRow outDims)).offset ch.val row.val col.val / 2) none =
            some (fullOutT ch row col)) ∧
        stFinal.inputs = st.inputs ∧ (forbidOutputSurf = true → stFinal.outputs = st.outputs) := by
  intro slices
  induction slices with
  | nil =>
    intro taskId cOff _ tasks remTasks st buf0 hInv _ hPart hRead0 hPrev hVal
    cases hVal; dsimp only [SokPartition] at hPart
    exact ⟨[], st, buf0, rfl, rfl, rfl, hInv, hRead0,
      fun ch row col => hPrev ch.val (hPart ▸ ch.isLt) ch.isLt row col, rfl, fun _ => rfl⟩
  | cons hd restSlices ih =>
    rcases hd with ⟨srcReg, d, c0⟩
    intro taskId cOff nextTaskId tasks remTasks st buf0 hInv hSlicesM hPart hRead0 hPrev hVal
    rcases hPart with ⟨hc0Eq, hdcPos, hdcBound, hPartRest⟩; subst hc0Eq
    cases tasks with | nil => cases hVal | cons task restTasks =>
    unfold validateSokMatCopiesRest at hVal
    obtain ⟨⟨dst, stages⟩, hViewCopy, hVal1⟩ := except_bind_ok_dag hVal; dsimp only at hVal1
    obtain ⟨hNoOutF, hVal2⟩ := guardForbidOutputSurf_ok hVal1
    obtain ⟨hDstEq, hVal3⟩ := bind_guard_ok hVal2
    obtain ⟨hDisjAll, hStageAll, hRestVal⟩ := bind_disj_stage hVal3
    obtain ⟨hdh, hdw, _, _, _, hSrcM⟩ := hSlicesM srcReg d c0 (List.mem_cons_self ..)
    obtain ⟨hDstV, st1, hStep1, hOuts1, hDstM1, hOutPres1, hFrame1⟩ :=
      validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
        ⟨hdcPos, hdh ▸ hOutPos.2.1, hdw ▸ hOutPos.2.2⟩ (fun _ _ _ => hFullNorm _ _ _) hInv.1 hSrcM hViewCopy
    rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDstEq) hDstM1 with ⟨buf1, hRead1, hElem1⟩
    have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => List.mem_append_right _ h) hDisjAll hStageAll hFrame1
    have hSlicesM1 := sokMatCopy_slices_frame (fun r sd cJ hm => hSlicesM r sd cJ (List.mem_cons_of_mem _ hm))
      hDisjAll hStageAll hFrame1
    have hPrev1 : ∀ ch' (_hch' : ch' < c0 + d.c) (hcLt : ch' < outDims.c) (row : Fin outDims.h) (col : Fin outDims.w),
        buf1.getD ((MemPort.mk .chw parentBase (surfPlane outDims) (surfRow outDims)).offset ch' row.val col.val / 2) none =
          some (fullOutT ⟨ch', hcLt⟩ row col) := fun ch' hch' hcLt row col => by
      by_cases hlt : ch' < c0
      · exact chw_earlier_chan_preserved hNotL2 hOutPos hDstV hDstEq hRead0 hRead1 hFrame1 hlt (hPrev ch' hlt hcLt) row col
      · have hge := Nat.le_of_not_lt hlt; have hChAdd : c0 + (ch' - c0) = ch' := Nat.add_sub_cancel' hge
        rw [memPort_chw_offset_cSub (cOff := c0) (hge := hge)]
        have h1 := hElem1 ⟨ch' - c0, Nat.sub_lt_left_of_lt_add hge hch'⟩ ⟨row.val, hdh.symm ▸ row.isLt⟩ ⟨col.val, hdw.symm ▸ col.isLt⟩
        have hChEq : (⟨c0 + (ch' - c0), hChAdd.symm ▸ hcLt⟩ : Fin outDims.c) = ⟨ch', hcLt⟩ := Fin.ext hChAdd
        simpa [hChEq] using h1
    obtain ⟨tsConsumedRest, stFinal, bufF, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hElemF, hInF, hOutF⟩ :=
      ih hInv1 hSlicesM1 hPartRest hRead1 hPrev1 hRestVal
    exact ⟨task :: tsConsumedRest, stFinal, bufF, by rw [hTasksRest]; rfl, by rw [hNextId, add_len_cons],
      by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
      hInvF, hReadF, hElemF, hInF.trans hOutPres1.1, fun hF => (hOutF hF).trans (hOutPres1.2.1 (hNoOutF hF))⟩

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
  cases slices with | nil => cases hVal | cons s0 restSlices =>
  rcases s0 with ⟨srcReg0, d0, c0⟩
  cases tasks with | nil => cases hVal | cons task0 restTasks =>
  obtain ⟨hc0, hVal1⟩ := bind_guard_beq hVal; subst hc0
  obtain ⟨⟨dst0, stages0⟩, hView0, hVal2⟩ := except_bind_ok_dag hVal1; dsimp only at hVal2
  obtain ⟨hNoOutF, hVal3⟩ := guardForbidOutputSurf_ok hVal2
  obtain ⟨hLay0, hVal4⟩ := bind_guard_layout hVal3
  obtain ⟨hNotL2, hVal5⟩ := bind_guard_not_l2 hVal4
  obtain ⟨hDst0Eq, hVal6⟩ := bind_guard_ok hVal5
  obtain ⟨hDisj0, hStage0, hVal8⟩ := bind_disj_stage hVal6
  obtain ⟨⟨nextTaskId', remTasks'⟩, hRestMat, hPure⟩ := except_bind_ok_dag hVal8
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure; rcases hPure with ⟨hParentEq, rfl, rfl⟩
  rcases hPart with ⟨_, hd0Pos, _, hPartRest⟩
  obtain ⟨hd0h, hd0w, _, _, _, hSrcM0⟩ := hSlicesM srcReg0 d0 0 (List.mem_cons_self ..)
  obtain ⟨hDst0V, st1, hStep0, hOuts1, hDstM0, hOutPres0, hFrame0⟩ :=
    validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
      ⟨hd0Pos, hd0h ▸ hOutPos.2.1, hd0w ▸ hOutPos.2.2⟩ (fun _ _ _ => hFullNorm _ _ _) hInv.1 hSrcM0 hView0
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDst0Eq) hDstM0 with ⟨buf1, hRead1, hElem0⟩
  have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => List.mem_append_right _ h) hDisj0 hStage0 hFrame0
  have hSlicesM1 := sokMatCopy_slices_frame (fun r sd cJ hm => hSlicesM r sd cJ (List.mem_cons_of_mem _ hm)) hDisj0 hStage0 hFrame0
  obtain ⟨tsConsumedRest, stFinal, bufF, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hElemF, hInF, hOutF⟩ :=
    validateSokMatCopiesRest_sound hNotL2 hOutPos hFullNorm hInv1 hSlicesM1 hPartRest hRead1
      (fun ch' hch' _ row col => by simpa using hElem0 ⟨ch', Nat.zero_add d0.c ▸ hch'⟩ ⟨row.val, hd0h.symm ▸ row.isLt⟩ ⟨col.val, hd0w.symm ▸ col.isLt⟩)
      hRestMat
  exact ⟨hParentEq ▸ regionValid_canonChw hOutPos (regionValid_base_dvd_64 hDst0V hLay0),
    task0 :: tsConsumedRest, stFinal, by rw [hTasksRest]; rfl, by rw [hNextId, add_len_cons],
    by simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]; exact hRunRest,
    hInvF, hParentEq ▸ ⟨bufF, hReadF, hElemF⟩, hInF.trans hOutPres0.1, fun hF => (hOutF hF).trans (hOutPres0.2.1 (hNoOutF hF))⟩

private abbrev DagContPost {α : Type} (hwx : ByteArray) (info : HwxInfo)
    (out0 : ValidatedSurface) (totalTasks : Nat)
    (finish : Nat → List DecodedTask → LiveLocMap → Except String α)
    (forbidOutputSurf : Bool) (taskId : Nat) (vEnv : DagEnv)
    (nodes : List DagAneNode) (tasks : List DecodedTask) (st : ProgState) (res : α) : Prop :=
  ∃ vEnvFinal stFinal tsConsumed remTasks nextTaskId locFinal,
    tasks = tsConsumed ++ remTasks ∧
    nextTaskId = taskId + tsConsumed.length ∧
    evalDagNodes vEnv nodes = some vEnvFinal ∧
    Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
    LiveStateMatch out0 vEnvFinal locFinal stFinal ∧
    finish nextTaskId remTasks locFinal = .ok res ∧
    stFinal.inputs = st.inputs ∧
    (forbidOutputSurf = true → stFinal.outputs = st.outputs)

private theorem dagNodesValid_append_elim :
    ∀ {l1 l2 : List DagAneNode} {se0 se2 : List (ValueId × TensorDims)},
      DagNodesValid se0 (l1 ++ l2) se2 → ∃ se1, DagNodesValid se0 l1 se1 ∧ DagNodesValid se1 l2 se2
  | [], _, se0, _, h => ⟨se0, rfl, h⟩
  | _ :: _, _, _, _, ⟨hx, hr⟩ =>
    let ⟨se1, h1, h2⟩ := dagNodesValid_append_elim hr
    ⟨se1, ⟨hx, h1⟩, h2⟩

private theorem dagNodesValid_shape_mono :
    ∀ {l : List DagAneNode} {se0 se1 : List (ValueId × TensorDims)} {v : ValueId},
      DagNodesValid se0 l se1 → (lookupShape se0 v).isSome = true → (lookupShape se1 v).isSome = true
  | [], _, _, _, rfl, hs => hs
  | x :: _, _, _, v, ⟨_, hr⟩, hs =>
    dagNodesValid_shape_mono hr (by unfold lookupShape; by_cases hv : x.outId == v <;> simp [hv, hs])

private theorem evalDagNodes_append :
    ∀ {l1 l2 : List DagAneNode} {ve0 ve1 : DagEnv},
      evalDagNodes ve0 l1 = some ve1 → evalDagNodes ve0 (l1 ++ l2) = evalDagNodes ve1 l2
  | [], _, _, _, h => by cases h; rfl
  | x :: xs, l2, ve0, _, h => by
    unfold evalDagNodes at h
    cases hx : evalDagNode ve0 x with
    | none => simp [hx] at h
    | some ve' =>
      simp only [hx] at h; rw [List.cons_append]
      change (match evalDagNode ve0 x with | none => none | some env' => evalDagNodes env' (xs ++ l2)) = _
      rw [hx]; exact evalDagNodes_append h

section DagCont

variable {α : Type} {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface}
  {totalTasks : Nat} {lastUse : ValueId → Nat}
  {finish : Nat → List DecodedTask → LiveLocMap → Except String α}
  {forbidOutputSurf : Bool}

private abbrev DagRecTail (sEnv' : List (ValueId × TensorDims)) (nodeIdx' : Nat)
    (nds : List DagAneNode) (res : α) : Prop :=
  ∀ {tid vEnv' ts loc' st'},
    (∀ k, (lookupDagVal vEnv' k).isSome = (lookupShape sEnv' k).isSome) →
    LiveStateMatch out0 vEnv' loc' st' →
    validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
      nodeIdx' tid nds ts loc' forbidOutputSurf = .ok res →
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf tid vEnv' nds ts st' res

private abbrev sokFinishM (nodeIdx taskId afterConvId : Nat) (outId : ValueId) (outDims : TensorDims)
    (nds : List DagAneNode) (afterConvTasks : List DecodedTask) (loc : LiveLocMap)
    (slices : List (MemRegion × TensorDims × Nat)) : Except String α :=
  let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > nodeIdx
  match (do
      let parentReg ← checkSokZeroCopy outDims taskId slices
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
        (nodeIdx + 1) afterConvId nds afterConvTasks ((outId, parentReg, outDims, true) :: pruned) forbidOutputSurf) with
    | .ok r => .ok r
    | .error _ => do
      let (parentReg, afterJoinId, afterJoinTasks) ←
        validateSokMatCopies info out0 pruned outDims slices afterConvId afterConvTasks forbidOutputSurf
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
        (nodeIdx + 1) afterJoinId nds afterJoinTasks ((outId, parentReg, outDims, true) :: pruned) forbidOutputSurf

private theorem dagCont_prepend_step {taskId midTaskId : Nat} {vEnv vEnv' : DagEnv}
    {nd : DagAneNode} {nds : List DagAneNode} {tasks ts1 tsRest : List DecodedTask}
    {st st1 : ProgState} {res : α}
    (hTasks : tasks = ts1 ++ tsRest) (hMidId : midTaskId = taskId + ts1.length)
    (hEv1 : evalDagNode vEnv nd = some vEnv')
    (hRun1 : Machine.runTasksFrom hwx info totalTasks taskId ts1 st = .ok st1)
    (hIn1 : st1.inputs = st.inputs) (hOut1 : forbidOutputSurf = true → st1.outputs = st.outputs)
    (hRest : DagContPost hwx info out0 totalTasks finish forbidOutputSurf midTaskId vEnv' nds tsRest st1 res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (nd :: nds) tasks st res := by
  obtain ⟨vEnvF, stF, tsAfter, remTasks, nextIdF, locF, hTA, hNId, hEvR, hRunR, hInvF, hFin, hInF, hOutF⟩ := hRest
  refine ⟨vEnvF, stF, ts1 ++ tsAfter, remTasks, nextIdF, locF,
    by rw [hTasks, hTA, List.append_assoc], by rw [hNId, hMidId, add_len_append],
    by simp [evalDagNodes, hEv1, hEvR], ?_, hInvF, hFin,
    hInF.trans hIn1, fun hF => (hOutF hF).trans (hOut1 hF)⟩
  rw [runTasksFrom_append_dag, hRun1]; simp only [bind, Except.bind, ← hMidId]; exact hRunR

private theorem dagCont_single_step {nodeIdx taskId : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {nds : List DagAneNode} {t0 : DecodedTask} {ts0 : List DecodedTask}
    {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : nd.Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail (hwx := hwx) (info := info) (out0 := out0) (totalTasks := totalTasks)
      (lastUse := lastUse) (finish := finish) (forbidOutputSurf := forbidOutputSurf)
      ((nd.outId, nd.outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hDo : (do
      let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId nd t0 loc forbidOutputSurf
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
        (nodeIdx + 1) (taskId + 1) nds ts0 loc' forbidOutputSurf) = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (nd :: nds) (t0 :: ts0) st res := by
  obtain ⟨loc', hStepVal, hRestVal⟩ := except_bind_ok_dag hDo
  obtain ⟨vEnv', st', hEv1, hRun1, hDom', hInv', hIn1, hOut1⟩ := validateDagStep_sound hndV hDom hInv hStepVal
  exact dagCont_prepend_step (ts1 := [t0]) rfl rfl hEv1
    (by simp [Machine.runTasksFrom, hRun1, bind, Except.bind]) hIn1 hOut1 (hRec hDom' hInv' hRestVal)

private theorem dagCont_sok_finish {nodeIdx taskId afterConvId : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {nd : DagAneNode} {nds : List DagAneNode}
    {tasks tsConv afterConvTasks : List DecodedTask}
    {loc : LiveLocMap} {st stConv : ProgState} {res : α}
    {fullOutT : Tensor UInt16 nd.outDims} {slices : List (MemRegion × TensorDims × Nat)}
    (hOutPos : 0 < nd.outDims.c ∧ 0 < nd.outDims.h ∧ 0 < nd.outDims.w)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hFreshV : lookupDagVal vEnv nd.outId = none)
    (hEval1 : evalDagNode vEnv nd = some ((nd.outId, ⟨nd.outDims, fullOutT⟩) :: vEnv))
    (hFullNorm : TensorNormed nd.outDims fullOutT)
    (hTasksConv : tasks = tsConv ++ afterConvTasks) (hAfterConvId : afterConvId = taskId + tsConv.length)
    (hRunConv : Machine.runTasksFrom hwx info totalTasks taskId tsConv st = .ok stConv)
    (hInvConv : LiveStateMatch out0 vEnv loc stConv)
    (hSlicesM : SokSlicesMatch stConv nd.outDims fullOutT slices)
    (hPart : SokPartition 0 nd.outDims.c slices)
    (hInConv : stConv.inputs = st.inputs)
    (hOutConv : forbidOutputSurf = true → stConv.outputs = st.outputs)
    (hRec : DagRecTail (hwx := hwx) (info := info) (out0 := out0) (totalTasks := totalTasks)
      (lastUse := lastUse) (finish := finish) (forbidOutputSurf := forbidOutputSurf)
      ((nd.outId, nd.outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hMatch : sokFinishM (hwx := hwx) (info := info) (out0 := out0) (totalTasks := totalTasks)
      (lastUse := lastUse) (finish := finish) (forbidOutputSurf := forbidOutputSurf)
      nodeIdx taskId afterConvId nd.outId nd.outDims nds afterConvTasks loc slices = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv (nd :: nds) tasks st res := by
  dsimp only [sokFinishM] at hMatch
  have hInvPruned := liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInvConv
  split at hMatch
  · rename_i r1A h1A; cases hMatch
    obtain ⟨parentReg, hZc, hRestVal⟩ := except_bind_ok_dag h1A
    obtain ⟨hParentV, hParentM⟩ := checkSokZeroCopy_sound hOutPos hSlicesM hPart hZc
    have hInvNext := liveStateMatch_cons_fresh (isNormed := true) hInvPruned hFreshV hParentV hParentM (fun _ => hFullNorm)
    exact dagCont_prepend_step hTasksConv hAfterConvId hEval1 hRunConv hInConv hOutConv
      (hRec (domExt_cons hDom _ _ fullOutT) hInvNext hRestVal)
  · obtain ⟨⟨parentReg, afterJoinId, afterJoinTasks⟩, hMatSok, hRestVal⟩ := except_bind_ok_dag hMatch
    dsimp only at hRestVal
    obtain ⟨hParentV, tsJoin, stJoin, hTasksJoin, hAfterJoinId, hRunJoin, hInvJoin, hParentM, hInJoin, hOutJoin⟩ :=
      validateSokMatCopies_sound hOutPos hFullNorm hInvPruned hSlicesM hPart hMatSok
    have hInvNext := liveStateMatch_cons_fresh (isNormed := true) hInvJoin hFreshV hParentV hParentM (fun _ => hFullNorm)
    have hRunBoth : Machine.runTasksFrom hwx info totalTasks taskId (tsConv ++ tsJoin) st = .ok stJoin := by
      rw [runTasksFrom_append_dag, hRunConv]; simp only [bind, Except.bind, ← hAfterConvId]; exact hRunJoin
    exact dagCont_prepend_step (by rw [hTasksConv, hTasksJoin, List.append_assoc])
      (by rw [hAfterJoinId, hAfterConvId, add_len_append]) hEval1 hRunBoth
      (hInJoin.trans hInConv) (fun hF => (hOutJoin hF).trans (hOutConv hF))
      (hRec (domExt_cons hDom _ _ fullOutT) hInvNext hRestVal)

private theorem dagCont_cSlice {nodeIdx taskId : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims} {cStart : Nat}
    {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.cSlice inId outId inDims outDims cStart).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail (hwx := hwx) (info := info) (out0 := out0) (totalTasks := totalTasks)
      (lastUse := lastUse) (finish := finish) (forbidOutputSurf := forbidOutputSurf)
      ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal : validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
      nodeIdx taskId (.cSlice inId outId inDims outDims cStart :: nds) tasks loc forbidOutputSurf = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv
      (.cSlice inId outId inDims outDims cStart :: nds) tasks st res := by
  rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, hH, hW, hCB⟩
  have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
  have mkEval : ∀ (t : Tensor UInt16 inDims), lookupDagVal vEnv inId = some ⟨inDims, t⟩ →
      evalDagNode vEnv (.cSlice inId outId inDims outDims cStart) =
        some ((outId, ⟨outDims, fun ch r col =>
          t ⟨cStart + ch.val, add_lt_of_lt_bound ch.isLt hCB⟩ ⟨r.val, hH ▸ r.isLt⟩ ⟨col.val, hW ▸ col.isLt⟩⟩) :: vEnv) := by
    intro t ht; dsimp only [evalDagNode]; rw [ht]; dsimp only
    rw [dite_eq_left_of_eq_true (eq_true ⟨rfl, hH, hW, hCB⟩)]
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal
  split at hVal
  · rename_i rMat hMat; cases hVal
    obtain ⟨⟨subReg, srcNorm⟩, hSubVal, hMat1⟩ := except_bind_ok_dag hMat; dsimp only at hMat1
    obtain ⟨hNormOk, hMat2⟩ := bind_guard_ok hMat1
    cases tasks with | nil => cases hMat2 | cons task restTasks =>
    obtain ⟨⟨dst, stages⟩, hViewCopy, hMat3⟩ := except_bind_ok_dag hMat2; dsimp only at hMat3
    obtain ⟨hNoOutF, hMat4⟩ := guardForbidOutputSurf_ok hMat3
    obtain ⟨hDisjAll, hStageAll, hRestVal⟩ := bind_disj_stage hMat4
    obtain ⟨_, t, htLookup, hSubM, hSubN⟩ := validateDagCSliceSubview_sound ⟨hc0, hh0, hw0⟩ hH hW hCB hInv hSubVal
    obtain ⟨hDstV, st', hStep1, hOuts', hDstM, hOutPres1, hFrame⟩ :=
      validateDagViewCopy_sound (hwx := hwx) (totalTasks := totalTasks)
        ⟨hc0, hh0, hw0⟩ (hSubN hNormOk) hInv.1 hSubM hViewCopy
    have hInv' := liveStateMatch_after_step (lastUse := lastUse) (nodeIdx := nodeIdx) (isNormed := true)
      hInv hFreshV hOuts' hDstV hDstM (fun _ => hSubN hNormOk) hFrame hDisjAll hStageAll
    exact dagCont_prepend_step (ts1 := [task]) rfl rfl (mkEval t htLookup)
      (by simp [Machine.runTasksFrom, hStep1, bind, Except.bind]) hOutPres1.1
      (fun hF => hOutPres1.2.1 (hNoOutF hF)) (hRec (domExt_cons hDom outId outDims _) hInv' hRestVal)
  · obtain ⟨⟨subReg, srcNorm⟩, hSubVal, hRestVal⟩ := except_bind_ok_dag hVal; dsimp only at hRestVal
    obtain ⟨hSubV, t, htLookup, hSubM, hSubN⟩ := validateDagCSliceSubview_sound ⟨hc0, hh0, hw0⟩ hH hW hCB hInv hSubVal
    have hInv' := liveStateMatch_cons_fresh (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInv) hFreshV hSubV hSubM hSubN
    exact dagCont_prepend_step (ts1 := []) rfl rfl (mkEval t htLookup) rfl rfl (fun _ => rfl)
      (hRec (domExt_cons hDom outId outDims _) hInv' hRestVal)

private theorem dagCont_cConcat {nodeIdx taskId : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inIds : List ValueId} {outId : ValueId} {inDims : List TensorDims} {outDims : TensorDims}
    {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.cConcat inIds outId inDims outDims).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail (hwx := hwx) (info := info) (out0 := out0) (totalTasks := totalTasks)
      (lastUse := lastUse) (finish := finish) (forbidOutputSurf := forbidOutputSurf)
      ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal : validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
      nodeIdx taskId (.cConcat inIds outId inDims outDims :: nds) tasks loc forbidOutputSurf = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv
      (.cConcat inIds outId inDims outDims :: nds) tasks st res := by
  rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, hLenEq, hAllZip, hSumC⟩
  have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
  have hAllD : ∀ d ∈ inDims, 0 < d.c ∧ d.h = outDims.h ∧ d.w = outDims.w := fun d hd => by
    obtain ⟨x, hm⟩ := mem_zip_right_of_len_eq hLenEq hd; exact (hAllZip _ hm).2
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal
  split at hVal
  · rename_i rZc hZc; cases hVal
    obtain ⟨⟨parentReg, allNorm⟩, hZcVal, hRestVal⟩ := except_bind_ok_dag hZc; dsimp only at hRestVal
    unfold validateDagZeroCopyCConcat at hZcVal
    cases hInIds : inIds with | nil => simp [hInIds] at hZcVal | cons v0 vs =>
    cases hInDims : inDims with | nil => simp [hInIds, hInDims] at hZcVal | cons d0 ds =>
    simp only [hInIds, hInDims] at hZcVal
    obtain ⟨⟨reg0, d_, norm0⟩, hLoc0, hZ1⟩ := bind_requireSome_ok hZcVal; dsimp only at hZ1; obtain ⟨hDEq_, hZc2⟩ := bind_guard_decide hZ1; subst d_; clear hZ1
    obtain ⟨hLay0, hZc3⟩ := bind_guard_layout hZc2
    obtain ⟨_, _, hZc4⟩ := except_bind_ok_dag hZc3
    obtain ⟨allNorm', hSlices, hPure⟩ := except_bind_ok_dag hZc4
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure; rcases hPure with ⟨hParentEq, rfl⟩
    have ⟨hReg0V, _, _, ⟨buf, hRead0, _⟩, _⟩ := hInv.2 v0 reg0 d0 norm0 (lookupLoc_mem hLoc0)
    have hParentV : RegionValid parentReg outDims := hParentEq ▸ regionValid_canonChw ⟨hc0, hh0, hw0⟩ (regionValid_base_dvd_64 hReg0V hLay0)
    obtain ⟨ts, hTsLookup, hElems⟩ := checkZeroCopyCConcatSlices_sound hInv hRead0
      (by simpa [hInIds, hInDims] using hLenEq) (by simpa [hInDims] using hAllD) hSlices
    let outT : Tensor UInt16 outDims := fun ch r col => evalConcatPixel outDims.h outDims.w ts ch.val r col
    have hSumC' : cConcatSumC (d0 :: ds) = outDims.c := by simpa [hInDims] using hSumC
    have hParentM : RegionMatches st parentReg outDims outT :=
      hParentEq ▸ ⟨buf, hRead0, fun ch r col => by simpa [Nat.zero_add] using (hElems ch.val (hSumC'.symm ▸ ch.isLt) r col).1⟩
    have hInv' := liveStateMatch_cons_fresh (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInv)
      hFreshV hParentV hParentM (fun hAN ch r col => (hElems ch.val (hSumC'.symm ▸ ch.isLt) r col).2 hAN)
    exact dagCont_prepend_step (ts1 := []) rfl rfl (by simp only [evalDagNode, hTsLookup]; rfl) rfl rfl (fun _ => rfl)
      (hRec (domExt_cons hDom outId outDims outT) hInv' hRestVal)
  · obtain ⟨⟨parentReg, nextTaskId0, restTasks0⟩, hMatVal, hValAfterMat⟩ := except_bind_ok_dag hVal; dsimp only at hValAfterMat
    obtain ⟨hNoOutParent, hRestVal⟩ := guardForbidOutputSurf_ok hValAfterMat
    unfold validateDagMatCConcat at hMatVal
    cases hInIds : inIds with | nil => simp [hInIds] at hMatVal | cons v0 vs =>
    cases hInDims : inDims with | nil => simp [hInIds, hInDims] at hMatVal | cons d0 ds =>
    cases tasks with | nil => simp [hInIds, hInDims] at hMatVal | cons task0 tasks0 =>
    simp only [hInIds, hInDims] at hMatVal
    obtain ⟨⟨srcReg0, d_, srcNorm0⟩, hLoc0, hM1⟩ := bind_requireSome_ok hMatVal; dsimp only at hM1; obtain ⟨hDEq_, hM2⟩ := bind_guard_decide hM1; subst d_; clear hM1
    obtain ⟨hNorm0Ok, hM3⟩ := bind_guard_ok hM2
    obtain ⟨⟨dst0, stages0⟩, hView0, hM4⟩ := except_bind_ok_dag hM3; dsimp only at hM4
    obtain ⟨hLay0, hM5⟩ := bind_guard_layout hM4
    obtain ⟨hNotL2, hM6⟩ := bind_guard_not_l2 hM5
    obtain ⟨hDst0Eq, hM7⟩ := bind_guard_ok hM6
    obtain ⟨hDisj0, hStage0, hM9⟩ := bind_disj_stage hM7
    obtain ⟨⟨nextTaskId', restTasks'⟩, hRestMat, hPure⟩ := except_bind_ok_dag hM9
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure; rcases hPure with ⟨hParentEq, rfl, rfl⟩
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
      if h : ch' < d0.c then t0 ⟨ch', h⟩ ⟨r.val, hhD0.symm ▸ r.isLt⟩ ⟨col.val, hwD0.symm ▸ col.isLt⟩ else 0x0000
    obtain ⟨tsRest, tsConsumedRest, stMid, bufMid, hTsRest, hTasksRest, hNextIdMid, hRunMid,
        hInvMid, hReadMid, hPrevMid, hRestMid, hNormRest, hInMid, hOutMid⟩ :=
      validateDagMatCConcatRest_sound (hwx := hwx) (totalTasks := totalTasks) (prevVal := prev0)
        hNotL2 ⟨hc0, hh0, hw0⟩ (by simpa [hInIds, hInDims] using hLenEq)
        (fun x hx => hAllD' x (List.mem_cons_of_mem _ hx)) hInv1 hRead1
        (fun ch' hch' r col => by simp only [prev0, hch', ↓reduceDIte]; exact hElem0 ⟨ch', hch'⟩ ⟨r.val, hhD0.symm ▸ r.isLt⟩ ⟨col.val, hwD0.symm ▸ col.isLt⟩)
        hRestMat
    let tsAll := ⟨d0, t0⟩ :: tsRest
    have hTsAll : lookupDagConcatInputs vEnv outDims.h outDims.w (v0 :: vs) (d0 :: ds) = some tsAll := by
      unfold lookupDagConcatInputs; rw [ht0Lookup, hTsRest]; simp [hhD0, hwD0, tsAll]
    let outT : Tensor UInt16 outDims := fun ch r col => evalConcatPixel outDims.h outDims.w tsAll ch.val r col
    have hSumC' : d0.c + cConcatSumC ds = outDims.c := by simpa [hInDims, cConcatSumC] using hSumC
    have hParentM : RegionMatches stMid parentReg outDims outT := hParentEq ▸ ⟨bufMid, hReadMid, fun ch r col => by
      by_cases hlt : ch.val < d0.c
      · dsimp only [outT, tsAll]; rw [evalConcatPixel_cons_lt hlt hhD0 hwD0]; simpa [prev0, hlt] using hPrevMid ch.val hlt r col
      · have hge := Nat.le_of_not_lt hlt; dsimp only [outT, tsAll]; rw [evalConcatPixel_cons_ge hlt]
        simpa [Nat.add_sub_cancel' hge] using hRestMid (ch.val - d0.c) (Nat.sub_lt_left_of_lt_add hge (hSumC'.symm ▸ ch.isLt)) r col⟩
    have hOutNorm : TensorNormed outDims outT := fun ch r col => by
      dsimp only [outT, tsAll]; by_cases hlt : ch.val < d0.c
      · rw [evalConcatPixel_cons_lt hlt hhD0 hwD0]; exact hSrcN0 hNorm0Ok _ _ _
      · rw [evalConcatPixel_cons_ge hlt]; exact hNormRest (ch.val - d0.c) r col
    have hInvMid' := liveStateMatch_cons_fresh (isNormed := true) (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInvMid)
      hFreshV (hParentEq ▸ regionValid_canonChw ⟨hc0, hh0, hw0⟩ (regionValid_base_dvd_64 hDst0V hLay0)) hParentM (fun _ => hOutNorm)
    exact dagCont_prepend_step (ts1 := task0 :: tsConsumedRest) (by rw [hTasksRest]; rfl) (by rw [hNextIdMid, add_len_cons])
      (by simp only [evalDagNode, hTsAll]; rfl) (by simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]; exact hRunMid)
      (hInMid.trans hOutPres0.1) (fun hF => (hOutMid (hNoOutDst0 hF)).trans (hOutPres0.2.1 (hNoOutDst0 hF)))
      (hRec (domExt_cons hDom outId outDims outT) hInvMid' hRestVal)

private theorem dagCont_hwConcat {nodeIdx taskId : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inIds : List ValueId} {outId : ValueId} {inDims : List TensorDims} {outDims : TensorDims} {axis : Nat}
    {nds : List DagAneNode} {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.hwConcat inIds outId inDims outDims axis).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail (hwx := hwx) (info := info) (out0 := out0) (totalTasks := totalTasks)
      (lastUse := lastUse) (finish := finish) (forbidOutputSurf := forbidOutputSurf)
      ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal : validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
      nodeIdx taskId (.hwConcat inIds outId inDims outDims axis :: nds) tasks loc forbidOutputSurf = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv
      (.hwConcat inIds outId inDims outDims axis :: nds) tasks st res := by
  rcases hndV with ⟨hc0, hh0, hw0, hFreshS, hAxis, _, hLenEq, hAllZip, hSumAx, hWAlign⟩
  have hFreshV := lookupDagVal_none_of_shape_none hDom hFreshS
  have hAllD' : ∀ d ∈ inDims, 0 < d.c ∧ 0 < d.h ∧ 0 < d.w ∧ d.c = outDims.c ∧
      (axis = 2 → d.w = outDims.w) ∧ (axis = 3 → d.h = outDims.h) := fun d hd => by
    obtain ⟨x, hm⟩ := mem_zip_right_of_len_eq hLenEq hd; exact (hAllZip _ hm).2
  unfold validateDagStepsWithCont at hVal; dsimp only at hVal
  obtain ⟨⟨parentReg, nextTaskIdMid, remAfterMat⟩, hMat, hTail0⟩ := except_bind_ok_dag hVal; dsimp only at hTail0
  obtain ⟨hNoOutP, hRestVal⟩ := guardForbidOutputSurf_ok hTail0
  unfold validateDagMatHwConcat at hMat
  cases hInIds : inIds with | nil => simp [hInIds] at hMat | cons v0 vs =>
  cases hInDims : inDims with | nil => simp [hInIds, hInDims] at hMat | cons d0 ds =>
  cases tasks with | nil => simp [hInIds, hInDims] at hMat | cons task0 tasks0 =>
  simp only [hInIds, hInDims] at hMat
  obtain ⟨⟨srcReg0, d_, srcNorm0⟩, hLoc0, hM1⟩ := bind_requireSome_ok hMat; dsimp only at hM1; obtain ⟨hDEq_, hM2⟩ := bind_guard_decide hM1; subst d_; clear hM1
  obtain ⟨hNorm0Ok, hM3⟩ := bind_guard_ok hM2
  obtain ⟨hNodup0, hM4⟩ := bind_guard_ok hM3
  obtain ⟨hCls0, hM5⟩ := bind_guard_kind hM4
  obtain ⟨⟨dst0, stages0⟩, hView0, hM6⟩ := except_bind_ok_dag hM5; dsimp only at hM6
  obtain ⟨hLay0, hM7⟩ := bind_guard_layout hM6
  obtain ⟨hNotL2, hM8⟩ := bind_guard_not_l2 hM7
  obtain ⟨hDst0Eq, hM9⟩ := bind_guard_ok hM8
  obtain ⟨_, _, hM10⟩ := except_bind_ok_dag hM9
  obtain ⟨hDisj0, hStage0, hM12⟩ := bind_disj_stage hM10
  obtain ⟨⟨nextId', rem'⟩, hRestMat, hPure⟩ := except_bind_ok_dag hM12
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure; rcases hPure with ⟨hParentEq, rfl, rfl⟩
  have hNoOutDst0 : forbidOutputSurf = true → ∀ a sp, dst0.target ≠ .outputSurf a sp :=
    fun hF a sp hEq => hNoOutP hF a sp (by rw [← hParentEq]; exact hEq)
  have ⟨hcD0, hhD0, hwD0, hDC0, hDW02, hDH03⟩ := hAllD' d0 (by simp [hInDims])
  have ⟨_, t0, ht0Lookup, hSrcM0, hSrcN0⟩ := hInv.2 v0 srcReg0 d0 srcNorm0 (lookupLoc_mem hLoc0)
  obtain ⟨hDst0V, _, st1, hStep0Ne, hOuts1, hDstM0, hOutPres0, _, hFrame0⟩ :=
    validateDagNeViewCopy_sound_exact ⟨hcD0, hhD0, hwD0⟩ hInv.1 hSrcM0 hView0
  rw [show (fun ch r col => neNorm (t0 ch r col)) = t0 from
    funext fun ch => funext fun r => funext fun col => hSrcN0 hNorm0Ok ch r col] at hDstM0
  have hStep0 : Machine.stepTask hwx info totalTasks taskId task0 st = .ok st1 := by rw [stepTask_of_nodup hNodup0, hCls0]; exact hStep0Ne
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hDst0Eq) hDstM0 with ⟨buf1, hRead1, hElem0⟩
  have hInv1 := liveStateMatch_frame hInv hOuts1 (fun _ h => h) hDisj0 hStage0 hFrame0
  have hBase64 : dst0.port.base % 64 = 0 := regionValid_base_dvd_64 hDst0V hLay0
  let step0 := if axis == 2 then d0.h else d0.w
  let prev0 : Fin outDims.c → Fin outDims.h → Fin outDims.w → UInt16 := fun ch r col =>
    if h2 : axis = 2 then
      if hlt : r.val < d0.h then t0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, hlt⟩ ⟨col.val, (hDW02 h2).symm ▸ col.isLt⟩ else 0x0000
    else
      if hlt : col.val < d0.w then t0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, (hDH03 (hAxis.resolve_left h2)).symm ▸ r.isLt⟩ ⟨col.val, hlt⟩ else 0x0000
  have hPrev0 : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      (if axis = 2 then r.val else col.val) < step0 →
      buf1.getD ((MemPort.mk .chw dst0.port.base (surfPlane outDims) (surfRow outDims)).offset ch.val r.val col.val / 2) none =
        some (prev0 ch r col) := fun ch r col hlt => by
    rcases hAxis with rfl | rfl
    · simp only [step0, beq_self_eq_true, ↓reduceIte] at hlt; simp only [prev0, ↓reduceDIte, hlt]
      exact hElem0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, hlt⟩ ⟨col.val, (hDW02 rfl).symm ▸ col.isLt⟩
    · simp only [step0, show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte, eq_false three_ne_two] at hlt
      simp only [prev0, eq_false three_ne_two, ↓reduceDIte, hlt]
      exact hElem0 ⟨ch.val, hDC0.symm ▸ ch.isLt⟩ ⟨r.val, (hDH03 rfl).symm ▸ r.isLt⟩ ⟨col.val, hlt⟩
  have hSumRest : step0 + hwConcatSumAxis axis ds ≤ (if axis = 2 then outDims.h else outDims.w) := by
    rcases hAxis with rfl | rfl <;> exact Nat.le_of_eq (by simpa [hInDims, hwConcatSumAxis, step0] using hSumAx)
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
    unfold lookupDagHwConcatInputs; rw [ht0Lookup, hTsRest]; rcases hAxis with rfl | rfl <;> simp [hDC0, hDW02, hDH03, tsAll]
  let outT : Tensor UInt16 outDims := fun ch r col =>
    evalHwConcatPixel axis outDims tsAll ch r col (if axis == 2 then r.val else col.val)
  have hParentM : RegionMatches stMid parentReg outDims outT := hParentEq ▸ ⟨bufMid, hReadMid, fun ch r col => by
    dsimp only [outT, tsAll]; rw [evalHwConcatPixel_cons_step hAxis hDC0 hDW02 hDH03]
    rcases hAxis with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte, ↓reduceDIte]
      by_cases hlt : r.val < d0.h
      · simp only [hlt, ↓reduceDIte]; simpa [prev0, hlt] using hPrevMid ch r col (by simpa [step0] using hlt)
      · simp only [hlt, ↓reduceDIte]
        have hSum2 : d0.h + hwConcatSumAxis 2 ds = outDims.h := by simpa [hInDims, hwConcatSumAxis] using hSumAx
        simpa [step0] using hRestMid ch r col (by simpa [step0] using Nat.le_of_not_lt hlt) (by simp [step0, hSum2])
    · simp only [show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte, eq_false three_ne_two, ↓reduceDIte]
      by_cases hlt : col.val < d0.w
      · simp only [hlt, ↓reduceDIte]; simpa [prev0, hlt] using hPrevMid ch r col (by simpa [step0] using hlt)
      · simp only [hlt, ↓reduceDIte]
        have hSum3 : d0.w + hwConcatSumAxis 3 ds = outDims.w := by simpa [hInDims, hwConcatSumAxis] using hSumAx
        simpa [step0] using hRestMid ch r col (by simpa [step0] using Nat.le_of_not_lt hlt) (by simp [step0, hSum3])⟩
  have hOutNorm : TensorNormed outDims outT := fun ch r col => by
    dsimp only [outT, tsAll]; rw [evalHwConcatPixel_cons_step hAxis hDC0 hDW02 hDH03]
    rcases hAxis with rfl | rfl
    · simp only [beq_self_eq_true, ↓reduceIte, ↓reduceDIte]
      by_cases hlt : r.val < d0.h <;> simp only [hlt, ↓reduceDIte]
      · exact hSrcN0 hNorm0Ok _ _ _
      · exact hNormRest ch r col _
    · simp only [show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte, eq_false three_ne_two, ↓reduceDIte]
      by_cases hlt : col.val < d0.w <;> simp only [hlt, ↓reduceDIte]
      · exact hSrcN0 hNorm0Ok _ _ _
      · exact hNormRest ch r col _
  have hInvMid' := liveStateMatch_cons_fresh (isNormed := true) (liveStateMatch_filter (fun e => lastUse e.1 > nodeIdx) hInvMid)
    hFreshV (hParentEq ▸ regionValid_canonChw ⟨hc0, hh0, hw0⟩ hBase64) hParentM (fun _ => hOutNorm)
  exact dagCont_prepend_step (ts1 := task0 :: tsConsumedRest) (by rw [hTasksRest]; rfl) (by rw [hNextIdMid, add_len_cons])
    (by simp only [evalDagNode, hTsAll]; rfl) (by simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]; exact hRunMid)
    (hInMid.trans hOutPres0.1) (fun hF => (hOutMid (hNoOutDst0 hF)).trans (hOutPres0.2.1 (hNoOutDst0 hF)))
    (hRec (domExt_cons hDom outId outDims outT) hInvMid' hRestVal)

private theorem dagCont_neConv_sok {nodeIdx taskId : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims} {kh kw sy sx pt pl : Nat}
    {weights : Array UInt16} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {nds : List DagAneNode} {task0 : DecodedTask} {rest0 : List DecodedTask}
    {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.neConv inId outId inDims outDims kh kw sy sx pt pl false weights bias? act 1 1 false).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail (hwx := hwx) (info := info) (out0 := out0) (totalTasks := totalTasks)
      (lastUse := lastUse) (finish := finish) (forbidOutputSurf := forbidOutputSurf)
      ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal2 : (do
      let (srcReg, srcD, _) ← requireSome (lookupLoc loc inId)
        s!"DAG validator (task {taskId}): SOK conv input value {inId} is not live"
      guardOk (decide (srcD = inDims))
        s!"DAG validator (task {taskId}): SOK conv input value {inId} dims mismatch"
      let (slices, afterConvId, afterConvTasks) ←
        collectSokConvSlices hwx info out0 totalTasks inDims outDims kh kw sy sx pt pl
          weights bias? act srcReg loc 0 taskId (task0 :: rest0) [] [] forbidOutputSurf
      sokFinishM (hwx := hwx) (info := info) (out0 := out0) (totalTasks := totalTasks)
        (lastUse := lastUse) (finish := finish) (forbidOutputSurf := forbidOutputSurf)
        nodeIdx taskId afterConvId outId outDims nds afterConvTasks loc slices) = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv
      (.neConv inId outId inDims outDims kh kw sy sx pt pl false weights bias? act 1 1 false :: nds)
      (task0 :: rest0) st res := by
  rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, hInC, hInH, hInW, _, _, _, _,
    hSy, hSx, _, _, _, _, _, _, _, _, _, hWSz, hBSz, hActV, hEffSome⟩
  simp only [Nat.mul_one] at hWSz hBSz hEffSome
  cases hEff : effectiveConvBias? outDims.c bias? act with
  | none => simp [hEff] at hEffSome
  | some effBias? =>
    obtain ⟨⟨srcReg, d_, srcNorm⟩, hLocIn, hV3⟩ := bind_requireSome_ok hVal2; dsimp only at hV3; obtain ⟨hDEq_, hVal4⟩ := bind_guard_decide hV3; subst d_; clear hV3
    obtain ⟨⟨slices, afterConvId, afterConvTasks⟩, hCollect, hVal5⟩ := except_bind_ok_dag hVal4; dsimp only at hVal5
    have ⟨_, t, htLookup, _, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
    obtain ⟨tsConv, stConv, hTasksConv, hAfterConvId, hRunConv, hInvConv, hSlicesM, hPart, hInConv, hOutConv⟩ :=
      collectSokConvSlices_sound ⟨hc0, hh0, hw0⟩ ⟨hInC, hInH, hInW⟩ hSy hSx hActV hEff
        (by simpa using hWSz) hBSz ⟨inId, srcNorm, lookupLoc_mem hLocIn, htLookup⟩
        (task0 :: rest0) (cOff := 0) (acc := []) hInv (fun _ _ _ hm => by cases hm) rfl
        (fun _ _ _ hm => by cases hm) hCollect
    exact dagCont_sok_finish ⟨hc0, hh0, hw0⟩ hDom (lookupDagVal_none_of_shape_none hDom hFreshS)
      (by simp only [evalDagNode, htLookup, Nat.mul_one, hEff, ↓reduceDIte, Nat.div_one, Nat.mod_one, Nat.add_zero]; rfl)
      (fun _ _ _ => neNorm_convActDesc hActV (neNorm_q15ToFp16 _))
      hTasksConv hAfterConvId hRunConv hInvConv hSlicesM hPart hInConv hOutConv hRec hVal5

private theorem dagCont_neConvQuant_sok {nodeIdx taskId : Nat}
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {inId outId : ValueId} {inDims outDims : TensorDims} {kh kw pt pl : Nat}
    {qWeights : QuantConvWeights} {bias? : Option (Array UInt16)} {act : ConvActDesc}
    {nds : List DagAneNode} {task0 : DecodedTask} {rest0 : List DecodedTask}
    {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act).Valid sEnv)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hRec : DagRecTail (hwx := hwx) (info := info) (out0 := out0) (totalTasks := totalTasks)
      (lastUse := lastUse) (finish := finish) (forbidOutputSurf := forbidOutputSurf)
      ((outId, outDims) :: sEnv) (nodeIdx + 1) nds res)
    (hVal2 : (do
      let (srcReg, srcD, _) ← requireSome (lookupLoc loc inId)
        s!"DAG validator (task {taskId}): SOK quant conv input value {inId} is not live"
      guardOk (decide (srcD = inDims))
        s!"DAG validator (task {taskId}): SOK quant conv input value {inId} dims mismatch"
      let forcedBShift? ← match qWeights, bias? with
        | .int _ _ storedScales scalePexp _ fbs?, some b =>
          let (bShift, _) ← Vane.Quant.foldQuantBiasesExact storedScales scalePexp b fbs?
          pure (some bShift)
        | _, _ => pure none
      let (slices, afterConvId, afterConvTasks) ←
        collectSokQuantConvSlices hwx info out0 totalTasks inDims outDims kh kw pt pl
          qWeights bias? forcedBShift? act srcReg loc 0 taskId (task0 :: rest0) [] [] forbidOutputSurf
      sokFinishM (hwx := hwx) (info := info) (out0 := out0) (totalTasks := totalTasks)
        (lastUse := lastUse) (finish := finish) (forbidOutputSurf := forbidOutputSurf)
        nodeIdx taskId afterConvId outId outDims nds afterConvTasks loc slices) = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv
      (.neConvQuant inId outId inDims outDims kh kw pt pl qWeights bias? act :: nds)
      (task0 :: rest0) st res := by
  rcases hndV with ⟨hc0, hh0, hw0, hFreshS, _, _, _, _, _, _, _, hQWValid, hBiasOk, hActV, _⟩
  have hBSz : ∀ b, bias? = some b → b.size = outDims.c := by
    intro b hb; subst hb; unfold neConvQuantBiasOk at hBiasOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hBiasOk; exact hBiasOk.1.1
  obtain ⟨⟨srcReg, d_, srcNorm⟩, hLocIn, hV3⟩ := bind_requireSome_ok hVal2; dsimp only at hV3; obtain ⟨hDEq_, hVal4⟩ := bind_guard_decide hV3; subst d_; clear hV3
  obtain ⟨forcedBShift?, hForcedProp, hVal4b⟩ :
      ∃ forcedBShift?,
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
          sokFinishM (hwx := hwx) (info := info) (out0 := out0) (totalTasks := totalTasks)
            (lastUse := lastUse) (finish := finish) (forbidOutputSurf := forbidOutputSurf)
            nodeIdx taskId afterConvId outId outDims nds afterConvTasks loc slices) = .ok res := by
    cases hQW : qWeights <;> cases hbi : bias? <;> simp only [hQW, hbi] at hVal4 ⊢
    · exact ⟨none, rfl, by simpa only [pure, Except.pure, bind, Except.bind] using hVal4⟩
    · exact ⟨none, rfl, by simpa only [pure, Except.pure, bind, Except.bind] using hVal4⟩
    · exact ⟨none, rfl, by simpa only [pure, Except.pure, bind, Except.bind] using hVal4⟩
    · obtain ⟨⟨bShift, folded⟩, hFold, hNext⟩ := except_bind_ok_dag hVal4
      exact ⟨some bShift, ⟨bShift, folded, hFold, rfl⟩, by simpa only [pure, Except.pure, bind, Except.bind] using hNext⟩
  obtain ⟨⟨slices, afterConvId, afterConvTasks⟩, hCollect, hVal5⟩ := except_bind_ok_dag hVal4b; dsimp only at hVal5
  have ⟨_, t, htLookup, _, _⟩ := hInv.2 inId srcReg inDims srcNorm (lookupLoc_mem hLocIn)
  obtain ⟨fullOutT, hEvalQ⟩ := evalNeConvQuantTensor_isSome (inDims := inDims) (outDims := outDims)
    (kh := kh) (kw := kw) (pt := pt) (pl := pl) (act := act) hBiasOk t
  obtain ⟨tsConv, stConv, hTasksConv, hAfterConvId, hRunConv, hInvConv, hSlicesM, hPart, hInConv, hOutConv⟩ :=
    collectSokQuantConvSlices_sound ⟨hc0, hh0, hw0⟩ hActV hQWValid hBSz hEvalQ hForcedProp
      ⟨inId, srcNorm, lookupLoc_mem hLocIn, htLookup⟩
      (task0 :: rest0) (cOff := 0) (acc := []) hInv (fun _ _ _ hm => by cases hm) rfl
      (fun _ _ _ hm => by cases hm) hCollect
  exact dagCont_sok_finish ⟨hc0, hh0, hw0⟩ hDom (lookupDagVal_none_of_shape_none hDom hFreshS)
    (by simp only [evalDagNode, htLookup, hEvalQ, ↓reduceDIte]; rfl)
    (neNorm_evalNeConvQuantTensor hActV hEvalQ)
    hTasksConv hAfterConvId hRunConv hInvConv hSlicesM hPart hInConv hOutConv hRec hVal5

private theorem dagCont_matmulGroup {nodeIdx taskId : Nat}
    {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
    {aId bId outId joinOutId : ValueId} {heads m k n m0 totalM : Nat} {scaleBits : UInt16}
    {nds remNds : List DagAneNode} {slices : List (ValueId × Nat × Nat)}
    {tasks : List DecodedTask} {loc : LiveLocMap} {st : ProgState} {res : α}
    (hndV : (DagAneNode.neMatmul aId bId outId heads m k n m0 totalM scaleBits).Valid sEnv)
    (hrestV : DagNodesValid ((outId, { c := heads * m, h := 1, w := n }) :: sEnv) nds sEnvOut)
    (hDom : ∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hSplit : splitMatmulSliceGroup aId bId heads k n totalM scaleBits 0 []
      (.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: nds) = some (slices, joinOutId, remNds))
    (hRec : ∀ {sEnvAfterJoin}, DagNodesValid sEnvAfterJoin remNds sEnvOut →
      DagRecTail (hwx := hwx) (info := info) (out0 := out0) (totalTasks := totalTasks)
        (lastUse := lastUse) (finish := finish) (forbidOutputSurf := forbidOutputSurf)
        sEnvAfterJoin (nodeIdx + slices.length + 1) remNds res)
    (hVal : (do
      let joinNodeIdx := nodeIdx + slices.length
      guardOk (slices.all fun s => lastUse s.1 == joinNodeIdx)
        s!"DAG validator (task {taskId}): multi-slice neMatmul intermediate slice escapes matmulJoin"
      let (aReg, aD, _) ← requireSome (lookupLoc loc aId)
        s!"DAG validator (task {taskId}): multi-slice neMatmul input A value {aId} is not live"
      let (bReg, bD, _) ← requireSome (lookupLoc loc bId)
        s!"DAG validator (task {taskId}): multi-slice neMatmul input B value {bId} is not live"
      guardOk (decide (aD = ({ c := heads * totalM, h := 1, w := k } : TensorDims) ∧
          bD = ({ c := heads * k, h := 1, w := n } : TensorDims)))
        s!"DAG validator (task {taskId}): multi-slice neMatmul input dims mismatch"
      let (parentReg, nextTaskId, remTasks) ←
        validateMatmulSlices info out0 totalTasks heads k n totalM scaleBits aReg bReg loc taskId slices tasks forbidOutputSurf
      let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
      let pruned := loc.filter fun (e : ValueId × MemRegion × TensorDims × Bool) => lastUse e.1 > joinNodeIdx
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
        (joinNodeIdx + 1) nextTaskId remNds remTasks ((joinOutId, parentReg, outDims, true) :: pruned) forbidOutputSurf) = .ok res) :
    DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv
      (.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: nds) tasks st res := by
  obtain ⟨hLastUseB, hVal1⟩ := bind_guard_ok hVal
  have hLastUse : ∀ s ∈ slices, lastUse s.1 = nodeIdx + slices.length :=
    fun s hs => beq_iff_eq.mp (List.all_eq_true.mp hLastUseB s hs)
  obtain ⟨⟨aReg, aD, aNorm⟩, hLocA, hVal2⟩ := bind_requireSome_ok hVal1; dsimp only at hVal2
  obtain ⟨⟨bReg, bD, bNorm⟩, hLocB, hVal3⟩ := bind_requireSome_ok hVal2; dsimp only at hVal3
  obtain ⟨⟨_, _⟩, hVal4⟩ := bind_guard_decide hVal3; subst aD bD
  obtain ⟨⟨parentReg, afterMmId, afterMmTasks⟩, hMmVal, hRestVal⟩ := except_bind_ok_dag hVal4; dsimp only at hRestVal
  have ⟨hHPos, hm1, _, hKPos, hNPos, hmBound, _, _, _, _⟩ := hndV
  have hTotPos : 0 < totalM := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hm1 (Nat.le_add_left m m0))) hmBound
  have ⟨suf, hSufEq, _, hPart, hNdsEq⟩ := splitMatmulSliceGroup_props (acc := []) (expM0 := 0) (by dsimp [MatmulSlicePartition]) hSplit
  simp only [List.reverse_nil, List.nil_append] at hSufEq; subst hSufEq
  let sliceNodes := slices.map fun s => DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits
  let joinNode := DagAneNode.matmulJoin (slices.map (·.1)) joinOutId heads totalM n (slices.map (·.2.2))
  have hNdsEq' : DagAneNode.neMatmul aId bId outId heads m k n m0 totalM scaleBits :: nds = (sliceNodes ++ [joinNode]) ++ remNds := by
    rw [hNdsEq, List.append_assoc]; rfl
  have hAllV : DagNodesValid sEnv ((sliceNodes ++ [joinNode]) ++ remNds) sEnvOut := by
    rw [← hNdsEq']; exact ⟨hndV, hrestV⟩
  obtain ⟨sEnvAfterJoin, hGroupV, hRemV⟩ := dagNodesValid_append_elim hAllV
  obtain ⟨sEnvMid, hSlV, hJoinV, _⟩ := dagNodesValid_append_elim hGroupV
  have hJoinFreshS : lookupShape sEnvMid joinOutId = none := hJoinV.2.2.2.1
  have ⟨hAV, ta, htaLu, hAM, _⟩ := hInv.2 aId aReg { c := heads * totalM, h := 1, w := k } aNorm (lookupLoc_mem hLocA)
  have ⟨hBV, tb, htbLu, hBM, _⟩ := hInv.2 bId bReg { c := heads * k, h := 1, w := n } bNorm (lookupLoc_mem hLocB)
  obtain ⟨hParentV, hOutNorm, tsMm, stMm, hTasksMm, hAfterMmId, hRunMm, hInvMm, hParentM, hInMm, hOutMm⟩ :=
    validateMatmulSlices_sound (hwx := hwx) ⟨hHPos, hTotPos, hKPos, hNPos⟩ hInv hAM hBM hAV hBV
      (List.mem_map.mpr ⟨_, lookupLoc_mem hLocA, rfl⟩) (List.mem_map.mpr ⟨_, lookupLoc_mem hLocB, rfl⟩) hPart hMmVal
  obtain ⟨vEnvMid, hEvGroup, hDomAfterJoin, hPresGroup⟩ :=
    evalDagNodes_matmulSliceGroup ⟨hHPos, hTotPos, hKPos, hNPos⟩ hGroupV hDom htaLu htbLu hPart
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
      have hNotSl : ∀ s ∈ slices, s.1 ≠ v := fun s hs hEq => by subst hEq; exact Nat.lt_irrefl _ (hLastUse s hs ▸ hGt)
      have hNeJoin : joinOutId ≠ v := fun hEq => by
        subst hEq; have hSomeMid := dagNodesValid_shape_mono hSlV (by rw [← hDom joinOutId, htvLu]; rfl)
        rw [hJoinFreshS] at hSomeMid; cases hSomeMid
      exact ⟨hrv, tv, by rw [hPresGroup v hNotSl hNeJoin]; exact htvLu, hrm, hrn⟩
  obtain ⟨vEnvF, stF, tsAfter, remTasks, nextTaskIdF, locF, hTasksAfter, hNextIdF, hEvRest,
      hRunRest, hInvF, hFin, hInF, hOutF⟩ := hRec hRemV hDomAfterJoin hInvAfterJoin hRestVal
  refine ⟨vEnvF, stF, tsMm ++ tsAfter, remTasks, nextTaskIdF, locF,
    by rw [hTasksMm, hTasksAfter, List.append_assoc], by rw [hNextIdF, hAfterMmId, add_len_append],
    by rw [hNdsEq', evalDagNodes_append hEvGroup]; exact hEvRest, ?_, hInvF, hFin,
    hInF.trans hInMm, fun hF => (hOutF hF).trans (hOutMm hF)⟩
  rw [runTasksFrom_append_dag, hRunMm]; simp only [bind, Except.bind, ← hAfterMmId]; exact hRunRest

private theorem validateDagStepsWithCont_sound_fuel :
    ∀ (fuel : Nat) {nodeIdx taskId : Nat} {sEnv sEnvOut : List (ValueId × TensorDims)} {vEnv : DagEnv}
      {nodes : List DagAneNode} {tasks : List DecodedTask}
      {loc : LiveLocMap} {st : ProgState} {res : α},
      nodes.length ≤ fuel → DagNodesValid sEnv nodes sEnvOut →
      (∀ k, (lookupDagVal vEnv k).isSome = (lookupShape sEnv k).isSome) →
      LiveStateMatch out0 vEnv loc st →
      validateDagStepsWithCont hwx info out0 totalTasks lastUse finish
        nodeIdx taskId nodes tasks loc forbidOutputSurf = .ok res →
      DagContPost hwx info out0 totalTasks finish forbidOutputSurf taskId vEnv nodes tasks st res := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ taskId _ _ vEnv nodes tasks loc st _ hFuel _ _ hInv hVal
    cases nodes with
    | nil => unfold validateDagStepsWithCont at hVal; exact ⟨vEnv, st, [], tasks, taskId, loc, rfl, rfl, rfl, rfl, hInv, hVal, rfl, fun _ => rfl⟩
    | cons _ _ => exact absurd hFuel (Nat.not_succ_le_zero _)
  | succ fuel ih =>
    intro nodeIdx taskId sEnv sEnvOut vEnv nodes tasks loc st res hFuel hNodesV hDom hInv hVal
    cases nodes with
    | nil => unfold validateDagStepsWithCont at hVal; exact ⟨vEnv, st, [], tasks, taskId, loc, rfl, rfl, rfl, rfl, hInv, hVal, rfl, fun _ => rfl⟩
    | cons nd nds =>
      rcases hNodesV with ⟨hndV, hrestV⟩
      have hRecTail : DagRecTail (hwx := hwx) (info := info) (out0 := out0) (totalTasks := totalTasks)
          (lastUse := lastUse) (finish := finish) (forbidOutputSurf := forbidOutputSurf)
          ((nd.outId, nd.outDims) :: sEnv) (nodeIdx + 1) nds res :=
        fun hD hI hV => ih (Nat.le_of_succ_le_succ hFuel) hrestV hD hI hV
      cases nd with
      | cSlice _ _ _ _ _ => exact dagCont_cSlice hndV hDom hInv hRecTail hVal
      | cConcat _ _ _ _ => exact dagCont_cConcat hndV hDom hInv hRecTail hVal
      | hwConcat _ _ _ _ _ => exact dagCont_hwConcat hndV hDom hInv hRecTail hVal
      | neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad =>
        by_cases hStd : isDw = false ∧ hx = 1 ∧ vy = 1 ∧ edgePad = false
        · rcases hStd with ⟨rfl, rfl, rfl, rfl⟩
          unfold validateDagStepsWithCont at hVal; dsimp only at hVal
          cases tasks with | nil => cases hVal | cons task0 rest0 =>
          obtain ⟨_, _, hVal1⟩ := except_bind_ok_dag hVal
          obtain ⟨⟨_, _, _, dc0, _, _⟩, _, hVal2⟩ := except_bind_ok_dag hVal1; dsimp only at hVal2
          by_cases hDcEq : (dc0 == outDims.c) = true
          · simp only [hDcEq, ↓reduceIte] at hVal2; exact dagCont_single_step hndV hDom hInv hRecTail hVal2
          · simp only [hDcEq, Bool.false_eq_true, ↓reduceIte] at hVal2; exact dagCont_neConv_sok hndV hDom hInv hRecTail hVal2
        · have hVal' : (match tasks with
            | task :: restTasks => do
                let loc' ← validateDagStep hwx info out0 totalTasks lastUse nodeIdx taskId
                  (.neConv inId outId inDims outDims kh kw sy sx pt pl isDw weights bias? act hx vy edgePad) task loc forbidOutputSurf
                validateDagStepsWithCont hwx info out0 totalTasks lastUse finish (nodeIdx + 1) (taskId + 1) nds restTasks loc' forbidOutputSurf
            | [] => Except.error s!"DAG validator (task {taskId}): ran out of decoded tasks at node {nodeIdx}") = .ok res := by
            unfold validateDagStepsWithCont at hVal
            rcases isDw with _ | _ <;> rcases hx with _ | _ | _ <;> rcases vy with _ | _ | _ <;> rcases edgePad with _ | _ <;>
              first | exact absurd ⟨rfl, rfl, rfl, rfl⟩ hStd | exact hVal
          cases tasks with | nil => cases hVal' | cons _ _ => exact dagCont_single_step hndV hDom hInv hRecTail hVal'
      | neConvQuant _ _ _ outDims _ _ _ _ _ _ _ =>
        unfold validateDagStepsWithCont at hVal; dsimp only at hVal
        cases tasks with | nil => cases hVal | cons _ _ =>
        obtain ⟨_, _, hVal1⟩ := except_bind_ok_dag hVal
        obtain ⟨⟨_, _, _, dc0, _, _⟩, _, hVal2⟩ := except_bind_ok_dag hVal1; dsimp only at hVal2
        by_cases hDcEq : (dc0 == outDims.c) = true
        · simp only [hDcEq, ↓reduceIte] at hVal2; exact dagCont_single_step hndV hDom hInv hRecTail hVal2
        · simp only [hDcEq, Bool.false_eq_true, ↓reduceIte] at hVal2; exact dagCont_neConvQuant_sok hndV hDom hInv hRecTail hVal2
      | neMatmul aId bId outId heads m k n m0 totalM scaleBits =>
        unfold validateDagStepsWithCont at hVal; dsimp only at hVal
        by_cases hSingle : (m == totalM && m0 == 0) = true
        · simp only [hSingle, ↓reduceIte] at hVal
          cases tasks with | nil => cases hVal | cons _ _ => exact dagCont_single_step hndV hDom hInv hRecTail hVal
        · simp only [hSingle, Bool.false_eq_true, ↓reduceIte] at hVal
          split at hVal
          · cases hVal
          · rename_i slices joinOutId remNds hSplit
            have hRemLe : remNds.length ≤ fuel :=
              Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (splitMatmulSliceGroup_lt aId bId heads k n totalM scaleBits hSplit) hFuel)
            exact dagCont_matmulGroup hndV hrestV hDom hInv hSplit (fun hRV => ih hRemLe hRV) hVal
      | matmulJoin _ _ _ _ _ _ => unfold validateDagStepsWithCont at hVal; cases hVal
      | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _
      | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ | reshape _ _ _ _ _ | transpose _ _ _ _ _
      | matmulTr _ _ _ _ _ | constAnchor _ _ _ | slice4D _ _ _ _ _ _ _ _ _ =>
        unfold validateDagStepsWithCont at hVal; dsimp only at hVal
        cases tasks with | nil => cases hVal | cons _ _ => exact dagCont_single_step hndV hDom hInv hRecTail hVal

end DagCont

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
        (forbidOutputSurf = true → stFinal.outputs = st.outputs) :=
  fun hV hDom hInv hVal => validateDagStepsWithCont_sound_fuel _ (Nat.le_refl _) hV hDom hInv hVal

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
  ⟨rfl, surfRow_dvd_64 d, surfPlane_dvd_64 d, alignUp64_ge _, Nat.le_refl _⟩

theorem surfaceOf_getD_inputPort (d : TensorDims) (t : Tensor UInt16 d)
    (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    (surfaceOf d t).getD
      (({ layout := .chw, base := 0, chanStride := surfPlane d, rowStride := surfRow d } : MemPort).offset
        ch.val r.val col.val / 2) none = some (t ch r col) := by
  have hcol : 2 * col.val < surfRow d :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left col.isLt Nat.two_pos) (alignUp64_ge _)
  have hspEv : surfSpan d % 2 = 0 := mul_mod_zero_of_right (surfPlane_dvd_2 d)
  have hrc : r.val * surfRow d + 2 * col.val < surfPlane d := mul_add_lt_mul r.isLt hcol
  have hAssoc : surfOffset d ch.val r.val col.val = ch.val * surfPlane d + (r.val * surfRow d + 2 * col.val) :=
    Nat.add_assoc _ _ _
  have hlt : surfOffset d ch.val r.val col.val < surfSpan d := hAssoc ▸ mul_add_lt_mul ch.isLt hrc
  have hOffEq : ({ layout := .chw, base := 0, chanStride := surfPlane d, rowStride := surfRow d } : MemPort).offset
      ch.val r.val col.val = surfOffset d ch.val r.val col.val := by simp [MemPort.offset, surfOffset]
  have ⟨hdP, hmP⟩ := div_mod_linear (a := ch.val) hrc
  have ⟨hdR, hmR⟩ := div_mod_linear (a := r.val) hcol
  have hdivP : surfOffset d ch.val r.val col.val / surfPlane d = ch.val := hAssoc ▸ hdP
  have hmodP : surfOffset d ch.val r.val col.val % surfPlane d = r.val * surfRow d + 2 * col.val := hAssoc ▸ hmP
  rw [hOffEq, Array.getD_eq_getD_getElem?]
  simp only [surfaceOf, Array.getElem?_ofFn, div2_lt_div2_of_even hspEv hlt, ↓reduceDIte, Option.getD_some,
    two_mul_div_two (surfOffset_even d ch.val r.val col.val), hdivP, hmodP, hdR, hmR,
    ch.isLt, r.isLt, Nat.mul_div_cancel_left col.val Nat.two_pos, col.isLt, and_self]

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
          ih srest (fun j => f j.succ) (fun j => g j.succ) (Nat.succ.inj hlen) hmRest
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

private theorem array_toList_eq_ofFn {α : Type} (a : Array α) :
    a.toList = List.ofFn (fun i : Fin a.size => a[i]) :=
  List.ext_getElem (by rw [Array.length_toList, List.length_ofFn])
    (fun i h1 h2 => by rw [Array.getElem_toList, List.getElem_ofFn]; rfl)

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
  rw [array_toList_eq_ofFn]; exact initEnv_dom_aux (fun i => desc.inputs[i]) xs k

theorem initMultiDagEnv_dom (desc : MultiDagAneDesc) (xs : desc.Inputs) (k : ValueId) :
    (lookupDagVal (initMultiDagEnv desc xs) k).isSome =
    (lookupShape (dagInputShapeEnv desc.inputs.toList) k).isSome := by
  rw [array_toList_eq_ofFn]; exact initEnv_dom_aux (fun i => desc.inputs[i]) xs k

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
  rw [array_toList_eq_ofFn] at hl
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
  have hidxIn : idx < (info.surfaces.filter (·.direction == .input)).size := by
    rw [Array.size_zip, Array.size_ofFn, hInSz, Nat.min_self] at hidx; exact hInSz.symm ▸ hidx
  have hidxI : idx < inputs.size := hInSz ▸ hidxIn
  have hlenZ : idx < ((info.surfaces.filter (·.direction == .input)).toList.zip inputs.toList).length := by
    rw [List.length_zip, Array.length_toList, Array.length_toList, hInSz, Nat.min_self]; exact hidxI
  have hMem : ((info.surfaces.filter (·.direction == .input))[idx]'hidxIn, inputs[idx]'hidxI) ∈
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
  rw [array_toList_eq_ofFn inputs] at hsMem
  obtain ⟨i, hd, hid, hSurfMem, hEnvMem⟩ :=
    mem_zip_ofFn_find (info.surfaces.filter (·.direction == .input)).toList
      (fun j => inputs[j]) xs (by rw [Array.length_toList]; exact hInSz) hsMem
  have hEnvNd : ((List.ofFn fun j : Fin inputs.size => (inputs[j].id, (⟨inputs[j].dims, xs j⟩ : DagVal))).map Prod.fst).Nodup := by
    rw [array_toList_eq_ofFn inputs, List.map_ofFn] at hIdNd
    simpa only [List.map_ofFn, Function.comp_def] using hIdNd
  have hReadBuf : ProgState.readBuf
      { inputs := (info.surfaces.filter (·.direction == .input)).zip surfs
        outputs := outs0, l2 := #[], scratch := #[] }
      (.inputSurf s.sect.addr s.span.toNat) = .ok (surfaceOf inputs[i].dims (xs i)) := by
    dsimp only [ProgState.readBuf]
    rw [← Array.find?_toList, Array.toList_zip, Array.toList_ofFn,
      find_zip_nodup (f := fun s : ValidatedSurface => s.sect.addr) hInNdList hSurfMem]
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
  simp only [hSlice, hDecode, Nat.not_lt.mpr hTGe, hInNdB, hOutNdB, hInSurfSz,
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
  obtain ⟨text, tasks, hSlice, hDecode, hv2⟩ := except_bind_2 hVal; clear hVal
  obtain ⟨hTGe, hv3⟩ := bind_guard_ok hv2; clear hv2
  have hTGe : 1 ≤ tasks.size := of_decide_eq_true hTGe
  have hAfterVar := except_ite_bind_unit_ok hv3; clear hv3
  obtain ⟨hInSz, hv4⟩ := bind_guard_beq hAfterVar; clear hAfterVar
  obtain ⟨hOutSz, hv5⟩ := bind_guard_beq hv4; clear hv4
  obtain ⟨hInNdB, hv6⟩ := bind_guard_ok hv5; clear hv5
  obtain ⟨hOutNdB, hv7⟩ := bind_guard_ok hv6; clear hv6
  obtain ⟨out0, hOut0, hv8⟩ := bind_requireSome_ok hv7; clear hv7
  obtain ⟨loc0, locFinal, hLoc0, hSteps, hv10⟩ := except_bind_2 hv8; clear hv8
  obtain ⟨⟨outReg, d_, outNorm⟩, hOutLoc, hV1⟩ := bind_requireSome_ok hv10; dsimp only at hV1; obtain ⟨hDEq_, hVal2⟩ := bind_guard_decide hV1; subst d_; clear hv10 hV1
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

theorem surfSpan_dvd_64 (d : TensorDims) : surfSpan d % 64 = 0 :=
  mul_mod_zero_of_right (surfPlane_dvd_64 d)

theorem packedOutOffset_dvd_64 (outs : Array DagAneOutput) (oi : Nat) :
    packedOutOffset outs oi % 64 = 0 := by
  have hGo : ∀ (rem j acc : Nat), rem = min oi outs.size - j → acc % 64 = 0 →
      packedOutOffset.go outs oi j acc % 64 = 0 := by
    intro rem; induction rem with
    | zero =>
      intro j acc hrem hacc; unfold packedOutOffset.go
      simp only [Nat.not_lt.mpr (Nat.sub_eq_zero_iff_le.mp hrem.symm), ↓reduceDIte]; exact hacc
    | succ r ih =>
      intro j acc hrem hacc; unfold packedOutOffset.go
      have hj : j < min oi outs.size := Nat.lt_of_sub_pos (hrem ▸ Nat.zero_lt_succ r)
      simp only [hj, ↓reduceDIte]
      have hrem' : r = min oi outs.size - (j + 1) := by
        rw [Nat.sub_add_eq, ← hrem, Nat.add_sub_cancel]
      exact ih (j + 1) (acc + surfSpan outs[j].dims) hrem'
        (add_mod_zero_of_both hacc (surfSpan_dvd_64 outs[j].dims))
  exact hGo (min oi outs.size) 0 0 (Nat.sub_zero _).symm rfl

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
      have hOiEq : oi = allOuts.size := Nat.add_zero oi ▸ hLen
      exact ⟨st, y, rfl, hy, fun idx =>
        let ⟨_, _, t, hLu, hM⟩ := hPacked idx.val (hOiEq ▸ idx.isLt) idx.isLt
        ⟨t, hLu, hM⟩⟩
  | oi, taskId, outSpec :: restOuts, tasks, loc, packedSlots, st, hLen, hIdxEq, hInv, hPacked, hVal => by
    unfold validatePackedOutputs at hVal
    obtain ⟨⟨curReg, d_, curNorm⟩, hLocOut, hV1⟩ := bind_requireSome_ok hVal; dsimp only at hV1; obtain ⟨hDEq_, hVal2⟩ := bind_guard_decide hV1; subst d_; clear hV1
    have hLenRest : oi + 1 + restOuts.length = allOuts.size := add_len_cons oi outSpec restOuts ▸ hLen
    have hOiLt : oi < allOuts.size := hLenRest ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self oi) (Nat.le_add_right _ _)
    have hSpecEq : outSpec = allOuts[oi] := by
      have h := hIdxEq 0 (Nat.zero_lt_succ _); simp only [Nat.add_zero] at h; exact h
    have ⟨hCurV, tOut, htOutLu, hCurM, hCurN⟩ := hInv.2 outSpec.id curReg outSpec.dims curNorm (lookupLoc_mem hLocOut)
    let slotOff := packedOutOffset allOuts oi
    let expReg := outputSurfRegionAt out0 outSpec.dims slotOff
    have hExpV : RegionValid expReg outSpec.dims :=
      regionValid_canonChw ⟨hCurV.1, hCurV.2.1, hCurV.2.2.1⟩ (packedOutOffset_dvd_64 allOuts oi)
    have hIdxRest : ∀ k (hk : k < restOuts.length),
        restOuts[k] = allOuts[oi + 1 + k]'(add_lt_of_lt_bound hk (Nat.le_of_eq hLenRest)) := fun k hk => by
      have h := hIdxEq (k + 1) (Nat.succ_lt_succ hk)
      simp only [add_succ_comm oi k] at h; exact h
    let loc' := if restOuts.any (·.id == outSpec.id) then loc else loc.filter fun e => e.1 != outSpec.id
    have hLoc'Sub : ∀ e ∈ loc', e ∈ loc := fun e he => by
      dsimp only [loc'] at he; split at he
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
        · obtain ⟨hMem, hV, tj, hLu, hM⟩ := hPacked j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjeq) hjSz
          exact ⟨List.mem_cons_of_mem _ hMem, hV, tj, hLu, hM⟩
      exact validatePackedOutputs_sound hLenRest hIdxRest hInv' hPacked' hRestVal
    · simp only [expReg, slotOff] at hDirect; simp only [hDirect, Bool.false_eq_true, ↓reduceIte] at hVal2
      obtain ⟨hNormOk, hVal3⟩ := bind_guard_ok hVal2
      cases tasks with
      | nil => cases hVal3
      | cons task restTasks =>
        obtain ⟨⟨dst, stages⟩, hViewCopy, hVal4⟩ := except_bind_ok_dag hVal3; dsimp only at hVal4
        obtain ⟨hDstEq, hVal5⟩ := bind_guard_ok hVal4
        obtain ⟨hDisjAll, hStageAll, hRestVal⟩ := bind_disj_stage hVal5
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
          · obtain ⟨hMem, hV, tj, hLu, hM⟩ := hPacked j (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hjeq) hjSz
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
  obtain ⟨text, tasks, hSlice, hDecode, hv2⟩ := except_bind_2 hVal; clear hVal
  obtain ⟨hTGe, hv3⟩ := bind_guard_ok hv2; clear hv2; have hTGe : 1 ≤ tasks.size := of_decide_eq_true hTGe
  obtain ⟨hInSz, hv4⟩ := bind_guard_beq hv3; clear hv3
  obtain ⟨hOutSz, hv5⟩ := bind_guard_beq hv4; clear hv4
  obtain ⟨hInNdB, hv6⟩ := bind_guard_ok hv5; clear hv5
  obtain ⟨hOutNdB, hv7⟩ := bind_guard_ok hv6; clear hv6
  obtain ⟨out0, hOut0, hv8⟩ := bind_requireSome_ok hv7; clear hv7
  have hAfterSpan := except_ite_either_bind_ok hv8; clear hv8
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
      (by simp) (fun _ _ => by simp) hInvMid (fun _ hj _ => absurd hj (Nat.not_lt_zero _)) hPackVal
  have hRunAll : Machine.runTasksFrom hwx info tasks.size 0 tasks.toList
      { inputs := (info.surfaces.filter (·.direction == .input)).zip (desc.inputSurfaces xs)
        outputs := (info.surfaces.filter (·.direction == .output)).map fun s => (s, Array.replicate (s.span.toNat / 2) none)
        l2 := #[], scratch := #[] } = .ok stFinal := by
    dsimp only [MultiDagAneDesc.inputSurfaces]
    rw [hTasksSplit, runTasksFrom_append_dag, hRunCompute]
    simp only [bind, Except.bind, ← hAfterComputeId]; exact hRunPack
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
    cases tl with | cons _ _ => rw [hOuts] at h; cases h | nil =>
    rw [hOuts] at h
    have hOutSz : prog.graph.outputs.size = 1 := by simpa using congrArg List.length hOuts
    have hCond : (prog.graph.nodes.size < 1 || prog.graph.inputs.size < 1 ||
        prog.graph.inputs.size > 3 || prog.graph.outputs.size < 1) = false := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hSz
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, hOutSz]
      exact ⟨⟨⟨hSz.1.1, hSz.1.2⟩, hSz.2⟩, Nat.not_lt.mpr (Nat.le_refl 1)⟩
    simp only [hCond, Bool.false_eq_true, ↓reduceIte]
    cases hIn : extractDagInputs prog.graph.inputs.toList with | none => rw [hIn] at h; cases h | some inps =>
    rw [hIn] at h; dsimp only at h ⊢
    cases hNd : extractDagNodes (dagInputShapeEnv inps) prog.graph.nodes.toList with
    | none => rw [hNd] at h; cases h
    | some pair =>
      rcases pair with ⟨dNodes, envFinal⟩; rw [hNd] at h; dsimp only at h ⊢
      split at h; · cases h
      rename_i hNorm
      split at h; · cases h
      rename_i hNotIn0
      cases hLu : lookupShape envFinal outId with | none => rw [hLu] at h; cases h | some outDims =>
      rw [hLu] at h; cases h
      exact ⟨by simp [extractDagOutputs, hNotIn0, hLu], by
        simpa [MultiDagAneDesc.needsInputNeNorm] using
          (show dagNeedsInputNeNorm dNodes [outId] = false by
            cases hbn : dagNeedsInputNeNorm dNodes [outId] with | false => rfl | true => exact absurd hbn hNorm)⟩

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
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact absurd (htot ▸ h2.2) (Nat.lt_irrefl _)
    · split at h
      · rename_i h3; obtain ⟨_, _, hPure⟩ := except_bind_ok_dag h; cases hPure
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
        exact absurd (htot ▸ h3.2) (Nat.lt_irrefl _)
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
      (fun hT => absurd (hNoNorm.symm.trans hT) Bool.false_ne_true)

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