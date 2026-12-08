module

public import Vane.Spec.ConcurrentMachine
import all Vane.Verify
import all Vane.Backend.SyncAndEmit
import Vane.Proofs.ProofHelpers
public import Vane.Proofs.Verify

public section

/-!
# Phase 4 Formalization: Concurrent ANE Multi-Task Synchronization & End-to-End Composition

Proves over the unbounded-`N` 4-micro-op concurrent ANE hardware model
(`Vane.Spec.ConcurrentMachine`):

1. `concurrent_deadlock_free`: every reachable state satisfies `DeadlockFree fps st`
   (and every complete trace has length `4 * fps.size` with every task micro-op occurring once).
2. `concurrent_race_free`: whenever `verifyProgramHazards fps = .ok ()` and
   `ExtProducersValid fps`, every reachable state satisfies
   `NoL2DataRace fps st ∧ NoDramDataRace fps st ∧ NoStaleScratchRead fps`.
3. `concurrent_trace_serializable`: every complete concurrent trace of a verified program is
   Mazurkiewicz trace-equivalent to the canonical sequential trace `seqTrace fps.size`, and
   evaluates identically under every `FootprintRespecting` semantics.
4. `byteMemSem_footprintRespecting`: non-vacuity proof that any concrete byte-level
   `ByteMicroOpSem` satisfies `FootprintRespecting fps`.
5. `compileAneProgram_verifyFootprints`: every `.ok (aneOut, cm)` emitted by
   `compileAneProgram` yields verified footprints passing `verifyProgramHazards` and
   `ExtProducersValid`.
6. `e2e_core_to_hwx_concurrent_sound` and `s_e2e_core_to_hwx_concurrent_unfolded`:
   unbroken end-to-end CoreIR → HWX functional + concurrent safety & serializability theorem.
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Hwx
open Vane.Verify
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. MicroOp & Canonical Sequential Trace Properties
-- ============================================================================

private theorem microOp_phase_lt_4 (m : MicroOp) : m.phase < 4 := by
  cases m
  · exact Nat.zero_lt_succ 3
  · exact Nat.succ_lt_succ (Nat.zero_lt_succ 2)
  · exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 1))
  · exact Nat.lt_succ_self 3

private theorem microOp_seqIdx_div4 (m : MicroOp) : m.seqIdx / 4 = m.task := by
  rw [MicroOp.seqIdx, Nat.mul_comm 4]
  exact mul_add_div (microOp_phase_lt_4 m)

private theorem microOp_seqIdx_mod4 (m : MicroOp) : m.seqIdx % 4 = m.phase := by
  rw [MicroOp.seqIdx, Nat.mul_comm 4]
  exact mul_add_mod (microOp_phase_lt_4 m)

private theorem microOp_seqIdx_inj {m1 m2 : MicroOp} (h : m1.seqIdx = m2.seqIdx) : m1 = m2 := by
  have ht : m1.task = m2.task := by rw [← microOp_seqIdx_div4 m1, ← microOp_seqIdx_div4 m2, h]
  have hp : m1.phase = m2.phase := by rw [← microOp_seqIdx_mod4 m1, ← microOp_seqIdx_mod4 m2, h]
  cases m1 <;> cases m2 <;> simp only [MicroOp.task, MicroOp.phase] at ht hp <;>
    first | exact congrArg _ ht | cases hp

private theorem microOp_task_lt_of_seqIdx_lt {m1 m2 : MicroOp}
    (hne : m1.task ≠ m2.task) (hlt : m1.seqIdx < m2.seqIdx) : m1.task < m2.task :=
  Nat.lt_of_le_of_ne
    (by rw [← microOp_seqIdx_div4 m1, ← microOp_seqIdx_div4 m2]
        exact Nat.div_le_div_right (Nat.le_of_lt hlt))
    hne

private theorem seqTrace_mem_iff (n : Nat) (m : MicroOp) :
    m ∈ seqTrace n ↔ m.task < n := by
  unfold seqTrace
  induction n with
  | zero => simp [seqTraceAux]
  | succ k ih =>
    simp only [seqTraceAux, List.mem_append, ih, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · intro h
      rcases h with hlt | rfl | rfl | rfl | rfl
      · exact Nat.lt_succ_of_lt hlt
      · exact Nat.lt_succ_self k
      · exact Nat.lt_succ_self k
      · exact Nat.lt_succ_self k
      · exact Nat.lt_succ_self k
    · intro hlt
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hk | hEq
      · exact Or.inl hk
      · right
        cases m <;> simp only [MicroOp.task] at hEq <;> subst hEq <;> simp

private theorem seqTrace_length (n : Nat) : (seqTrace n).length = 4 * n := by
  unfold seqTrace
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [seqTraceAux, List.length_append, ih, List.length_cons, List.length_nil]
    rw [Nat.mul_succ]

private theorem seqTrace_pairwise_lt (n : Nat) :
    (seqTrace n).Pairwise (fun a b => a.seqIdx < b.seqIdx) := by
  unfold seqTrace
  induction n with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    unfold seqTraceAux
    rw [List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.Pairwise.cons ?_
        (List.Pairwise.cons (fun _ h => nomatch h) List.Pairwise.nil)))
      · intro b hb; rcases List.mem_cons.mp hb with rfl | hb
        · exact Nat.add_lt_add_left (Nat.zero_lt_succ 0) _
        · rcases List.mem_cons.mp hb with rfl | hb
          · exact Nat.add_lt_add_left (Nat.zero_lt_succ 1) _
          · rcases List.mem_singleton.mp hb with rfl
            exact Nat.add_lt_add_left (Nat.zero_lt_succ 2) _
      · intro b hb; rcases List.mem_cons.mp hb with rfl | hb
        · exact Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.zero_lt_succ 0)) _
        · rcases List.mem_singleton.mp hb with rfl
          exact Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.zero_lt_succ 1)) _
      · intro b hb; rcases List.mem_singleton.mp hb with rfl
        exact Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ 0))) _
    · intro a ha b hb
      have haLt : a.task < k := (seqTrace_mem_iff k a).mp ha
      have hbTask : b.task = k := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl <;> rfl
      have h1 : a.seqIdx < 4 * k := by
        rw [MicroOp.seqIdx, Nat.mul_comm 4 a.task, Nat.mul_comm 4 k]
        exact mul_add_lt_mul haLt (microOp_phase_lt_4 a)
      exact Nat.lt_of_lt_of_le h1 (by rw [MicroOp.seqIdx, hbTask]; exact Nat.le_add_right _ _)

-- ============================================================================
-- 2. Reachable-State Invariants & Monotonicity
-- ============================================================================

private theorem microOpDone_set_self (st : ConcState) (m : MicroOp) :
    microOpDone (setMicroOpDone st m) m = true := by
  cases m <;> simp [microOpDone, setMicroOpDone]

private theorem microOpDone_set_ne (st : ConcState) {m m' : MicroOp} (hne : m' ≠ m) :
    microOpDone (setMicroOpDone st m) m' = microOpDone st m' := by
  cases m <;> cases m' <;> simp [microOpDone, setMicroOpDone] at hne ⊢ <;>
    exact fun h => absurd h hne

private theorem setMicroOpDone_mono (st : ConcState) (m m' : MicroOp)
    (h : microOpDone st m' = true) :
    microOpDone (setMicroOpDone st m) m' = true := by
  by_cases heq : m' = m
  · subst heq; exact microOpDone_set_self st m'
  · rw [microOpDone_set_ne st heq]; exact h

private theorem setMicroOpDone_rDone_mono (st : ConcState) (m : MicroOp) (t : Nat)
    (h : st.rDone t = true) : (setMicroOpDone st m).rDone t = true :=
  setMicroOpDone_mono st m (.r t) h

private theorem setMicroOpDone_cDone_mono (st : ConcState) (m : MicroOp) (t : Nat)
    (h : st.cDone t = true) : (setMicroOpDone st m).cDone t = true :=
  setMicroOpDone_mono st m (.c t) h

private theorem setMicroOpDone_s1Done_mono (st : ConcState) (m : MicroOp) (t : Nat)
    (h : st.s1Done t = true) : (setMicroOpDone st m).s1Done t = true :=
  setMicroOpDone_mono st m (.s1 t) h

private theorem setMicroOpDone_s2Done_mono (st : ConcState) (m : MicroOp) (t : Nat)
    (h : st.s2Done t = true) : (setMicroOpDone st m).s2Done t = true :=
  setMicroOpDone_mono st m (.s2 t) h

private theorem src1WaitOk_mono {fps : Array VerifiedTaskFootprint} {st : ConcState} {m : MicroOp} {i : Nat}
    (h : src1WaitOk fps st i) : src1WaitOk fps (setMicroOpDone st m) i := by
  refine ⟨fun hw5 j hj heng => setMicroOpDone_rDone_mono st m j (h.1 hw5 j hj heng),
    fun hw22 => ?_⟩
  have h2 := h.2 hw22
  unfold latestPeRDone at h2 ⊢
  cases hlat : vLatestEngBefore fps .pe i with
  | none => trivial
  | some j => rw [hlat] at h2; exact setMicroOpDone_rDone_mono st m j h2

private theorem latestNeCDone_mono {fps : Array VerifiedTaskFootprint} {st : ConcState} {m : MicroOp} {i : Nat}
    (h : latestNeCDone fps st i) : latestNeCDone fps (setMicroOpDone st m) i := by
  unfold latestNeCDone at h ⊢
  cases hlat : vLatestEngBefore fps .ne i with
  | none => trivial
  | some j => rw [hlat] at h; exact setMicroOpDone_cDone_mono st m j h

private theorem latestPeCDone_mono {fps : Array VerifiedTaskFootprint} {st : ConcState} {m : MicroOp} {i : Nat}
    (h : latestPeCDone fps st i) : latestPeCDone fps (setMicroOpDone st m) i := by
  unfold latestPeCDone at h ⊢
  cases hlat : vLatestEngBefore fps .pe i with
  | none => trivial
  | some j => rw [hlat] at h; exact setMicroOpDone_cDone_mono st m j h

/-- Structural invariant preserved by every `ConcStep` from `initConcState`. -/
private structure ConcInv (fps : Array VerifiedTaskFootprint) (st : ConcState) : Prop where
  bound : ∀ m, microOpDone st m = true → m.task < fps.size
  rImpC : ∀ t, st.rDone t = true → st.cDone t = true
  cImpS1 : ∀ t, st.cDone t = true → st.s1Done t = true
  cImpS2 : ∀ t, st.cDone t = true → st.s2Done t = true
  neS2ImpS1 : ∀ t, fps[t]!.engine = .ne → st.s2Done t = true → st.s1Done t = true
  s1Wait : ∀ i, st.s1Done i = true → src1WaitOk fps st i
  s1HoNe : ∀ i, st.s1Done i = true → fps[i]!.sync.src1HandoffNe = true → latestNeCDone fps st i
  s1HoPe : ∀ i, st.s1Done i = true → fps[i]!.sync.src1HandoffPe = true → latestPeCDone fps st i
  s1Raw : ∀ i, st.s1Done i = true →
    (fps[i]!.sync.hasSrc1Dma = true ∧
     (fps[i]!.sync.src1DepKind = 1 ∨ fps[i]!.sync.src1DepKind = 2) ∧
     fps[i]!.sync.src1DepDist = 0 ∧ 0 < i ∧
     vSrc1DramReadsFromWrite fps[i - 1]! fps[i]! = true) → st.rDone (i - 1) = true
  s1EngNe : ∀ i, st.s1Done i = true → fps[i]!.engine = .ne → latestNeCDone fps st i
  s1EngPe : ∀ i, st.s1Done i = true → fps[i]!.engine = .pe → latestPeCDone fps st i
  s1Ext : ∀ i, st.s1Done i = true → ∀ p, fps[i]!.extProducerTask = some p → p < i → st.rDone p = true

private theorem concInv_init (fps : Array VerifiedTaskFootprint) : ConcInv fps initConcState :=
  ⟨(fun m hm => by cases m <;> cases hm),
   (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
   (fun _ _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
   (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
   (fun _ h => by cases h), (fun _ h => by cases h)⟩

private theorem canStartOp_task_lt {fps : Array VerifiedTaskFootprint} {st : ConcState} {m : MicroOp}
    (h : canStartOp fps st m) : m.task < fps.size := by
  cases m <;> exact h.1

private theorem canStartOp_not_done {fps : Array VerifiedTaskFootprint} {st : ConcState} {m : MicroOp}
    (h : canStartOp fps st m) : microOpDone st m = false := by
  cases m <;> exact h.2.1

private theorem s1_inv_step {fps : Array VerifiedTaskFootprint} {st : ConcState} {m : MicroOp}
    (P : ConcState → Nat → Prop)
    (hCan : canStartOp fps st m)
    (hPrev : ∀ i, st.s1Done i = true → P st i)
    (hMono : ∀ i, P st i → P (setMicroOpDone st m) i)
    (hNew : ∀ i, canStartS1 fps st i → P st i) :
    ∀ i, (setMicroOpDone st m).s1Done i = true → P (setMicroOpDone st m) i := by
  intro i hs1
  cases m with
  | s1 t0 =>
    simp only [setMicroOpDone, beq_iff_eq] at hs1
    split at hs1
    · rename_i heq; subst heq; exact hMono i (hNew i hCan)
    · exact hMono i (hPrev i hs1)
  | s2 _ | c _ | r _ => exact hMono i (hPrev i hs1)

private theorem concInv_step {fps : Array VerifiedTaskFootprint} {st st' : ConcState} {m : MicroOp}
    (hInv : ConcInv fps st) (hStep : ConcStep fps st m st') : ConcInv fps st' := by
  cases hStep with
  | step hCan =>
    refine ⟨?_, ?_, ?_, ?_, ?_,
      s1_inv_step (fun s i => src1WaitOk fps s i) hCan hInv.s1Wait (fun _ => src1WaitOk_mono) (fun _ h => h.2.2.1),
      s1_inv_step (fun s i => fps[i]!.sync.src1HandoffNe = true → latestNeCDone fps s i) hCan hInv.s1HoNe
        (fun _ h hho => latestNeCDone_mono (h hho)) (fun _ h => h.2.2.2.1),
      s1_inv_step (fun s i => fps[i]!.sync.src1HandoffPe = true → latestPeCDone fps s i) hCan hInv.s1HoPe
        (fun _ h hho => latestPeCDone_mono (h hho)) (fun _ h => h.2.2.2.2.1),
      s1_inv_step (fun s i => (fps[i]!.sync.hasSrc1Dma = true ∧ (fps[i]!.sync.src1DepKind = 1 ∨ fps[i]!.sync.src1DepKind = 2) ∧
          fps[i]!.sync.src1DepDist = 0 ∧ 0 < i ∧ vSrc1DramReadsFromWrite fps[i - 1]! fps[i]! = true) → s.rDone (i - 1) = true)
        hCan hInv.s1Raw (fun _ h hraw => setMicroOpDone_rDone_mono st m _ (h hraw)) (fun _ h => h.2.2.2.2.2.1),
      s1_inv_step (fun s i => fps[i]!.engine = .ne → latestNeCDone fps s i) hCan hInv.s1EngNe
        (fun _ h hne => latestNeCDone_mono (h hne)) (fun _ h => h.2.2.2.2.2.2.1),
      s1_inv_step (fun s i => fps[i]!.engine = .pe → latestPeCDone fps s i) hCan hInv.s1EngPe
        (fun _ h hpe => latestPeCDone_mono (h hpe)) (fun _ h => h.2.2.2.2.2.2.2.1),
      s1_inv_step (fun s i => ∀ p, fps[i]!.extProducerTask = some p → p < i → s.rDone p = true) hCan hInv.s1Ext
        (fun _ h p hp hpi => setMicroOpDone_rDone_mono st m _ (h p hp hpi)) (fun _ h => h.2.2.2.2.2.2.2.2)⟩
    · intro m' hm'
      by_cases heq : m' = m
      · subst heq; exact canStartOp_task_lt hCan
      · rw [microOpDone_set_ne st heq] at hm'; exact hInv.bound m' hm'
    · intro t hr
      cases m with
      | r t0 =>
        simp only [setMicroOpDone, beq_iff_eq] at hr ⊢
        split at hr
        · rename_i heq; subst heq; exact hCan.2.2
        · exact hInv.rImpC t hr
      | s1 _ | s2 _ | c _ => exact setMicroOpDone_cDone_mono st _ t (hInv.rImpC t hr)
    · intro t hc
      cases m with
      | c t0 =>
        simp only [setMicroOpDone, beq_iff_eq] at hc ⊢
        split at hc
        · rename_i heq; subst heq; exact hCan.2.2.1
        · exact hInv.cImpS1 t hc
      | s1 _ | s2 _ | r _ => exact setMicroOpDone_s1Done_mono st _ t (hInv.cImpS1 t hc)
    · intro t hc
      cases m with
      | c t0 =>
        simp only [setMicroOpDone, beq_iff_eq] at hc ⊢
        split at hc
        · rename_i heq; subst heq; exact hCan.2.2.2.1
        · exact hInv.cImpS2 t hc
      | s1 _ | s2 _ | r _ => exact setMicroOpDone_s2Done_mono st _ t (hInv.cImpS2 t hc)
    · intro t hNe hs2
      cases m with
      | s2 t0 =>
        simp only [setMicroOpDone, beq_iff_eq] at hs2 ⊢
        split at hs2
        · rename_i heq; subst heq; exact hCan.2.2.2.2.2 hNe
        · exact hInv.neS2ImpS1 t hNe hs2
      | s1 _ | c _ | r _ => exact setMicroOpDone_s1Done_mono st _ t (hInv.neS2ImpS1 t hNe hs2)

private theorem concInv_trace {fps : Array VerifiedTaskFootprint} {st0 st1 : ConcState} {tr : List MicroOp}
    (hInv : ConcInv fps st0) (hTr : ConcTrace fps st0 tr st1) : ConcInv fps st1 := by
  induction hTr with
  | nil _ => exact hInv
  | cons hStep _ ih => exact ih (concInv_step hInv hStep)

private theorem concTrace_done_mono {fps : Array VerifiedTaskFootprint} {st0 st1 : ConcState}
    {tr : List MicroOp} (hTr : ConcTrace fps st0 tr st1) {m : MicroOp}
    (hm : microOpDone st0 m = true) : microOpDone st1 m = true := by
  induction hTr with
  | nil _ => exact hm
  | cons hStep _ ih =>
    cases hStep with
    | step _ => exact ih (setMicroOpDone_mono _ _ m hm)

private theorem concTrace_nodup_and_mem {fps : Array VerifiedTaskFootprint}
    {st0 st1 : ConcState} {tr : List MicroOp} (hTr : ConcTrace fps st0 tr st1) :
    tr.Nodup ∧
    (∀ m, m ∈ tr → microOpDone st0 m = false ∧ microOpDone st1 m = true) ∧
    (∀ m, microOpDone st1 m = true → microOpDone st0 m = true ∨ m ∈ tr) := by
  induction hTr with
  | nil st =>
    exact ⟨List.nodup_nil, (fun _ hm => by cases hm), (fun _ hd => Or.inl hd)⟩
  | cons hStep hRest ih =>
    rename_i stA stB stC m0 rest
    cases hStep with
    | step hCan =>
      obtain ⟨hNd, hMem, hDone⟩ := ih
      have hNotDone0 : microOpDone stA m0 = false := canStartOp_not_done hCan
      have hDoneB : microOpDone (setMicroOpDone stA m0) m0 = true := microOpDone_set_self stA m0
      have hNotMemRest : m0 ∉ rest := by
        intro hm
        have hF := (hMem m0 hm).1
        rw [hDoneB] at hF; cases hF
      refine ⟨List.nodup_cons.mpr ⟨hNotMemRest, hNd⟩, ?_, ?_⟩
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨hNotDone0, concTrace_done_mono hRest hDoneB⟩
        · have ⟨hF, hT⟩ := hMem m hm'
          rw [microOpDone_set_ne stA (fun hEq => hNotMemRest (by rw [← hEq]; exact hm'))] at hF
          exact ⟨hF, hT⟩
      · intro m hm
        rcases hDone m hm with hB | hm'
        · by_cases heq : m = m0
          · subst heq; exact Or.inr List.mem_cons_self
          · rw [microOpDone_set_ne stA heq] at hB; exact Or.inl hB
        · exact Or.inr (List.mem_cons_of_mem m0 hm')

-- ============================================================================
-- 3. HappensBefore / HappensBeforeL2 Realization in `ConcState`
-- ============================================================================

private theorem engine_beq_eq {e1 e2 : Engine} (h : (e1 == e2) = true) : e1 = e2 := by
  cases e1 <;> cases e2 <;> first | rfl | cases h

private theorem optNat_beq_eq {o1 o2 : Option Nat} (h : (o1 == o2) = true) : o1 = o2 := by
  cases o1 <;> cases o2 with
  | none => first | rfl | cases h
  | some _ => first | cases h | exact congrArg some (beq_iff_eq.mp h)

private theorem stepHB_elim {fps : Array VerifiedTaskFootprint} {j i : Nat}
    (h : stepHB fps j i = true) :
    j < i ∧ i < fps.size ∧
    ((fps[j]!.engine = .ne ∧ fps[i]!.sync.src1WaitNe5 = true) ∨
     (fps[j]!.engine = .pe ∧ vLatestEngBefore fps .pe i = some j ∧ fps[i]!.sync.src1WaitPe22 = true)) := by
  unfold stepHB at h
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
               Classical.not_not] at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    refine ⟨hc.1, hc.2, ?_⟩
    rcases h with ⟨hNe, hw5⟩ | ⟨⟨hPe, hLp⟩, hw22⟩
    · exact Or.inl ⟨engine_beq_eq hNe, hw5⟩
    · exact Or.inr ⟨engine_beq_eq hPe, optNat_beq_eq hLp, hw22⟩

private theorem stepHBL_elim {fps : Array VerifiedTaskFootprint} {j i : Nat}
    (h : stepHBL fps j i = true) :
    j < i ∧ i < fps.size ∧
    (stepHB fps j i = true ∨
     (fps[i]!.engine = .ne ∧ vLatestEngBefore fps .ne i = some j) ∨
     (fps[i]!.engine = .pe ∧ vLatestEngBefore fps .pe i = some j)) := by
  unfold stepHBL at h
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
               Classical.not_not] at hc
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    refine ⟨hc.1, hc.2, ?_⟩
    rcases h with (hHb | ⟨hNe, hLn⟩) | ⟨hPe, hLp⟩
    · exact Or.inl hHb
    · exact Or.inr (Or.inl ⟨engine_beq_eq hNe, optNat_beq_eq hLn⟩)
    · exact Or.inr (Or.inr ⟨engine_beq_eq hPe, optNat_beq_eq hLp⟩)

private theorem stepHB_imp_rDone_of_src1WaitOk {fps : Array VerifiedTaskFootprint} {st : ConcState}
    {j i : Nat} (hStep : stepHB fps j i = true) (hWait : src1WaitOk fps st i) :
    st.rDone j = true := by
  obtain ⟨hji, _, hDisj⟩ := stepHB_elim hStep
  rcases hDisj with ⟨hNe, hw5⟩ | ⟨_, hLp, hw22⟩
  · exact hWait.1 hw5 j hji hNe
  · have hLat := hWait.2 hw22
    unfold latestPeRDone at hLat; rw [hLp] at hLat; exact hLat

private theorem concInv_hb_of_src1WaitOk {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hHB : HappensBefore fps k i)
    (hWait : src1WaitOk fps st i) : st.rDone k = true := by
  induction hHB with
  | single hStep => exact stepHB_imp_rDone_of_src1WaitOk hStep hWait
  | tail _ hStep ih =>
    exact ih (hInv.s1Wait _ (hInv.cImpS1 _ (hInv.rImpC _ (stepHB_imp_rDone_of_src1WaitOk hStep hWait))))

private theorem concInv_hb_of_s1Done {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hHB : HappensBefore fps k i)
    (hs1 : st.s1Done i = true) : st.rDone k = true :=
  concInv_hb_of_src1WaitOk hInv hHB (hInv.s1Wait i hs1)

private theorem concInv_hbEq_of_rDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k j : Nat} (hEq : HappensBeforeEq fps k j)
    (hr : st.rDone j = true) : st.rDone k = true :=
  hEq.elim (fun h => h ▸ hr) (fun hHB => concInv_hb_of_s1Done hInv hHB (hInv.cImpS1 j (hInv.rImpC j hr)))

private theorem stepHBL_imp_cDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {j i : Nat} (hStep : stepHBL fps j i = true)
    (hWait : src1WaitOk fps st i)
    (hNe : fps[i]!.engine = .ne → latestNeCDone fps st i)
    (hPe : fps[i]!.engine = .pe → latestPeCDone fps st i) :
    st.cDone j = true := by
  obtain ⟨_, _, hDisj⟩ := stepHBL_elim hStep
  rcases hDisj with hHb | ⟨heNe, hLn⟩ | ⟨hePe, hLp⟩
  · exact hInv.rImpC j (stepHB_imp_rDone_of_src1WaitOk hHb hWait)
  · have h := hNe heNe; unfold latestNeCDone at h; rw [hLn] at h; exact h
  · have h := hPe hePe; unfold latestPeCDone at h; rw [hLp] at h; exact h

private theorem concInv_hbl_of_ready {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hHBL : HappensBeforeL2 fps k i)
    (hWait : src1WaitOk fps st i)
    (hNe : fps[i]!.engine = .ne → latestNeCDone fps st i)
    (hPe : fps[i]!.engine = .pe → latestPeCDone fps st i) :
    st.cDone k = true := by
  induction hHBL with
  | single hStep => exact stepHBL_imp_cDone hInv hStep hWait hNe hPe
  | tail _ hStep ih =>
    have hs1 := hInv.cImpS1 _ (stepHBL_imp_cDone hInv hStep hWait hNe hPe)
    exact ih (hInv.s1Wait _ hs1) (hInv.s1EngNe _ hs1) (hInv.s1EngPe _ hs1)

private theorem concInv_hbl_of_s1Done {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hHBL : HappensBeforeL2 fps k i)
    (hs1 : st.s1Done i = true) : st.cDone k = true :=
  concInv_hbl_of_ready hInv hHBL (hInv.s1Wait i hs1) (hInv.s1EngNe i hs1) (hInv.s1EngPe i hs1)

private theorem concInv_hblEq_of_cDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k j : Nat} (hEq : HappensBeforeL2Eq fps k j)
    (hc : st.cDone j = true) : st.cDone k = true :=
  hEq.elim (fun h => h ▸ hc) (fun hHBL => concInv_hbl_of_s1Done hInv hHBL (hInv.cImpS1 j hc))

-- ============================================================================
-- 4. Deliverable 3.1: Deadlock Freedom & Complete Trace Structure
-- ============================================================================

private theorem vLatestEngBefore_lt_local (fps : Array VerifiedTaskFootprint) (eng : Engine) :
    ∀ n j, vLatestEngBefore fps eng n = some j → j < n := by
  intro n
  induction n with
  | zero => intro j h; simp [vLatestEngBefore] at h
  | succ m ih =>
    intro j h
    unfold vLatestEngBefore at h
    cases hget : fps[m]? with
    | none => rw [hget] at h; exact Nat.lt_succ_of_lt (ih j h)
    | some fp =>
      rw [hget] at h; dsimp only at h
      split at h
      · cases h; exact Nat.lt_succ_self m
      · exact Nat.lt_succ_of_lt (ih j h)

private theorem exists_min_incomplete (P : Nat → Prop) :
    ∀ n, (∃ i < n, ¬ P i) → ∃ i < n, ¬ P i ∧ ∀ j < i, P j := by
  intro n
  induction n with
  | zero => intro ⟨_, hi, _⟩; exact absurd hi (Nat.not_lt_zero _)
  | succ m ih =>
    intro ⟨i, hi, hni⟩
    by_cases hprev : ∃ j < m, ¬ P j
    · obtain ⟨j, hjm, hnj, hmin⟩ := ih hprev
      exact ⟨j, Nat.lt_succ_of_lt hjm, hnj, hmin⟩
    · have hall : ∀ j < m, P j := fun j hjm =>
        Classical.byContradiction fun hnj => hprev ⟨j, hjm, hnj⟩
      have hiEq : i = m :=
        (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
          (fun hlt => absurd ⟨i, hlt, hni⟩ hprev) id
      subst hiEq
      exact ⟨i, Nat.lt_succ_self i, hni, hall⟩

/-- Deadlock freedom: for any task list `fps` with valid forward extended-header producers
    (`ExtProducersValid fps`), every reachable state `st` either has all tasks completed or
    has an enabled micro-op `m`. -/
theorem concurrent_deadlock_free
    (fps : Array VerifiedTaskFootprint)
    (_hExt : ExtProducersValid fps)
    (tr : List MicroOp) (st : ConcState)
    (_hTr : ConcTrace fps initConcState tr st) :
    DeadlockFree fps st := by
  unfold DeadlockFree
  by_cases hall : allDone fps.size st
  · exact Or.inl hall
  · right
    have hEx : ∃ i < fps.size,
        ¬ (st.s1Done i = true ∧ st.s2Done i = true ∧ st.cDone i = true ∧ st.rDone i = true) :=
      Classical.byContradiction fun hnone =>
        hall fun i hi => Classical.byContradiction fun hni => hnone ⟨i, hi, hni⟩
    obtain ⟨i, hiSz, hNotDone, hPriorDone⟩ := exists_min_incomplete
      (fun t => st.s1Done t = true ∧ st.s2Done t = true ∧ st.cDone t = true ∧ st.rDone t = true)
      fps.size hEx
    have hAllNeR : allPriorNeRDone fps st i := fun j hj _ => (hPriorDone j hj).2.2.2
    have hLatPeR : latestPeRDone fps st i := by
      unfold latestPeRDone
      cases hlat : vLatestEngBefore fps .pe i with
      | none => trivial
      | some j => exact (hPriorDone j (vLatestEngBefore_lt_local fps .pe i j hlat)).2.2.2
    have hLatNeC : latestNeCDone fps st i := by
      unfold latestNeCDone
      cases hlat : vLatestEngBefore fps .ne i with
      | none => trivial
      | some j => exact (hPriorDone j (vLatestEngBefore_lt_local fps .ne i j hlat)).2.2.1
    have hLatPeC : latestPeCDone fps st i := by
      unfold latestPeCDone
      cases hlat : vLatestEngBefore fps .pe i with
      | none => trivial
      | some j => exact (hPriorDone j (vLatestEngBefore_lt_local fps .pe i j hlat)).2.2.1
    have hW1 : src1WaitOk fps st i := ⟨fun _ => hAllNeR, fun _ => hLatPeR⟩
    have hW2 : src2WaitOk fps st i := ⟨fun _ => hAllNeR, fun _ => hLatPeR⟩
    cases hs1 : st.s1Done i with
    | false =>
      refine ⟨.s1 i, hiSz, hs1, hW1, (fun _ => hLatNeC), (fun _ => hLatPeC), ?_,
        (fun _ => hLatNeC), (fun _ => hLatPeC), fun p _ hpi => (hPriorDone p hpi).2.2.2⟩
      intro hraw; exact (hPriorDone (i - 1) (Nat.sub_lt hraw.2.2.2.1 Nat.zero_lt_one)).2.2.2
    | true =>
      cases hs2 : st.s2Done i with
      | false =>
        refine ⟨.s2 i, hiSz, hs2, hW2, (fun _ => hLatNeC), ?_, (fun _ => hs1)⟩
        intro hraw; exact (hPriorDone (i - 1) (Nat.sub_lt hraw.2.2.2.2.1 Nat.zero_lt_one)).2.2.2
      | true =>
        cases hc : st.cDone i with
        | false =>
          exact ⟨.c i, hiSz, hc, hs1, hs2, (fun _ => hLatNeC), (fun _ => hLatPeC), hW1⟩
        | true =>
          cases hr : st.rDone i with
          | false => exact ⟨.r i, hiSz, hr, hc⟩
          | true => exact False.elim (hNotDone ⟨hs1, hs2, hc, hr⟩)

/-- Any complete concurrent trace (`allDone fps.size stEnd`) is duplicate-free, contains
    exactly all `4 * fps.size` micro-ops for tasks `< fps.size`, and has length `4 * fps.size`. -/
theorem concurrent_complete_trace_structure
    (fps : Array VerifiedTaskFootprint)
    (tr : List MicroOp) (stEnd : ConcState)
    (hTr : ConcTrace fps initConcState tr stEnd)
    (hDone : allDone fps.size stEnd) :
    tr.Nodup ∧ (∀ m, m ∈ tr ↔ m.task < fps.size) ∧ tr.length = 4 * fps.size := by
  have hInvEnd := concInv_trace (concInv_init fps) hTr
  obtain ⟨hNd, hMemDone, hDoneMem⟩ := concTrace_nodup_and_mem hTr
  have hMemIff : ∀ m, m ∈ tr ↔ m.task < fps.size := by
    intro m
    constructor
    · intro hm; exact hInvEnd.bound m (hMemDone m hm).2
    · intro hlt
      have hmDone : microOpDone stEnd m = true := by
        have hd := hDone m.task hlt
        cases m with
        | s1 _ => exact hd.1
        | s2 _ => exact hd.2.1
        | c _ => exact hd.2.2.1
        | r _ => exact hd.2.2.2
      rcases hDoneMem m hmDone with hInit | hm
      · cases m <;> cases hInit
      · exact hm
  have hPerm : tr.Perm (seqTrace fps.size) := by
    rw [List.perm_ext_iff_of_nodup hNd
      ((seqTrace_pairwise_lt fps.size).imp (fun hlt heq => by rw [heq] at hlt; exact Nat.lt_irrefl _ hlt))]
    intro m; rw [hMemIff, seqTrace_mem_iff]
  exact ⟨hNd, hMemIff, hPerm.length_eq.trans (seqTrace_length fps.size)⟩

-- ============================================================================
-- 5. Deliverable 3.2: Concurrent Race Freedom & BAR 3 Coherence
-- ============================================================================

private theorem rDone_imp_all_microOps_done {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k : Nat} (hr : st.rDone k = true) (m : MicroOp) (hm : m.task = k) :
    microOpDone st m = true := by
  cases m with
  | s1 t => cases hm; exact hInv.cImpS1 t (hInv.rImpC t hr)
  | s2 t => cases hm; exact hInv.cImpS2 t (hInv.rImpC t hr)
  | c t => cases hm; exact hInv.rImpC t hr
  | r t => cases hm; exact hr

private theorem concTrace_split {fps : Array VerifiedTaskFootprint}
    {st0 st2 : ConcState} {l1 l2 : List MicroOp}
    (h : ConcTrace fps st0 (l1 ++ l2) st2) :
    ∃ st1, ConcTrace fps st0 l1 st1 ∧ ConcTrace fps st1 l2 st2 := by
  induction l1 generalizing st0 with
  | nil => exact ⟨st0, ConcTrace.nil _, h⟩
  | cons _ _ ih =>
    cases h with
    | cons hStep hRest =>
      obtain ⟨stMid, h1, h2⟩ := ih hRest
      exact ⟨stMid, ConcTrace.cons hStep h1, h2⟩

/-- In any concurrent trace from `initConcState`, if `HappensBefore fps k i`, then whenever `.r i`
    executes at any split `tr = trPre ++ .r i :: trSuf`, every micro-op `m` of task `k` has
    already completed before `.r i` and therefore cannot appear in `trSuf`. -/
theorem concTrace_hb_all_before_r
    {fps : Array VerifiedTaskFootprint} {tr : List MicroOp} {stEnd : ConcState}
    (hTr : ConcTrace fps initConcState tr stEnd)
    {k i : Nat} (hHB : HappensBefore fps k i)
    (m : MicroOp) (hm : m.task = k) :
    ∀ (trPre trSuf : List MicroOp), tr = trPre ++ .r i :: trSuf → m ∉ trSuf := by
  intro trPre trSuf hEq
  subst hEq
  obtain ⟨stA, hPre, hTail⟩ := concTrace_split hTr
  cases hTail with
  | cons hStep hSuf =>
    cases hStep with
    | step hCanR =>
      have hInvA := concInv_trace (concInv_init fps) hPre
      have hRK := concInv_hb_of_s1Done hInvA hHB (hInvA.cImpS1 i hCanR.2.2)
      have hMDoneB := setMicroOpDone_mono stA (.r i) m (rDone_imp_all_microOps_done hInvA hRK m hm)
      intro hInSuf
      have hMFalse := ((concTrace_nodup_and_mem hSuf).2.1 m hInSuf).1
      rw [hMDoneB] at hMFalse; cases hMFalse

private theorem rDone_imp_l2AccessDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k : Nat} (hr : st.rDone k = true) (a : VerifiedL2Access) :
    l2AccessDone fps st k a := by
  unfold l2AccessDone; split
  · exact hr
  · exact hInv.rImpC k hr

private theorem rDone_imp_dramAccessDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k : Nat} (hr : st.rDone k = true) (a : VerifiedDramAccess) :
    dramAccessDone st k a :=
  rDone_imp_all_microOps_done hInv hr (dramAccessOp k a) (by unfold dramAccessOp; cases a.port <;> rfl)

private theorem waitPe22_imp_rDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} {flag : Bool}
    (hBar : flag = true ∧ ∃ j, vLatestEngBefore fps .pe i = some j ∧ HappensBeforeEq fps k j)
    (hWait : flag = true → latestPeRDone fps st i) :
    st.rDone k = true := by
  rcases hBar with ⟨hw22, j, hlat, hEq⟩
  have hLat := hWait hw22
  unfold latestPeRDone at hLat; rw [hlat] at hLat
  exact concInv_hbEq_of_rDone hInv hEq hLat

private theorem waitNe5_imp_rDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} {flag : Bool} (hki : k < i)
    (hBar : flag = true ∧ (fps[k]!.engine = .ne ∨ ∃ j < i, fps[j]!.engine = .ne ∧ HappensBeforeEq fps k j))
    (hWait : flag = true → allPriorNeRDone fps st i) :
    st.rDone k = true := by
  rcases hBar with ⟨hw5, hNe | ⟨j, hji, hjNe, hEq⟩⟩
  · exact hWait hw5 k hki hNe
  · exact concInv_hbEq_of_rDone hInv hEq (hWait hw5 j hji hjNe)

private theorem dramRaw_imp_rDone_of_s1 {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hki : k < i)
    (hBar : DramRawBarrier fps k i)
    (hS1 : canStartS1 fps st i ∨ st.s1Done i = true) :
    st.rDone k = true := by
  rcases hBar with ⟨hhas, hkind, hdist, hraw, hEq⟩
  have hiPos : 0 < i := Nat.lt_of_le_of_lt (Nat.zero_le k) hki
  have hrPrev : st.rDone (i - 1) = true :=
    hS1.elim (fun hCan => hCan.2.2.2.2.2.1 ⟨hhas, hkind, hdist, hiPos, hraw⟩)
             (fun hDone => hInv.s1Raw i hDone ⟨hhas, hkind, hdist, hiPos, hraw⟩)
  exact concInv_hbEq_of_rDone hInv hEq hrPrev

private theorem hb_imp_rDone_of_s1_or_c {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hHB : HappensBefore fps k i)
    (hReady : canStartS1 fps st i ∨ canStartC fps st i ∨ st.s1Done i = true) :
    st.rDone k = true := by
  rcases hReady with hS1 | hC | hDone
  · exact concInv_hb_of_src1WaitOk hInv hHB hS1.2.2.1
  · exact concInv_hb_of_src1WaitOk hInv hHB hC.2.2.2.2.2.2
  · exact concInv_hb_of_s1Done hInv hHB hDone

private theorem hbl_imp_cDone_of_s1_or_c {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k i : Nat} (hHBL : HappensBeforeL2 fps k i)
    (hReady : canStartS1 fps st i ∨ canStartC fps st i ∨ st.s1Done i = true) :
    st.cDone k = true := by
  rcases hReady with hS1 | hC | hDone
  · exact concInv_hbl_of_ready hInv hHBL hS1.2.2.1 hS1.2.2.2.2.2.2.1 hS1.2.2.2.2.2.2.2.1
  · exact concInv_hbl_of_ready hInv hHBL hC.2.2.2.2.2.2 hC.2.2.2.2.1 hC.2.2.2.2.2.1
  · exact concInv_hbl_of_s1Done hInv hHBL hDone

private theorem l2AccessStartOp_ready {fps : Array VerifiedTaskFootprint} {st : ConcState}
    {i : Nat} {b : VerifiedL2Access}
    (hCan : canStartOp fps st (l2AccessStartOp i b))
    (hNotPeS2 : ¬ (fps[i]!.engine = .pe ∧ (b.role = .src2Stage ∨ b.role = .src2L2))) :
    canStartS1 fps st i ∨ canStartC fps st i ∨ st.s1Done i = true := by
  unfold l2AccessStartOp at hCan
  cases hb : b.role with
  | src1Stage | src1L2 => rw [hb] at hCan; exact Or.inl hCan
  | resStage | resL2 => rw [hb] at hCan; exact Or.inr (Or.inl hCan)
  | src2Stage =>
    rw [hb] at hCan
    cases heng : fps[i]!.engine with
    | pe => exact absurd ⟨heng, Or.inl hb⟩ hNotPeS2
    | ne => exact Or.inr (Or.inr (hCan.2.2.2.2.2 heng))
  | src2L2 =>
    rw [hb] at hCan
    cases heng : fps[i]!.engine with
    | pe => exact absurd ⟨heng, Or.inr hb⟩ hNotPeS2
    | ne => exact Or.inr (Or.inr (hCan.2.2.2.2.2 heng))

private theorem dramAccessOp_ready {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {i : Nat} {b : VerifiedDramAccess}
    (hCan : canStartOp fps st (dramAccessOp i b))
    (hNotPeS2 : ¬ (fps[i]!.engine = .pe ∧ b.port = .src2Dma)) :
    canStartS1 fps st i ∨ st.s1Done i = true := by
  unfold dramAccessOp at hCan
  cases hp : b.port with
  | src1Dma | kernel | lut => rw [hp] at hCan; exact Or.inl hCan
  | resDma => rw [hp] at hCan; exact Or.inr (hInv.cImpS1 i hCan.2.2)
  | src2Dma =>
    rw [hp] at hCan
    cases heng : fps[i]!.engine with
    | pe => exact absurd ⟨heng, hp⟩ hNotPeS2
    | ne => exact Or.inr (hCan.2.2.2.2.2 heng)

private theorem mem_toList_getElem! {α : Type} [Inhabited α] {arr : Array α} {x : α}
    (h : x ∈ arr.toList) : ∃ idx, idx < arr.size ∧ arr[idx]! = x := by
  obtain ⟨idx, hidx, hx⟩ := List.mem_iff_getElem.mp h
  have hsz : idx < arr.size := Array.length_toList ▸ hidx
  exact ⟨idx, hsz, by rw [getElem!_pos _ idx hsz]; exact hx⟩

/-- Concurrent race-freedom and BAR 3 scratch coherence: whenever `verifyProgramHazards fps = .ok ()`
    and `ExtProducersValid fps`, every reachable concurrent state satisfies `NoL2DataRace`,
    `NoDramDataRace`, and `NoStaleScratchRead`. -/
theorem concurrent_race_free
    (fps : Array VerifiedTaskFootprint)
    (hHaz : verifyProgramHazards fps = .ok ())
    (hExt : ExtProducersValid fps)
    (tr : List MicroOp) (st : ConcState)
    (hTr : ConcTrace fps initConcState tr st) :
    NoL2DataRace fps st ∧ NoDramDataRace fps st ∧ NoStaleScratchRead fps := by
  have hInv : ConcInv fps st := concInv_trace (concInv_init fps) hTr
  refine ⟨?_, ?_, ?_⟩
  -- 1. NoL2DataRace
  · intro k i hki hiSz a ha b hb hWr hOv hCan
    obtain ⟨ia, hia', ha'⟩ := mem_toList_getElem! ha
    obtain ⟨ib, hib', hb'⟩ := mem_toList_getElem! hb
    have hOrd := verifyProgramHazards_l2_ordered_of_overlap fps hHaz k i hki hiSz ia ib hia' hib'
      (ha' ▸ hb' ▸ hWr) (ha' ▸ hb' ▸ hOv)
    rw [ha', hb'] at hOrd
    unfold L2Ordered at hOrd
    dsimp only at hOrd
    split at hOrd
    · rename_i hs2
      have hCanS2 : canStartS2 fps st i := by
        rcases hs2.2 with hr | hr <;> simpa [l2AccessStartOp, canStartOp, hr] using hCan
      rcases hOrd with hW22 | hW5 | hS2k | ⟨_, _, har, hNotRes, hHoDisj, j, hLat, hEq⟩
      · exact rDone_imp_l2AccessDone hInv (waitPe22_imp_rDone hInv hW22 hCanS2.2.2.1.2) a
      · exact rDone_imp_l2AccessDone hInv (waitNe5_imp_rDone hInv hki hW5 hCanS2.2.2.1.1) a
      · rcases hS2k with ⟨hPrevPe, hhas, hkind, hdist, hEq⟩
        have hrPrev := hCanS2.2.2.2.2.1 ⟨hs2.1, hhas, hkind, hdist, Nat.lt_of_le_of_lt (Nat.zero_le k) hki, hPrevPe⟩
        exact rDone_imp_l2AccessDone hInv (concInv_hbEq_of_rDone hInv hEq hrPrev) a
      · have hNotMb : fps[k]!.isMultiBatch = false := by
          cases hmb : fps[k]!.isMultiBatch with
          | false => rfl
          | true => exact absurd (Or.inr ⟨har, hmb⟩) hNotRes
        unfold l2AccessDone; rw [har, hNotMb]
        simp only [show (L2AccessRole.resL2 == L2AccessRole.resStage) = false from rfl,
          Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
        rcases hHoDisj with ⟨hb1, _⟩ | ⟨_, h2⟩
        · rcases hs2.2 with h | h <;> (rw [hb1] at h; cases h)
        · have hLatC := hCanS2.2.2.2.1 h2
          unfold latestNeCDone at hLatC; rw [hLat] at hLatC
          exact concInv_hblEq_of_cDone hInv hEq hLatC
    · rename_i hs2
      split at hOrd
      · rename_i hst
        have hCanS1 : canStartS1 fps st i := by simpa [l2AccessStartOp, canStartOp, hst.1] using hCan
        rcases hOrd with hW5 | hW22
        · exact rDone_imp_l2AccessDone hInv (waitNe5_imp_rDone hInv hki hW5 hCanS1.2.2.1.1) a
        · exact rDone_imp_l2AccessDone hInv (waitPe22_imp_rDone hInv hW22 hCanS1.2.2.1.2) a
      · split at hOrd
        · exact rDone_imp_l2AccessDone hInv (hb_imp_rDone_of_s1_or_c hInv hOrd (l2AccessStartOp_ready hCan hs2)) a
        · rename_i haRes
          have hNotRes : (a.role == .resStage || (a.role == .resL2 && fps[k]!.isMultiBatch)) = false := by
            cases har : a.role
            case resStage => exact absurd (Or.inl har) haRes
            case resL2 =>
              cases hmb : fps[k]!.isMultiBatch
              · rfl
              · exact absurd (Or.inr ⟨har, hmb⟩) haRes
            all_goals rfl
          unfold l2AccessDone
          simp only [hNotRes, Bool.false_eq_true, ↓reduceIte]
          rcases hOrd with hHbl | ⟨_, _, _, hHo2Disj, j, hLat, hEq⟩ | ⟨_, _, _, hbS1L2, hHoPe, j, hLat, hEq⟩
          · exact hbl_imp_cDone_of_s1_or_c hInv hHbl (l2AccessStartOp_ready hCan hs2)
          · rcases hHo2Disj with ⟨hb1, hHo1⟩ | ⟨hb2, hHo2⟩
            · have hCanS1 : canStartS1 fps st i := by simpa [l2AccessStartOp, canStartOp, hb1] using hCan
              have hLatC := hCanS1.2.2.2.1 hHo1
              unfold latestNeCDone at hLatC; rw [hLat] at hLatC
              exact concInv_hblEq_of_cDone hInv hEq hLatC
            · have hCanS2 : canStartS2 fps st i := by simpa [l2AccessStartOp, canStartOp, hb2] using hCan
              have hLatC := hCanS2.2.2.2.1 hHo2
              unfold latestNeCDone at hLatC; rw [hLat] at hLatC
              exact concInv_hblEq_of_cDone hInv hEq hLatC
          · have hCanS1 : canStartS1 fps st i := by simpa [l2AccessStartOp, canStartOp, hbS1L2] using hCan
            have hLatC := hCanS1.2.2.2.2.1 hHoPe
            unfold latestPeCDone at hLatC; rw [hLat] at hLatC
            exact concInv_hblEq_of_cDone hInv hEq hLatC
  -- 2. NoDramDataRace
  · intro k i hki hiSz a ha b hb hRes hWr hOv hCan
    obtain ⟨ia, hia', ha'⟩ := mem_toList_getElem! ha
    obtain ⟨ib, hib', hb'⟩ := mem_toList_getElem! hb
    have hOrd := verifyProgramHazards_dram_ordered_of_overlap fps hHaz k i hki hiSz ia ib hia' hib'
      (ha' ▸ hb' ▸ hRes) (ha' ▸ hb' ▸ hWr) (ha' ▸ hb' ▸ hOv)
    rw [ha', hb'] at hOrd
    unfold DramOrdered at hOrd
    dsimp only at hOrd
    split at hOrd
    · rename_i hkern
      obtain ⟨_, p, hp, hEq⟩ := hOrd
      have hCanS1 : canStartS1 fps st i := by simpa [dramAccessOp, canStartOp, hkern] using hCan
      exact rDone_imp_dramAccessDone hInv
        (concInv_hbEq_of_rDone hInv hEq (hCanS1.2.2.2.2.2.2.2.2 p hp (hExt i hiSz p hp))) a
    · split at hOrd
      · rename_i hne1
        have hCanS1 : canStartS1 fps st i := by simpa [dramAccessOp, canStartOp, hne1.2] using hCan
        rcases hOrd.2 with hHb | hRaw
        · exact rDone_imp_dramAccessDone hInv (concInv_hb_of_src1WaitOk hInv hHb hCanS1.2.2.1) a
        · exact rDone_imp_dramAccessDone hInv (dramRaw_imp_rDone_of_s1 hInv hki hRaw (Or.inl hCanS1)) a
      · split at hOrd
        · rename_i hpe2
          have hCanS2 : canStartS2 fps st i := by simpa [dramAccessOp, canStartOp, hpe2.2] using hCan
          rcases hOrd with hS2k | hW22 | hW5
          · rcases hS2k with ⟨hPrevPe, hhas, hkind, hdist, hEq⟩
            have hrPrev := hCanS2.2.2.2.2.1 ⟨hpe2.1, hhas, hkind, hdist, Nat.lt_of_le_of_lt (Nat.zero_le k) hki, hPrevPe⟩
            exact rDone_imp_dramAccessDone hInv (concInv_hbEq_of_rDone hInv hEq hrPrev) a
          · exact rDone_imp_dramAccessDone hInv (waitPe22_imp_rDone hInv hW22 hCanS2.2.2.1.2) a
          · exact rDone_imp_dramAccessDone hInv (waitNe5_imp_rDone hInv hki hW5 hCanS2.2.2.1.1) a
        · rename_i hpe2
          have hS1Ready := dramAccessOp_ready hInv hCan hpe2
          have hR : canStartS1 fps st i ∨ canStartC fps st i ∨ st.s1Done i = true :=
            hS1Ready.elim Or.inl (fun h => Or.inr (Or.inr h))
          split at hOrd
          · rcases hOrd with hHb | hRaw
            · exact rDone_imp_dramAccessDone hInv (hb_imp_rDone_of_s1_or_c hInv hHb hR) a
            · exact rDone_imp_dramAccessDone hInv (dramRaw_imp_rDone_of_s1 hInv hki hRaw hS1Ready) a
          · exact rDone_imp_dramAccessDone hInv (hb_imp_rDone_of_s1_or_c hInv hOrd hR) a
  -- 3. NoStaleScratchRead
  · intro i hiSz b hb hSc hRd
    obtain ⟨ib, hib', hb'⟩ := mem_toList_getElem! hb
    have hCoh := verifyProgramHazards_scratch_coherence fps hHaz i hiSz ib hib'
      (hb' ▸ hSc) (hb' ▸ hRd)
    rw [hb'] at hCoh
    refine ⟨?_, hCoh⟩
    intro x hxLo hxHi
    obtain ⟨p, hpLt, ia, hia, haRes, haPort, haWr, hCov, hOv, _⟩ :=
      verifyProgramHazards_scratch_read_covered fps hHaz i hiSz ib hib' x
        (hb' ▸ hSc) (hb' ▸ hRd) (hb' ▸ hxLo) (hb' ▸ hxHi)
    have haMem : fps[p]!.dramAccesses[ia]! ∈ fps[p]!.dramAccesses.toList := by
      rw [getElem!_pos _ ia hia, List.mem_iff_getElem]
      exact ⟨ia, Array.length_toList.symm ▸ hia, rfl⟩
    exact ⟨p, hpLt, fps[p]!.dramAccesses[ia]!, haMem, haRes, haPort, haWr, hCov, hb' ▸ hOv⟩

-- ============================================================================
-- 6. Deliverable 3.3: Mazurkiewicz Trace Serializability
-- ============================================================================

private def countInv : List MicroOp → Nat
  | [] => 0
  | x :: xs => (xs.filter (fun y => y.seqIdx.blt x.seqIdx)).length + countInv xs

private theorem countInv_eq_zero_iff_pairwise :
    ∀ l : List MicroOp, countInv l = 0 ↔ l.Pairwise (fun a b => a.seqIdx ≤ b.seqIdx)
  | [] => by simp [countInv]
  | x :: xs => by
    simp only [countInv, Nat.add_eq_zero_iff, List.length_eq_zero_iff, List.filter_eq_nil_iff,
               Nat.blt_eq, Nat.not_lt, List.pairwise_cons, countInv_eq_zero_iff_pairwise]

private theorem exists_adj_inversion :
    ∀ l : List MicroOp, 0 < countInv l →
      ∃ pre a b suf, l = pre ++ a :: b :: suf ∧ b.seqIdx < a.seqIdx
  | [] => fun h => absurd h (Nat.lt_irrefl 0)
  | [_] => fun h => absurd h (Nat.lt_irrefl 0)
  | x :: y :: rest => fun h => by
    by_cases hxy : y.seqIdx < x.seqIdx
    · exact ⟨[], x, y, rest, rfl, hxy⟩
    · have hle : x.seqIdx ≤ y.seqIdx := Nat.le_of_not_lt hxy
      by_cases hrest : 0 < countInv (y :: rest)
      · obtain ⟨pre, a, b, suf, heq, hlt⟩ := exists_adj_inversion (y :: rest) hrest
        exact ⟨x :: pre, a, b, suf, congrArg (x :: ·) heq, hlt⟩
      · have hpw : (y :: rest).Pairwise (fun a b => a.seqIdx ≤ b.seqIdx) :=
          (countInv_eq_zero_iff_pairwise _).mp (Nat.eq_zero_of_not_pos hrest)
        have hpwFull : (x :: y :: rest).Pairwise (fun a b => a.seqIdx ≤ b.seqIdx) :=
          List.Pairwise.cons (fun z hz =>
            (List.mem_cons.mp hz).elim (· ▸ hle)
              (fun hmem => Nat.le_trans hle ((List.pairwise_cons.mp hpw).1 z hmem))) hpw
        rw [(countInv_eq_zero_iff_pairwise _).mpr hpwFull] at h
        exact absurd h (Nat.lt_irrefl 0)

private theorem countInv_swap (pre suf : List MicroOp) (a b : MicroOp) (hlt : b.seqIdx < a.seqIdx) :
    countInv (pre ++ b :: a :: suf) + 1 = countInv (pre ++ a :: b :: suf) := by
  induction pre with
  | nil =>
    simp only [List.nil_append, countInv]
    have hba : a.seqIdx.blt b.seqIdx = false := by
      cases h : a.seqIdx.blt b.seqIdx
      · rfl
      · exact absurd (Nat.lt_trans hlt (Nat.blt_eq.mp h)) (Nat.lt_irrefl _)
    have hab : b.seqIdx.blt a.seqIdx = true := Nat.blt_eq.mpr hlt
    simp only [List.filter_cons, hba, hab, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    rw [Nat.add_assoc, Nat.add_right_comm _ (countInv suf) 1, Nat.add_left_comm]
  | cons x xs ih =>
    simp only [List.cons_append, countInv]
    have hFiltLen :
        ((xs ++ b :: a :: suf).filter (fun y => y.seqIdx.blt x.seqIdx)).length =
        ((xs ++ a :: b :: suf).filter (fun y => y.seqIdx.blt x.seqIdx)).length :=
      ((List.Perm.append_left xs (List.Perm.swap a b suf)).filter _).length_eq
    rw [hFiltLen, Nat.add_assoc, ih]

private theorem list_eq_of_pairwise_lt_same_mem :
    ∀ (l1 l2 : List MicroOp),
      l1.Pairwise (fun a b => a.seqIdx < b.seqIdx) →
      l2.Pairwise (fun a b => a.seqIdx < b.seqIdx) →
      (∀ m, m ∈ l1 ↔ m ∈ l2) →
      l1 = l2
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, hMem => nomatch (hMem y).mpr List.mem_cons_self
  | x :: _, [], _, _, hMem => nomatch (hMem x).mp List.mem_cons_self
  | x :: xs, y :: ys, h1, h2, hMem => by
    have ⟨hxAll, hxsPw⟩ := List.pairwise_cons.mp h1
    have ⟨hyAll, hysPw⟩ := List.pairwise_cons.mp h2
    have hxy : x = y := by
      rcases List.mem_cons.mp ((hMem x).mp List.mem_cons_self) with rfl | hxYs
      · rfl
      · rcases List.mem_cons.mp ((hMem y).mpr List.mem_cons_self) with rfl | hyXs
        · rfl
        · exact absurd (Nat.lt_trans (hxAll y hyXs) (hyAll x hxYs)) (Nat.lt_irrefl _)
    subst hxy
    refine congrArg (x :: ·) (list_eq_of_pairwise_lt_same_mem xs ys hxsPw hysPw fun m => ⟨?_, ?_⟩)
    · intro hm
      have hne : m ≠ x := fun hEq => Nat.lt_irrefl _ (hEq ▸ hxAll m hm)
      exact (List.mem_cons.mp ((hMem m).mp (List.mem_cons_of_mem x hm))).elim (absurd · hne) id
    · intro hm
      have hne : m ≠ x := fun hEq => Nat.lt_irrefl _ (hEq ▸ hyAll m hm)
      exact (List.mem_cons.mp ((hMem m).mpr (List.mem_cons_of_mem x hm))).elim (absurd · hne) id

private theorem microOpsConflict_symm {fps : Array VerifiedTaskFootprint} {m1 m2 : MicroOp}
    (h : MicroOpsConflict fps m1 m2) : MicroOpsConflict fps m2 m1 := by
  rcases h with ⟨heq, hnot⟩ | ⟨hne, hL2 | hDram⟩
  · exact Or.inl ⟨heq.symm, fun h12 => hnot (h12.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h2, h1⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h2, h1⟩))⟩
  · rcases hL2 with ⟨h1, h2, a, ha, b, hb, ht1, ht2, hwr, hov⟩
    exact Or.inr ⟨hne.symm, Or.inl ⟨h2, h1, b, hb, a, ha, ht2, ht1, hwr.symm, vIntervalsOverlap_symm _ _ _ _ ▸ hov⟩⟩
  · rcases hDram with ⟨h1, h2, a, ha, b, hb, hop1, hop2, hres, hwr, hov⟩
    exact Or.inr ⟨hne.symm, Or.inr ⟨h2, h1, b, hb, a, ha, hop2, hop1, hres.symm, hwr.symm, vIntervalsOverlap_symm _ _ _ _ ▸ hov⟩⟩

/-- Strict index-order relation: whenever `a` and `b` appear in `l`, `a` appears before `b`. -/
private def InOrder (l : List MicroOp) (a b : MicroOp) : Prop :=
  ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i] = a → l[j] = b → i < j

private theorem not_inOrder_adj_rev (pre suf : List MicroOp) (a b : MicroOp)
    (hOrd : InOrder (pre ++ a :: b :: suf) b a) : False := by
  have hi : pre.length < (pre ++ a :: b :: suf).length := by simp
  have hj : pre.length + 1 < (pre ++ a :: b :: suf).length := by simp
  have hlt := hOrd (pre.length + 1) pre.length hj hi (by simp) (by simp)
  exact Nat.not_lt_of_ge (Nat.le_succ _) hlt

private theorem nat_cases_around (n k : Nat) :
    k < n ∨ k = n ∨ k = n + 1 ∨ n + 1 < k := by
  rcases Nat.lt_trichotomy k n with hlt | heq | hgt
  · exact Or.inl hlt
  · exact Or.inr (Or.inl heq)
  · rcases Nat.lt_or_eq_of_le hgt with hlt2 | heq2
    · exact Or.inr (Or.inr (Or.inr hlt2))
    · exact Or.inr (Or.inr (Or.inl heq2.symm))

private theorem getElem_swap_tail {α : Type} (a b : α) (suf : List α) {d : Nat}
    (h2 : 2 ≤ d) (h1 : d < (a :: b :: suf).length) (h2' : d < (b :: a :: suf).length) :
    (a :: b :: suf)[d]'h1 = (b :: a :: suf)[d]'h2' := by
  match d, h2 with | _ + 2, _ => rfl

private theorem inOrder_swap_of_ne_pair (pre suf : List MicroOp) (a b x y : MicroOp)
    (hOrd : InOrder (pre ++ a :: b :: suf) x y)
    (hNe : ¬ (x = a ∧ y = b)) :
    InOrder (pre ++ b :: a :: suf) x y := by
  intro i j hi hj hxi hyj
  let n := pre.length
  let mapIdx (k : Nat) : Nat := if k = n then n + 1 else if k = n + 1 then n else k
  have hLen : (pre ++ b :: a :: suf).length = (pre ++ a :: b :: suf).length := by simp
  have hMapLt : ∀ k, k < (pre ++ b :: a :: suf).length → mapIdx k < (pre ++ a :: b :: suf).length := by
    intro k hk; dsimp only [mapIdx]
    split
    · simp [n]
    · split
      · simp [n]
      · exact hLen ▸ hk
  have hMapGet : ∀ k (hk : k < (pre ++ b :: a :: suf).length),
      (pre ++ a :: b :: suf)[mapIdx k]'(hMapLt k hk) = (pre ++ b :: a :: suf)[k]'hk := by
    intro k hk; dsimp only [mapIdx]
    rcases nat_cases_around n k with hlt | rfl | rfl | hgt
    · have h1 : k ≠ n := Nat.ne_of_lt hlt
      have h2 : k ≠ n + 1 := Nat.ne_of_lt (Nat.lt_succ_of_lt hlt)
      simp only [h1, h2, ↓reduceIte]
      rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
    · simp [n]
    · simp [n]
    · have h1 : k ≠ n := Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self n) hgt)
      have h2 : k ≠ n + 1 := Nat.ne_of_gt hgt
      simp only [h1, h2, ↓reduceIte]
      have hge : n ≤ k := Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self n) hgt)
      rw [List.getElem_append_right hge, List.getElem_append_right hge]
      exact getElem_swap_tail a b suf (Nat.le_sub_of_add_le' hgt) _ _
  have hOrdMap : mapIdx i < mapIdx j :=
    hOrd (mapIdx i) (mapIdx j) (hMapLt i hi) (hMapLt j hj)
      ((hMapGet i hi).trans hxi) ((hMapGet j hj).trans hyj)
  have hMapEq : ∀ k, (k < n → mapIdx k = k) ∧ (k = n → mapIdx k = n + 1) ∧
      (k = n + 1 → mapIdx k = n) ∧ (n + 1 < k → mapIdx k = k) := fun k =>
    ⟨fun h => by dsimp only [mapIdx]; rw [ite_eq_right (Nat.ne_of_lt h), ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_lt h))],
     fun h => by dsimp only [mapIdx]; rw [ite_eq_left h],
     fun h => by dsimp only [mapIdx]; rw [ite_eq_right (h ▸ Nat.ne_of_gt (Nat.lt_succ_self n)), ite_eq_left h],
     fun h => by dsimp only [mapIdx]; rw [ite_eq_right (Nat.ne_of_gt (Nat.lt_trans (Nat.lt_succ_self n) h)), ite_eq_right (Nat.ne_of_gt h)]⟩
  rcases nat_cases_around n i with hi1 | hi2 | hi3 | hi4 <;>
    rcases nat_cases_around n j with hj1 | hj2 | hj3 | hj4
  · rw [(hMapEq i).1 hi1, (hMapEq j).1 hj1] at hOrdMap; exact hOrdMap
  · exact hj2 ▸ hi1
  · exact hj3 ▸ Nat.lt_succ_of_lt hi1
  · exact Nat.lt_trans (Nat.lt_succ_of_lt hi1) hj4
  · rw [(hMapEq i).2.1 hi2, (hMapEq j).1 hj1] at hOrdMap
    exact absurd (Nat.lt_trans hOrdMap hj1) (Nat.not_lt_of_ge (Nat.le_succ n))
  · rw [(hMapEq i).2.1 hi2, (hMapEq j).2.1 hj2] at hOrdMap; exact absurd hOrdMap (Nat.lt_irrefl _)
  · rw [(hMapEq i).2.1 hi2, (hMapEq j).2.2.1 hj3] at hOrdMap; exact absurd hOrdMap (Nat.not_lt_of_ge (Nat.le_succ n))
  · exact hi2 ▸ Nat.lt_trans (Nat.lt_succ_self n) hj4
  · rw [(hMapEq i).2.2.1 hi3, (hMapEq j).1 hj1] at hOrdMap; exact absurd (Nat.lt_trans hOrdMap hj1) (Nat.lt_irrefl _)
  · exfalso; exact hNe ⟨by rw [← hxi]; subst hi3; simp [n], by rw [← hyj]; subst hj2; simp [n]⟩
  · rw [(hMapEq i).2.2.1 hi3, (hMapEq j).2.2.1 hj3] at hOrdMap; exact absurd hOrdMap (Nat.lt_irrefl _)
  · exact hi3 ▸ hj4
  · rw [(hMapEq i).2.2.2 hi4, (hMapEq j).1 hj1] at hOrdMap
    exact absurd (Nat.lt_trans hi4 (Nat.lt_trans hOrdMap hj1)) (Nat.not_lt_of_ge (Nat.le_succ n))
  · rw [(hMapEq i).2.2.2 hi4, (hMapEq j).2.1 hj2] at hOrdMap; exact absurd (Nat.lt_trans hi4 hOrdMap) (Nat.lt_irrefl _)
  · rw [(hMapEq i).2.2.2 hi4, (hMapEq j).2.2.1 hj3] at hOrdMap
    exact absurd (Nat.lt_trans hi4 hOrdMap) (Nat.not_lt_of_ge (Nat.le_succ n))
  · rw [(hMapEq i).2.2.2 hi4, (hMapEq j).2.2.2 hj4] at hOrdMap; exact hOrdMap

private theorem traceEquiv_of_conflict_ordered
    (fps : Array VerifiedTaskFootprint) :
    ∀ k (tr : List MicroOp),
      countInv tr = k →
      tr.Nodup →
      (∀ m, m ∈ tr ↔ m.task < fps.size) →
      (∀ m1 m2, MicroOpsConflict fps m1 m2 → m1.seqIdx < m2.seqIdx → InOrder tr m1 m2) →
      TraceEquiv fps tr (seqTrace fps.size) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro tr hInvEq hNd hMem hConfOrd
    cases k with
    | zero =>
      have hPwLe := (countInv_eq_zero_iff_pairwise tr).mp hInvEq
      have hPwLt : tr.Pairwise (fun a b => a.seqIdx < b.seqIdx) := by
        have hNe := List.pairwise_iff_getElem.mp hNd
        rw [List.pairwise_iff_getElem] at hPwLe ⊢
        intro i j hi hj hij
        exact Nat.lt_of_le_of_ne (hPwLe i j hi hj hij)
          (fun h => hNe i j hi hj hij (microOp_seqIdx_inj h))
      rw [list_eq_of_pairwise_lt_same_mem tr (seqTrace fps.size) hPwLt (seqTrace_pairwise_lt fps.size)
        (fun m => (hMem m).trans (seqTrace_mem_iff fps.size m).symm)]
      exact TraceEquiv.refl _
    | succ k' =>
      obtain ⟨pre, a, b, suf, hTrEq, hbaLt⟩ := exists_adj_inversion tr (hInvEq ▸ Nat.zero_lt_succ k')
      have hNoConf : ¬ MicroOpsConflict fps a b := fun hConf =>
        not_inOrder_adj_rev pre suf a b (hTrEq ▸ hConfOrd b a (microOpsConflict_symm hConf) hbaLt)
      let tr' := pre ++ b :: a :: suf
      have hStep : TraceSwapStep fps tr tr' := hTrEq ▸ TraceSwapStep.swap pre suf a b hNoConf
      have hCountLt : countInv tr' < k' + 1 := by
        have hSwap := countInv_swap pre suf a b hbaLt
        rw [← hTrEq, hInvEq] at hSwap
        exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_of_eq hSwap)
      have hPerm : tr'.Perm tr := hTrEq ▸ List.Perm.append_left pre (List.Perm.swap a b suf)
      have hConfOrd' : ∀ m1 m2, MicroOpsConflict fps m1 m2 → m1.seqIdx < m2.seqIdx → InOrder tr' m1 m2 :=
        fun m1 m2 hC hLt => inOrder_swap_of_ne_pair pre suf a b m1 m2 (hTrEq ▸ hConfOrd m1 m2 hC hLt)
          (fun ⟨h1, h2⟩ => hNoConf (h1 ▸ h2 ▸ hC))
      exact TraceEquiv.head hStep
        (ih (countInv tr') hCountLt tr' rfl (hPerm.nodup_iff.mpr hNd) (fun m => hPerm.mem_iff.trans (hMem m)) hConfOrd')

private theorem evalMicroTrace_append {σ : Type} (sem : MicroOp → σ → Except String σ) :
    ∀ (l1 l2 : List MicroOp) (s : σ),
      evalMicroTrace sem (l1 ++ l2) s = (evalMicroTrace sem l1 s >>= evalMicroTrace sem l2)
  | [], _, _ => rfl
  | m :: ms, l2, s => by
    simp only [List.cons_append, evalMicroTrace]
    cases sem m s with
    | error _ => rfl
    | ok s' => exact evalMicroTrace_append sem ms l2 s'

private theorem evalMicroTrace_two {σ : Type} (sem : MicroOp → σ → Except String σ)
    (a b : MicroOp) (s : σ) :
    evalMicroTrace sem [a, b] s = (sem a s >>= sem b) := by
  simp only [evalMicroTrace, bind, Except.bind]
  cases sem a s with
  | error _ => rfl
  | ok s' => dsimp only; cases sem b s' <;> rfl

private theorem evalMicroTrace_swap {σ : Type} {fps : Array VerifiedTaskFootprint}
    {sem : MicroOp → σ → Except String σ} (hFR : FootprintRespecting fps sem)
    {tr1 tr2 : List MicroOp} (hSwap : TraceSwapStep fps tr1 tr2) (s0 : σ) :
    evalMicroTrace sem tr1 s0 = evalMicroTrace sem tr2 s0 := by
  cases hSwap with
  | swap pre suf a b hNoConf =>
    rw [evalMicroTrace_append, evalMicroTrace_append]
    cases evalMicroTrace sem pre s0 with
    | error _ => rfl
    | ok s1 =>
      change evalMicroTrace sem ([a, b] ++ suf) s1 = evalMicroTrace sem ([b, a] ++ suf) s1
      rw [evalMicroTrace_append, evalMicroTrace_append, evalMicroTrace_two, evalMicroTrace_two, hFR a b hNoConf s1]

private theorem evalMicroTrace_of_traceEquiv {σ : Type} {fps : Array VerifiedTaskFootprint}
    {sem : MicroOp → σ → Except String σ} (hFR : FootprintRespecting fps sem)
    {tr1 tr2 : List MicroOp} (hEq : TraceEquiv fps tr1 tr2) (s0 : σ) :
    evalMicroTrace sem tr1 s0 = evalMicroTrace sem tr2 s0 := by
  induction hEq with
  | refl _ => rfl
  | head hStep _ ih => exact (evalMicroTrace_swap hFR hStep s0).trans ih

private theorem concTrace_snoc {fps : Array VerifiedTaskFootprint}
    {st0 st1 st2 : ConcState} {tr : List MicroOp} {m : MicroOp}
    (hPre : ConcTrace fps st0 tr st1) (hStep : ConcStep fps st1 m st2) :
    ConcTrace fps st0 (tr ++ [m]) st2 := by
  induction hPre with
  | nil _ => exact ConcTrace.cons hStep (ConcTrace.nil _)
  | cons hS _ ih => exact ConcTrace.cons hS (ih hStep)

private theorem concTrace_inOrder_of_step_guard {fps : Array VerifiedTaskFootprint}
    {st0 st1 : ConcState} {tr : List MicroOp} (hTr : ConcTrace fps st0 tr st1)
    {m1 m2 : MicroOp}
    (hGuard : ∀ stA stB trPre trSuf,
      ConcTrace fps st0 trPre stA →
      ConcStep fps stA m2 stB →
      ConcTrace fps stB trSuf st1 →
      tr = trPre ++ m2 :: trSuf →
      microOpDone stA m1 = true) :
    InOrder tr m1 m2 := by
  have hAux : ∀ {sA sB : ConcState} {l : List MicroOp} (hSub : ConcTrace fps sA l sB)
      (hEnd : sB = st1)
      (trPre : List MicroOp) (hPre : ConcTrace fps st0 trPre sA) (hEq : tr = trPre ++ l),
      InOrder l m1 m2 := by
    intro sA sB l hSub
    induction hSub with
    | nil _ => intro _ _ _ _ _ _ hi; cases hi
    | @cons s0 s1 s2 m rest hStep hRest ih =>
      intro hEnd trPre hPre hEq i j hi hj hxi hyj
      subst hEnd
      cases i with
      | zero =>
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero] at hxi hyj
          subst hxi; subst hyj
          cases hStep with
          | step hCan =>
            have hD := hGuard s0 _ trPre rest hPre (ConcStep.step hCan) hRest hEq
            rw [canStartOp_not_done hCan] at hD; cases hD
        | succ j' => exact Nat.zero_lt_succ j'
      | succ i' =>
        cases j with
        | zero =>
          exfalso
          simp only [List.getElem_cons_zero] at hyj; subst hyj
          have hDoneS0 := hGuard s0 s1 trPre rest hPre hStep hRest hEq
          cases hStep with
          | step _ =>
            have hDoneS1 := setMicroOpDone_mono s0 m m1 hDoneS0
            have hInRest : m1 ∈ rest := hxi ▸ List.getElem_mem (Nat.lt_of_succ_lt_succ hi)
            have hFalse := ((concTrace_nodup_and_mem hRest).2.1 m1 hInRest).1
            rw [hDoneS1] at hFalse; cases hFalse
        | succ j' =>
          exact Nat.succ_lt_succ (ih rfl (trPre ++ [m]) (concTrace_snoc hPre hStep)
            (by simpa [List.append_assoc] using hEq) i' j'
            (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (by simpa using hxi) (by simpa using hyj))
  exact hAux hTr rfl [] (ConcTrace.nil st0) rfl

private theorem inOrder_trans {l : List MicroOp} {a b c : MicroOp}
    (hbMem : b ∈ l) (h1 : InOrder l a b) (h2 : InOrder l b c) : InOrder l a c := by
  intro i k hi hk hai hck
  obtain ⟨j, hj, hbj⟩ := List.mem_iff_getElem.mp hbMem
  exact Nat.lt_trans (h1 i j hi hj hai hbj) (h2 j k hj hk hbj hck)

private theorem l2OpTouches_done_of_l2AccessDone {fps : Array VerifiedTaskFootprint} {st : ConcState}
    (hInv : ConcInv fps st) {k : Nat} {a : VerifiedL2Access} {m : MicroOp}
    (hmTask : m.task = k) (hT : l2OpTouches fps m a) (hDone : l2AccessDone fps st k a) :
    microOpDone st m = true := by
  unfold l2AccessDone at hDone
  cases ha : a.role <;> cases m
  all_goals simp [l2OpTouches, ha] at hT
  all_goals
    simp [MicroOp.task] at hmTask; subst hmTask
    try simp only [ha, hT, show (L2AccessRole.resStage == L2AccessRole.resStage) = true from rfl,
      show (L2AccessRole.resL2 == L2AccessRole.resL2) = true from rfl,
      show (L2AccessRole.resL2 == L2AccessRole.resStage) = false from rfl,
      Bool.true_or, Bool.false_or, Bool.true_and, Bool.and_true, ↓reduceIte] at hDone
    (try split at hDone) <;> first
      | exact hDone
      | exact hInv.rImpC _ hDone
      | exact hInv.cImpS1 _ hDone
      | exact hInv.cImpS2 _ hDone
      | exact hInv.cImpS1 _ (hInv.rImpC _ hDone)
      | exact hInv.cImpS2 _ (hInv.rImpC _ hDone)

private theorem l2StartOp_le_touched {fps : Array VerifiedTaskFootprint}
    {tr : List MicroOp} {stEnd : ConcState}
    (hTr : ConcTrace fps initConcState tr stEnd)
    {i : Nat} {b : VerifiedL2Access} {m2 : MicroOp}
    (hm2Task : m2.task = i) (hT2 : l2OpTouches fps m2 b) :
    l2AccessStartOp i b = m2 ∨ InOrder tr (l2AccessStartOp i b) m2 := by
  have hS1C : ∀ t, InOrder tr (.s1 t) (.c t) := fun _ =>
    concTrace_inOrder_of_step_guard hTr fun _ _ _ _ _ hStep _ _ => by
      cases hStep with | step hCan => exact hCan.2.2.1
  have hS2C : ∀ t, InOrder tr (.s2 t) (.c t) := fun _ =>
    concTrace_inOrder_of_step_guard hTr fun _ _ _ _ _ hStep _ _ => by
      cases hStep with | step hCan => exact hCan.2.2.2.1
  have hCR : ∀ t, InOrder tr (.c t) (.r t) := fun _ =>
    concTrace_inOrder_of_step_guard hTr fun _ _ _ _ _ hStep _ _ => by
      cases hStep with | step hCan => exact hCan.2.2
  unfold l2AccessStartOp
  cases hb : b.role <;> cases m2 <;> simp [l2OpTouches, hb] at hT2 <;>
    (simp [MicroOp.task] at hm2Task; subst hm2Task)
  · exact Or.inl rfl
  · exact Or.inr (hS1C _)
  · exact Or.inl rfl
  · exact Or.inr (hS2C _)
  · exact Or.inl rfl
  · exact Or.inr (hS1C _)
  · exact Or.inl rfl
  · exact Or.inr (hS2C _)
  · exact Or.inl rfl
  · exact Or.inr (hCR _)
  · exact Or.inl rfl
  · exact Or.inr (hCR _)

private theorem hazOk_of_two_tasks {fps : Array VerifiedTaskFootprint}
    (hHaz : fps.size ≤ 1 ∨ verifyProgramHazards fps = .ok ())
    {t1 t2 : Nat} (hlt : t1 < t2) (ht2 : t2 < fps.size) :
    verifyProgramHazards fps = .ok () :=
  hHaz.elim (fun hLe =>
    absurd (Nat.lt_of_lt_of_le (Nat.succ_lt_succ (Nat.lt_of_le_of_lt (Nat.zero_le t1) hlt)) ht2)
      (Nat.not_lt_of_ge hLe)) id

/-- Mazurkiewicz trace serializability: every complete concurrent execution trace of a
    verified program (`verifyProgramHazards fps = .ok ()` or `fps.size ≤ 1`, with
    `ExtProducersValid fps`) is Mazurkiewicz trace-equivalent to `seqTrace fps.size`, and
    evaluates identically under every `FootprintRespecting` semantics. -/
theorem concurrent_trace_serializable
    (fps : Array VerifiedTaskFootprint)
    (hHaz : fps.size ≤ 1 ∨ verifyProgramHazards fps = .ok ())
    (hExt : ExtProducersValid fps)
    (tr : List MicroOp) (stEnd : ConcState)
    (hTr : ConcTrace fps initConcState tr stEnd)
    (hDone : allDone fps.size stEnd) :
    TraceEquiv fps tr (seqTrace fps.size) ∧
    ∀ {σ : Type} (sem : MicroOp → σ → Except String σ),
      FootprintRespecting fps sem →
      ∀ (s0 : σ), evalMicroTrace sem tr s0 = evalMicroTrace sem (seqTrace fps.size) s0 := by
  obtain ⟨hNd, hMem, _⟩ := concurrent_complete_trace_structure fps tr stEnd hTr hDone
  have hConfOrd : ∀ m1 m2, MicroOpsConflict fps m1 m2 → m1.seqIdx < m2.seqIdx → InOrder tr m1 m2 := by
    intro m1 m2 hConf hLt
    rcases hConf with ⟨hSameTask, hNotS1S2⟩ | ⟨hDiffTask, hL2 | hDram⟩
    -- Case 1: same task (`m1.task = m2.task`, not `(s1, s2)` or `(s2, s1)`)
    · apply concTrace_inOrder_of_step_guard hTr
      intro sA _ _ _ hPre hStep _ _
      have hInv := concInv_trace (concInv_init fps) hPre
      cases hStep with
      | step hCan =>
        have hPhLt : m1.phase < m2.phase := by
          unfold MicroOp.seqIdx at hLt; rw [hSameTask] at hLt
          exact Nat.lt_of_add_lt_add_left hLt
        cases m1 <;> cases m2 <;> simp only [MicroOp.task, MicroOp.phase] at hSameTask hPhLt
        all_goals subst hSameTask
        all_goals first
          | exact absurd hPhLt (Nat.not_lt_of_ge (Nat.le_refl _))
          | exact absurd hPhLt (Nat.not_lt_of_ge (Nat.zero_le _))
          | exact absurd hPhLt (Nat.not_lt_of_ge (Nat.le_succ _))
          | exact absurd hPhLt (Nat.not_lt_of_ge (Nat.le_trans (Nat.le_succ _) (Nat.le_succ _)))
          | exact absurd (Or.inl ⟨rfl, rfl⟩) hNotS1S2
          | exact hCan.2.2.1
          | exact hInv.cImpS1 _ hCan.2.2
          | exact hCan.2.2.2.1
          | exact hInv.cImpS2 _ hCan.2.2
          | exact hCan.2.2
    -- Case 2: distinct tasks, L2 conflict
    · rcases hL2 with ⟨_, hm2Sz, a, ha, b, hb, hT1, hT2, hWr, hOv⟩
      have hTaskLt := microOp_task_lt_of_seqIdx_lt hDiffTask hLt
      have hHazOk := hazOk_of_two_tasks hHaz hTaskLt hm2Sz
      have hOrdStart : InOrder tr m1 (l2AccessStartOp m2.task b) :=
        concTrace_inOrder_of_step_guard hTr fun sA _ _ _ hPre hStep _ _ => by
          cases hStep with
          | step hCan =>
            exact l2OpTouches_done_of_l2AccessDone (concInv_trace (concInv_init fps) hPre) rfl hT1
              ((concurrent_race_free fps hHazOk hExt _ sA hPre).1 m1.task m2.task hTaskLt hm2Sz a ha b hb hWr hOv hCan)
      rcases l2StartOp_le_touched hTr rfl hT2 with hEq | hStartLt
      · rwa [hEq] at hOrdStart
      · exact inOrder_trans (by rw [hMem]; unfold l2AccessStartOp; cases b.role <;> exact hm2Sz) hOrdStart hStartLt
    -- Case 3: distinct tasks, DRAM conflict
    · rcases hDram with ⟨_, hm2Sz, a, ha, b, hb, hOp1, hOp2, hRes, hWr, hOv⟩
      have hTaskLt := microOp_task_lt_of_seqIdx_lt hDiffTask hLt
      have hHazOk := hazOk_of_two_tasks hHaz hTaskLt hm2Sz
      exact concTrace_inOrder_of_step_guard hTr fun sA _ _ _ hPre hStep _ _ => by
        cases hStep with
        | step hCan =>
          have haDone := (concurrent_race_free fps hHazOk hExt _ sA hPre).2.1
            m1.task m2.task hTaskLt hm2Sz a ha b hb hRes hWr hOv (hOp2 ▸ hCan)
          simpa [dramAccessDone, ← hOp1] using haDone
  have hEquiv := traceEquiv_of_conflict_ordered fps (countInv tr) tr rfl hNd hMem hConfOrd
  exact ⟨hEquiv, fun sem hFR s0 => evalMicroTrace_of_traceEquiv hFR hEquiv s0⟩

-- ============================================================================
-- 7. Deliverable 3.4: Concrete Byte-Level Memory Model Non-Vacuity
-- ============================================================================

private theorem byteInL2_disjoint_of_no_conflict
    {fps : Array VerifiedTaskFootprint} (hIntra : IntraTaskS1S2Disjoint fps)
    {m1 m2 : MicroOp} (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {addr : Nat} {w1 w2 : Bool} (hAtLeastOneWrite : w1 = true ∨ w2 = true)
    (h1 : ByteInL2Footprint fps m1 w1 addr) (h2 : ByteInL2Footprint fps m2 w2 addr) : False := by
  rcases h1 with ⟨hm1Sz, a, ha, hT1, hW1, haLo, haHi⟩
  rcases h2 with ⟨hm2Sz, b, hb, hT2, hW2, hbLo, hbHi⟩
  have hWr : a.isWrite = true ∨ b.isWrite = true :=
    hAtLeastOneWrite.elim (fun h => Or.inl (hW1.elim (fun hc => by rw [h] at hc; cases hc) id))
                          (fun h => Or.inr (hW2.elim (fun hc => by rw [h] at hc; cases hc) id))
  have hOv := vIntervalsOverlap_of_witness a.lo a.hi b.lo b.hi ⟨addr, haLo, haHi, hbLo, hbHi⟩
  by_cases hSame : m1.task = m2.task
  · have hS1S2 : (m1.phase = 0 ∧ m2.phase = 1) ∨ (m1.phase = 1 ∧ m2.phase = 0) :=
      Classical.byContradiction fun hnot => hNoConf (Or.inl ⟨hSame, hnot⟩)
    rcases hS1S2 with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · cases m1 <;> cases m2 <;> simp [MicroOp.phase, MicroOp.task] at hp1 hp2 hSame
      subst hSame
      rw [(hIntra _ hm1Sz).1 a ha b hb hT1 hT2 hWr] at hOv; cases hOv
    · cases m1 <;> cases m2 <;> simp [MicroOp.phase, MicroOp.task] at hp1 hp2 hSame
      subst hSame
      rw [vIntervalsOverlap_symm, (hIntra _ hm1Sz).1 b hb a ha hT2 hT1 hWr.symm] at hOv; cases hOv
  · exact hNoConf (Or.inr ⟨hSame, Or.inl ⟨hm1Sz, hm2Sz, a, ha, b, hb, hT1, hT2, hWr, hOv⟩⟩)

private theorem byteInDram_disjoint_of_no_conflict
    {fps : Array VerifiedTaskFootprint} (hIntra : IntraTaskS1S2Disjoint fps)
    {m1 m2 : MicroOp} (hNoConf : ¬ MicroOpsConflict fps m1 m2)
    {res : BarResource} {addr : Nat} {w1 w2 : Bool} (hAtLeastOneWrite : w1 = true ∨ w2 = true)
    (h1 : ByteInDramFootprint fps m1 w1 res addr) (h2 : ByteInDramFootprint fps m2 w2 res addr) : False := by
  rcases h1 with ⟨hm1Sz, a, ha, hOp1, hRes1, hW1, haLo, haHi⟩
  rcases h2 with ⟨hm2Sz, b, hb, hOp2, hRes2, hW2, hbLo, hbHi⟩
  have hWr : a.isWrite = true ∨ b.isWrite = true :=
    hAtLeastOneWrite.elim (fun h => Or.inl (hW1.elim (fun hc => by rw [h] at hc; cases hc) id))
                          (fun h => Or.inr (hW2.elim (fun hc => by rw [h] at hc; cases hc) id))
  have hOv := vIntervalsOverlap_of_witness a.lo a.hi b.lo b.hi ⟨addr, haLo, haHi, hbLo, hbHi⟩
  by_cases hSame : m1.task = m2.task
  · have hS1S2 : (m1.phase = 0 ∧ m2.phase = 1) ∨ (m1.phase = 1 ∧ m2.phase = 0) :=
      Classical.byContradiction fun hnot => hNoConf (Or.inl ⟨hSame, hnot⟩)
    rcases hS1S2 with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
    · cases m1 <;> cases m2 <;> simp [MicroOp.phase, MicroOp.task] at hp1 hp2 hSame
      subst hSame
      rw [(hIntra _ hm1Sz).2 a ha b hb hOp1 hOp2 (hRes1.trans hRes2.symm) hWr] at hOv; cases hOv
    · cases m1 <;> cases m2 <;> simp [MicroOp.phase, MicroOp.task] at hp1 hp2 hSame
      subst hSame
      rw [vIntervalsOverlap_symm, (hIntra _ hm1Sz).2 b hb a ha hOp2 hOp1 (hRes2.trans hRes1.symm) hWr.symm] at hOv; cases hOv
  · exact hNoConf (Or.inr ⟨hSame, Or.inr ⟨hm1Sz, hm2Sz, a, ha, b, hb, hOp1, hOp2,
      hRes1.trans hRes2.symm, hWr, hOv⟩⟩)

/-- Any concrete byte-level `ByteMicroOpSem` over `ByteMemState` satisfies `FootprintRespecting fps`
    (non-vacuity witness for `FootprintRespecting`). -/
theorem byteMemSem_footprintRespecting
    (fps : Array VerifiedTaskFootprint)
    (hIntra : IntraTaskS1S2Disjoint fps)
    (b : ByteMicroOpSem fps) :
    FootprintRespecting fps b.toSem := by
  intro m1 m2 hNoConf s
  simp only [ByteMicroOpSem.toSem, bind, Except.bind, Except.ok.injEq]
  have hRead12 := b.readDeps m1 s (b.step m2 s)
    (fun a ha => (b.l2Frame m2 s a (fun hw2 => byteInL2_disjoint_of_no_conflict hIntra hNoConf (Or.inr rfl) ha hw2)).symm)
    (fun r a ha => (b.dramFrame m2 s r a (fun hw2 => byteInDram_disjoint_of_no_conflict hIntra hNoConf (Or.inr rfl) ha hw2)).symm)
  have hRead21 := b.readDeps m2 s (b.step m1 s)
    (fun a ha => (b.l2Frame m1 s a (fun hw1 => byteInL2_disjoint_of_no_conflict hIntra hNoConf (Or.inl rfl) hw1 ha)).symm)
    (fun r a ha => (b.dramFrame m1 s r a (fun hw1 => byteInDram_disjoint_of_no_conflict hIntra hNoConf (Or.inl rfl) hw1 ha)).symm)
  have hL2Eq : ∀ addr, (b.step m2 (b.step m1 s)).l2 addr = (b.step m1 (b.step m2 s)).l2 addr := by
    intro addr
    by_cases hw1 : ByteInL2Footprint fps m1 true addr
    · rw [b.l2Frame m2 (b.step m1 s) addr (fun hw2 => byteInL2_disjoint_of_no_conflict hIntra hNoConf (Or.inl rfl) hw1 hw2)]
      exact hRead12.1 addr hw1
    · by_cases hw2 : ByteInL2Footprint fps m2 true addr
      · rw [b.l2Frame m1 (b.step m2 s) addr hw1]; exact (hRead21.1 addr hw2).symm
      · rw [b.l2Frame m2 (b.step m1 s) addr hw2, b.l2Frame m1 s addr hw1,
            b.l2Frame m1 (b.step m2 s) addr hw1, b.l2Frame m2 s addr hw2]
  have hDramEq : ∀ res addr,
      (b.step m2 (b.step m1 s)).readDram res addr = (b.step m1 (b.step m2 s)).readDram res addr := by
    intro res addr
    by_cases hw1 : ByteInDramFootprint fps m1 true res addr
    · rw [b.dramFrame m2 (b.step m1 s) res addr (fun hw2 => byteInDram_disjoint_of_no_conflict hIntra hNoConf (Or.inl rfl) hw1 hw2)]
      exact hRead12.2 res addr hw1
    · by_cases hw2 : ByteInDramFootprint fps m2 true res addr
      · rw [b.dramFrame m1 (b.step m2 s) res addr hw1]; exact (hRead21.2 res addr hw2).symm
      · rw [b.dramFrame m2 (b.step m1 s) res addr hw2, b.dramFrame m1 s res addr hw1,
            b.dramFrame m1 (b.step m2 s) res addr hw1, b.dramFrame m2 s res addr hw2]
  cases h1 : b.step m2 (b.step m1 s) with
  | mk l2A scA sfA kA =>
    cases h2 : b.step m1 (b.step m2 s) with
    | mk l2B scB sfB kB =>
      congr 1
      · funext a; have := hL2Eq a; rw [h1, h2] at this; exact this
      · funext a; have := hDramEq .scratch a; rw [h1, h2] at this; exact this
      · funext i a; have := hDramEq (.surface i "") a; rw [h1, h2] at this; exact this
      · funext a; have := hDramEq .kernel a; rw [h1, h2] at this; exact this

-- ============================================================================
-- 8. Deliverable 3.5: `compileAneProgram_verifyFootprints`
-- ============================================================================

private theorem checkRange_ok_cs {lo hi : Nat} {f : Nat → Except String Unit}
    (h : checkRange lo hi f = .ok ()) :
    ∀ i, lo ≤ i → i < hi → f i = .ok () := by
  intro i hlo hhi
  have haux : ∀ d lo, d = hi - lo → checkRange lo hi f = .ok () → lo ≤ i → i < hi → f i = .ok () := by
    intro d
    induction d with
    | zero =>
      intro lo hd _ hlo' hhi'
      exact absurd (Nat.lt_of_le_of_lt hlo' hhi') (Nat.not_lt_of_ge (Nat.le_of_sub_eq_zero hd.symm))
    | succ r ih =>
      intro lo hd hchk hlo' hhi'
      have hlt : lo < hi := Nat.lt_of_le_of_lt hlo' hhi'
      unfold checkRange at hchk
      simp only [hlt, ↓reduceDIte] at hchk
      cases hflo : f lo with
      | error _ => rw [hflo] at hchk; cases hchk
      | ok u =>
        cases u; rw [hflo] at hchk
        rcases Nat.lt_or_eq_of_le hlo' with hgt | hEq
        · have hd' : r = hi - (lo + 1) := by
            rw [Nat.sub_add_eq, ← hd, Nat.add_sub_cancel]
          exact ih (lo + 1) hd' hchk hgt hhi'
        · subst hEq; exact hflo
  exact haux (hi - lo) lo rfl h hlo hhi

/-- Extracting all structural S5 guarantees directly from `verifyHwxTasksWithFootprints`. -/
theorem verifyHwxTasksWithFootprints_props
    (hwx : ByteArray) (info : HwxInfo)
    (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint)
    (hOk : verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps)) :
    fps.size = summary.total ∧
    ExtProducersValid fps ∧
    verifyProgramHazards fps = .ok () := by
  unfold verifyHwxTasksWithFootprints at hOk
  obtain ⟨_, _, hOk⟩ := except_bind_ok hOk
  obtain ⟨tasks, _, hOk⟩ := except_bind_ok hOk
  extract_lets -underBinder +onlyGivenNames jpMax at hOk
  have ⟨_, hOk⟩ := except_ite_prop_throw_ok hOk
  dsimp -zeta only [jpMax] at hOk
  extract_lets -underBinder +onlyGivenNames jpK at hOk
  have ⟨_, hOk⟩ : ∃ kb, jpK kb = .ok (summary, fps) := by
    cases hk : info.kernelSection with
    | none => rw [hk] at hOk; exact ⟨none, hOk⟩
    | some _ => rw [hk] at hOk; obtain ⟨kb, _, h⟩ := except_bind_ok hOk; exact ⟨kb, h⟩
  dsimp -zeta only [jpK] at hOk
  obtain ⟨stLoop, _, hOk⟩ := except_bind_ok hOk
  extract_lets -underBinder +onlyGivenNames jpT0 at hOk
  have ⟨hTotNe0, hOk⟩ := except_ite_throw_ok hOk
  dsimp -zeta only [jpT0] at hOk
  extract_lets -underBinder +onlyGivenNames jpSz at hOk
  have ⟨hSzMatch, hOk⟩ := except_ite_throw_ok hOk
  dsimp -zeta only [jpSz] at hOk
  simp only [Bool.true_and, beq_eq_false_iff_ne, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hTotNe0 hSzMatch
  have hGt0 : 0 < stLoop.2.2.2.2.2.2.2.2.2.2.2.size :=
    Nat.pos_of_ne_zero (hSzMatch.1 ▸ hTotNe0)
  have hCondHaz : (stLoop.2.2.2.2.2.2.2.2.2.2.2.size == tasks.size &&
      stLoop.2.2.2.2.2.2.2.2.2.2.2.size > 0) = true := by
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    exact ⟨hSzMatch.2, hGt0⟩
  simp only [hCondHaz, ↓reduceIte] at hOk
  obtain ⟨⟨⟩, hHaz, hOk⟩ := except_bind_ok hOk
  obtain ⟨⟨⟩, hExtChk, hOk⟩ := except_bind_ok hOk
  obtain ⟨⟨⟩, _, hPure⟩ := except_bind_ok hOk
  cases hPure
  refine ⟨hSzMatch.1, ?_, hHaz⟩
  intro i hi p hp
  have hiOk := checkRange_ok_cs hExtChk i (Nat.zero_le i) hi
  rw [hp] at hiOk
  dsimp only at hiOk
  split at hiOk
  · assumption
  · cases hiOk

private theorem syncAndEmit_verified (mp : Vane.Machine.MachineProgram) (cm : CompiledMachineProgram)
    (h : syncAndEmit mp = .ok cm) :
    verifyHwxTasksSummary cm.hwx cm.info true = .ok cm.verifySummary := by
  unfold syncAndEmit at h
  obtain ⟨_, _, h⟩ := except_bind_ok h
  obtain ⟨_, _, h⟩ := except_bind_ok h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, hVer, h⟩ := except_bind_ok h
    have ⟨_, h⟩ := except_ite_throw_ok h
    cases h; exact hVer
  · obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, hVer, h⟩ := except_bind_ok h
    have ⟨_, h⟩ := except_ite_throw_ok h
    cases h; exact hVer

private theorem finalizeAneCompile_cm_eq
    {aneIn a aneOut : AneProgram} {c cm : CompiledMachineProgram}
    (h : finalizeAneCompile aneIn a c = .ok (aneOut, cm)) : cm = c := by
  unfold finalizeAneCompile at h
  extract_lets -underBinder +onlyGivenNames jp1 at h
  have hTail : jp1 () = .ok (aneOut, cm) → cm = c := by
    intro hOk
    dsimp -zeta only [jp1] at hOk
    obtain ⟨_, _, hOk⟩ := except_bind_ok hOk
    obtain ⟨_, _, hOk⟩ := except_bind_ok hOk
    obtain ⟨_, _, hOk⟩ := except_bind_ok hOk
    split at hOk
    · obtain ⟨_, _, hOk⟩ := except_bind_ok hOk; cases hOk; rfl
    · split at hOk
      · obtain ⟨_, _, hOk⟩ := except_bind_ok hOk; cases hOk; rfl
      · split at hOk
        · obtain ⟨_, _, hOk⟩ := except_bind_ok hOk; cases hOk; rfl
        · simp [throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at hOk
  split at h
  · obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨_, _, h⟩ := except_bind_ok h
    exact hTail h
  · exact hTail h

private theorem forIn_list_inv {α β : Type} (P : β → Prop)
    (f : α → β → Except String (ForInStep β))
    (hStep : ∀ x a b, P a → f x a = .ok (.yield b) → P b)
    (hDone : ∀ x a b, P a → f x a = .ok (.done b) → P b) :
    ∀ (l : List α) (init res : β), P init → forIn l init f = .ok res → P res
  | [], _, _, hInit, h => by rw [List.forIn_nil] at h; cases h; exact hInit
  | x :: xs, init, res, hInit, h => by
    rw [List.forIn_cons] at h
    obtain ⟨step, hfx, hRest⟩ := except_bind_ok h
    cases step with
    | done _ => cases hRest; exact hDone x init res hInit hfx
    | yield b => exact forIn_list_inv P f hStep hDone xs b res (hStep x init b hInit hfx) hRest

private theorem forIn_range_inv {β : Type} (P : β → Prop)
    (r : Std.Legacy.Range) (f : Nat → β → Except String (ForInStep β))
    (hStep : ∀ x a b, P a → f x a = .ok (.yield b) → P b)
    (hDone : ∀ x a b, P a → f x a = .ok (.done b) → P b)
    (init res : β) (hInit : P init) (h : forIn r init f = .ok res) : P res := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  exact forIn_list_inv P f hStep hDone _ init res hInit h

private theorem compileAneProgram_verified
    (aneProg : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm)) :
    verifyHwxTasksSummary cm.hwx cm.info true = .ok cm.verifySummary := by
  unfold compileAneProgram at h
  obtain ⟨aneSplit, _, h⟩ := except_bind_ok h
  cases stripMode with
  | off =>
    obtain ⟨mp, _, h⟩ := except_bind_ok h
    obtain ⟨c, hSync, hFin⟩ := except_bind_ok h
    rw [finalizeAneCompile_cm_eq hFin]; exact syncAndEmit_verified mp c hSync
  | fixed _ =>
    obtain ⟨_, _, h⟩ := except_bind_ok h
    obtain ⟨mp, _, h⟩ := except_bind_ok h
    obtain ⟨c, hSync, hFin⟩ := except_bind_ok h
    rw [finalizeAneCompile_cm_eq hFin]; exact syncAndEmit_verified mp c hSync
  | auto =>
    dsimp -zeta only at h
    extract_lets -underBinder +onlyGivenNames unstrippedMpRes jpAuto at h
    have hAuto : jpAuto () = .ok (aneOut, cm) →
        verifyHwxTasksSummary cm.hwx cm.info true = .ok cm.verifySummary := by
      intro hA
      dsimp -zeta only [jpAuto] at hA
      extract_lets -underBinder +onlyGivenNames jpFallback at hA
      have hFallback : jpFallback () = .ok (aneOut, cm) →
          verifyHwxTasksSummary cm.hwx cm.info true = .ok cm.verifySummary := by
        intro hf
        dsimp -zeta only [jpFallback] at hf
        obtain ⟨mp, _, hf⟩ := except_bind_ok hf
        obtain ⟨c, hSync, hFin⟩ := except_bind_ok hf
        rw [finalizeAneCompile_cm_eq hFin]; exact syncAndEmit_verified mp c hSync
      split at hA
      · dsimp only at hA
        split at hA
        · split at hA
          · obtain ⟨loopRes, hLoop, hAfter⟩ := except_bind_ok hA
            have hInvLoop : ∀ res, loopRes.2 = some res →
                verifyHwxTasksSummary res.2.hwx res.2.info true = .ok res.2.verifySummary :=
              forIn_range_inv
                (P := fun st : Nat × Option (AneProgram × CompiledMachineProgram) =>
                  ∀ res, st.2 = some res →
                    verifyHwxTasksSummary res.2.hwx res.2.info true = .ok res.2.verifySummary)
                _ _
                (fun _ a b hPa hf => by
                  split at hf
                  · cases hf
                  · split at hf
                    · rename_i res hAtt
                      cases hf; intro r hr; cases hr
                      obtain ⟨_, _, hAtt⟩ := except_bind_ok hAtt
                      obtain ⟨mp, _, hAtt⟩ := except_bind_ok hAtt
                      obtain ⟨c, hSync, hPure⟩ := except_bind_ok hAtt
                      cases hPure; exact syncAndEmit_verified mp c hSync
                    · split at hf
                      · split at hf
                        · cases hf
                        · cases hf; exact hPa
                      · cases hf)
                (fun _ a b hPa hf => by
                  split at hf
                  · cases hf; exact hPa
                  · split at hf
                    · cases hf
                    · split at hf
                      · split at hf
                        · cases hf; exact hPa
                        · cases hf
                      · cases hf; exact hPa)
                _ _ (fun _ hc => by cases hc) hLoop
            split at hAfter
            · rename_i res hSome
              split at hAfter
              · rename_i final hFin
                cases hAfter; rw [finalizeAneCompile_cm_eq hFin]; exact hInvLoop res hSome
              · exact hFallback hAfter
            · exact hFallback hAfter
          · exact hFallback hA
        · exact hFallback hA
      · split at hA
        · split at hA
          · split at hA
            · split at hA
              · split at hA
                · rename_i c hSync
                  split at hA
                  · rename_i final hFin
                    cases hA; rw [finalizeAneCompile_cm_eq hFin]; exact syncAndEmit_verified _ c hSync
                  · exact hFallback hA
                · exact hFallback hA
              · exact hFallback hA
            · exact hFallback hA
          · exact hFallback hA
        · exact hFallback hA
    clear_value unstrippedMpRes
    split at h
    · split at h
      · obtain ⟨c, hSync, hFin⟩ := except_bind_ok h
        rw [finalizeAneCompile_cm_eq hFin]; exact syncAndEmit_verified _ c hSync
      · exact hAuto h
    · exact hAuto h

/-- Every `.ok (aneOut, cm)` emitted by `compileAneProgram` passes `verifyHwxTasksWithFootprints`,
    producing footprints `fps` with `fps.size = cm.verifySummary.total`, `ExtProducersValid fps`,
    and `verifyProgramHazards fps = .ok ()`. -/
theorem compileAneProgram_verifyFootprints
    (aneProg : AneProgram) (stripMode : StripMode) (allowW : Bool)
    (aneOut : AneProgram) (cm : CompiledMachineProgram)
    (h : compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm)) :
    ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint),
      verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
      fps.size = cm.verifySummary.total ∧
      ExtProducersValid fps ∧
      (fps.size > 1 → verifyProgramHazards fps = .ok ()) ∧
      verifyProgramHazards fps = .ok () := by
  have hSum := compileAneProgram_verified aneProg stripMode allowW aneOut cm h
  unfold verifyHwxTasksSummary at hSum
  cases hFp : verifyHwxTasksWithFootprints cm.hwx cm.info true with
  | error _ => rw [hFp] at hSum; cases hSum
  | ok pair =>
    rcases pair with ⟨summary, fps⟩
    rw [hFp] at hSum
    simp only [Except.map, Except.ok.injEq] at hSum
    obtain ⟨hSz, hExt, hHaz⟩ := verifyHwxTasksWithFootprints_props cm.hwx cm.info summary fps hFp
    exact ⟨summary, fps, rfl, hSz.trans (congrArg TaskVerifySummary.total hSum), hExt, fun _ => hHaz, hHaz⟩

/-- Direct TCB soundness: `verifyScratchReadIntegrity fps = .ok ()` implies `ScratchDepDistFresh fps`. -/
theorem verifyScratchReadIntegrity_implies_ScratchDepDistFresh
    (fps : Array VerifiedTaskFootprint)
    (hOk : verifyScratchReadIntegrity fps = .ok ()) :
    ScratchDepDistFresh fps := by
  intro i hi b hb hbRes hbRd p hp a ha haRes haPort haWr hOv
  have ⟨h1, h2⟩ := verifyScratchReadIntegrity_depDist_fresh fps hOk i hi b hb hbRes hbRd p hp a ha haRes haPort haWr hOv
  exact ⟨fun hp1 => (h1 hp1).2, fun hp2 => (h2 hp2).2⟩

/-- Direct TCB soundness: `verifyProgramHazards fps = .ok ()` implies `ScratchDepDistFresh fps`. -/
theorem verifyProgramHazards_implies_ScratchDepDistFresh
    (fps : Array VerifiedTaskFootprint)
    (hOk : verifyProgramHazards fps = .ok ()) :
    ScratchDepDistFresh fps := by
  intro i hi b hb hbRes hbRd p hp a ha haRes haPort haWr hOv
  have ⟨h1, h2⟩ := verifyProgramHazards_scratch_depDist_fresh fps hOk i hi b hb hbRes hbRd p hp a ha haRes haPort haWr hOv
  exact ⟨fun hp1 => (h1 hp1).2, fun hp2 => (h2 hp2).2⟩

end Vane.Proofs
