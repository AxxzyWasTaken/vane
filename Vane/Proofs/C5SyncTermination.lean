import Vane.Binary
import Vane.Float16
import Vane.TaskStream
import Vane.Hwx
import Vane.Register
import Vane.Reach
import Vane.Alloc
import Vane.Tiling
import Vane.Quant
import Vane.Program
import Vane.Verify
import Vane.Pe
import Vane.Lut
import Vane.Pool
import Vane.Conv
import Vane.View
import Vane.Matmul
import Vane.Ane.Types
import Vane.Machine.Types
import Vane.Backend.MemoryPlan
import Vane.Backend.SyncAndEmit
import Vane.Proofs.C3MemoryPlan
import Vane.Proofs.C3Sync
import Vane.Proofs.C3Emit

/-!
# Sub-Milestone C5b — Section 1: `computeSynchronization` Termination & Convergence
-/

namespace Vane.Proofs.C5WholePass

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Reach
open Vane.Alloc
open Vane.Tiling
open Vane.Quant
open Vane.Program
open Vane.Verify
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Matmul
open Vane.Ane
open Vane.Machine
open Vane.Backend.MemoryPlan
open Vane.Backend.SyncAndEmit
open Vane.Proofs.C3MemoryPlan
open Vane.Proofs.C3Sync
open Vane.Proofs.C3Emit

private theorem anyLt_iff_local (p : Nat → Bool) (n : Nat) :
    anyLt p n = true ↔ ∃ j < n, p j = true := by
  induction n with
  | zero => simp [anyLt]
  | succ m ih =>
    simp only [anyLt, Bool.or_eq_true, ih]
    constructor
    · intro h
      rcases h with ⟨j, hj, hp⟩ | hm
      · exact ⟨j, by omega, hp⟩
      · exact ⟨m, Nat.lt_succ_self _, hm⟩
    · intro ⟨j, hj, hp⟩
      by_cases hjm : j < m
      · exact Or.inl ⟨j, hjm, hp⟩
      · have : j = m := by omega
        subst this; exact Or.inr hp

private theorem reachTableAux_size_local (step : Nat → Nat → Bool) (n m : Nat) :
    (reachTableAux step n m).size = m := by
  induction m with
  | zero => simp [reachTableAux]
  | succ k ih => simp [reachTableAux, ih]

private theorem reachTableAux_getElem?_lt_local (step : Nat → Nat → Bool) (n m i : Nat) (hi : i < m) :
    (reachTableAux step n m)[i]? = (reachTableAux step n (i + 1))[i]? := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hlt : i < k
    · conv => lhs; unfold reachTableAux; dsimp only
      have hsz := reachTableAux_size_local step n k
      have hne : i ≠ (reachTableAux step n k).size := by omega
      simp only [Array.getElem?_push, hne, ↓reduceIte]
      exact ih hlt
    · have hik : i = k := by omega
      subst hik; rfl

private theorem transGen_lt_of_fwd_local {step : Nat → Nat → Bool}
    (hFwd : ∀ a b, step a b = true → a < b) {k i : Nat}
    (h : Relation.TransGen (fun a b => step a b = true) k i) : k < i := by
  induction h with
  | single hki => exact hFwd _ _ hki
  | tail _ hji ih => exact Nat.lt_trans ih (hFwd _ _ hji)

private theorem ofFn_getD_local {n : Nat} (f : Fin n → Bool) (k : Nat) :
    (Array.ofFn f).getD k false = if h : k < n then f ⟨k, h⟩ else false := by
  unfold Array.getD
  split
  · rename_i hlt
    have hk : k < n := by simpa [Array.size_ofFn] using hlt
    simp only [hk, ↓reduceDIte]
    exact Array.getElem_ofFn hlt
  · rename_i hnot
    have hk : ¬ k < n := by simpa [Array.size_ofFn] using hnot
    simp only [hk, ↓reduceDIte]

private theorem reachB_aux_iff_local (step : Nat → Nat → Bool)
    (hFwd : ∀ a b, step a b = true → a < b) (n m : Nat) (hm : m ≤ n) :
    ∀ i < m, ∀ k,
      reachB (reachTableAux step n m) k i = true ↔
      Relation.TransGen (fun a b => step a b = true) k i := by
  induction m with
  | zero => intro i hi; omega
  | succ p ih =>
    intro i hi k
    have ihp := ih (by omega)
    by_cases hip : i < p
    · have hrow : (reachTableAux step n (p + 1))[i]? = (reachTableAux step n p)[i]? := by
        rw [reachTableAux_getElem?_lt_local step n (p + 1) i hi,
            reachTableAux_getElem?_lt_local step n p i hip]
      unfold reachB; rw [hrow]; exact ihp i hip k
    · have hiEq : i = p := by omega
      subst hiEq
      unfold reachB reachTableAux; dsimp only
      have hsz := reachTableAux_size_local step n i
      simp only [Array.getElem?_push, hsz, ↓reduceIte]
      rw [ofFn_getD_local]
      constructor
      · intro hget
        split at hget
        · simp only [Bool.or_eq_true] at hget
          rcases hget with hstep | hany
          · exact Relation.TransGen.single hstep
          · rw [anyLt_iff_local] at hany
            obtain ⟨j, hj, hcond⟩ := hany
            simp only [Bool.and_eq_true] at hcond
            exact Relation.TransGen.tail ((ihp j hj k).mp hcond.2) hcond.1
        · cases hget
      · intro htg
        have hki := transGen_lt_of_fwd_local hFwd htg
        have hkn : k < n := by omega
        simp only [hkn, ↓reduceDIte, Bool.or_eq_true]
        cases htg with
        | single hstep => exact Or.inl hstep
        | tail hkj hji =>
          right; rw [anyLt_iff_local]
          have hjiLt := hFwd _ _ hji
          have hReachJ : reachB (reachTableAux step n i) k _ = true := (ihp _ hjiLt k).mpr hkj
          exact ⟨_, hjiLt, by rw [hji]; exact hReachJ⟩

private theorem reachB_iff_local (step : Nat → Nat → Bool)
    (hFwd : ∀ a b, step a b = true → a < b) (n k i : Nat) (hi : i < n) :
    reachB (reachTable step n) k i = true ↔
    Relation.TransGen (fun a b => step a b = true) k i :=
  reachB_aux_iff_local step hFwd n n (Nat.le_refl n) i hi k

private theorem stepHB_fwd_local (fps : Array VerifiedTaskFootprint) (j i : Nat)
    (h : stepHB fps j i = true) : j < i := by
  unfold stepHB at h
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
               Classical.not_not] at hc
    exact hc.1

private theorem stepHBL_fwd_local (fps : Array VerifiedTaskFootprint) (j i : Nat)
    (h : stepHBL fps j i = true) : j < i := by
  unfold stepHBL at h
  split at h
  · cases h
  · rename_i hc
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not, not_or,
               Classical.not_not] at hc
    exact hc.1

private theorem vLatestEngArraysAux_spec_local (fps : Array VerifiedTaskFootprint) (n : Nat) :
    ∀ rem i lastNe lastPe (neArr peArr : Array (Option Nat)),
      rem = n - i → i ≤ n → neArr.size = i → peArr.size = i →
      lastNe = vLatestEngBefore fps .ne i →
      lastPe = vLatestEngBefore fps .pe i →
      (∀ j < i, neArr[j]! = vLatestEngBefore fps .ne j) →
      (∀ j < i, peArr[j]! = vLatestEngBefore fps .pe j) →
      let res := vLatestEngArraysAux fps n i lastNe lastPe neArr peArr
      res.1.size = n ∧ res.2.size = n ∧
      (∀ j < n, res.1[j]! = vLatestEngBefore fps .ne j) ∧
      (∀ j < n, res.2[j]! = vLatestEngBefore fps .pe j) := by
  intro rem
  induction rem with
  | zero =>
    intro i lastNe lastPe neArr peArr hrem hi hneSz hpeSz _ _ hnePre hpePre
    have hiEq : i = n := by omega
    subst hiEq
    unfold vLatestEngArraysAux
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact ⟨hneSz, hpeSz, hnePre, hpePre⟩
  | succ r ih =>
    intro i lastNe lastPe neArr peArr hrem hi hneSz hpeSz hlastNe hlastPe hnePre hpePre
    have hlt : i < n := by omega
    unfold vLatestEngArraysAux
    simp only [hlt, ↓reduceDIte]
    have hnePre' : ∀ j < i + 1, (neArr.push lastNe)[j]! = vLatestEngBefore fps .ne j := by
      intro j hj
      by_cases hji : j < i
      · have h1 : j < (neArr.push lastNe).size := by rw [Array.size_push]; omega
        have h2 : j < neArr.size := by omega
        rw [getElem!_pos (neArr.push lastNe) j h1, Array.getElem_push_lt h2, ← getElem!_pos neArr j h2]
        exact hnePre j hji
      · have hjEq : j = i := by omega
        subst j
        rw [getElem!_pos (neArr.push lastNe) i (by rw [Array.size_push]; omega)]
        simp [Array.getElem_push, hneSz, hlastNe]
    have hpePre' : ∀ j < i + 1, (peArr.push lastPe)[j]! = vLatestEngBefore fps .pe j := by
      intro j hj
      by_cases hji : j < i
      · have h1 : j < (peArr.push lastPe).size := by rw [Array.size_push]; omega
        have h2 : j < peArr.size := by omega
        rw [getElem!_pos (peArr.push lastPe) j h1, Array.getElem_push_lt h2, ← getElem!_pos peArr j h2]
        exact hpePre j hji
      · have hjEq : j = i := by omega
        subst j
        rw [getElem!_pos (peArr.push lastPe) i (by rw [Array.size_push]; omega)]
        simp [Array.getElem_push, hpeSz, hlastPe]
    have hnextEq :
        (match fps[i]? with
         | some fp => match fp.engine with | .ne => (some i, lastPe) | .pe => (lastNe, some i)
         | none => (lastNe, lastPe)) =
        (vLatestEngBefore fps .ne (i + 1), vLatestEngBefore fps .pe (i + 1)) := by
      unfold vLatestEngBefore
      cases hget : fps[i]? with
      | none => simp [hlastNe, hlastPe]
      | some fp =>
        cases heng : fp.engine with
        | ne =>
          simp [heng, hlastPe, show (Engine.ne == Engine.ne) = true from rfl,
                show (Engine.ne == Engine.pe) = false from rfl]
        | pe =>
          simp [heng, hlastNe, show (Engine.pe == Engine.pe) = true from rfl,
                show (Engine.pe == Engine.ne) = false from rfl]
    exact ih (i + 1) _ _ (neArr.push lastNe) (peArr.push lastPe)
      (by omega) (by omega) (by rw [Array.size_push]; omega) (by rw [Array.size_push]; omega)
      (congrArg Prod.fst hnextEq) (congrArg Prod.snd hnextEq) hnePre' hpePre'

private theorem vLatestEngArrays_eq_local (fps : Array VerifiedTaskFootprint) :
    (vLatestEngArrays fps).1.size = fps.size ∧
    (vLatestEngArrays fps).2.size = fps.size ∧
    (∀ i < fps.size, (vLatestEngArrays fps).1[i]! = vLatestEngBefore fps .ne i) ∧
    (∀ i < fps.size, (vLatestEngArrays fps).2[i]! = vLatestEngBefore fps .pe i) := by
  unfold vLatestEngArrays
  exact vLatestEngArraysAux_spec_local fps fps.size fps.size 0 none none
    (Array.mkEmpty fps.size) (Array.mkEmpty fps.size)
    (by omega) (by omega) (by simp) (by simp) rfl rfl
    (fun _ h => by omega) (fun _ h => by omega)

private theorem buildHBReachTables_hb_iff_local (fps : Array VerifiedTaskFootprint) (k i : Nat)
    (hi : i < fps.size) :
    reachB (buildHBReachTables fps).1 k i = true ↔ HB fps k i := by
  obtain ⟨_, _, hneArr, hpeArr⟩ := vLatestEngArrays_eq_local fps
  unfold buildHBReachTables; dsimp only
  have hstepEq :
      (fun j i =>
        if j < i && i < fps.size then
          ((Array.ofFn (n := fps.size) fun iFin =>
            let i := iFin.val
            let ti := fps[i]!
            let latestPe := (vLatestEngArrays fps).2[i]!
            let latestNe := (vLatestEngArrays fps).1[i]!
            Array.ofFn (n := i) fun jFin =>
              let j := jFin.val
              let tj := fps[j]!
              let poPe := ti.engine == .pe && latestPe == some j
              let poNeComp := ti.engine == .ne && tj.engine == .ne && latestNe == some j && tj.isNeCompute && ti.isNeCompute
              let w5 := tj.engine == .ne && (ti.sync.src1WaitNe5 || (ti.engine == .pe && ti.sync.src2WaitNe5))
              let wPe := tj.engine == .pe && latestPe == some j && (ti.sync.src1WaitPe22 || (ti.engine == .pe && ti.sync.src2WaitPe22))
              let depNonRaw :=
                j + 1 == i && ti.sync.hasSrc1Dma &&
                (ti.sync.src1DepKind == 1 || ti.sync.src1DepKind == 2) &&
                ti.sync.src1DepDist == 0 &&
                !vSrc1DramReadsFromWrite tj ti
              poPe || poNeComp || w5 || wPe || depNonRaw)[i]!)[j]!
        else false) = stepHB fps := by
    funext a b
    unfold stepHB
    by_cases hab : a < b ∧ b < fps.size
    · have hcond : (decide (a < b) && decide (b < fps.size)) = true := by simp [hab.1, hab.2]
      simp only [hcond, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      rw [getElem!_pos _ b (by rw [Array.size_ofFn]; exact hab.2), Array.getElem_ofFn,
          getElem!_pos _ a (by rw [Array.size_ofFn]; exact hab.1), Array.getElem_ofFn]
      simp only [hneArr b hab.2, hpeArr b hab.2]
    · have hcond : (decide (a < b) && decide (b < fps.size)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : a < b
        · right; intro h2; exact hab ⟨h1, h2⟩
        · left; exact h1
      simp [hcond]
  rw [hstepEq]
  exact reachB_iff_local (stepHB fps) (stepHB_fwd_local fps) fps.size k i hi

private theorem buildHBReachTables_hbl_iff_local (fps : Array VerifiedTaskFootprint) (k i : Nat)
    (hi : i < fps.size) :
    reachB (buildHBReachTables fps).2 k i = true ↔ HBL fps k i := by
  obtain ⟨_, _, hneArr, hpeArr⟩ := vLatestEngArrays_eq_local fps
  unfold buildHBReachTables; dsimp only
  have hstepEq :
      (fun j i =>
        if j < i && i < fps.size then
          ((Array.ofFn (n := fps.size) fun iFin =>
            let i := iFin.val
            let ti := fps[i]!
            let latestNe := (vLatestEngArrays fps).1[i]!
            let hbRow := (Array.ofFn (n := fps.size) fun iFin =>
              let i := iFin.val
              let ti := fps[i]!
              let latestPe := (vLatestEngArrays fps).2[i]!
              let latestNe := (vLatestEngArrays fps).1[i]!
              Array.ofFn (n := i) fun jFin =>
                let j := jFin.val
                let tj := fps[j]!
                let poPe := ti.engine == .pe && latestPe == some j
                let poNeComp := ti.engine == .ne && tj.engine == .ne && latestNe == some j && tj.isNeCompute && ti.isNeCompute
                let w5 := tj.engine == .ne && (ti.sync.src1WaitNe5 || (ti.engine == .pe && ti.sync.src2WaitNe5))
                let wPe := tj.engine == .pe && latestPe == some j && (ti.sync.src1WaitPe22 || (ti.engine == .pe && ti.sync.src2WaitPe22))
                let depNonRaw :=
                  j + 1 == i && ti.sync.hasSrc1Dma &&
                  (ti.sync.src1DepKind == 1 || ti.sync.src1DepKind == 2) &&
                  ti.sync.src1DepDist == 0 &&
                  !vSrc1DramReadsFromWrite tj ti
                poPe || poNeComp || w5 || wPe || depNonRaw)[i]!
            Array.ofFn (n := i) fun jFin =>
              let j := jFin.val
              hbRow[j]! || (ti.engine == .ne && latestNe == some j))[i]!)[j]!
        else false) = stepHBL fps := by
    funext a b
    unfold stepHBL stepHB
    by_cases hab : a < b ∧ b < fps.size
    · have hcond : (decide (a < b) && decide (b < fps.size)) = true := by simp [hab.1, hab.2]
      simp only [hcond, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      rw [getElem!_pos _ b (by rw [Array.size_ofFn]; exact hab.2), Array.getElem_ofFn,
          getElem!_pos _ a (by rw [Array.size_ofFn]; exact hab.1), Array.getElem_ofFn,
          getElem!_pos _ b (by rw [Array.size_ofFn]; exact hab.2), Array.getElem_ofFn,
          getElem!_pos _ a (by rw [Array.size_ofFn]; exact hab.1), Array.getElem_ofFn]
      simp only [hneArr b hab.2, hpeArr b hab.2]
    · have hcond : (decide (a < b) && decide (b < fps.size)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
        by_cases h1 : a < b
        · right; intro h2; exact hab ⟨h1, h2⟩
        · left; exact h1
      simp [hcond]
  rw [hstepEq]
  exact reachB_iff_local (stepHBL fps) (stepHBL_fwd_local fps) fps.size k i hi

-- ============================================================================
-- Section 1: `computeSynchronization` Termination & Convergence (Real SyncAndEmit)
-- ============================================================================

/-- Valid `src1DepKind` states in the finite 3-element hardware lattice `{0, 2, 1}` (`0 < 2 < 1`). -/
def syncTaskValid (s : TaskSyncInfo) : Prop :=
  (s.src1DepKind = 0 ∨ s.src1DepKind = 1 ∨ s.src1DepKind = 2) ∧
  s.src2HandoffNe = false

/-- Explicit monotone progress measure of a single `TaskSyncInfo` in `[0, 7]`:
    4 whole-task wait bits + `depKindRank ∈ {0, 1, 2}` + 1 bit for `src1DepDist == 0`. -/
def syncTaskProgress (s : TaskSyncInfo) : Nat :=
  syncWaitMeasure s + depKindRank s.src1DepKind + (if s.src1DepDist == 0 then 1 else 0)

/-- Sum of `syncTaskProgress` across all tasks in `syncs`. -/
def syncArrayProgress (syncs : Array TaskSyncInfo) : Nat :=
  syncs.toList.foldl (fun acc s => acc + syncTaskProgress s) 0

/-- Explicit well-founded finite potential on `SyncState` (`Array TaskSyncInfo`):
    starts at `≤ 7 * n`, strictly decreases by `≥ 1` on every `syncStep` reporting `changed = true`,
    and is bounded below by `0`. -/
def syncPotential (syncs : Array TaskSyncInfo) : Nat :=
  7 * syncs.size - syncArrayProgress syncs

/-- `depKindRank` is bounded above by `2` on all `Nat` inputs. -/
theorem depKindRank_le_two (k : Nat) : depKindRank k ≤ 2 := by
  unfold depKindRank
  split
  · omega
  · split <;> omega

/-- `depKindJoin` eliminates `1 ↔ 2` oscillation: `1` strictly dominates `2` in the finite lattice `0 < 2 < 1`. -/
theorem depKindJoin_no_oscillation :
    depKindJoin 1 2 = 1 ∧ depKindJoin 2 1 = 1 ∧ depKindJoin 1 1 = 1 ∧ depKindJoin 2 2 = 2 ∧
    depKindJoin 0 2 = 2 ∧ depKindJoin 0 1 = 1 := by
  decide

/-- `depKindJoin` is monotone in `depKindRank` and always stays inside `{0, 1, 2}`. -/
theorem depKindJoin_monotone (cur want : Nat) :
    depKindRank cur ≤ depKindRank (depKindJoin cur want) ∧
    (depKindJoin cur want = 0 ∨ depKindJoin cur want = 1 ∨ depKindJoin cur want = 2) := by
  unfold depKindJoin depKindRank
  by_cases h1 : cur = 1
  · subst h1; simp
  · by_cases hw1 : want = 1
    · subst hw1
      have h1f : (cur == 1) = false := by simp [h1]
      simp only [h1f, Bool.false_or, beq_self_eq_true, ↓reduceIte, or_true, true_or, and_true]
      cases (cur == 2) <;> simp
    · by_cases h2 : cur = 2
      · subst h2
        have hw1f : (want == 1) = false := by simp [hw1]
        simp [hw1f]
      · by_cases hw2 : want = 2
        · subst hw2
          have h1f : (cur == 1) = false := by simp [h1]
          have h2f : (cur == 2) = false := by simp [h2]
          simp [h1f, h2f]
        · have h1f : (cur == 1) = false := by simp [h1]
          have hw1f : (want == 1) = false := by simp [hw1]
          have h2f : (cur == 2) = false := by simp [h2]
          have hw2f : (want == 2) = false := by simp [hw2]
          simp [h1f, hw1f, h2f, hw2f]

/-- Any non-trivial transition `depKindJoin cur want ≠ cur` from `{0, 1, 2}` strictly increases `depKindRank`. -/
theorem depKindJoin_strict_of_ne (cur want : Nat)
    (hcur : cur = 0 ∨ cur = 1 ∨ cur = 2) (hwant : want = 1 ∨ want = 2)
    (hne : depKindJoin cur want ≠ cur) :
    depKindRank cur < depKindRank (depKindJoin cur want) := by
  rcases hcur with rfl | rfl | rfl <;> rcases hwant with rfl | rfl <;> simp_all [depKindJoin, depKindRank]

/-- `depKindJoin cur want` ALWAYS satisfies `depKindSatisfies _ want = true` for `want ∈ {1, 2}`. -/
theorem depKindSatisfies_of_join (cur want : Nat) (hwant : want = 1 ∨ want = 2) :
    depKindSatisfies (depKindJoin cur want) want = true := by
  rcases hwant with rfl | rfl
  · unfold depKindJoin depKindSatisfies; simp
  · unfold depKindJoin depKindSatisfies
    by_cases h1 : cur = 1
    · subst h1; simp
    · have h1f : (cur == 1) = false := by simp [h1]
      simp [h1f]

/-- Monotone progress theorem for `syncSetSrc1Dep` (called directly by `syncStep`):
    preserves `syncTaskValid`, never decreases `syncTaskProgress`, strictly increases
    `syncTaskProgress` whenever `changed = true`, and guarantees `depKindSatisfies` + `dist = 0`
    whenever `changed = false`! -/
theorem syncSetSrc1Dep_monotone_progress (s : TaskSyncInfo) (want : Nat)
    (hVal : syncTaskValid s) (hwant : want = 1 ∨ want = 2) :
    let (s', ch) := syncSetSrc1Dep s want
    syncTaskValid s' ∧
    syncTaskProgress s ≤ syncTaskProgress s' ∧
    (ch = true → syncTaskProgress s < syncTaskProgress s') ∧
    (ch = false → s' = s ∧ depKindSatisfies s.src1DepKind want = true ∧ s.src1DepDist = 0) := by
  unfold syncSetSrc1Dep
  dsimp only
  have hJoinMono := depKindJoin_monotone s.src1DepKind want
  have hSatJoin := depKindSatisfies_of_join s.src1DepKind want hwant
  split
  · rename_i hCh
    simp only [Bool.or_eq_true, bne_iff_ne] at hCh
    have hVal' : syncTaskValid { s with src1DepKind := depKindJoin s.src1DepKind want, src1DepDist := 0 } :=
      ⟨hJoinMono.2, hVal.2⟩
    have hProgStrict : syncTaskProgress s < syncTaskProgress { s with src1DepKind := depKindJoin s.src1DepKind want, src1DepDist := 0 } := by
      unfold syncTaskProgress
      dsimp only
      have hW : syncWaitMeasure { s with src1DepKind := depKindJoin s.src1DepKind want, src1DepDist := 0 } = syncWaitMeasure s := rfl
      rw [hW]
      simp only [beq_self_eq_true, ↓reduceIte]
      rcases hCh with hNeKind | hNeDist
      · have hRankLt := depKindJoin_strict_of_ne s.src1DepKind want hVal.1 hwant hNeKind
        cases hdist : (s.src1DepDist == 0) <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
      · have hDistFalse : (s.src1DepDist == 0) = false := by simp [hNeDist]
        rw [hDistFalse]; simp only [Bool.false_eq_true, ↓reduceIte]
        have := hJoinMono.1; omega
    exact ⟨hVal', Nat.le_of_lt hProgStrict, (fun _ => hProgStrict), (fun hc => by cases hc)⟩
  · rename_i hNoCh
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, Classical.not_not] at hNoCh
    refine ⟨hVal, Nat.le_refl _, (fun hc => by cases hc), ?_⟩
    intro _
    exact ⟨rfl, hNoCh.1 ▸ hSatJoin, hNoCh.2⟩

/-- `syncTaskProgress s` is always bounded above by `7`. -/
theorem syncTaskProgress_le_7 (s : TaskSyncInfo) : syncTaskProgress s ≤ 7 := by
  unfold syncTaskProgress
  have h1 := syncWaitMeasure_le_4 s
  have h2 := depKindRank_le_two s.src1DepKind
  split <;> omega

private theorem syncListProgress_le_7len (l : List TaskSyncInfo) (init : Nat) :
    l.foldl (fun acc s => acc + syncTaskProgress s) init ≤ init + 7 * l.length := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (init + syncTaskProgress hd)
    have h2 := syncTaskProgress_le_7 hd
    omega

/-- `syncArrayProgress syncs ≤ 7 * syncs.size` and `syncPotential syncs ≤ 7 * syncs.size`. -/
theorem syncPotential_bounds (syncs : Array TaskSyncInfo) :
    syncArrayProgress syncs ≤ 7 * syncs.size ∧ syncPotential syncs ≤ 7 * syncs.size := by
  unfold syncArrayProgress syncPotential
  have h := syncListProgress_le_7len syncs.toList 0
  simp only [Nat.zero_add, Array.length_toList] at h
  exact ⟨h, by omega⟩

private theorem foldl_add_shift {α : Type} (f : α → Nat) (l : List α) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f hd), ih (f hd)]
    omega

private theorem list_sum_set {α : Type} (f : α → Nat) :
    ∀ (l : List α) (idx : Nat) (v : α) (hidx : idx < l.length),
      (l.set idx v).foldl (fun acc x => acc + f x) 0 + f l[idx] =
      l.foldl (fun acc x => acc + f x) 0 + f v := by
  intro l
  induction l with
  | nil => intro _ _ h; cases h
  | cons hd tl ih =>
    intro idx v hidx
    cases idx with
    | zero =>
      simp only [List.set_cons_zero, List.foldl_cons, Nat.zero_add, List.getElem_cons_zero]
      rw [foldl_add_shift f tl (f v), foldl_add_shift f tl (f hd)]
      omega
    | succ k =>
      simp only [List.set_cons_succ, List.foldl_cons, Nat.zero_add, List.getElem_cons_succ]
      rw [foldl_add_shift f (tl.set k v) (f hd), foldl_add_shift f tl (f hd)]
      have hk : k < tl.length := by simpa using hidx
      have hRec := ih k v hk
      omega

private theorem syncArrayProgress_set (syncs : Array TaskSyncInfo) (idx : Nat)
    (hidx : idx < syncs.size) (s' : TaskSyncInfo) :
    syncArrayProgress (syncs.set idx s') + syncTaskProgress syncs[idx] =
    syncArrayProgress syncs + syncTaskProgress s' := by
  unfold syncArrayProgress
  rw [Array.toList_set]
  have h := list_sum_set syncTaskProgress syncs.toList idx s' (by simpa using hidx)
  simpa using h

/-- `syncSetSrc1Wait` preserves `syncTaskValid` and strictly increases `syncTaskProgress` when `ch = true`. -/
theorem syncSetSrc1Wait_taskProgress (s : TaskSyncInfo) (eng : Engine) (hVal : syncTaskValid s) :
    let (s', ch) := syncSetSrc1Wait s eng
    syncTaskValid s' ∧
    syncTaskProgress s ≤ syncTaskProgress s' ∧
    (ch = true → syncTaskProgress s < syncTaskProgress s') ∧
    (ch = false → s' = s ∧
      (eng = .ne → s.src1WaitNe5 = true) ∧ (eng = .pe → s.src1WaitPe22 = true)) := by
  have hW := syncSetSrc1Wait_monotone_progress s eng
  cases eng with
  | ne =>
    unfold syncSetSrc1Wait at hW ⊢
    cases h : s.src1WaitNe5 with
    | false =>
      simp only [h, Bool.not_false, ↓reduceIte] at hW ⊢
      have hInc : syncWaitMeasure { s with src1WaitNe5 := true, src1HandoffNe := false } = syncWaitMeasure s + 1 :=
        hW.2.1 trivial
      refine ⟨hVal, ?_, ?_, (fun hc => by cases hc)⟩
      · unfold syncTaskProgress; dsimp only; omega
      · intro _; unfold syncTaskProgress; dsimp only; omega
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hVal, Nat.le_refl _, (fun hc => by cases hc), ?_⟩
      intro _; refine ⟨trivial, ?_, ?_⟩
      · intro _; exact trivial
      · intro hne; cases hne
  | pe =>
    unfold syncSetSrc1Wait at hW ⊢
    cases h : s.src1WaitPe22 with
    | false =>
      simp only [h, Bool.not_false, ↓reduceIte] at hW ⊢
      have hInc : syncWaitMeasure { s with src1WaitPe22 := true, src1HandoffPe := false } = syncWaitMeasure s + 1 :=
        hW.2.1 trivial
      refine ⟨hVal, ?_, ?_, (fun hc => by cases hc)⟩
      · unfold syncTaskProgress; dsimp only; omega
      · intro _; unfold syncTaskProgress; dsimp only; omega
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hVal, Nat.le_refl _, (fun hc => by cases hc), ?_⟩
      intro _; refine ⟨trivial, ?_, ?_⟩
      · intro hne; cases hne
      · intro _; exact trivial

/-- `syncSetSrc2Wait` preserves `syncTaskValid` and strictly increases `syncTaskProgress` when `ch = true`. -/
theorem syncSetSrc2Wait_taskProgress (s : TaskSyncInfo) (eng : Engine) (hVal : syncTaskValid s) :
    let (s', ch) := syncSetSrc2Wait s eng
    syncTaskValid s' ∧
    syncTaskProgress s ≤ syncTaskProgress s' ∧
    (ch = true → syncTaskProgress s < syncTaskProgress s') ∧
    (ch = false → s' = s ∧
      (eng = .ne → s.src2WaitNe5 = true) ∧ (eng = .pe → s.src2WaitPe22 = true)) := by
  have hW := syncSetSrc2Wait_monotone_progress s eng
  cases eng with
  | ne =>
    unfold syncSetSrc2Wait at hW ⊢
    cases h : s.src2WaitNe5 with
    | false =>
      simp only [h, Bool.not_false, ↓reduceIte] at hW ⊢
      have hInc : syncWaitMeasure { s with src2WaitNe5 := true } = syncWaitMeasure s + 1 :=
        hW.2.1 trivial
      refine ⟨hVal, ?_, ?_, (fun hc => by cases hc)⟩
      · unfold syncTaskProgress; dsimp only; omega
      · intro _; unfold syncTaskProgress; dsimp only; omega
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hVal, Nat.le_refl _, (fun hc => by cases hc), ?_⟩
      intro _; refine ⟨trivial, ?_, ?_⟩
      · intro _; exact trivial
      · intro hne; cases hne
  | pe =>
    unfold syncSetSrc2Wait at hW ⊢
    cases h : s.src2WaitPe22 with
    | false =>
      simp only [h, Bool.not_false, ↓reduceIte] at hW ⊢
      have hInc : syncWaitMeasure { s with src2WaitPe22 := true } = syncWaitMeasure s + 1 :=
        hW.2.1 trivial
      refine ⟨hVal, ?_, ?_, (fun hc => by cases hc)⟩
      · unfold syncTaskProgress; dsimp only; omega
      · intro _; unfold syncTaskProgress; dsimp only; omega
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      refine ⟨hVal, Nat.le_refl _, (fun hc => by cases hc), ?_⟩
      intro _; refine ⟨trivial, ?_, ?_⟩
      · intro hne; cases hne
      · intro _; exact trivial

/-- State invariant threaded through every nested `syncFoldLt` inside `syncStep`. -/
structure SyncFoldInv (initSyncs : Array TaskSyncInfo) (st : Array TaskSyncInfo × Bool) : Prop where
  sizeEq : st.1.size = initSyncs.size
  allValid : ∀ i (hi : i < st.1.size), syncTaskValid st.1[i]
  progMono : syncArrayProgress initSyncs ≤ syncArrayProgress st.1
  progStrict : st.2 = true → syncArrayProgress initSyncs < syncArrayProgress st.1
  eqIfUnchanged : st.2 = false → st.1 = initSyncs

private theorem syncFoldInv_init (initSyncs : Array TaskSyncInfo)
    (hVal : ∀ i (hi : i < initSyncs.size), syncTaskValid initSyncs[i]) :
    SyncFoldInv initSyncs (initSyncs, false) :=
  ⟨rfl, hVal, Nat.le_refl _, (fun h => by cases h), (fun _ => rfl)⟩

private theorem syncUpdateAt_preserves_inv (initSyncs : Array TaskSyncInfo)
    (st : Array TaskSyncInfo × Bool) (hInv : SyncFoldInv initSyncs st)
    (idx : Nat) (upd : TaskSyncInfo → TaskSyncInfo × Bool)
    (hUpd : ∀ s, syncTaskValid s →
      syncTaskValid (upd s).1 ∧
      syncTaskProgress s ≤ syncTaskProgress (upd s).1 ∧
      ((upd s).2 = true → syncTaskProgress s < syncTaskProgress (upd s).1)) :
    SyncFoldInv initSyncs (syncUpdateAt st.1 st.2 idx upd) := by
  unfold syncUpdateAt
  split
  · rename_i hIdx
    have hu := hUpd st.1[idx] (hInv.allValid idx hIdx)
    dsimp only
    split
    · rename_i hCh
      have hSetProg := syncArrayProgress_set st.1 idx hIdx (upd st.1[idx]).1
      have hLt := hu.2.2 hCh
      have hMono := hInv.progMono
      refine ⟨by simp [hInv.sizeEq], ?_, ?_, ?_, (fun hc => by cases hc)⟩
      · intro i hi
        by_cases hEq : i = idx
        · subst hEq; simp [hu.1]
        · simp only [Array.getElem_set_ne (by simpa using hIdx) (by simpa using hi) (Ne.symm hEq)]
          exact hInv.allValid i (by simpa using hi)
      · dsimp only; omega
      · intro _; dsimp only; omega
    · exact hInv
  · exact hInv

private theorem syncUpdateAt_changed_mono (syncs : Array TaskSyncInfo) (changed : Bool)
    (idx : Nat) (upd : TaskSyncInfo → TaskSyncInfo × Bool) :
    changed = true → (syncUpdateAt syncs changed idx upd).2 = true := by
  intro hc
  unfold syncUpdateAt
  split
  · dsimp only
    split
    · rfl
    · exact hc
  · exact hc

private theorem syncFoldLt_inv {P : (Array TaskSyncInfo × Bool) → Prop}
    (n : Nat) (init : Array TaskSyncInfo × Bool) (f : Nat → Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool)
    (hInit : P init)
    (hStep : ∀ i < n, ∀ st, P st → P (f i st)) :
    P (syncFoldLt n init f) := by
  have hGo : ∀ rem i acc, rem = n - i → i ≤ n → P acc → P (syncFoldLt.go n f i acc) := by
    intro rem
    induction rem with
    | zero =>
      intro i acc hrem hi hP
      have : i = n := by omega
      subst this
      unfold syncFoldLt.go; simp only [Nat.lt_irrefl, ↓reduceDIte]; exact hP
    | succ r ih =>
      intro i acc hrem hi hP
      have hlt : i < n := by omega
      unfold syncFoldLt.go; simp only [hlt, ↓reduceDIte]
      exact ih (i + 1) (f i acc) (by omega) (by omega) (hStep i hlt acc hP)
  exact hGo n 0 init (by omega) (Nat.zero_le _) hInit

private theorem syncFoldLt_unchanged_every_step
    (n : Nat) (init : Array TaskSyncInfo × Bool)
    (f : Nat → Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool)
    (hMono : ∀ i < n, ∀ st, st.2 = true → (f i st).2 = true)
    (hEqWhenFalse : ∀ i < n, ∀ st, st.2 = false → (f i st).2 = false → (f i st).1 = st.1)
    (hInitFalse : init.2 = false)
    (hEndFalse : (syncFoldLt n init f).2 = false) :
    (syncFoldLt n init f).1 = init.1 ∧ ∀ i < n, (f i init).2 = false := by
  have hGo : ∀ rem i acc, rem = n - i → i ≤ n → acc.2 = false →
      (syncFoldLt.go n f i acc).2 = false →
      (syncFoldLt.go n f i acc).1 = acc.1 ∧ ∀ j, i ≤ j → j < n → (f j acc).2 = false := by
    intro rem
    induction rem with
    | zero =>
      intro i acc hrem hi _ _
      have hiEq : i = n := by omega
      subst i
      unfold syncFoldLt.go; simp only [Nat.lt_irrefl, ↓reduceDIte]
      refine ⟨trivial, ?_⟩; intro j hge hlt; omega
    | succ r ih =>
      intro i acc hrem hi hAccF hEndF
      have hlt : i < n := by omega
      unfold syncFoldLt.go at hEndF ⊢
      simp only [hlt, ↓reduceDIte] at hEndF ⊢
      have hStepF : (f i acc).2 = false := by
        cases h2 : (f i acc).2 with
        | false => rfl
        | true =>
          have hStayTrue : ∀ rem' k st', rem' = n - k → k ≤ n → st'.2 = true →
              (syncFoldLt.go n f k st').2 = true := by
            intro rem'
            induction rem' with
            | zero =>
              intro k st' h1 h2' hs
              have : k = n := by omega
              subst this; unfold syncFoldLt.go; simp [hs]
            | succ r' ih' =>
              intro k st' h1 h2' hs
              have hklt : k < n := by omega
              unfold syncFoldLt.go; simp only [hklt, ↓reduceDIte]
              exact ih' (k + 1) (f k st') (by omega) (by omega) (hMono k hklt st' hs)
          have hTrue := hStayTrue r (i + 1) (f i acc) (by omega) (by omega) h2
          rw [hTrue] at hEndF; cases hEndF
      have hEqAcc : f i acc = acc := by
        have h1 := hEqWhenFalse i hlt acc hAccF hStepF
        cases hf : f i acc with
        | mk a b =>
          cases acc with
          | mk a0 b0 =>
            simp only [hf] at h1 hStepF hAccF
            subst h1; subst hStepF; subst hAccF; rfl
      rw [hEqAcc] at hEndF ⊢
      obtain ⟨hFinal, hRest⟩ := ih (i + 1) acc (by omega) (by omega) hAccF hEndF
      refine ⟨hFinal, fun j hge hjlt => ?_⟩
      by_cases hjEq : j = i
      · subst hjEq; exact hStepF
      · exact hRest j (by omega) hjlt
  obtain ⟨h1, h2⟩ := hGo n 0 init (by omega) (Nat.zero_le _) hInitFalse hEndFalse
  exact ⟨h1, fun i hi => h2 i (Nat.zero_le _) hi⟩

private theorem syncStepDramPair_inv
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbTbl : Array (Array Bool)) (latestPe : Option Nat) (k i : Nat)
    (a b : VerifiedDramAccess) (initSyncs : Array TaskSyncInfo)
    (st : Array TaskSyncInfo × Bool) (hInv : SyncFoldInv initSyncs st) :
    SyncFoldInv initSyncs (syncStepDramPair pre fps hbTbl latestPe k i a b st) := by
  unfold syncStepDramPair
  split
  · split
    · dsimp only
      split
      · cases fps[i]!.extProducerTask with
        | none => exact hInv
        | some p =>
          exact syncUpdateAt_preserves_inv initSyncs st hInv p _
            (fun s hs => let h := syncSetSrc1Wait_taskProgress s fps[k]!.engine hs; ⟨h.1, h.2.1, h.2.2.1⟩)
      · split
        · have hDk := syncDramWantDepKind_one_or_two pre fps[i]! i b
          have hSt1 := syncUpdateAt_preserves_inv initSyncs st hInv i _
            (fun s hs => let h := syncSetSrc1Dep_monotone_progress s _ hs hDk; ⟨h.1, h.2.1, h.2.2.1⟩)
          split
          · exact syncUpdateAt_preserves_inv initSyncs _ hSt1 (i - 1) _
              (fun s hs => let h := syncSetSrc1Wait_taskProgress s fps[k]!.engine hs; ⟨h.1, h.2.1, h.2.2.1⟩)
          · exact hSt1
        · split
          · exact syncUpdateAt_preserves_inv initSyncs st hInv i _
              (fun s hs => let h := syncSetSrc2Wait_taskProgress s fps[k]!.engine hs; ⟨h.1, h.2.1, h.2.2.1⟩)
          · exact syncUpdateAt_preserves_inv initSyncs st hInv i _
              (fun s hs => let h := syncSetSrc1Wait_taskProgress s fps[k]!.engine hs; ⟨h.1, h.2.1, h.2.2.1⟩)
    · exact hInv
  · exact hInv

private theorem syncStepDramPair_changed_mono
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbTbl : Array (Array Bool)) (latestPe : Option Nat) (k i : Nat)
    (a b : VerifiedDramAccess) (st : Array TaskSyncInfo × Bool) (hc : st.2 = true) :
    (syncStepDramPair pre fps hbTbl latestPe k i a b st).2 = true := by
  unfold syncStepDramPair
  split
  · split
    · dsimp only
      split
      · cases fps[i]!.extProducerTask with
        | none => exact hc
        | some p => exact syncUpdateAt_changed_mono st.1 st.2 p _ hc
      · split
        · have h1 := syncUpdateAt_changed_mono st.1 st.2 i (fun s => syncSetSrc1Dep s (syncDramWantDepKind pre fps[i]! i b)) hc
          split
          · exact syncUpdateAt_changed_mono _ _ (i - 1) _ h1
          · exact h1
        · split
          · exact syncUpdateAt_changed_mono st.1 st.2 i _ hc
          · exact syncUpdateAt_changed_mono st.1 st.2 i _ hc
    · exact hc
  · exact hc

private theorem syncStepL2Pair_inv
    (fps : Array VerifiedTaskFootprint) (hbTbl hblTbl : Array (Array Bool))
    (latestNe latestPe : Option Nat) (k i : Nat)
    (a b : VerifiedL2Access) (initSyncs : Array TaskSyncInfo)
    (st : Array TaskSyncInfo × Bool) (hInv : SyncFoldInv initSyncs st) :
    SyncFoldInv initSyncs (syncStepL2Pair fps hbTbl hblTbl latestNe latestPe k i a b st) := by
  unfold syncStepL2Pair
  split
  · split
    · dsimp only
      split
      · exact syncUpdateAt_preserves_inv initSyncs st hInv i _
          (fun s hs => let h := syncSetSrc2Wait_taskProgress s fps[k]!.engine hs; ⟨h.1, h.2.1, h.2.2.1⟩)
      · exact syncUpdateAt_preserves_inv initSyncs st hInv i _
          (fun s hs => let h := syncSetSrc1Wait_taskProgress s fps[k]!.engine hs; ⟨h.1, h.2.1, h.2.2.1⟩)
    · exact hInv
  · exact hInv

private theorem syncStepL2Pair_changed_mono
    (fps : Array VerifiedTaskFootprint) (hbTbl hblTbl : Array (Array Bool))
    (latestNe latestPe : Option Nat) (k i : Nat)
    (a b : VerifiedL2Access) (st : Array TaskSyncInfo × Bool) (hc : st.2 = true) :
    (syncStepL2Pair fps hbTbl hblTbl latestNe latestPe k i a b st).2 = true := by
  unfold syncStepL2Pair
  split
  · split
    · dsimp only
      split <;> exact syncUpdateAt_changed_mono st.1 st.2 i _ hc
    · exact hc
  · exact hc

private theorem syncStepDonation_inv
    (pre : Array PreparedEmitTask) (hbTbl : Array (Array Bool)) (i : Nat) (d : BufferDonation)
    (initSyncs : Array TaskSyncInfo) (st : Array TaskSyncInfo × Bool) (hInv : SyncFoldInv initSyncs st) :
    SyncFoldInv initSyncs (syncStepDonation pre hbTbl i d st) := by
  unfold syncStepDonation
  split
  · split
    · exact syncUpdateAt_preserves_inv initSyncs st hInv i _
        (fun s hs => let h := syncSetSrc1Wait_taskProgress s pre[d.lastReadTask]!.task.engine hs; ⟨h.1, h.2.1, h.2.2.1⟩)
    · exact hInv
  · exact hInv

private theorem syncStepDonation_changed_mono
    (pre : Array PreparedEmitTask) (hbTbl : Array (Array Bool)) (i : Nat) (d : BufferDonation)
    (st : Array TaskSyncInfo × Bool) (hc : st.2 = true) :
    (syncStepDonation pre hbTbl i d st).2 = true := by
  unfold syncStepDonation
  split
  · split
    · exact syncUpdateAt_changed_mono st.1 st.2 i _ hc
    · exact hc
  · exact hc

/-- Core monotonicity and strict well-founded potential-decrease theorem directly on `syncStep`:
    - Preserves `syncs.size` and `syncTaskValid` across all tasks.
    - Never increases `syncPotential`.
    - Whenever `syncStep` reports `changed = true`, `syncPotential nextSyncs < syncPotential initSyncs`
      STRICTLY (by at least 1)! -/
theorem syncStep_monotone_and_strict_decrease
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (initSyncs : Array TaskSyncInfo)
    (hVal : ∀ i (hi : i < initSyncs.size), syncTaskValid initSyncs[i]) :
    let (nextSyncs, changed) := syncStep pre donations initSyncs
    nextSyncs.size = initSyncs.size ∧
    (∀ i (hi : i < nextSyncs.size), syncTaskValid nextSyncs[i]) ∧
    syncPotential nextSyncs ≤ syncPotential initSyncs ∧
    (changed = true → syncPotential nextSyncs < syncPotential initSyncs) ∧
    (changed = false → nextSyncs = initSyncs) := by
  have hInv : SyncFoldInv initSyncs (syncStep pre donations initSyncs) := by
    unfold syncStep
    dsimp only
    apply syncFoldLt_inv pre.size (initSyncs, false) _ (syncFoldInv_init initSyncs hVal)
    intro i _ st0 h0
    split
    · exact h0
    · apply syncFoldLt_inv donations.size _ _ ?_ (fun di _ stD hD => syncStepDonation_inv pre _ i _ initSyncs stD hD)
      apply syncFoldLt_inv i st0 _ h0
      intro k _ stK hK
      apply syncFoldLt_inv _ _ _ ?_ (fun ia _ stA hA =>
        syncFoldLt_inv _ stA _ hA (fun ib _ stB hB =>
          syncStepL2Pair_inv _ _ _ _ _ k i _ _ initSyncs stB hB))
      apply syncFoldLt_inv _ stK _ hK
      intro ia _ stA hA
      exact syncFoldLt_inv _ stA _ hA (fun ib _ stB hB =>
        syncStepDramPair_inv pre _ _ _ k i _ _ initSyncs stB hB)
  cases hStep : syncStep pre donations initSyncs with
  | mk nextSyncs changed =>
    rw [hStep] at hInv
    dsimp only
    have hB1 := (syncPotential_bounds initSyncs).1
    have hB2 := (syncPotential_bounds nextSyncs).1
    have hSz := hInv.sizeEq
    have hMono := hInv.progMono
    refine ⟨hSz, hInv.allValid, ?_, ?_, hInv.eqIfUnchanged⟩
    · unfold syncPotential; dsimp only at hSz hMono; rw [hSz]; omega
    · intro hc; unfold syncPotential; have hSt := hInv.progStrict hc; dsimp only at hSz hSt; rw [hSz]; omega

/-- Well-formedness invariant on `PreparedEmitTask` array produced by `buildPreparedEmitTasks`:
    for every conflicting `.kernel` DRAM access pair `(a, b)` on `k < i < pre.size` with
    `extProducerTask? = some p`, the recorded producer satisfies `k ≤ p < pre.size` (since
    `buildPreparedEmitTasks` records the latest scratch writer overlapping the kernel read). -/
def SyncPreWellFormed (pre : Array PreparedEmitTask) : Prop :=
  ∀ i, i < pre.size → ∀ k, k < i →
    ∀ ia, ia < pre[k]!.dramAccesses.size →
    ∀ ib, ib < pre[i]!.dramAccesses.size →
    let a := pre[k]!.dramAccesses[ia]!
    let b := pre[i]!.dramAccesses[ib]!
    a.resource = b.resource → (a.isWrite = true ∨ b.isWrite = true) →
    vIntervalsOverlap a.lo a.hi b.lo b.hi = true →
    b.port = .kernel →
    ∀ p, pre[i]!.extProducerTask? = some p → k ≤ p ∧ p < pre.size

private theorem syncFoldLt_changed_mono_of_step
    (n : Nat) (f : Nat → Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool)
    (hStep : ∀ i < n, ∀ st, st.2 = true → (f i st).2 = true) :
    ∀ st, st.2 = true → (syncFoldLt n st f).2 = true := by
  intro st hst
  have hGo : ∀ rem i acc, rem = n - i → i ≤ n → acc.2 = true → (syncFoldLt.go n f i acc).2 = true := by
    intro rem
    induction rem with
    | zero =>
      intro i acc hrem hi ha
      have : i = n := by omega
      subst this; unfold syncFoldLt.go; simp [ha]
    | succ r ih =>
      intro i acc hrem hi ha
      have hlt : i < n := by omega
      unfold syncFoldLt.go; simp only [hlt, ↓reduceDIte]
      exact ih (i + 1) (f i acc) (by omega) (by omega) (hStep i hlt acc ha)
  exact hGo n 0 st (by omega) (Nat.zero_le _) hst

private theorem syncUpdateAt_eq_of_false (syncs : Array TaskSyncInfo) (idx : Nat)
    (upd : TaskSyncInfo → TaskSyncInfo × Bool)
    (hFalse : (syncUpdateAt syncs false idx upd).2 = false) :
    (syncUpdateAt syncs false idx upd).1 = syncs ∧
    (∀ hIdx : idx < syncs.size, (upd syncs[idx]).2 = false) := by
  unfold syncUpdateAt at hFalse ⊢
  split at hFalse
  · rename_i hIdx
    simp only [hIdx, ↓reduceDIte]
    dsimp only at hFalse ⊢
    split at hFalse
    · cases hFalse
    · rename_i hNot
      have hUpdF : (upd syncs[idx]).2 = false := by cases h : (upd syncs[idx]).2 <;> simp_all
      simp only [hUpdF, Bool.false_eq_true, ↓reduceIte]
      exact ⟨trivial, fun _ => trivial⟩
  · rename_i hNotIdx
    simp only [hNotIdx, ↓reduceDIte]
    exact ⟨trivial, fun hIdx => absurd hIdx (by exact False.elim)⟩

private theorem waitBit_implies_hb_any_eng
    (fps : Array VerifiedTaskFootprint) (k target : Nat)
    (hkt : k < target) (htSz : target < fps.size)
    (hWait : (fps[k]!.engine = .ne → fps[target]!.sync.src1WaitNe5 = true) ∧
             (fps[k]!.engine = .pe → fps[target]!.sync.src1WaitPe22 = true)) :
    HB fps k target := by
  cases hEng : fps[k]!.engine with
  | ne => exact waitNe5_implies_hb_all_prior_ne fps k target hkt htSz hEng (Or.inl (hWait.1 hEng))
  | pe => exact waitPe22_implies_hb_all_prior_pe fps k target hkt htSz hEng (Or.inl (hWait.2 hEng))

private theorem src2WaitBit_implies_vSrc2Wait
    (fps : Array VerifiedTaskFootprint) (k i : Nat)
    (hki : k < i) (hiSz : i < fps.size)
    (hWait : (fps[k]!.engine = .ne → fps[i]!.sync.src2WaitNe5 = true) ∧
             (fps[k]!.engine = .pe → fps[i]!.sync.src2WaitPe22 = true)) :
    let hbTbl := (buildHBReachTables fps).1
    let hbEq := fun x y => x == y || reachB hbTbl x y
    let latestPe := (vLatestEngArrays fps).2[i]!
    vSrc2Wait22 fps[i]! hbEq latestPe k = true ∨ vSrc2Wait5 fps hbEq k i = true := by
  intro hbTbl hbEq latestPe
  cases hEng : fps[k]!.engine with
  | ne =>
    right
    unfold vSrc2Wait5
    simp [hWait.1 hEng, hEng, show (Engine.ne == Engine.ne) = true from rfl]
  | pe =>
    left
    unfold vSrc2Wait22
    have hW22 := hWait.2 hEng
    have hLatEq : latestPe = vLatestEngBefore fps .pe i := (vLatestEngArrays_eq_local fps).2.2.2 i hiSz
    obtain ⟨p, hpEq, hkp, hpi, hpSz, hpPe⟩ :=
      vLatestEngBefore_ge_of_mem fps .pe i k hki (Nat.lt_trans hki hiSz) hEng
    rw [hLatEq, hpEq]
    simp only [hW22, Bool.or_true, Bool.true_and]
    by_cases hEq : k = p
    · subst hEq; simp [hbEq]
    · have hHb : HB fps k p := pe_programOrder_chain fps p k (by omega) hpSz hEng hpPe
      have hR : reachB hbTbl k p = true := (buildHBReachTables_hb_iff_local fps k p hpSz).mpr hHb
      simp [hbEq, hR]

private theorem src1WaitBit_implies_vSrc2Wait
    (fps : Array VerifiedTaskFootprint) (k i : Nat)
    (hki : k < i) (hiSz : i < fps.size)
    (hWait : (fps[k]!.engine = .ne → fps[i]!.sync.src1WaitNe5 = true) ∧
             (fps[k]!.engine = .pe → fps[i]!.sync.src1WaitPe22 = true)) :
    let hbTbl := (buildHBReachTables fps).1
    let hbEq := fun x y => x == y || reachB hbTbl x y
    let latestPe := (vLatestEngArrays fps).2[i]!
    vSrc2Wait5 fps hbEq k i = true ∨ vSrc2Wait22 fps[i]! hbEq latestPe k = true := by
  intro hbTbl hbEq latestPe
  cases hEng : fps[k]!.engine with
  | ne =>
    left
    unfold vSrc2Wait5
    simp [hWait.1 hEng, hEng, show (Engine.ne == Engine.ne) = true from rfl]
  | pe =>
    right
    unfold vSrc2Wait22
    have hW22 := hWait.2 hEng
    have hLatEq : latestPe = vLatestEngBefore fps .pe i := (vLatestEngArrays_eq_local fps).2.2.2 i hiSz
    obtain ⟨p, hpEq, hkp, hpi, hpSz, hpPe⟩ :=
      vLatestEngBefore_ge_of_mem fps .pe i k hki (Nat.lt_trans hki hiSz) hEng
    rw [hLatEq, hpEq]
    simp only [hW22, Bool.true_or, Bool.true_and]
    by_cases hEq : k = p
    · subst hEq; simp [hbEq]
    · have hHb : HB fps k p := pe_programOrder_chain fps p k (by omega) hpSz hEng hpPe
      have hR : reachB hbTbl k p = true := (buildHBReachTables_hb_iff_local fps k p hpSz).mpr hHb
      simp [hbEq, hR]

private theorem syncUpdateAt_eq_of_unchanged (syncs : Array TaskSyncInfo) (changed : Bool)
    (idx : Nat) (upd : TaskSyncInfo → TaskSyncInfo × Bool)
    (hF : changed = false) (hEndF : (syncUpdateAt syncs changed idx upd).2 = false) :
    (syncUpdateAt syncs changed idx upd).1 = syncs := by
  subst hF
  exact (syncUpdateAt_eq_of_false syncs idx upd hEndF).1

private theorem syncStepDramPair_eq_of_unchanged
    (pre : Array PreparedEmitTask) (fps : Array VerifiedTaskFootprint)
    (hbTbl : Array (Array Bool)) (latestPe : Option Nat) (k i : Nat)
    (a b : VerifiedDramAccess) (st : Array TaskSyncInfo × Bool)
    (hF : st.2 = false) (hEndF : (syncStepDramPair pre fps hbTbl latestPe k i a b st).2 = false) :
    (syncStepDramPair pre fps hbTbl latestPe k i a b st).1 = st.1 := by
  unfold syncStepDramPair at hEndF ⊢
  split at hEndF
  · rename_i hc1; simp only [hc1, ↓reduceIte]
    split at hEndF
    · rename_i hc2; simp only [hc2, ↓reduceIte]
      dsimp only at hEndF ⊢
      split at hEndF
      · rename_i hK; simp only [hK, ↓reduceIte]
        cases hExt : fps[i]!.extProducerTask with
        | none => rfl
        | some p =>
          rw [hExt] at hEndF
          exact syncUpdateAt_eq_of_unchanged st.1 st.2 p _ hF hEndF
      · rename_i hK; simp only [ite_eq_right hK]
        split at hEndF
        · rename_i hNe; simp only [hNe, ↓reduceIte]
          split at hEndF
          · rename_i hNotHb; simp only [hNotHb, ↓reduceIte]
            have hSt1F : (syncUpdateAt st.1 st.2 i (fun s => syncSetSrc1Dep s (syncDramWantDepKind pre fps[i]! i b))).2 = false := by
              let st1 := syncUpdateAt st.1 st.2 i (fun s => syncSetSrc1Dep s (syncDramWantDepKind pre fps[i]! i b))
              cases h1 : st1.2 with
              | false => rfl
              | true =>
                have hT := syncUpdateAt_changed_mono st1.1 st1.2 (i - 1) (fun s => syncSetSrc1Wait s fps[k]!.engine) h1
                change (syncUpdateAt st1.1 st1.2 (i - 1) (fun s => syncSetSrc1Wait s fps[k]!.engine)).2 = false at hEndF
                rw [hT] at hEndF; cases hEndF
            have hEq1 := syncUpdateAt_eq_of_unchanged st.1 st.2 i _ hF hSt1F
            have hEq2 := syncUpdateAt_eq_of_unchanged _ _ (i - 1) _ hSt1F hEndF
            rw [hEq2, hEq1]
          · rename_i hHb; simp only [ite_eq_right hHb]
            exact syncUpdateAt_eq_of_unchanged st.1 st.2 i _ hF hEndF
        · rename_i hNe; simp only [ite_eq_right hNe]
          split at hEndF
          · rename_i hPe; simp only [hPe, ↓reduceIte]
            exact syncUpdateAt_eq_of_unchanged st.1 st.2 i _ hF hEndF
          · rename_i hPe; simp only [ite_eq_right hPe]
            exact syncUpdateAt_eq_of_unchanged st.1 st.2 i _ hF hEndF
    · rename_i hc2; simp only [ite_eq_right hc2]
  · rename_i hc1; simp only [ite_eq_right hc1]

private theorem syncStepL2Pair_eq_of_unchanged
    (fps : Array VerifiedTaskFootprint) (hbTbl hblTbl : Array (Array Bool))
    (latestNe latestPe : Option Nat) (k i : Nat) (a b : VerifiedL2Access)
    (st : Array TaskSyncInfo × Bool) (hF : st.2 = false)
    (hEndF : (syncStepL2Pair fps hbTbl hblTbl latestNe latestPe k i a b st).2 = false) :
    (syncStepL2Pair fps hbTbl hblTbl latestNe latestPe k i a b st).1 = st.1 := by
  unfold syncStepL2Pair at hEndF ⊢
  split at hEndF
  · rename_i hc1; simp only [hc1, ↓reduceIte]
    split at hEndF
    · rename_i hc2; simp only [hc2, ↓reduceIte]
      dsimp only at hEndF ⊢
      split at hEndF
      · rename_i hc3; simp only [hc3, ↓reduceIte]
        exact syncUpdateAt_eq_of_unchanged st.1 st.2 i _ hF hEndF
      · rename_i hc3; simp only [ite_eq_right hc3]
        exact syncUpdateAt_eq_of_unchanged st.1 st.2 i _ hF hEndF
    · rename_i hc2; simp only [ite_eq_right hc2]
  · rename_i hc1; simp only [ite_eq_right hc1]

private theorem syncStepDonation_eq_of_unchanged
    (pre : Array PreparedEmitTask) (hbTbl : Array (Array Bool)) (i : Nat) (d : BufferDonation)
    (st : Array TaskSyncInfo × Bool) (hF : st.2 = false)
    (hEndF : (syncStepDonation pre hbTbl i d st).2 = false) :
    (syncStepDonation pre hbTbl i d st).1 = st.1 := by
  unfold syncStepDonation at hEndF ⊢
  split at hEndF
  · rename_i hc1; simp only [hc1, ↓reduceIte]
    split at hEndF
    · rename_i hc2; simp only [hc2, ↓reduceIte]
      exact syncUpdateAt_eq_of_unchanged st.1 st.2 i _ hF hEndF
    · rename_i hc2; simp only [ite_eq_right hc2]
  · rename_i hc1; simp only [ite_eq_right hc1]

private theorem syncFoldLt_eq_of_unchanged
    (n : Nat) (f : Nat → Array TaskSyncInfo × Bool → Array TaskSyncInfo × Bool)
    (hMono : ∀ i < n, ∀ st, st.2 = true → (f i st).2 = true)
    (hEq : ∀ i < n, ∀ st, st.2 = false → (f i st).2 = false → (f i st).1 = st.1) :
    ∀ st, st.2 = false → (syncFoldLt n st f).2 = false → (syncFoldLt n st f).1 = st.1 := by
  intro st hF hEndF
  exact (syncFoldLt_unchanged_every_step n st f hMono hEq hF hEndF).1

private theorem barResource_eq_of_beq {r1 r2 : BarResource} (h : (r1 == r2) = true) : r1 = r2 := by
  cases r1 with
  | surface i1 n1 =>
    cases r2 with
    | surface i2 n2 =>
      have h' : (i1 == i2 && n1 == n2) = true := h
      simp only [Bool.and_eq_true, beq_iff_eq] at h'
      rw [h'.1, h'.2]
    | scratch => cases h
    | kernel => cases h
  | scratch =>
    cases r2 with
    | scratch => rfl
    | surface _ _ => cases h
    | kernel => cases h
  | kernel =>
    cases r2 with
    | kernel => rfl
    | surface _ _ => cases h
    | scratch => cases h

/-- Whenever `syncStep` reports `changed = false` on a well-formed `pre` and valid `initSyncs`
    with `initSyncs.size = pre.size`, `syncStateConverged pre donations initSyncs = true`! -/
theorem syncStep_unchanged_implies_converged
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (initSyncs : Array TaskSyncInfo)
    (hWf : SyncPreWellFormed pre)
    (hSz : initSyncs.size = pre.size)
    (hVal : ∀ i (hi : i < initSyncs.size), syncTaskValid initSyncs[i])
    (hNoCh : (syncStep pre donations initSyncs).2 = false) :
    syncStateConverged pre donations initSyncs = true := by
  let fps := buildSyncFootprints pre initSyncs
  have hFpsSz : fps.size = pre.size := by simp [fps, buildSyncFootprints]
  have hFpsSync : ∀ idx (hidx : idx < pre.size), fps[idx]!.sync = initSyncs[idx]'(hSz ▸ hidx) := by
    intro idx hidx
    rw [getElem!_pos fps idx (hFpsSz ▸ hidx)]
    simp [fps, buildSyncFootprints, getElem!_pos initSyncs idx (hSz ▸ hidx)]
  have hFpsEng : ∀ idx (hidx : idx < pre.size), fps[idx]!.engine = pre[idx]!.task.engine := by
    intro idx hidx
    rw [getElem!_pos fps idx (hFpsSz ▸ hidx)]
    simp [fps, buildSyncFootprints, hidx]
  have hFpsDram : ∀ idx (hidx : idx < pre.size), fps[idx]!.dramAccesses = pre[idx]!.dramAccesses := by
    intro idx hidx
    rw [getElem!_pos fps idx (hFpsSz ▸ hidx)]
    simp [fps, buildSyncFootprints, hidx]
  have hFpsExt : ∀ idx (hidx : idx < pre.size), fps[idx]!.extProducerTask = pre[idx]!.extProducerTask? := by
    intro idx hidx
    rw [getElem!_pos fps idx (hFpsSz ▸ hidx)]
    simp [fps, buildSyncFootprints, hidx]
  let tbls := buildHBReachTables fps
  let hbTbl := tbls.1
  let hblTbl := tbls.2
  let lats := vLatestEngArrays fps
  let latestNeArr := lats.1
  let latestPeArr := lats.2

  -- Define per-level fold bodies with exact monotonicity & unchanged-equality lemmas
  let bodyDramB := fun (k i : Nat) (a : VerifiedDramAccess) (ib : Nat) (stB : Array TaskSyncInfo × Bool) =>
    syncStepDramPair pre fps hbTbl latestPeArr[i]! k i a fps[i]!.dramAccesses[ib]! stB
  let bodyDramA := fun (k i : Nat) (ia : Nat) (stA : Array TaskSyncInfo × Bool) =>
    syncFoldLt fps[i]!.dramAccesses.size stA (bodyDramB k i fps[k]!.dramAccesses[ia]!)
  let bodyL2B := fun (k i : Nat) (a : VerifiedL2Access) (ib : Nat) (stB : Array TaskSyncInfo × Bool) =>
    syncStepL2Pair fps hbTbl hblTbl latestNeArr[i]! latestPeArr[i]! k i a fps[i]!.l2Accesses[ib]! stB
  let bodyL2A := fun (k i : Nat) (ia : Nat) (stA : Array TaskSyncInfo × Bool) =>
    syncFoldLt fps[i]!.l2Accesses.size stA (bodyL2B k i fps[k]!.l2Accesses[ia]!)
  let bodyK := fun (i : Nat) (k : Nat) (stK : Array TaskSyncInfo × Bool) =>
    let stDram := syncFoldLt fps[k]!.dramAccesses.size stK (bodyDramA k i)
    syncFoldLt fps[k]!.l2Accesses.size stDram (bodyL2A k i)
  let bodyDon := fun (i : Nat) (di : Nat) (stD : Array TaskSyncInfo × Bool) =>
    syncStepDonation pre hbTbl i donations[di]! stD
  let bodyI := fun (i : Nat) (st0 : Array TaskSyncInfo × Bool) =>
    if i == 0 then st0
    else
      let st1 := syncFoldLt i st0 (bodyK i)
      syncFoldLt donations.size st1 (bodyDon i)

  have hDramAMono : ∀ k i ia, ∀ st, st.2 = true → (bodyDramA k i ia st).2 = true := fun k i ia =>
    syncFoldLt_changed_mono_of_step _ _ (fun ib _ stB hc => syncStepDramPair_changed_mono pre fps hbTbl _ k i _ _ stB hc)
  have hDramAEq : ∀ k i ia, ∀ st, st.2 = false → (bodyDramA k i ia st).2 = false → (bodyDramA k i ia st).1 = st.1 := fun k i ia =>
    syncFoldLt_eq_of_unchanged _ _
      (fun ib _ stB hc => syncStepDramPair_changed_mono pre fps hbTbl _ k i _ _ stB hc)
      (fun ib _ stB hF hEF => syncStepDramPair_eq_of_unchanged pre fps hbTbl _ k i _ _ stB hF hEF)
  have hL2AMono : ∀ k i ia, ∀ st, st.2 = true → (bodyL2A k i ia st).2 = true := fun k i ia =>
    syncFoldLt_changed_mono_of_step _ _ (fun ib _ stB hc => syncStepL2Pair_changed_mono fps hbTbl hblTbl _ _ k i _ _ stB hc)
  have hL2AEq : ∀ k i ia, ∀ st, st.2 = false → (bodyL2A k i ia st).2 = false → (bodyL2A k i ia st).1 = st.1 := fun k i ia =>
    syncFoldLt_eq_of_unchanged _ _
      (fun ib _ stB hc => syncStepL2Pair_changed_mono fps hbTbl hblTbl _ _ k i _ _ stB hc)
      (fun ib _ stB hF hEF => syncStepL2Pair_eq_of_unchanged fps hbTbl hblTbl _ _ k i _ _ stB hF hEF)
  have hKMono : ∀ i k, ∀ st, st.2 = true → (bodyK i k st).2 = true := fun i k st hc =>
    syncFoldLt_changed_mono_of_step _ _ (fun ia _ => hL2AMono k i ia) _
      (syncFoldLt_changed_mono_of_step _ _ (fun ia _ => hDramAMono k i ia) st hc)
  have hKEq : ∀ i k, ∀ st, st.2 = false → (bodyK i k st).2 = false → (bodyK i k st).1 = st.1 := by
    intro i k st hF hEF
    have hDramF : (syncFoldLt fps[k]!.dramAccesses.size st (bodyDramA k i)).2 = false := by
      cases h1 : (syncFoldLt fps[k]!.dramAccesses.size st (bodyDramA k i)).2 with
      | false => rfl
      | true =>
        have hT := syncFoldLt_changed_mono_of_step fps[k]!.l2Accesses.size (bodyL2A k i) (fun ia _ => hL2AMono k i ia) _ h1
        rw [hT] at hEF; cases hEF
    have hEq1 := syncFoldLt_eq_of_unchanged _ _ (fun ia _ => hDramAMono k i ia) (fun ia _ => hDramAEq k i ia) st hF hDramF
    have hEq2 := syncFoldLt_eq_of_unchanged _ _ (fun ia _ => hL2AMono k i ia) (fun ia _ => hL2AEq k i ia) _ hDramF hEF
    rw [hEq2, hEq1]
  have hDonMono : ∀ i di, ∀ st, st.2 = true → (bodyDon i di st).2 = true := fun i di st hc =>
    syncStepDonation_changed_mono pre hbTbl i _ st hc
  have hDonEq : ∀ i di, ∀ st, st.2 = false → (bodyDon i di st).2 = false → (bodyDon i di st).1 = st.1 := fun i di st hF hEF =>
    syncStepDonation_eq_of_unchanged pre hbTbl i _ st hF hEF
  have hIMono : ∀ i, ∀ st, st.2 = true → (bodyI i st).2 = true := by
    intro i st hc; dsimp only [bodyI]
    split
    · exact hc
    · exact syncFoldLt_changed_mono_of_step _ _ (fun di _ => hDonMono i di) _
        (syncFoldLt_changed_mono_of_step _ _ (fun k _ => hKMono i k) st hc)
  have hIEq : ∀ i, ∀ st, st.2 = false → (bodyI i st).2 = false → (bodyI i st).1 = st.1 := by
    intro i st hF hEF; dsimp only [bodyI] at hEF ⊢
    split at hEF
    · rename_i hEq0; simp only [hEq0, ↓reduceIte]
    · rename_i hne; simp only [ite_eq_right hne]
      have hSt1F : (syncFoldLt i st (bodyK i)).2 = false := by
        cases h1 : (syncFoldLt i st (bodyK i)).2 with
        | false => rfl
        | true =>
          have hT := syncFoldLt_changed_mono_of_step donations.size (bodyDon i) (fun di _ => hDonMono i di) _ h1
          rw [hT] at hEF; cases hEF
      have hEq1 := syncFoldLt_eq_of_unchanged _ _ (fun k _ => hKMono i k) (fun k _ => hKEq i k) st hF hSt1F
      have hEq2 := syncFoldLt_eq_of_unchanged _ _ (fun di _ => hDonMono i di) (fun di _ => hDonEq i di) _ hSt1F hEF
      rw [hEq2, hEq1]

  have hOuterI : ∀ i < pre.size, (bodyI i (initSyncs, false)).2 = false :=
    (syncFoldLt_unchanged_every_step pre.size (initSyncs, false) bodyI
      (fun i _ => hIMono i) (fun i _ => hIEq i) rfl hNoCh).2

  -- Helper: extract per-(i, k) and per-(i, di) unchanged facts
  have hPerTask : ∀ i (hi : i < pre.size), i ≠ 0 →
      (syncFoldLt i (initSyncs, false) (bodyK i)).2 = false ∧
      (syncFoldLt donations.size (initSyncs, false) (bodyDon i)).2 = false := by
    intro i hi hne
    have hI := hOuterI i hi
    dsimp only [bodyI] at hI
    have hneB : (i == 0) = false := by simp [hne]
    rw [hneB] at hI; simp only [Bool.false_eq_true, ↓reduceIte] at hI
    have hSt1F : (syncFoldLt i (initSyncs, false) (bodyK i)).2 = false := by
      cases h1 : (syncFoldLt i (initSyncs, false) (bodyK i)).2 with
      | false => rfl
      | true =>
        have hT := syncFoldLt_changed_mono_of_step donations.size (bodyDon i) (fun di _ => hDonMono i di) _ h1
        rw [hT] at hI; cases hI
    have hSt1Eq : (syncFoldLt i (initSyncs, false) (bodyK i)) = (initSyncs, false) := by
      have hEq1 := syncFoldLt_eq_of_unchanged _ _ (fun k _ => hKMono i k) (fun k _ => hKEq i k) (initSyncs, false) rfl hSt1F
      cases hst : syncFoldLt i (initSyncs, false) (bodyK i) with
      | mk a b => simp only [hst] at hEq1 hSt1F; subst hEq1; subst hSt1F; rfl
    rw [hSt1Eq] at hI
    exact ⟨hSt1F, hI⟩

  -- Now prove `syncStateConverged pre donations initSyncs = true`!
  unfold syncStateConverged
  dsimp only
  simp only [Bool.and_eq_true]
  constructor
  · rw [syncAllLt_iff]
    intro i hiFps
    have hi : i < pre.size := hFpsSz ▸ hiFps
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have hi0f : (i == 0) = false := by simp [hi0]
      simp only [hi0f, Bool.false_eq_true, ↓reduceIte]
      have hKFold := (hPerTask i hi hi0).1
      have hEachK := (syncFoldLt_unchanged_every_step i (initSyncs, false) (bodyK i)
        (fun k _ => hKMono i k) (fun k _ => hKEq i k) rfl hKFold).2
      rw [syncAllLt_iff]
      intro k hk
      have hkSz : k < pre.size := Nat.lt_trans hk hi
      have hKStep := hEachK k hk
      dsimp only [bodyK] at hKStep
      have hDramFold : (syncFoldLt fps[k]!.dramAccesses.size (initSyncs, false) (bodyDramA k i)).2 = false := by
        cases h1 : (syncFoldLt fps[k]!.dramAccesses.size (initSyncs, false) (bodyDramA k i)).2 with
        | false => rfl
        | true =>
          have hT := syncFoldLt_changed_mono_of_step fps[k]!.l2Accesses.size (bodyL2A k i) (fun ia _ => hL2AMono k i ia) _ h1
          rw [hT] at hKStep; cases hKStep
      have hDramFoldEq : syncFoldLt fps[k]!.dramAccesses.size (initSyncs, false) (bodyDramA k i) = (initSyncs, false) := by
        have hEq1 := syncFoldLt_eq_of_unchanged _ _ (fun ia _ => hDramAMono k i ia) (fun ia _ => hDramAEq k i ia) (initSyncs, false) rfl hDramFold
        cases hst : syncFoldLt fps[k]!.dramAccesses.size (initSyncs, false) (bodyDramA k i) with
        | mk a b => simp only [hst] at hEq1 hDramFold; subst hEq1; subst hDramFold; rfl
      rw [hDramFoldEq] at hKStep
      simp only [Bool.and_eq_true]
      constructor
      · -- DRAM pairs
        have hEachDramA := (syncFoldLt_unchanged_every_step _ (initSyncs, false) (bodyDramA k i)
          (fun ia _ => hDramAMono k i ia) (fun ia _ => hDramAEq k i ia) rfl hDramFold).2
        rw [syncAllLt_iff]
        intro ia hia
        have hEachDramB := (syncFoldLt_unchanged_every_step _ (initSyncs, false) (bodyDramB k i fps[k]!.dramAccesses[ia]!)
          (fun ib _ stB hc => syncStepDramPair_changed_mono pre fps hbTbl _ k i _ _ stB hc)
          (fun ib _ stB hF hEF => syncStepDramPair_eq_of_unchanged pre fps hbTbl _ k i _ _ stB hF hEF)
          rfl (hEachDramA ia hia)).2
        rw [syncAllLt_iff]
        intro ib hib
        split
        · rename_i hConf
          cases hSatF : syncDramPairSatisfied pre fps hbTbl latestPeArr[i]! k i
              fps[k]!.dramAccesses[ia]! fps[i]!.dramAccesses[ib]! with
          | true => rfl
          | false =>
            exfalso
            have hPairF := hEachDramB ib hib
            dsimp only [bodyDramB] at hPairF
            have hConfB : (fps[k]!.dramAccesses[ia]!.resource == fps[i]!.dramAccesses[ib]!.resource &&
                (fps[k]!.dramAccesses[ia]!.isWrite || fps[i]!.dramAccesses[ib]!.isWrite) &&
                vIntervalsOverlap fps[k]!.dramAccesses[ia]!.lo fps[k]!.dramAccesses[ia]!.hi
                  fps[i]!.dramAccesses[ib]!.lo fps[i]!.dramAccesses[ib]!.hi) = true := by
              change (((buildSyncFootprints pre initSyncs)[k]!.dramAccesses[ia]!.resource ==
                  (buildSyncFootprints pre initSyncs)[i]!.dramAccesses[ib]!.resource) &&
                  ((buildSyncFootprints pre initSyncs)[k]!.dramAccesses[ia]!.isWrite ||
                   (buildSyncFootprints pre initSyncs)[i]!.dramAccesses[ib]!.isWrite) &&
                  vIntervalsOverlap (buildSyncFootprints pre initSyncs)[k]!.dramAccesses[ia]!.lo
                    (buildSyncFootprints pre initSyncs)[k]!.dramAccesses[ia]!.hi
                    (buildSyncFootprints pre initSyncs)[i]!.dramAccesses[ib]!.lo
                    (buildSyncFootprints pre initSyncs)[i]!.dramAccesses[ib]!.hi) = true
              rw [hConf.1.1, hConf.1.2, hConf.2]; rfl
            unfold syncStepDramPair at hPairF
            rw [hConfB, hSatF] at hPairF
            simp only [↓reduceIte, Bool.not_false] at hPairF
            by_cases hPortK : (fps[i]!.dramAccesses[ib]!.port == .kernel) = true
            · simp only [hPortK, ↓reduceIte] at hPairF
              cases hExt : fps[i]!.extProducerTask with
              | none =>
                unfold syncDramPairSatisfied at hSatF
                simp [hPortK, hExt] at hSatF
              | some p =>
                rw [hExt] at hPairF
                have hPortKEq : fps[i]!.dramAccesses[ib]!.port = .kernel := by
                  cases hP : fps[i]!.dramAccesses[ib]!.port <;> rw [hP] at hPortK <;> first | rfl | cases hPortK
                have hConfParts : fps[k]!.dramAccesses[ia]!.resource = fps[i]!.dramAccesses[ib]!.resource ∧
                    (fps[k]!.dramAccesses[ia]!.isWrite = true ∨ fps[i]!.dramAccesses[ib]!.isWrite = true) ∧
                    vIntervalsOverlap fps[k]!.dramAccesses[ia]!.lo fps[k]!.dramAccesses[ia]!.hi
                      fps[i]!.dramAccesses[ib]!.lo fps[i]!.dramAccesses[ib]!.hi = true :=
                  ⟨barResource_eq_of_beq hConf.1.1, (Bool.or_eq_true _ _).mp hConf.1.2, hConf.2⟩
                have hPBounds : k ≤ p ∧ p < pre.size := by
                  have hDramK := hFpsDram k hkSz
                  have hDramI := hFpsDram i hi
                  have hExtI := hFpsExt i hi
                  exact hWf i hi k hk ia (hDramK ▸ hia) ib (hDramI ▸ hib)
                    (by rw [← hDramK, ← hDramI]; exact hConfParts.1)
                    (by rw [← hDramK, ← hDramI]; exact hConfParts.2.1)
                    (by rw [← hDramK, ← hDramI]; exact hConfParts.2.2)
                    (by rw [← hDramI]; exact hPortKEq)
                    p (by rw [← hExtI]; exact hExt)
                by_cases hkpEq : k = p
                · unfold syncDramPairSatisfied at hSatF
                  simp [hPortK, hExt, hkpEq] at hSatF
                · have hkpLt : k < p := by omega
                  have hUpdF := (syncUpdateAt_eq_of_false initSyncs p _ hPairF).2 (hSz ▸ hPBounds.2)
                  have hWaitP := (syncSetSrc1Wait_taskProgress initSyncs[p] fps[k]!.engine (hVal p (hSz ▸ hPBounds.2))).2.2.2 hUpdF
                  have hHb : HB fps k p := waitBit_implies_hb_any_eng fps k p hkpLt (hFpsSz ▸ hPBounds.2)
                    ⟨fun he => by rw [hFpsSync p hPBounds.2]; exact hWaitP.2.1 he,
                     fun he => by rw [hFpsSync p hPBounds.2]; exact hWaitP.2.2 he⟩
                  have hReach : reachB hbTbl k p = true := (buildHBReachTables_hb_iff_local fps k p (hFpsSz ▸ hPBounds.2)).mpr hHb
                  unfold syncDramPairSatisfied at hSatF
                  simp [hPortK, hExt, hReach, hbTbl, tbls] at hSatF
            · have hPortKF : (fps[i]!.dramAccesses[ib]!.port == .kernel) = false := by
                cases h : (fps[i]!.dramAccesses[ib]!.port == .kernel) <;> simp_all
              simp only [hPortKF, Bool.false_eq_true, ↓reduceIte] at hPairF
              by_cases hNeS1 : (fps[i]!.engine == .ne && fps[i]!.dramAccesses[ib]!.port == .src1Dma) = true
              · simp only [hNeS1, ↓reduceIte] at hPairF
                let want := syncDramWantDepKind pre fps[i]! i fps[i]!.dramAccesses[ib]!
                have hWant12 := syncDramWantDepKind_one_or_two pre fps[i]! i fps[i]!.dramAccesses[ib]!
                have hSt1F : (syncUpdateAt initSyncs false i (fun s => syncSetSrc1Dep s want)).2 = false := by
                  split at hPairF
                  · let st1 := syncUpdateAt initSyncs false i (fun s => syncSetSrc1Dep s want)
                    cases h1 : st1.2 with
                    | false => rfl
                    | true =>
                      have hT := syncUpdateAt_changed_mono st1.1 st1.2 (i - 1) (fun s => syncSetSrc1Wait s fps[k]!.engine) h1
                      change (syncUpdateAt st1.1 st1.2 (i - 1) (fun s => syncSetSrc1Wait s fps[k]!.engine)).2 = false at hPairF
                      rw [hT] at hPairF; cases hPairF
                  · exact hPairF
                have hDepF := (syncUpdateAt_eq_of_false initSyncs i _ hSt1F).2 (hSz ▸ hi)
                have hDepSat := (syncSetSrc1Dep_monotone_progress initSyncs[i] want (hVal i (hSz ▸ hi)) hWant12).2.2.2 hDepF
                have hNotHbEq : (k == i - 1 || reachB hbTbl k (i - 1)) = false := by
                  unfold syncDramPairSatisfied at hSatF
                  simp only [hPortKF, Bool.false_eq_true, ↓reduceIte, hNeS1] at hSatF
                  have hSyncI := hFpsSync i hi
                  rw [hSyncI] at hSatF
                  rw [hDepSat.2.1, hDepSat.2.2] at hSatF
                  simpa [hbTbl, tbls] using hSatF
                have hkNePred : k ≠ i - 1 := by
                  intro heq; simp [heq] at hNotHbEq
                have hkLtPred : k < i - 1 := by omega
                have hPredLt : i - 1 < pre.size := by omega
                have hSt1Eq : (syncUpdateAt initSyncs false i (fun s => syncSetSrc1Dep s want)) = (initSyncs, false) := by
                  have hEq1 := (syncUpdateAt_eq_of_false initSyncs i _ hSt1F).1
                  cases hs1 : syncUpdateAt initSyncs false i (fun s => syncSetSrc1Dep s want) with
                  | mk a b => simp only [hs1] at hEq1 hSt1F; subst hEq1; subst hSt1F; rfl
                have hSt1Eq' : syncUpdateAt initSyncs false i (fun s => syncSetSrc1Dep s (syncDramWantDepKind pre fps[i]! i fps[i]!.dramAccesses[ib]!)) = (initSyncs, false) := hSt1Eq
                simp only [hNotHbEq, Bool.not_false, ↓reduceIte] at hPairF
                rw [hSt1Eq'] at hPairF
                dsimp only at hPairF
                have hWaitPredF := (syncUpdateAt_eq_of_false initSyncs (i - 1) _ hPairF).2 (hSz ▸ hPredLt)
                have hWaitPred := (syncSetSrc1Wait_taskProgress initSyncs[i - 1] fps[k]!.engine (hVal (i - 1) (hSz ▸ hPredLt))).2.2.2 hWaitPredF
                have hHb : HB fps k (i - 1) := waitBit_implies_hb_any_eng fps k (i - 1) hkLtPred (hFpsSz ▸ hPredLt)
                  ⟨fun he => by rw [hFpsSync (i - 1) hPredLt]; exact hWaitPred.2.1 he,
                   fun he => by rw [hFpsSync (i - 1) hPredLt]; exact hWaitPred.2.2 he⟩
                have hReach : reachB hbTbl k (i - 1) = true :=
                  (buildHBReachTables_hb_iff_local fps k (i - 1) (hFpsSz ▸ hPredLt)).mpr hHb
                simp [hReach] at hNotHbEq
              · have hNeS1F : (fps[i]!.engine == .ne && fps[i]!.dramAccesses[ib]!.port == .src1Dma) = false :=
                  Bool.eq_false_iff.mpr hNeS1
                simp only [hNeS1F, Bool.false_eq_true, ↓reduceIte] at hPairF
                by_cases hPeS2 : (fps[i]!.engine == .pe && fps[i]!.dramAccesses[ib]!.port == .src2Dma) = true
                · simp only [hPeS2, ↓reduceIte] at hPairF
                  have hUpdF := (syncUpdateAt_eq_of_false initSyncs i _ hPairF).2 (hSz ▸ hi)
                  have hWaitI := (syncSetSrc2Wait_taskProgress initSyncs[i] fps[k]!.engine (hVal i (hSz ▸ hi))).2.2.2 hUpdF
                  have hOr := src2WaitBit_implies_vSrc2Wait fps k i hk (hFpsSz ▸ hi)
                    ⟨fun he => by rw [hFpsSync i hi]; exact hWaitI.2.1 he,
                     fun he => by rw [hFpsSync i hi]; exact hWaitI.2.2 he⟩
                  unfold syncDramPairSatisfied at hSatF
                  simp only [hPortKF, hNeS1F, Bool.false_eq_true, ↓reduceIte, hPeS2] at hSatF
                  rcases hOr with h22 | h5
                  · simp [h22, latestPeArr, lats, hbTbl, tbls] at hSatF
                  · simp [h5, hbTbl, tbls] at hSatF
                · have hPeS2F : (fps[i]!.engine == .pe && fps[i]!.dramAccesses[ib]!.port == .src2Dma) = false :=
                    Bool.eq_false_iff.mpr hPeS2
                  simp only [hPeS2F, Bool.false_eq_true, ↓reduceIte] at hPairF
                  have hUpdF := (syncUpdateAt_eq_of_false initSyncs i _ hPairF).2 (hSz ▸ hi)
                  have hWaitI := (syncSetSrc1Wait_taskProgress initSyncs[i] fps[k]!.engine (hVal i (hSz ▸ hi))).2.2.2 hUpdF
                  have hHb : HB fps k i := waitBit_implies_hb_any_eng fps k i hk (hFpsSz ▸ hi)
                    ⟨fun he => by rw [hFpsSync i hi]; exact hWaitI.2.1 he,
                     fun he => by rw [hFpsSync i hi]; exact hWaitI.2.2 he⟩
                  have hReach : reachB hbTbl k i = true :=
                    (buildHBReachTables_hb_iff_local fps k i (hFpsSz ▸ hi)).mpr hHb
                  unfold syncDramPairSatisfied at hSatF
                  simp only [hPortKF, hNeS1F, hPeS2F, Bool.false_eq_true, ↓reduceIte] at hSatF
                  split at hSatF <;> simp [hReach, hbTbl, tbls] at hSatF
        · rfl
      · -- L2 pairs
        have hEachL2A := (syncFoldLt_unchanged_every_step _ (initSyncs, false) (bodyL2A k i)
          (fun ia _ => hL2AMono k i ia) (fun ia _ => hL2AEq k i ia) rfl hKStep).2
        rw [syncAllLt_iff]
        intro ia hia
        have hEachL2B := (syncFoldLt_unchanged_every_step _ (initSyncs, false) (bodyL2B k i fps[k]!.l2Accesses[ia]!)
          (fun ib _ stB hc => syncStepL2Pair_changed_mono fps hbTbl hblTbl _ _ k i _ _ stB hc)
          (fun ib _ stB hF hEF => syncStepL2Pair_eq_of_unchanged fps hbTbl hblTbl _ _ k i _ _ stB hF hEF)
          rfl (hEachL2A ia hia)).2
        rw [syncAllLt_iff]
        intro ib hib
        split
        · rename_i hConf
          cases hSatF : syncL2PairSatisfied fps hbTbl hblTbl latestNeArr[i]! latestPeArr[i]! k i
              fps[k]!.l2Accesses[ia]! fps[i]!.l2Accesses[ib]! with
          | true => rfl
          | false =>
            exfalso
            have hPairF := hEachL2B ib hib
            dsimp only [bodyL2B] at hPairF
            have hConfB : ((fps[k]!.l2Accesses[ia]!.isWrite || fps[i]!.l2Accesses[ib]!.isWrite) &&
                vIntervalsOverlap fps[k]!.l2Accesses[ia]!.lo fps[k]!.l2Accesses[ia]!.hi
                  fps[i]!.l2Accesses[ib]!.lo fps[i]!.l2Accesses[ib]!.hi) = true := by
              change (((buildSyncFootprints pre initSyncs)[k]!.l2Accesses[ia]!.isWrite ||
                   (buildSyncFootprints pre initSyncs)[i]!.l2Accesses[ib]!.isWrite) &&
                  vIntervalsOverlap (buildSyncFootprints pre initSyncs)[k]!.l2Accesses[ia]!.lo
                    (buildSyncFootprints pre initSyncs)[k]!.l2Accesses[ia]!.hi
                    (buildSyncFootprints pre initSyncs)[i]!.l2Accesses[ib]!.lo
                    (buildSyncFootprints pre initSyncs)[i]!.l2Accesses[ib]!.hi) = true
              rw [hConf.1, hConf.2]; rfl
            unfold syncStepL2Pair at hPairF
            rw [hConfB, hSatF] at hPairF
            simp only [↓reduceIte, Bool.not_false] at hPairF
            by_cases hPeS2 : (fps[i]!.engine == .pe &&
                (fps[i]!.l2Accesses[ib]!.role == .src2Stage || fps[i]!.l2Accesses[ib]!.role == .src2L2)) = true
            · simp only [hPeS2, ↓reduceIte] at hPairF
              have hUpdF := (syncUpdateAt_eq_of_false initSyncs i _ hPairF).2 (hSz ▸ hi)
              have hWaitI := (syncSetSrc2Wait_taskProgress initSyncs[i] fps[k]!.engine (hVal i (hSz ▸ hi))).2.2.2 hUpdF
              have hOr := src2WaitBit_implies_vSrc2Wait fps k i hk (hFpsSz ▸ hi)
                ⟨fun he => by rw [hFpsSync i hi]; exact hWaitI.2.1 he,
                 fun he => by rw [hFpsSync i hi]; exact hWaitI.2.2 he⟩
              unfold syncL2PairSatisfied at hSatF
              simp only [hPeS2, ↓reduceIte] at hSatF
              rcases hOr with h22 | h5
              · simp [h22, latestPeArr, lats, hbTbl, tbls] at hSatF
              · simp [h5, hbTbl, tbls] at hSatF
            · have hPeS2F : (fps[i]!.engine == .pe &&
                  (fps[i]!.l2Accesses[ib]!.role == .src2Stage || fps[i]!.l2Accesses[ib]!.role == .src2L2)) = false :=
                Bool.eq_false_iff.mpr hPeS2
              simp only [hPeS2F, Bool.false_eq_true, ↓reduceIte] at hPairF
              have hUpdF := (syncUpdateAt_eq_of_false initSyncs i _ hPairF).2 (hSz ▸ hi)
              have hWaitI := (syncSetSrc1Wait_taskProgress initSyncs[i] fps[k]!.engine (hVal i (hSz ▸ hi))).2.2.2 hUpdF
              unfold syncL2PairSatisfied at hSatF
              simp only [hPeS2F, Bool.false_eq_true, ↓reduceIte] at hSatF
              split at hSatF
              · have hOr := src1WaitBit_implies_vSrc2Wait fps k i hk (hFpsSz ▸ hi)
                  ⟨fun he => by rw [hFpsSync i hi]; exact hWaitI.2.1 he,
                   fun he => by rw [hFpsSync i hi]; exact hWaitI.2.2 he⟩
                rcases hOr with h5 | h22
                · simp [h5, hbTbl, tbls] at hSatF
                · simp [h22, latestPeArr, lats, hbTbl, tbls] at hSatF
              · have hHb : HB fps k i := waitBit_implies_hb_any_eng fps k i hk (hFpsSz ▸ hi)
                  ⟨fun he => by rw [hFpsSync i hi]; exact hWaitI.2.1 he,
                   fun he => by rw [hFpsSync i hi]; exact hWaitI.2.2 he⟩
                have hHbl : HBL fps k i := hb_imp_hbl fps hHb
                have hReachL : reachB hblTbl k i = true :=
                  (buildHBReachTables_hbl_iff_local fps k i (hFpsSz ▸ hi)).mpr hHbl
                simp [hReachL, hblTbl, tbls] at hSatF
        · rfl
  · -- Donations
    rw [syncAllLt_iff]
    intro di hdi
    split
    · rename_i hAct
      simp only [decide_eq_true_eq] at hAct
      let d := donations[di]!
      have hFwLt : d.firstWriteTask < pre.size := hFpsSz ▸ hAct.1
      have hLrLtFw : d.lastReadTask < d.firstWriteTask := hAct.2
      have hFwNe0 : d.firstWriteTask ≠ 0 := by omega
      have hLrLt : d.lastReadTask < pre.size := Nat.lt_trans hLrLtFw hFwLt
      have hDonFold := (hPerTask d.firstWriteTask hFwLt hFwNe0).2
      have hEachDon := (syncFoldLt_unchanged_every_step donations.size (initSyncs, false) (bodyDon d.firstWriteTask)
        (fun j _ => hDonMono d.firstWriteTask j) (fun j _ => hDonEq d.firstWriteTask j) rfl hDonFold).2
      have hStepD := hEachDon di hdi
      dsimp only [bodyDon] at hStepD
      cases hSatF : syncDonationSatisfied hbTbl d with
      | true => rfl
      | false =>
        exfalso
        unfold syncStepDonation at hStepD
        have hCondD : (d.firstWriteTask == d.firstWriteTask && d.lastReadTask < d.firstWriteTask) = true := by
          simp [hLrLtFw]
        rw [hCondD, hSatF] at hStepD
        simp only [↓reduceIte, Bool.not_false] at hStepD
        have hUpdF := (syncUpdateAt_eq_of_false initSyncs d.firstWriteTask _ hStepD).2 (hSz ▸ hFwLt)
        have hWaitFw := (syncSetSrc1Wait_taskProgress initSyncs[d.firstWriteTask] pre[d.lastReadTask]!.task.engine
          (hVal d.firstWriteTask (hSz ▸ hFwLt))).2.2.2 hUpdF
        have hHb : HB fps d.lastReadTask d.firstWriteTask :=
          waitBit_implies_hb_any_eng fps d.lastReadTask d.firstWriteTask hLrLtFw (hFpsSz ▸ hFwLt)
            ⟨fun he => by
              rw [hFpsSync d.firstWriteTask hFwLt]
              exact hWaitFw.2.1 (by rw [← hFpsEng d.lastReadTask hLrLt]; exact he),
             fun he => by
              rw [hFpsSync d.firstWriteTask hFwLt]
              exact hWaitFw.2.2 (by rw [← hFpsEng d.lastReadTask hLrLt]; exact he)⟩
        have hReach : reachB hbTbl d.lastReadTask d.firstWriteTask = true :=
          (buildHBReachTables_hb_iff_local fps d.lastReadTask d.firstWriteTask (hFpsSz ▸ hFwLt)).mpr hHb
        unfold syncDonationSatisfied at hSatF
        simp [hReach] at hSatF
    · rfl

/-- `cleanupRedundantHandoffs` preserves `syncStateConverged = true` whenever `src2HandoffNe = false`
    across `syncs` (always true for `computeSynchronization`!). -/
theorem cleanupRedundantHandoffs_preserves_syncStateConverged
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (syncs : Array TaskSyncInfo)
    (hSz : syncs.size = pre.size)
    (hNoSrc2HandoffNe : ∀ i (hi : i < syncs.size), syncs[i].src2HandoffNe = false)
    (hConv : syncStateConverged pre donations syncs = true) :
    syncStateConverged pre donations (syncs.map cleanupRedundantHandoffs) = true := by
  let fps := buildSyncFootprints pre syncs
  have hMapFps : buildSyncFootprints pre (syncs.map cleanupRedundantHandoffs) = cleanupFootprints fps := by
    apply Array.ext_getElem?
    intro i
    by_cases hi : i < pre.size
    · dsimp only [fps, buildSyncFootprints, cleanupFootprints]
      rw [Array.getElem?_ofFn, Array.getElem?_map, Array.getElem?_ofFn]
      simp only [hi, ↓reduceDIte, Option.map_some]
      have hiS : i < syncs.size := hSz ▸ hi
      rw [getElem!_pos (syncs.map cleanupRedundantHandoffs) i (by rw [Array.size_map]; exact hiS),
          getElem!_pos syncs i hiS, Array.getElem_map]
    · simp [fps, buildSyncFootprints, cleanupFootprints, hi]
  have hFpsSz : fps.size = pre.size := by simp [fps, buildSyncFootprints]
  have hCleanSz : (cleanupFootprints fps).size = pre.size := by simp [cleanupFootprints, hFpsSz]
  have hTblEq := cleanupFootprints_preserves_buildHBReachTables fps
  have hLatEq : vLatestEngArrays (cleanupFootprints fps) = vLatestEngArrays fps := by
    have hAux : ∀ rem i lastNe lastPe neArr peArr,
        rem = fps.size - i → i ≤ fps.size →
        vLatestEngArraysAux (cleanupFootprints fps) (cleanupFootprints fps).size i lastNe lastPe neArr peArr =
        vLatestEngArraysAux fps fps.size i lastNe lastPe neArr peArr := by
      intro rem
      induction rem with
      | zero =>
        intro i _ _ _ _ hrem hi
        have : i = fps.size := by omega
        subst this; unfold vLatestEngArraysAux
        rw [show (cleanupFootprints fps).size = fps.size from by simp [cleanupFootprints]]; simp
      | succ r ih =>
        intro i lastNe lastPe neArr peArr hrem hi
        have hlt : i < fps.size := by omega
        have hCleanSizeEq : (cleanupFootprints fps).size = fps.size := by simp [cleanupFootprints]
        unfold vLatestEngArraysAux
        rw [hCleanSizeEq]
        simp only [hlt, ↓reduceDIte]
        rw [Array.getElem?_eq_getElem (hCleanSizeEq ▸ hlt), Array.getElem?_eq_getElem hlt]
        have hEngEq : ((cleanupFootprints fps)[i]'(hCleanSizeEq ▸ hlt)).engine = fps[i].engine := by
          simp [cleanupFootprints]
        dsimp only
        rw [hEngEq]
        cases fps[i].engine with
        | ne => simpa [hCleanSizeEq] using ih (i + 1) (some i) lastPe (neArr.push lastNe) (peArr.push lastPe) (by omega) (by omega)
        | pe => simpa [hCleanSizeEq] using ih (i + 1) lastNe (some i) (neArr.push lastNe) (peArr.push lastPe) (by omega) (by omega)
    unfold vLatestEngArrays
    have hCleanSizeEq : (cleanupFootprints fps).size = fps.size := by simp [cleanupFootprints]
    have hE : (Array.mkEmpty (cleanupFootprints fps).size : Array (Option Nat)) = Array.mkEmpty fps.size := by
      rw [hCleanSizeEq]
    rw [hE]
    exact hAux fps.size 0 none none _ _ (by omega) (Nat.zero_le _)
  unfold syncStateConverged at hConv ⊢
  dsimp only at hConv ⊢
  rw [hMapFps, hTblEq, hLatEq]
  simp only [Bool.and_eq_true] at hConv ⊢
  refine ⟨?_, ?_⟩
  · rw [syncAllLt_iff]
    intro i hiClean
    have hiFps : i < fps.size := by rw [hCleanSz] at hiClean; rw [hFpsSz]; exact hiClean
    have hiPre : i < pre.size := hFpsSz ▸ hiFps
    have hOldI := (syncAllLt_iff _ _).mp hConv.1 i hiFps
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have hi0f : (i == 0) = false := by simp [hi0]
      simp only [hi0f, Bool.false_eq_true, ↓reduceIte] at hOldI ⊢
      rw [syncAllLt_iff]
      intro k hk
      have hkFps : k < fps.size := Nat.lt_trans hk hiFps
      have hOldK := (syncAllLt_iff _ _).mp hOldI k hk
      simp only [Bool.and_eq_true] at hOldK ⊢
      have hCleanI : (cleanupFootprints fps)[i]! = { fps[i]! with sync := cleanupRedundantHandoffs fps[i]!.sync } := by
        rw [getElem!_pos (cleanupFootprints fps) i hiClean, getElem!_pos fps i hiFps]
        simp [cleanupFootprints]
      have hCleanK : (cleanupFootprints fps)[k]! = { fps[k]! with sync := cleanupRedundantHandoffs fps[k]!.sync } := by
        have hkClean : k < (cleanupFootprints fps).size := by rw [hCleanSz, ← hFpsSz]; exact hkFps
        rw [getElem!_pos (cleanupFootprints fps) k hkClean, getElem!_pos fps k hkFps]
        simp [cleanupFootprints]
      constructor
      · -- DRAM pairs: `syncDramPairSatisfied` does NOT depend on any handoff bit!
        rw [syncAllLt_iff]
        intro ia hia
        rw [hCleanK] at hia
        have hOldA := (syncAllLt_iff _ _).mp hOldK.1 ia hia
        rw [syncAllLt_iff]
        intro ib hib
        rw [hCleanI] at hib
        have hOldB := (syncAllLt_iff _ _).mp hOldA ib hib
        rw [hCleanK, hCleanI]
        dsimp only
        split
        · rename_i hConf
          have hOldSat : syncDramPairSatisfied pre fps (buildHBReachTables fps).1 (vLatestEngArrays fps).2[i]! k i
              fps[k]!.dramAccesses[ia]! fps[i]!.dramAccesses[ib]! = true := by
            split at hOldB
            · exact hOldB
            · contradiction
          unfold syncDramPairSatisfied at hOldSat ⊢
          rw [hCleanI]
          have hCleanEqV : ∀ x (hx : x < fps.size), (cleanupFootprints fps)[x]!.engine = fps[x]!.engine ∧
              (cleanupFootprints fps)[x]!.sync.src1WaitNe5 = fps[x]!.sync.src1WaitNe5 ∧
              (cleanupFootprints fps)[x]!.sync.src1WaitPe22 = fps[x]!.sync.src1WaitPe22 ∧
              (cleanupFootprints fps)[x]!.sync.src2WaitNe5 = fps[x]!.sync.src2WaitNe5 ∧
              (cleanupFootprints fps)[x]!.sync.src2WaitPe22 = fps[x]!.sync.src2WaitPe22 ∧
              (cleanupFootprints fps)[x]!.sync.hasSrc1Dma = fps[x]!.sync.hasSrc1Dma ∧
              (cleanupFootprints fps)[x]!.sync.hasSrc2Dma = fps[x]!.sync.hasSrc2Dma ∧
              (cleanupFootprints fps)[x]!.sync.src1DepKind = fps[x]!.sync.src1DepKind ∧
              (cleanupFootprints fps)[x]!.sync.src1DepDist = fps[x]!.sync.src1DepDist ∧
              (cleanupFootprints fps)[x]!.sync.src2DepKind = fps[x]!.sync.src2DepKind ∧
              (cleanupFootprints fps)[x]!.sync.src2DepDist = fps[x]!.sync.src2DepDist := by
            intro x hx
            rw [getElem!_pos (cleanupFootprints fps) x (by rw [hCleanSz, ← hFpsSz]; exact hx), getElem!_pos fps x hx]
            simp [cleanupFootprints, cleanupRedundantHandoffs]
          have hS2K : ∀ hbEq, vSrc2Kind (cleanupFootprints fps) hbEq k i = vSrc2Kind fps hbEq k i := by
            intro hbEq; unfold vSrc2Kind
            have hi1 : i - 1 < fps.size := by omega
            have h1 := hCleanEqV (i - 1) hi1
            have h2 := hCleanEqV i hiFps
            simp [h1.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2]
          have hS2W22 : ∀ hbEq lp, vSrc2Wait22 { fps[i]! with sync := cleanupRedundantHandoffs fps[i]!.sync } hbEq lp k =
              vSrc2Wait22 fps[i]! hbEq lp k := by
            intro hbEq lp; unfold vSrc2Wait22; simp [cleanupRedundantHandoffs]
          have hS2W5 : ∀ hbEq, vSrc2Wait5 (cleanupFootprints fps) hbEq k i = vSrc2Wait5 fps hbEq k i := by
            intro hbEq; unfold vSrc2Wait5
            rw [hCleanI, hCleanK]; simp only [cleanupRedundantHandoffs]
            have hAnyEq : anyLt (fun j => (cleanupFootprints fps)[j]!.engine == .ne && hbEq k j) i =
                anyLt (fun j => fps[j]!.engine == .ne && hbEq k j) i := by
              have hGen : ∀ m ≤ i, anyLt (fun j => (cleanupFootprints fps)[j]!.engine == .ne && hbEq k j) m =
                  anyLt (fun j => fps[j]!.engine == .ne && hbEq k j) m := by
                intro m
                induction m with
                | zero => intro _; rfl
                | succ r ihr =>
                  intro hr; unfold anyLt
                  rw [ihr (by omega), (hCleanEqV r (by omega)).1]
              exact hGen i (Nat.le_refl _)
            rw [hAnyEq]
          have hRawK : ∀ hbEq, vDramRawKind (cleanupFootprints fps) hbEq k i = vDramRawKind fps hbEq k i := by
            intro hbEq; unfold vDramRawKind; rw [hCleanI]; simp [cleanupRedundantHandoffs]
          have hWantEq : syncDramWantDepKind pre { fps[i]! with sync := cleanupRedundantHandoffs fps[i]!.sync } i fps[i]!.dramAccesses[ib]! =
              syncDramWantDepKind pre fps[i]! i fps[i]!.dramAccesses[ib]! := rfl
          dsimp only at hOldSat ⊢
          rw [hWantEq, hS2K, hS2W22, hS2W5, hRawK]
          simpa [cleanupRedundantHandoffs] using hOldSat
        · rfl
      · -- L2 pairs: any cleared `src1HandoffNe`/`src1HandoffPe` is subsumed by `hbl k i` via `src1WaitNe5`/`src1WaitPe22`!
        rw [syncAllLt_iff]
        intro ia hia
        rw [hCleanK] at hia
        have hOldA := (syncAllLt_iff _ _).mp hOldK.2 ia hia
        rw [syncAllLt_iff]
        intro ib hib
        rw [hCleanI] at hib
        have hOldB := (syncAllLt_iff _ _).mp hOldA ib hib
        rw [hCleanK, hCleanI]
        dsimp only
        split
        · rename_i hConf
          have hOldB : syncL2PairSatisfied fps (buildHBReachTables fps).1 (buildHBReachTables fps).2
              (vLatestEngArrays fps).1[i]! (vLatestEngArrays fps).2[i]! k i
              fps[k]!.l2Accesses[ia]! fps[i]!.l2Accesses[ib]! = true := by
            split at hOldB
            · exact hOldB
            · contradiction
          unfold syncL2PairSatisfied at hOldB ⊢
          rw [hCleanI]
          dsimp only at hOldB ⊢
          have hNoS2 : fps[i]!.sync.src2HandoffNe = false := by
            rw [getElem!_pos fps i hiFps]
            simp only [fps, buildSyncFootprints, Array.getElem_ofFn, getElem!_pos syncs i (hSz ▸ hiPre)]
            exact hNoSrc2HandoffNe i (hSz ▸ hiPre)
          have hS2K : ∀ hbEq, vSrc2Kind (cleanupFootprints fps) hbEq k i = vSrc2Kind fps hbEq k i := by
            intro hbEq; unfold vSrc2Kind
            have hi1 : i - 1 < fps.size := by omega
            rw [getElem!_pos (cleanupFootprints fps) (i - 1) (by rw [hCleanSz, ← hFpsSz]; exact hi1),
                getElem!_pos fps (i - 1) hi1, hCleanI]
            simp [cleanupFootprints, cleanupRedundantHandoffs]
          have hS2W22 : ∀ hbEq lp, vSrc2Wait22 { fps[i]! with sync := cleanupRedundantHandoffs fps[i]!.sync } hbEq lp k =
              vSrc2Wait22 fps[i]! hbEq lp k := by
            intro hbEq lp; unfold vSrc2Wait22; simp [cleanupRedundantHandoffs]
          have hS2W5 : ∀ hbEq, vSrc2Wait5 (cleanupFootprints fps) hbEq k i = vSrc2Wait5 fps hbEq k i := by
            intro hbEq; unfold vSrc2Wait5
            rw [hCleanI, hCleanK]; simp only [cleanupRedundantHandoffs]
            have hGen : ∀ m ≤ i, anyLt (fun j => (cleanupFootprints fps)[j]!.engine == .ne && hbEq k j) m =
                anyLt (fun j => fps[j]!.engine == .ne && hbEq k j) m := by
              intro m
              induction m with
              | zero => intro _; rfl
              | succ r ihr =>
                intro hr; unfold anyLt
                rw [ihr (by omega)]
                rw [getElem!_pos (cleanupFootprints fps) r (by rw [hCleanSz, ← hFpsSz]; omega),
                    getElem!_pos fps r (by omega)]
                simp [cleanupFootprints]
            rw [hGen i (Nat.le_refl _)]
          rw [hS2W22, hS2W5, hS2K]
          by_cases hc1 : (fps[i]!.engine == .pe && (fps[i]!.l2Accesses[ib]!.role == .src2Stage || fps[i]!.l2Accesses[ib]!.role == .src2L2)) = true
          · simp only [hc1, ↓reduceIte] at hOldB ⊢
            simp [cleanupRedundantHandoffs, hNoS2] at hOldB ⊢
            rcases hOldB with h1 | ⟨h2a, ⟨_, h2b, _⟩, _⟩
            · exact Or.inl h1
            · cases hR : fps[i]!.l2Accesses[ib]!.role <;> rw [hR] at h2a h2b <;> cases h2a <;> cases h2b
          · have hc1f : (fps[i]!.engine == .pe && (fps[i]!.l2Accesses[ib]!.role == .src2Stage || fps[i]!.l2Accesses[ib]!.role == .src2L2)) = false :=
              Bool.eq_false_iff.mpr hc1
            simp only [hc1f, Bool.false_eq_true, ↓reduceIte] at hOldB ⊢
            by_cases hc2 : (fps[i]!.l2Accesses[ib]!.role == .src1Stage && fps[k]!.l2Accesses[ia]!.role == .resStage) = true
            · simp only [hc2, ↓reduceIte] at hOldB ⊢
              exact hOldB
            · have hc2f : (fps[i]!.l2Accesses[ib]!.role == .src1Stage && fps[k]!.l2Accesses[ia]!.role == .resStage) = false :=
                Bool.eq_false_iff.mpr hc2
              simp only [hc2f, Bool.false_eq_true, ↓reduceIte] at hOldB ⊢
              simp only [Bool.or_eq_true, cleanupRedundantHandoffs, hNoS2, Bool.false_and, Bool.and_false, Bool.or_false] at hOldB ⊢
              rcases hOldB with (hHbl | hHo2) | hHo3
              · exact Or.inl (Or.inl hHbl)
              · cases hw5 : fps[i]!.sync.src1WaitNe5 with
                | false =>
                  simp only [Bool.not_false, Bool.and_true]
                  exact Or.inl (Or.inr hHo2)
                | true =>
                  left; left
                  simp only [Bool.and_eq_true] at hHo2
                  have hLatNe := (vLatestEngArrays_eq_local fps).2.2.1 i hiFps
                  cases hLN : (vLatestEngArrays fps).1[i]! with
                  | none => rw [hLN] at hHo2; cases hHo2.2
                  | some j =>
                    rw [hLN] at hHo2
                    have hjSpec := vLatestEngBefore_spec fps .ne i j (hLatNe ▸ hLN)
                    have hjiHbl : HBL fps j i :=
                      waitNe5_implies_hbl_all_prior_ne fps j i hjSpec.1 hiFps hjSpec.2.2 (Or.inl hw5)
                    have hkiHbl : HBL fps k i := by
                      simp only [Bool.or_eq_true, beq_iff_eq] at hHo2
                      rcases hHo2.2 with rfl | hRkj
                      · exact hjiHbl
                      · exact Relation.TransGen.trans ((buildHBReachTables_hbl_iff_local fps k j hjSpec.2.1).mp hRkj) hjiHbl
                    exact (buildHBReachTables_hbl_iff_local fps k i hiFps).mpr hkiHbl
              · cases hw22 : fps[i]!.sync.src1WaitPe22 with
                | false =>
                  simp only [Bool.not_false, Bool.and_true]
                  exact Or.inr hHo3
                | true =>
                  left; left
                  simp only [Bool.and_eq_true] at hHo3
                  have hLatPe := (vLatestEngArrays_eq_local fps).2.2.2 i hiFps
                  cases hLP : (vLatestEngArrays fps).2[i]! with
                  | none => rw [hLP] at hHo3; cases hHo3.2
                  | some j =>
                    rw [hLP] at hHo3
                    have hjSpec := vLatestEngBefore_spec fps .pe i j (hLatPe ▸ hLP)
                    have hjiHbl : HBL fps j i :=
                      waitPe22_implies_hbl_all_prior_pe fps j i hjSpec.1 hiFps hjSpec.2.2 (Or.inl hw22)
                    have hkiHbl : HBL fps k i := by
                      simp only [Bool.or_eq_true, beq_iff_eq] at hHo3
                      rcases hHo3.2 with rfl | hRkj
                      · exact hjiHbl
                      · exact Relation.TransGen.trans ((buildHBReachTables_hbl_iff_local fps k j hjSpec.2.1).mp hRkj) hjiHbl
                    exact (buildHBReachTables_hbl_iff_local fps k i hiFps).mpr hkiHbl
        · rfl
  · -- Donations: identical because `hbTbl` and `fps.size` are identical!
    rw [show (cleanupFootprints fps).size = fps.size from Array.size_map]
    exact hConv.2

/-- Every initial `seedTaskSync pre i` satisfies `syncTaskValid` (`src1DepKind ∈ {0, 1, 2}` and `src2HandoffNe = false`). -/
theorem seedTaskSync_valid (pre : Array PreparedEmitTask) (i : Nat) :
    syncTaskValid (seedTaskSync pre i) := by
  unfold seedTaskSync
  split
  · exact ⟨Or.inl rfl, rfl⟩
  · dsimp only
    have hs1Valid : syncTaskValid (match pre[i]!.src1Storage with
        | .l2 _ _ =>
          let isBcastSrc1 : Bool := match pre[i]!.task.tilePlan with
            | .pe pp => pp.hwSrc2?.isSome && pp.hwSrc1 != pp.outDims
            | _ => false
          match pre[i]!.src1L2Producer? with
          | some prod =>
            let prodEng := pre[prod]!.task.engine
            if isBcastSrc1 then
              if prodEng == .ne then { hasSrc1Dma := pre[i]!.hasSrc1Dma, hasSrc2Dma := pre[i]!.hasSrc2Dma, src1WaitNe5 := true }
              else { hasSrc1Dma := pre[i]!.hasSrc1Dma, hasSrc2Dma := pre[i]!.hasSrc2Dma, src1WaitPe22 := true }
            else if prodEng == .ne && latestEngineBefore pre .ne i == some prod then
              { hasSrc1Dma := pre[i]!.hasSrc1Dma, hasSrc2Dma := pre[i]!.hasSrc2Dma, src1HandoffNe := true }
            else if prodEng == .pe && latestEngineBefore pre .pe i == some prod then
              { hasSrc1Dma := pre[i]!.hasSrc1Dma, hasSrc2Dma := pre[i]!.hasSrc2Dma, src1HandoffPe := true }
            else { hasSrc1Dma := pre[i]!.hasSrc1Dma, hasSrc2Dma := pre[i]!.hasSrc2Dma }
          | none => { hasSrc1Dma := pre[i]!.hasSrc1Dma, hasSrc2Dma := pre[i]!.hasSrc2Dma }
        | _ => { hasSrc1Dma := pre[i]!.hasSrc1Dma, hasSrc2Dma := pre[i]!.hasSrc2Dma }) := by
      cases pre[i]!.src1Storage with
      | l2 _ _ =>
        cases pre[i]!.src1L2Producer? with
        | none => exact ⟨Or.inl rfl, rfl⟩
        | some prod =>
          dsimp only
          by_cases hBc : (match pre[i]!.task.tilePlan with
              | .pe pp => pp.hwSrc2?.isSome && pp.hwSrc1 != pp.outDims
              | _ => false) = true
          · simp only [hBc, ↓reduceIte]
            split
            · exact ⟨Or.inl rfl, rfl⟩
            · exact ⟨Or.inl rfl, rfl⟩
          · simp only [ite_eq_right hBc]
            split
            · exact ⟨Or.inl rfl, rfl⟩
            · split
              · exact ⟨Or.inl rfl, rfl⟩
              · exact ⟨Or.inl rfl, rfl⟩
      | _ => exact ⟨Or.inl rfl, rfl⟩
    split
    · rw [← Array.foldl_toList]
      have hFold : ∀ (l : List VerifiedDramAccess) (init : TaskSyncInfo),
          syncTaskValid init →
          syncTaskValid (l.foldl (fun s b =>
            if b.resource == .scratch && !b.isWrite then
              match latestScratchWriterBefore pre i b.lo b.hi with
              | some j =>
                let depKind := if pre[i]!.task.isMultiBatch || anyActiveMultiBatchScratchWriterBefore pre i b.lo b.hi then 1 else 2
                let dist := min 15 (i - j - 1)
                if b.port == .src1Dma then
                  { s with src1DepKind := depKind, src1DepDist := dist }
                else if b.port == .src2Dma then
                  { s with src2DepKind := depKind, src2DepDist := dist }
                else s
              | none => s
            else s) init) := by
        intro l
        induction l with
        | nil => intro init h; exact h
        | cons b rest ih =>
          intro init h
          simp only [List.foldl_cons]
          apply ih
          split
          · cases latestScratchWriterBefore pre i b.lo b.hi with
            | none => exact h
            | some j =>
              dsimp only
              split
              · refine ⟨?_, h.2⟩
                split
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr rfl)
              · split
                · exact ⟨h.1, h.2⟩
                · exact h
          · exact h
      exact hFold pre[i]!.dramAccesses.toList _ hs1Valid
    · exact hs1Valid

/-- Well-founded termination & convergence theorem directly on `syncFixpointLoop`:
    whenever `fuel > syncPotential syncs`, `syncFixpointLoop pre donations fuel syncs`
    NEVER exhausts fuel — it ALWAYS terminates with `syncStateConverged = true` and preserves
    `size` and `syncTaskValid`! -/
theorem syncFixpointLoop_terminates_and_converges
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (hWf : SyncPreWellFormed pre) :
    ∀ fuel syncs,
      syncs.size = pre.size →
      (∀ i (hi : i < syncs.size), syncTaskValid syncs[i]) →
      syncPotential syncs < fuel →
      let out := syncFixpointLoop pre donations fuel syncs
      out.size = pre.size ∧
      (∀ i (hi : i < out.size), syncTaskValid out[i]) ∧
      syncStateConverged pre donations out = true := by
  intro fuel
  induction fuel with
  | zero => intro syncs _ _ hlt; omega
  | succ f ih =>
    intro syncs hSz hVal hPotLt
    unfold syncFixpointLoop
    have hStep := syncStep_monotone_and_strict_decrease pre donations syncs hVal
    cases hS : syncStep pre donations syncs with
    | mk nextSyncs changed =>
      rw [hS] at hStep
      dsimp only at hStep ⊢
      cases changed with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        have hEq := hStep.2.2.2.2 rfl
        have hConvNow := syncStep_unchanged_implies_converged pre donations syncs hWf hSz hVal (by rw [hS])
        rw [hEq]
        exact ⟨hSz, hVal, hConvNow⟩
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hPotDec := hStep.2.2.2.1 rfl
        exact ih nextSyncs (hStep.1.trans hSz) hStep.2.1 (by omega)

/-- **Deliverable 1 Main Theorem (directly on the REAL `Vane.Backend.SyncAndEmit.computeSynchronization`)**:
    For ANY well-formed task array `pre` (`SyncPreWellFormed pre`) and ANY `donations`,
    the fuel budget `8 * pre.size + 2` strictly exceeds the maximum possible potential `7 * pre.size`,
    so `computeSynchronization pre donations` ALWAYS terminates with `syncStateConverged = true`
    (it can NEVER silently exhaust fuel on a non-converged schedule!) and preserves `size = pre.size`. -/
theorem computeSynchronization_terminates_and_converges
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation)
    (hWf : SyncPreWellFormed pre) :
    let syncs := computeSynchronization pre donations
    syncs.size = pre.size ∧
    syncStateConverged pre donations syncs = true := by
  unfold computeSynchronization
  dsimp only
  let seeded : Array TaskSyncInfo := Array.ofFn (n := pre.size) fun i => seedTaskSync pre i.val
  have hSeedSz : seeded.size = pre.size := Array.size_ofFn
  have hSeedVal : ∀ i (hi : i < seeded.size), syncTaskValid seeded[i] := by
    intro i hi
    simp only [seeded, Array.getElem_ofFn]
    exact seedTaskSync_valid pre i
  have hPotBound : syncPotential seeded < 8 * pre.size + 2 := by
    have hLe := (syncPotential_bounds seeded).2
    rw [hSeedSz] at hLe
    omega
  have hLoop := syncFixpointLoop_terminates_and_converges pre donations hWf (8 * pre.size + 2) seeded
    hSeedSz hSeedVal hPotBound
  have hNoS2 : ∀ i (hi : i < (syncFixpointLoop pre donations (8 * pre.size + 2) seeded).size),
      (syncFixpointLoop pre donations (8 * pre.size + 2) seeded)[i].src2HandoffNe = false :=
    fun i hi => (hLoop.2.1 i hi).2
  refine ⟨by rw [Array.size_map]; exact hLoop.1, ?_⟩
  exact cleanupRedundantHandoffs_preserves_syncStateConverged pre donations _ hLoop.1 hNoS2 hLoop.2.2


/-- **Unconditional termination**: for ANY prepared tasks and donations, whenever `fuel` exceeds the
    well-founded potential, `syncFixpointLoop` stops at a genuine fixpoint of `syncStep`
    (one more `syncStep` reports `changed = false`), never by exhausting its fuel. -/
theorem syncFixpointLoop_reaches_fixpoint
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) :
    ∀ fuel syncs,
      (∀ i (hi : i < syncs.size), syncTaskValid syncs[i]) →
      syncPotential syncs < fuel →
      (syncStep pre donations (syncFixpointLoop pre donations fuel syncs)).2 = false := by
  intro fuel
  induction fuel with
  | zero => intro syncs _ hlt; omega
  | succ f ih =>
    intro syncs hVal hPotLt
    unfold syncFixpointLoop
    have hStep := syncStep_monotone_and_strict_decrease pre donations syncs hVal
    cases hS : syncStep pre donations syncs with
    | mk nextSyncs changed =>
      rw [hS] at hStep
      dsimp only at hStep ⊢
      cases changed with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        have hEq := hStep.2.2.2.2 rfl
        rw [hEq, hS]
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hPotDec := hStep.2.2.2.1 rfl
        exact ih nextSyncs hStep.2.1 (by omega)

/-- **Unconditional termination of the real `computeSynchronization`**: for ANY `pre` and `donations`,
    the result is `cleanupRedundantHandoffs` applied to a genuine fixpoint of `syncStep` reached within
    the `8 * pre.size + 2` iteration budget (the budget strictly exceeds the potential bound
    `7 * pre.size`), so the loop never silently runs out of fuel. -/
theorem computeSynchronization_reaches_fixpoint
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) :
    ∃ solved : Array TaskSyncInfo,
      solved.size = pre.size ∧
      computeSynchronization pre donations = solved.map cleanupRedundantHandoffs ∧
      (syncStep pre donations solved).2 = false := by
  let seeded : Array TaskSyncInfo := Array.ofFn (n := pre.size) fun i => seedTaskSync pre i.val
  have hSeedSz : seeded.size = pre.size := Array.size_ofFn
  have hSeedVal : ∀ i (hi : i < seeded.size), syncTaskValid seeded[i] := by
    intro i hi
    simp only [seeded, Array.getElem_ofFn]
    exact seedTaskSync_valid pre i
  have hPotBound : syncPotential seeded < 8 * pre.size + 2 := by
    have hLe := (syncPotential_bounds seeded).2
    rw [hSeedSz] at hLe
    omega
  have hSzPres : ∀ fuel syncs, (∀ i (hi : i < syncs.size), syncTaskValid syncs[i]) →
      (syncFixpointLoop pre donations fuel syncs).size = syncs.size := by
    intro fuel
    induction fuel with
    | zero => intro syncs _; rfl
    | succ f ih =>
      intro syncs hVal
      unfold syncFixpointLoop
      have hStep := syncStep_monotone_and_strict_decrease pre donations syncs hVal
      cases hS : syncStep pre donations syncs with
      | mk nextSyncs changed =>
        rw [hS] at hStep
        dsimp only at hStep ⊢
        cases changed with
        | false => exact hStep.1
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [ih nextSyncs hStep.2.1]; exact hStep.1
  refine ⟨syncFixpointLoop pre donations (8 * pre.size + 2) seeded, ?_, rfl, ?_⟩
  · rw [hSzPres _ _ hSeedVal, hSeedSz]
  · exact syncFixpointLoop_reaches_fixpoint pre donations _ seeded hSeedVal hPotBound

/-- Soundness of the executable producer-ordering check: `syncPreWellFormedB pre = true` implies
    `SyncPreWellFormed pre`. -/
theorem syncPreWellFormedB_sound (pre : Array PreparedEmitTask) (h : syncPreWellFormedB pre = true) :
    SyncPreWellFormed pre := by
  intro i hi k hk ia hia ib hib _ _ hRes hW hOv hPort p hp
  unfold syncPreWellFormedB at h
  have h1 := (syncAllLt_iff _ _).mp h i hi
  have h2 := (syncAllLt_iff _ _).mp h1 k hk
  have h3 := (syncAllLt_iff _ _).mp h2 ia hia
  have h4 := (syncAllLt_iff _ _).mp h3 ib hib
  dsimp only at h4
  have hCond : (decide (pre[k]!.dramAccesses[ia]!.resource = pre[i]!.dramAccesses[ib]!.resource) &&
      (pre[k]!.dramAccesses[ia]!.isWrite || pre[i]!.dramAccesses[ib]!.isWrite) &&
      vIntervalsOverlap pre[k]!.dramAccesses[ia]!.lo pre[k]!.dramAccesses[ia]!.hi
        pre[i]!.dramAccesses[ib]!.lo pre[i]!.dramAccesses[ib]!.hi &&
      decide (pre[i]!.dramAccesses[ib]!.port = .kernel)) = true := by
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hRes, hW⟩, hOv⟩, hPort⟩
  simp only [hCond, ↓reduceIte, hp] at h4
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
  exact h4

/-- Completeness of the producer-ordering check: `SyncPreWellFormed pre` implies
    `syncPreWellFormedB pre = true`, so the checked pipeline never rejects well-formed inputs. -/
theorem syncPreWellFormedB_complete (pre : Array PreparedEmitTask) (hWf : SyncPreWellFormed pre) :
    syncPreWellFormedB pre = true := by
  unfold syncPreWellFormedB
  refine (syncAllLt_iff _ _).mpr fun i hi => (syncAllLt_iff _ _).mpr fun k hk =>
    (syncAllLt_iff _ _).mpr fun ia hia => (syncAllLt_iff _ _).mpr fun ib hib => ?_
  dsimp only
  split
  · rename_i hCond
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hCond
    obtain ⟨⟨⟨hRes, hW⟩, hOv⟩, hPort⟩ := hCond
    cases hp : pre[i]!.extProducerTask? with
    | none => rfl
    | some p =>
      have := hWf i hi k hk ia hia ib hib hRes hW hOv hPort p hp
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact this
  · rfl

/-- **Deliverable 1, checked pipeline form**: whenever the guarded entry point used by `syncAndEmit`
    succeeds, the returned schedule has one entry per task and satisfies `syncStateConverged`. -/
theorem computeSynchronizationChecked_converges
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (syncs : Array TaskSyncInfo)
    (h : computeSynchronizationChecked pre donations = .ok syncs) :
    syncs.size = pre.size ∧ syncStateConverged pre donations syncs = true := by
  unfold computeSynchronizationChecked at h
  split at h
  · rename_i hB
    cases h
    exact computeSynchronization_terminates_and_converges pre donations (syncPreWellFormedB_sound pre hB)
  · cases h

/-- The guarded entry point agrees with `computeSynchronization` exactly on well-formed inputs. -/
theorem computeSynchronizationChecked_eq_of_wf
    (pre : Array PreparedEmitTask) (donations : Array BufferDonation) (hWf : SyncPreWellFormed pre) :
    computeSynchronizationChecked pre donations = .ok (computeSynchronization pre donations) := by
  unfold computeSynchronizationChecked
  simp only [syncPreWellFormedB_complete pre hWf, ↓reduceIte]

end Vane.Proofs.C5WholePass
