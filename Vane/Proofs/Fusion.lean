module

public import Vane.Spec.FrozenFusion
import all Vane.Conv
import all Vane.IR.Passes.CoreFuse
import all Vane.IR.Passes.HighFuse
import Vane.Proofs.ProofHelpers
import Vane.Proofs.CoreIR
import Vane.Proofs.ViewSimplify
import Vane.Proofs.CoreFuse
import Vane.Proofs.CoreToHwx.Common
import Vane.Proofs.BackendStripDag

public section

namespace Vane.Proofs

open Vane.Float16
open Vane.Conv
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Verify
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Shared Generic Graph-Insertion, Fresh-ID & Producer Helpers
-- ============================================================================

private theorem withGoal {P : Prop} (h : ∀ {Q : Prop}, (P → Q) → Q) : P := h id

private theorem allDefinedIdsBefore_mono_f {Op : Type} {g : SSAGraph Op} {j k : Nat}
    (hjk : j ≤ k) {v : ValueId} (hv : v ∈ g.allDefinedIdsBefore j) :
    v ∈ g.allDefinedIdsBefore k := by
  unfold SSAGraph.allDefinedIdsBefore at hv ⊢
  rcases List.mem_append.mp hv with h1 | h2
  · exact List.mem_append_left _ h1
  · refine List.mem_append_right _ ?_
    have hsubT : (g.nodes.toList.take j).Sublist (g.nodes.toList.take k) := by
      have : g.nodes.toList.take j = (g.nodes.toList.take k).take j := by
        rw [List.take_take, Nat.min_eq_left hjk]
      rw [this]; exact List.take_sublist _ _
    exact (sublist_flatMap IRNode.outputIds hsubT).subset h2

private theorem allDefinedIdsBefore_sub_all {Op : Type} {g : SSAGraph Op} {k : Nat}
    {v : ValueId} (hv : v ∈ g.allDefinedIdsBefore k) : v ∈ g.allDefinedIds := by
  rw [allDefinedIds_split g k]
  exact List.mem_append_left _ hv

private theorem defBeforeUse_of_lt {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j idx : Nat} (hj : j < idx) (hjSz : j < g.nodes.size) {v : ValueId}
    (hv : v ∈ (g.nodes[j]'hjSz).inputs.toList) : v ∈ g.allDefinedIdsBefore idx :=
  allDefinedIdsBefore_mono_f (Nat.le_of_lt hj) (hwf.defBeforeUse j hjSz v hv)

private theorem dtype_eq_of_beq_f {a b : DType} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | cases h | exact congrArg DType.pal (beq_iff_eq.mp h)

private theorem tensorType_eq_of_beq_f {a b : TensorType} (h : (a == b) = true) : a = b := by
  cases a with | mk sa da =>
  cases b with | mk sb db =>
  change ((sa == sb) && (da == db)) = true at h
  rw [Bool.and_eq_true] at h
  rw [beq_iff_eq.mp h.1, dtype_eq_of_beq_f h.2]

private theorem list_foldl_max_ge_init {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun a x => max a (f x)) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem list_foldl_max_ge_mem {α : Type} (f : α → Nat) (xs : List α) (init : Nat)
    {x : α} (hx : x ∈ xs) : f x ≤ xs.foldl (fun a y => max a (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right _ _) (list_foldl_max_ge_init f rest _)
    · exact ih _ hmem

private theorem list_foldl_nested_ge_init {α β : Type} (g : α → List β) (f : β → Nat)
    (xs : List α) (init : Nat) :
    init ≤ xs.foldl (fun acc x => (g x).foldl (fun a y => max a (f y)) acc) init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x _ ih => exact Nat.le_trans (list_foldl_max_ge_init f (g x) init) (ih _)

private theorem list_foldl_nested_ge_mem {α β : Type} (g : α → List β) (f : β → Nat)
    (xs : List α) (init : Nat) {x : α} {y : β} (hx : x ∈ xs) (hy : y ∈ g x) :
    f y ≤ xs.foldl (fun acc z => (g z).foldl (fun a w => max a (f w)) acc) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons a rest ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_trans (list_foldl_max_ge_mem f (g x) init hy) (list_foldl_nested_ge_init g f rest _)
    · exact ih _ hmem

theorem nextValueId_gt_allDefinedIds {Op : Type} (g : SSAGraph Op)
    {v : ValueId} (hv : v ∈ g.allDefinedIds) : v < g.nextValueId := by
  unfold SSAGraph.nextValueId
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hconv : ∀ (xs : List (IRNode Op)) (init : Nat),
      xs.foldl (fun acc nd => nd.outputs.foldl (fun a o => max a (o.1 + 1)) acc) init =
      xs.foldl (fun acc nd => nd.outputs.toList.foldl (fun a o => max a (o.1 + 1)) acc) init := by
    intro xs init
    induction xs generalizing init with
    | nil => rfl
    | cons nd rest ih => rw [List.foldl_cons, List.foldl_cons, ← Array.foldl_toList]; exact ih _
  rw [hconv]
  unfold SSAGraph.allDefinedIds SSAGraph.inputIds at hv
  rcases List.mem_append.mp hv with hvIn | hvNd
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hvIn
    have h1 := list_foldl_max_ge_mem (fun e : ValueId × String × TensorType => e.1 + 1) g.inputs.toList 0 he
    have h2 := list_foldl_nested_ge_init (fun nd : IRNode Op => nd.outputs.toList)
      (fun o : ValueId × TensorType => o.1 + 1) g.nodes.toList
      (g.inputs.toList.foldl (fun acc (e : ValueId × String × TensorType) => max acc (e.1 + 1)) 0)
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self e.1) (Nat.le_trans h1 h2)
  · obtain ⟨nd, hnd, hvOut⟩ := List.mem_flatMap.mp hvNd
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hvOut
    have h1 := list_foldl_nested_ge_mem (fun nd : IRNode Op => nd.outputs.toList)
      (fun o : ValueId × TensorType => o.1 + 1) g.nodes.toList
      (g.inputs.toList.foldl (fun acc (e : ValueId × String × TensorType) => max acc (e.1 + 1)) 0) hnd ho
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self o.1) h1

private theorem not_mem_allDefinedIds_of_ge_nextValueId {Op : Type} (g : SSAGraph Op)
    {v : ValueId} (hge : g.nextValueId ≤ v) : v ∉ g.allDefinedIds :=
  fun hv => Nat.not_lt_of_ge hge (nextValueId_gt_allDefinedIds g hv)

private theorem findFirstNodeMatchExcept_some {Op β : Type}
    {f : Nat → IRNode Op → Except String (Option β)}
    {base : Nat} {xs : List (IRNode Op)} {y : β}
    (h : findFirstNodeMatchExcept f base xs = .ok (some y)) :
    ∃ k, ∃ (hk : k < xs.length), f (base + k) xs[k] = .ok (some y) := by
  induction xs generalizing base with
  | nil => cases h
  | cons nd rest ih =>
    obtain ⟨opt, hf, hrest⟩ := except_bind_ok h
    cases opt with
    | some _ => cases hrest; exact ⟨0, by simp, by simpa using hf⟩
    | none => obtain ⟨k, hk, hfk⟩ := ih hrest; exact ⟨k + 1, by simp; omega, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hfk⟩

private theorem findFirstNodeMatchExceptHigh_some {β : Type}
    {f : Nat → IRNode HighOp → Except String (Option β)}
    {base : Nat} {xs : List (IRNode HighOp)} {y : β}
    (h : findFirstNodeMatchExceptHigh f base xs = .ok (some y)) :
    ∃ k, ∃ (hk : k < xs.length), f (base + k) xs[k] = .ok (some y) := by
  induction xs generalizing base with
  | nil => cases h
  | cons nd rest ih =>
    obtain ⟨opt, hf, hrest⟩ := except_bind_ok h
    cases opt with
    | some _ => cases hrest; exact ⟨0, by simp, by simpa using hf⟩
    | none => obtain ⟨k, hk, hfk⟩ := ih hrest; exact ⟨k + 1, by simp; omega, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hfk⟩

private theorem list_split_at_idx {α : Type} (xs : List α) {idx : Nat} (hidx : idx < xs.length) :
    xs = xs.take idx ++ [xs[idx]] ++ xs.drop (idx + 1) := by
  rw [List.append_assoc]; exact (List.take_append_drop idx xs).symm.trans (by rw [List.drop_eq_getElem_cons hidx]; rfl)

private theorem node_outputIds_nodup {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j : Nat} (hj : j < g.nodes.size) : g.nodes[j].outputIds.Nodup := by
  have hnd := (List.nodup_append.mp hwf.uniqueIds).2.1
  rw [list_split_at_idx g.nodes.toList (by simpa using hj), List.flatMap_append, List.flatMap_append,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] at hnd
  exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1

private theorem unique_node_index_of_outputId {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j j' : Nat} (hj : j < g.nodes.size) (hj' : j' < g.nodes.size) {v : ValueId}
    (hv1 : v ∈ g.nodes[j].outputIds) (hv2 : v ∈ g.nodes[j'].outputIds) : j = j' := by
  have hnd := (List.nodup_append.mp hwf.uniqueIds).2.1
  have hlt_absurd : ∀ {a b : Nat} (_ : a < b) (_ : b < g.nodes.size),
      v ∈ g.nodes[a].outputIds → v ∈ g.nodes[b].outputIds → False := fun {a b} hab hb hva hvb => by
    have hnd' := hnd
    rw [← List.take_append_drop b g.nodes.toList, List.flatMap_append] at hnd'
    exact nodup_append_disjoint hnd' v
      (List.mem_flatMap.mpr ⟨g.nodes[a], by
        rw [← show (g.nodes.toList.take b)[a]'(by simp; omega) = g.nodes[a] by simp [List.getElem_take]]
        exact List.getElem_mem _, hva⟩)
      (List.mem_flatMap.mpr ⟨g.nodes[b], by
        rw [← show (g.nodes.toList.drop b)[0]'(by simp; omega) = g.nodes[b] by simp [List.getElem_drop]]
        exact List.getElem_mem _, hvb⟩)
  rcases Nat.lt_trichotomy j j' with h | h | h
  · exact False.elim (hlt_absurd h hj' hv1 hv2)
  · exact h
  · exact False.elim (hlt_absurd h hj hv2 hv1)

private theorem valueType?_of_mem_node_outputs {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j : Nat} (hj : j < g.nodes.size) {v : ValueId} {ty1 ty2 : TensorType}
    (hmem : (v, ty1) ∈ g.nodes[j].outputs.toList)
    (hVT : g.valueType? v = some ty2) : ty1 = ty2 := by
  unfold SSAGraph.valueType? at hVT
  have hvOut : v ∈ g.nodes[j].outputIds := List.mem_map.mpr ⟨(v, ty1), hmem, rfl⟩
  have hvInNodes : v ∈ g.nodes.toList.flatMap IRNode.outputIds :=
    List.mem_flatMap.mpr ⟨g.nodes[j], Array.mem_def.mp (Array.getElem_mem hj), hvOut⟩
  cases hIn : g.inputs.find? (fun e => e.1 == v) with
  | some e =>
    have heMem := Array.mem_def.mp (Array.mem_of_find?_eq_some hIn)
    have heId : e.1 = v := beq_iff_eq.mp (Array.find?_some (p := fun x : ValueId × String × TensorType => x.1 == v) hIn)
    exact absurd hvInNodes (nodup_append_disjoint hwf.uniqueIds v (List.mem_map.mpr ⟨e, heMem, heId⟩))
  | none =>
    simp only [hIn] at hVT; rw [← Array.findSome?_toList] at hVT
    obtain ⟨nd', hnd'Mem, hmap⟩ := List.exists_of_findSome?_eq_some hVT
    simp only [Option.map_eq_some_iff] at hmap
    obtain ⟨o', ho'Find, rfl⟩ := hmap
    have ho'Mem := Array.mem_def.mp (Array.mem_of_find?_eq_some ho'Find)
    have ho'Id : o'.1 = v := beq_iff_eq.mp (Array.find?_some (p := fun x : ValueId × TensorType => x.1 == v) ho'Find)
    obtain ⟨j', hj', hj'Eq⟩ := List.mem_iff_getElem.mp hnd'Mem
    have hj'Sz : j' < g.nodes.size := by simpa using hj'
    have hndEq : g.nodes[j']'hj'Sz = nd' := hj'Eq
    have hjEqJ' : j = j' := unique_node_index_of_outputId hwf hj hj'Sz hvOut
      (by rw [hndEq]; exact List.mem_map.mpr ⟨o', ho'Mem, ho'Id⟩)
    subst hjEqJ'; subst hndEq
    obtain ⟨k1, hk1, hk1Eq⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨k2, hk2, hk2Eq⟩ := List.mem_iff_getElem.mp ho'Mem
    have hkEq : k1 = k2 := list_nodup_getElem_inj (node_outputIds_nodup hwf hj)
      (by simp [IRNode.outputIds]; exact hk1) (by simp [IRNode.outputIds]; exact hk2)
      (by simp [IRNode.outputIds, hk1Eq, hk2Eq, ho'Id])
    subst hkEq; exact congrArg Prod.snd (hk1Eq.symm.trans hk2Eq)

private theorem valueType_eq_of_soleProducer {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j : Nat} (hj : j < g.nodes.size) {v : ValueId} {ty1 ty2 : TensorType}
    (hOut : g.nodes[j].outputs.toList = [(v, ty1)])
    (hVT : g.valueType? v = some ty2) : ty1 = ty2 :=
  valueType?_of_mem_node_outputs hwf hj (by rw [hOut]; exact List.mem_cons_self ..) hVT

private theorem lookupAll_cons_elim {α : Type} {env : Env α} {id : ValueId} {rest : List ValueId}
    {vals : List (TensorVal α)} (h : lookupAll env (id :: rest) = some vals) :
    ∃ v vs, env id = some v ∧ lookupAll env rest = some vs ∧ vals = v :: vs := by
  unfold lookupAll at h
  cases h1 : env id with
  | none => simp [h1] at h
  | some v =>
    cases h2 : lookupAll env rest with
    | none => simp [h1, h2] at h
    | some vs => simp only [h1, h2, Option.some.injEq] at h; exact ⟨v, vs, rfl, rfl, h.symm⟩

private theorem lookupAll_one_elim {α : Type} {env : Env α} {id : ValueId}
    {vals : List (TensorVal α)} (h : lookupAll env [id] = some vals) :
    ∃ v, env id = some v ∧ vals = [v] := by
  obtain ⟨v, vs, h1, h2, rfl⟩ := lookupAll_cons_elim h
  cases h2; exact ⟨v, h1, rfl⟩

private theorem lookupAll_two_elim {α : Type} {env : Env α} {a b : ValueId}
    {vals : List (TensorVal α)} (h : lookupAll env [a, b] = some vals) :
    ∃ va vb, env a = some va ∧ env b = some vb ∧ vals = [va, vb] := by
  obtain ⟨va, vs, h1, h2, rfl⟩ := lookupAll_cons_elim h
  obtain ⟨vb, h3, rfl⟩ := lookupAll_one_elim h2
  exact ⟨va, vb, h1, h3, rfl⟩

private theorem evalNode_elim {Op α : Type} {sem : OpSemantics Op α} {env envAfter : Env α}
    {nd : IRNode Op} (h : evalNode sem env nd = some envAfter) :
    ∃ inVals outVals,
      lookupAll env nd.inputs.toList = some inVals ∧
      sem.evalOp nd.op inVals (nd.outputs.toList.map Prod.snd) = some outVals ∧
      shapesMatch nd.outputs.toList outVals = true ∧
      envAfter = bindOutputs env nd.outputs.toList outVals := by
  unfold evalNode at h
  cases hlu : lookupAll env nd.inputs.toList with
  | none => simp [hlu] at h
  | some inVals =>
    simp only [hlu] at h
    cases hop : sem.evalOp nd.op inVals (nd.outputs.toList.map Prod.snd) with
    | none => simp [hop] at h
    | some outVals =>
      simp only [hop] at h
      cases hsm : shapesMatch nd.outputs.toList outVals with
      | false => simp [hsm] at h
      | true => simp only [hsm, ↓reduceIte, Option.some.injEq] at h; exact ⟨inVals, outVals, rfl, hop, hsm, h.symm⟩

private theorem evalNode_singleOut_elim {Op α : Type} {sem : OpSemantics Op α} {env envAfter : Env α}
    {nd : IRNode Op} {outId : ValueId} {outTy : TensorType}
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (h : evalNode sem env nd = some envAfter) :
    ∃ inVals y,
      lookupAll env nd.inputs.toList = some inVals ∧
      sem.evalOp nd.op inVals [outTy] = some [y] ∧
      shapesMatch [(outId, outTy)] [y] = true ∧
      envAfter = bindOutputs env [(outId, outTy)] [y] := by
  obtain ⟨inVals, outVals, hlu, hop, hsm, hEq⟩ := evalNode_elim h
  rw [hOut] at hop hsm hEq
  rcases outVals with _ | ⟨y, _ | _⟩
  · simp [shapesMatch] at hsm
  · exact ⟨inVals, y, hlu, hop, hsm, hEq⟩
  · simp [shapesMatch] at hsm

private theorem evalNode_singleOut_intro {Op α : Type} {sem : OpSemantics Op α} {env : Env α}
    {nd : IRNode Op} {outId : ValueId} {outTy : TensorType}
    {inVals : List (TensorVal α)} {y : TensorVal α}
    (hOut : nd.outputs.toList = [(outId, outTy)])
    (hlu : lookupAll env nd.inputs.toList = some inVals)
    (hop : sem.evalOp nd.op inVals [outTy] = some [y])
    (hsm : shapesMatch [(outId, outTy)] [y] = true) :
    evalNode sem env nd = some (bindOutputs env [(outId, outTy)] [y]) := by
  unfold evalNode; rw [hlu, hOut]; simp only [List.map_cons, List.map_nil, hop, hsm, ↓reduceIte]

private theorem evalNodes_take_const_at_j {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {env envIdx : Env α}
    {j idx : Nat} (hj : j < idx) (hidx : idx < g.nodes.size)
    {cid : ValueId} {cTy : TensorType}
    (hJIn : (g.nodes[j]'(by omega)).inputs.toList = [])
    (hJOut : (g.nodes[j]'(by omega)).outputs.toList = [(cid, cTy)])
    (hevPre : evalNodes sem env (g.nodes.toList.take idx) = some envIdx) :
    ∃ tc, envIdx cid = some tc ∧ sem.evalOp (g.nodes[j]'(by omega)).op [] [cTy] = some [tc] := by
  obtain ⟨ins, tc, hlu, hEnv, hop⟩ := evalNodes_take_node_at_j sem hwf hj hidx hJOut hevPre
  rw [hJIn] at hlu; cases hlu; exact ⟨tc, hEnv, hop⟩

private theorem rewriteNodeInPlace_getElem {Op : Type} (g : SSAGraph Op) (fIdx : Nat)
    (newOp : Op) (newInputs : Array ValueId) (newName? : Option String := none)
    {k : Nat} (hk : k < (rewriteNodeInPlace g fIdx newOp newInputs newName?).nodes.size) :
    (rewriteNodeInPlace g fIdx newOp newInputs newName?).nodes[k]'hk =
      if fIdx = k then
        { g.nodes[k]'(by simpa [rewriteNodeInPlace] using hk) with
          name := newName?.getD (g.nodes[k]'(by simpa [rewriteNodeInPlace] using hk)).name
          op := newOp
          inputs := newInputs }
      else g.nodes[k]'(by simpa [rewriteNodeInPlace] using hk) := by
  have hkSz : k < g.nodes.size := by simpa [rewriteNodeInPlace] using hk
  change (g.nodes.modify fIdx _)[k]'(by simp [hkSz]) = _
  rw [Array.getElem_modify]

private theorem evalNodes_agree_on {Op α : Type} (sem : OpSemantics Op α)
    (S : List ValueId) (nodes : List (IRNode Op)) (env1 env2 final1 : Env α)
    (hagree : ∀ v ∈ S, env2 v = env1 v)
    (hInS : ∀ nd ∈ nodes, ∀ v ∈ nd.inputs.toList, v ∈ S)
    (hev : evalNodes sem env1 nodes = some final1) :
    ∃ final2, evalNodes sem env2 nodes = some final2 ∧ ∀ v ∈ S, final2 v = final1 v := by
  induction nodes generalizing env1 env2 with
  | nil => simp only [evalNodes, Option.some.injEq] at hev ⊢; subst hev; exact ⟨env2, rfl, hagree⟩
  | cons nd rest ih =>
    simp only [evalNodes] at hev ⊢
    cases hnd1 : evalNode sem env1 nd with
    | none => simp [hnd1] at hev
    | some env1' =>
      simp only [hnd1] at hev
      obtain ⟨inVals, outVals, hlu, hop, hsm, rfl⟩ := evalNode_elim hnd1
      have hnd2 : evalNode sem env2 nd = some (bindOutputs env2 nd.outputs.toList outVals) := by
        unfold evalNode
        rw [lookupAll_congr (fun v hv => hagree v (hInS nd (List.mem_cons_self ..) v hv)), hlu]
        simp only [hop, hsm, ↓reduceIte]
      rw [hnd2]
      exact ih _ _
        (fun v hv => bindOutputs_agree env1 env2 nd.outputs.toList outVals v (hagree v hv))
        (fun m hm => hInS m (List.mem_cons_of_mem _ hm)) hev

private theorem nodup_insert_middle {α : Type} {l1 l2 m : List α}
    (h12 : (l1 ++ l2).Nodup) (hm : m.Nodup)
    (hdisj : ∀ x ∈ m, x ∉ l1 ++ l2) :
    (l1 ++ m ++ l2).Nodup := by
  rw [List.append_assoc, List.nodup_append]
  have h12' := List.nodup_append.mp h12
  refine ⟨h12'.1, List.nodup_append.mpr ⟨hm, h12'.2.1, fun x hx y hy heq => by
    subst heq; exact hdisj x hx (List.mem_append_right _ hy)⟩, fun x hx y hy heq => by
    subst heq
    rcases List.mem_append.mp hy with hxm | hx2
    · exact hdisj x hxm (List.mem_append_left _ hx)
    · exact h12'.2.2 x hx x hx2 rfl⟩

private theorem insertBeforeAndRewrite_preservesWF {Op : Type}
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    (prefixNodes : List (IRNode Op)) (newNd : IRNode Op)
    (hOutSame : newNd.outputs = g.nodes[idx].outputs)
    (hPreNoIn : ∀ p ∈ prefixNodes, p.inputs.toList = [])
    (hPreNodup : (prefixNodes.flatMap IRNode.outputIds).Nodup)
    (hPreFresh : ∀ v ∈ prefixNodes.flatMap IRNode.outputIds, v ∉ g.allDefinedIds)
    (hPrePos : ∀ p ∈ prefixNodes, ∀ o ∈ p.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0)
    (hNewIn : ∀ v ∈ newNd.inputs.toList, v ∈ g.allDefinedIdsBefore idx ++ prefixNodes.flatMap IRNode.outputIds) :
    WellFormed { g with
      nodes := (g.nodes.toList.take idx ++ prefixNodes ++ [newNd] ++ g.nodes.toList.drop (idx + 1)).toArray } := by
  let nodes' := g.nodes.toList.take idx ++ prefixNodes ++ [newNd] ++ g.nodes.toList.drop (idx + 1)
  let g' : SSAGraph Op := { g with nodes := nodes'.toArray }
  have hlenTake : (g.nodes.toList.take idx).length = idx := by simp; omega
  have hnewOutIds : newNd.outputIds = g.nodes[idx].outputIds := by unfold IRNode.outputIds; rw [hOutSame]
  have hsplitG : g.nodes.toList = g.nodes.toList.take idx ++ [g.nodes[idx]] ++ g.nodes.toList.drop (idx + 1) :=
    list_split_at_idx g.nodes.toList (by simpa using hidx)
  have hallG : g.allDefinedIds =
      g.allDefinedIdsBefore idx ++ ([g.nodes[idx]].flatMap IRNode.outputIds ++ (g.nodes.toList.drop (idx + 1)).flatMap IRNode.outputIds) := by
    unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore
    rw [congrArg (List.flatMap IRNode.outputIds) hsplitG, List.flatMap_append, List.flatMap_append, List.append_assoc, List.append_assoc]
  have hallG' : g'.allDefinedIds =
      g.allDefinedIdsBefore idx ++ prefixNodes.flatMap IRNode.outputIds ++
      ([g.nodes[idx]].flatMap IRNode.outputIds ++ (g.nodes.toList.drop (idx + 1)).flatMap IRNode.outputIds) := by
    unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore g' nodes'
    simp [SSAGraph.inputIds, List.flatMap_append, List.append_assoc, hnewOutIds]
  refine ⟨hwf.inputsDense, hwf.inputsPositive, ?_, ?_, ?_, ?_⟩
  · rw [hallG']
    exact nodup_insert_middle (hallG ▸ hwf.uniqueIds) hPreNodup (fun x hx hmem => hPreFresh x hx (hallG.symm ▸ hmem))
  · intro k hk v hv
    have hk' : k < nodes'.length := by simpa only [List.size_toArray] using hk
    have hv' : v ∈ nodes'[k].inputs.toList := by simpa only [List.getElem_toArray] using hv
    change v ∈ g.inputIds ++ (nodes'.take k).flatMap IRNode.outputIds
    by_cases hlt : k < idx
    · have hndEq : nodes'[k] = g.nodes[k] := by
        simp only [nodes', List.append_assoc]; rw [List.getElem_append_left (by omega), List.getElem_take]; rfl
      have htakeEq : nodes'.take k = g.nodes.toList.take k := by
        simp only [nodes', List.append_assoc]
        rw [List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
      rw [hndEq] at hv'; rw [htakeEq]; exact hwf.defBeforeUse k (by omega) v hv'
    · by_cases hpre : k < idx + prefixNodes.length
      · have hndEq : nodes'[k] = prefixNodes[k - idx]'(by omega) := by
          simp only [nodes', List.append_assoc]
          rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]; simp [hlenTake]
        rw [hndEq, hPreNoIn _ (List.getElem_mem _)] at hv'; cases hv'
      · by_cases heq : k = idx + prefixNodes.length
        · subst heq
          have hndEq : nodes'[idx + prefixNodes.length] = newNd := by
            simp only [nodes', List.append_assoc]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp [hlenTake]),
                List.getElem_append_left (by simp [hlenTake])]; simp [hlenTake]
          have htakeEq : nodes'.take (idx + prefixNodes.length) = g.nodes.toList.take idx ++ prefixNodes := by
            simp only [nodes', List.append_assoc]
            rw [List.take_append, hlenTake, List.take_of_length_le (by omega),
                show idx + prefixNodes.length - idx = prefixNodes.length by omega,
                List.take_append_of_le_length (Nat.le_refl _), List.take_of_length_le (Nat.le_refl _)]
          rw [hndEq] at hv'; rw [htakeEq, List.flatMap_append, ← List.append_assoc]; exact hNewIn v hv'
        · let k0 := k - prefixNodes.length
          have hk0Lt : k0 < g.nodes.size := by
            have : nodes'.length = g.nodes.size + prefixNodes.length := by simp [nodes', hlenTake]; omega
            omega
          have hndEq : nodes'[k] = g.nodes[k0] := by
            simp only [nodes', List.append_assoc]
            rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp [hlenTake]; omega),
                List.getElem_append_right (by simp [hlenTake]; omega)]
            simp only [hlenTake, List.length_singleton, List.getElem_drop,
              show idx + 1 + (k - idx - prefixNodes.length - 1) = k0 by omega]; rfl
          rw [hndEq] at hv'
          have hdef0 := hwf.defBeforeUse k0 hk0Lt v hv'
          have hsubTake : g.nodes.toList.take k0 = g.nodes.toList.take idx ++ [g.nodes[idx]] ++ (g.nodes.toList.drop (idx + 1)).take (k0 - idx - 1) := by
            rw [congrArg (List.take k0) hsplitG]
            simp only [List.append_assoc, List.take_append, hlenTake, List.length_singleton,
              List.take_of_length_le (show (g.nodes.toList.take idx).length ≤ k0 by omega),
              List.take_of_length_le (show ([g.nodes[idx]] : List (IRNode Op)).length ≤ k0 - idx by simp; omega)]
          have htakeG' : nodes'.take k = g.nodes.toList.take idx ++ prefixNodes ++ [newNd] ++ (g.nodes.toList.drop (idx + 1)).take (k0 - idx - 1) := by
            simp only [nodes', List.append_assoc, List.take_append, hlenTake, List.length_singleton,
              List.take_of_length_le (show (g.nodes.toList.take idx).length ≤ k by omega),
              List.take_of_length_le (show prefixNodes.length ≤ k - idx by omega),
              List.take_of_length_le (show ([newNd] : List (IRNode Op)).length ≤ k - idx - prefixNodes.length by simp; omega),
              show k - idx - prefixNodes.length - 1 = k0 - idx - 1 by omega]
          rw [htakeG']; unfold SSAGraph.allDefinedIdsBefore at hdef0; rw [hsubTake] at hdef0
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, hnewOutIds] at hdef0 ⊢
          rcases hdef0 with h0 | ((h1 | h2) | h3)
          · exact Or.inl h0
          · exact Or.inr (Or.inl (Or.inl (Or.inl h1)))
          · exact Or.inr (Or.inl (Or.inr h2))
          · exact Or.inr (Or.inr h3)
  · intro k hk o ho d hd
    have hk' : k < nodes'.length := by simpa only [List.size_toArray] using hk
    have hmem : nodes'[k]'hk' ∈ nodes' := List.getElem_mem hk'
    have ho' : o ∈ (nodes'[k]'hk').outputs.toList := by rwa [← List.getElem_toArray hk]
    simp only [nodes', List.mem_append, List.mem_singleton] at hmem
    rcases hmem with ((hTake | hPre) | hNew) | hDrop
    · obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_take hTake)
      exact hwf.nodeOutputsPositive j (by simpa using hj) o (hjEq.symm ▸ ho') d hd
    · exact hPrePos _ hPre o ho' d hd
    · exact hwf.nodeOutputsPositive idx hidx o (by rw [← hOutSame, ← hNew]; exact ho') d hd
    · obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_drop hDrop)
      exact hwf.nodeOutputsPositive j (by simpa using hj) o (hjEq.symm ▸ ho') d hd
  · intro v hv
    have hvG := hwf.outputsValid v hv; rw [hallG] at hvG; rw [hallG']
    simp only [List.mem_append] at hvG ⊢; exact hvG.imp Or.inl id

private theorem insertBeforeAndRewrite_preservesSem_at {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    (prefixNodes : List (IRNode Op)) (newNd : IRNode Op) (env : Env α)
    (hstep : ∀ (envIdx envAfter : Env α),
      inputShapesMatch env g.inputs.toList = true →
      evalNodes sem env (g.nodes.toList.take idx) = some envIdx →
      evalNode sem envIdx g.nodes[idx] = some envAfter →
      ∃ envPre' envAfter',
        evalNodes sem envIdx prefixNodes = some envPre' ∧
        evalNode sem envPre' newNd = some envAfter' ∧
        (∀ v ∈ g.allDefinedIds, envAfter' v = envAfter v))
    (outs : List (TensorVal α))
    (hout : evalGraphOutputs sem g env = some outs) :
    evalGraphOutputs sem { g with
      nodes := (g.nodes.toList.take idx ++ prefixNodes ++ [newNd] ++ g.nodes.toList.drop (idx + 1)).toArray } env = some outs := by
  unfold evalGraphOutputs evalGraph at hout ⊢
  cases hInMatch : inputShapesMatch env g.inputs.toList with
  | false => simp [hInMatch] at hout
  | true =>
    simp only [hInMatch, ↓reduceIte] at hout ⊢
    cases hev : evalNodes sem env g.nodes.toList with
    | none => simp [hev] at hout
    | some final1 =>
      simp only [hev] at hout
      have hsplitG : g.nodes.toList = g.nodes.toList.take idx ++ [g.nodes[idx]] ++ g.nodes.toList.drop (idx + 1) :=
        list_split_at_idx g.nodes.toList (by simpa using hidx)
      rw [hsplitG, evalNodes_append, evalNodes_append] at hev
      simp only [evalNodes_append]
      cases hevPre : evalNodes sem env (g.nodes.toList.take idx) with
      | none => simp [hevPre] at hev
      | some envIdx =>
        simp only [hevPre] at hev
        cases hevI : evalNode sem envIdx g.nodes[idx] with
        | none => simp [evalNodes, hevI] at hev
        | some envAfter =>
          simp only [evalNodes, hevI] at hev
          obtain ⟨envPre', envAfter', hPreEv, hNewEv, hAgree⟩ := hstep envIdx envAfter hInMatch hevPre hevI
          simp only [hPreEv, evalNodes, hNewEv]
          have hDropIn : ∀ nd ∈ g.nodes.toList.drop (idx + 1), ∀ v ∈ nd.inputs.toList, v ∈ g.allDefinedIds := by
            intro nd hnd v hv
            obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp (List.mem_of_mem_drop hnd)
            exact allDefinedIdsBefore_sub_all (hwf.defBeforeUse j (by simpa using hj) v (hjEq.symm ▸ hv))
          obtain ⟨final2, hev2, hFinalAgree⟩ :=
            evalNodes_agree_on sem g.allDefinedIds (g.nodes.toList.drop (idx + 1)) envAfter envAfter' final1
              hAgree hDropIn hev
          simp only [hev2]
          rw [lookupAll_congr (fun v hv => hFinalAgree v (hwf.outputsValid v hv))]
          exact hout

private theorem insertBeforeAndRewrite_preservesSem {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    (prefixNodes : List (IRNode Op)) (newNd : IRNode Op)
    (hstep : ∀ (env envIdx envAfter : Env α),
      inputShapesMatch env g.inputs.toList = true →
      evalNodes sem env (g.nodes.toList.take idx) = some envIdx →
      evalNode sem envIdx g.nodes[idx] = some envAfter →
      ∃ envPre' envAfter',
        evalNodes sem envIdx prefixNodes = some envPre' ∧
        evalNode sem envPre' newNd = some envAfter' ∧
        (∀ v ∈ g.allDefinedIds, envAfter' v = envAfter v)) :
    SemRefines sem g { g with
      nodes := (g.nodes.toList.take idx ++ prefixNodes ++ [newNd] ++ g.nodes.toList.drop (idx + 1)).toArray } :=
  fun env outs hout => insertBeforeAndRewrite_preservesSem_at sem hwf hidx prefixNodes newNd env (hstep env) outs hout

private theorem isChannelBiasShapeCore_elim {bSh cSh : Array Nat}
    (h : isChannelBiasShapeCore bSh cSh = true) :
    cSh[1]! > 0 ∧ shapeProd bSh.toList = cSh[1]! ∧ (cSh.size = 2 ∨ cSh.size = 4) := by
  unfold isChannelBiasShapeCore at h
  cases h2 : (cSh.size == 2) with
  | true =>
    simp only [h2, ↓reduceIte] at h
    cases hc : (cSh[1]! == 0) with
    | true => simp [hc] at h
    | false =>
      have hne := beq_eq_false_iff_ne.mp hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
        beq_iff_eq, Array.isEmpty_iff] at h
      exact ⟨by omega, by rcases h with (hEq | hEq) | ⟨hc1, hEmp⟩ <;> simp [*, shapeProd], Or.inl (beq_iff_eq.mp h2)⟩
  | false =>
    simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
    cases h4 : (cSh.size == 4) with
    | false => simp [h4] at h
    | true =>
      simp only [h4, ↓reduceIte] at h
      cases hc : (cSh[1]! == 0) with
      | true => simp [hc] at h
      | false =>
        have hne := beq_eq_false_iff_ne.mp hc
        simp only [hc, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true,
          beq_iff_eq, Array.isEmpty_iff] at h
        exact ⟨by omega, by rcases h with (hEq | hEq) | ⟨hc1, (hEmp | hEq1) | hEq2⟩ <;> simp [*, shapeProd], Or.inr (beq_iff_eq.mp h4)⟩

private theorem inputShapesMatch_typed {α : Type} {env : Env α}
    {ins : List (ValueId × String × TensorType)}
    (h : inputShapesMatch env ins = true)
    {v : ValueId} {nm : String} {ty : TensorType} (hmem : (v, nm, ty) ∈ ins) :
    ∃ t, env v = some t ∧ t.shape = ty.shape.toList := by
  induction ins with
  | nil => cases hmem
  | cons e rest ih =>
    rcases e with ⟨vid, enm, ety⟩; unfold inputShapesMatch at h
    cases he : env vid with
    | none => simp [he] at h
    | some t =>
      simp only [he, Bool.and_eq_true, beq_iff_eq] at h
      rcases List.mem_cons.mp hmem with hEq | hRest
      · cases hEq; exact ⟨t, he, h.1⟩
      · exact ih h.2 hRest

private theorem bindOutputs_typed_of_shapesMatch {α : Type} (env : Env α)
    (os : List (ValueId × TensorType)) (ts : List (TensorVal α))
    (hnd : (os.map Prod.fst).Nodup) (hsm : shapesMatch os ts = true)
    {v : ValueId} {ty : TensorType} (hmem : (v, ty) ∈ os) :
    ∃ t, bindOutputs env os ts v = some t ∧ t.shape = ty.shape.toList := by
  induction os generalizing env ts with
  | nil => cases hmem
  | cons o rest ih =>
    cases ts with
    | nil => simp [shapesMatch] at hsm
    | cons t ts' =>
      rcases o with ⟨oid, oty⟩
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [shapesMatch, Bool.and_eq_true, beq_iff_eq] at hsm
      simp only [bindOutputs]
      rcases List.mem_cons.mp hmem with hEq | hRest
      · cases hEq
        rw [bindOutputs_not_mem (Env.set env v t) rest ts' v
          (fun o' ho' heq => hnd.1 (List.mem_map.mpr ⟨o', ho', heq⟩))]
        exact ⟨t, by simp [Env.set], hsm.1⟩
      · exact ih (Env.set env oid t) ts' hnd.2 hsm.2 hRest

private theorem valueType?_of_mem_inputs {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {v : ValueId} {nm : String} {ty1 ty2 : TensorType}
    (hmem : (v, nm, ty1) ∈ g.inputs.toList) (hVT : g.valueType? v = some ty2) : ty1 = ty2 := by
  unfold SSAGraph.valueType? at hVT
  cases hFind : g.inputs.find? (fun e => e.1 == v) with
  | none =>
    have hnone := Array.find?_eq_none.mp hFind (v, nm, ty1) (Array.mem_def.mpr hmem); simp at hnone
  | some e =>
    rw [hFind] at hVT; simp only [Option.some.injEq] at hVT
    have heMem := Array.mem_def.mp (Array.mem_of_find?_eq_some hFind)
    have heId : e.1 = v := beq_iff_eq.mp (Array.find?_some (p := fun x : ValueId × String × TensorType => x.1 == v) hFind)
    obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp heMem
    have hInNd : (g.inputs.toList.map Prod.fst).Nodup := (List.nodup_append.mp hwf.uniqueIds).1
    have hiEq : i1 = i2 := list_nodup_getElem_inj hInNd
      (by simp; exact hi1) (by simp; exact hi2) (by simp [hi1Eq, hi2Eq, heId])
    subst hiEq; rw [← hi1Eq.symm.trans hi2Eq] at hVT; exact hVT

private theorem evalNodes_take_typed {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {env envIdx : Env α} {idx : Nat}
    (hidx : idx ≤ g.nodes.size)
    (hIn : inputShapesMatch env g.inputs.toList = true)
    (hevPre : evalNodes sem env (g.nodes.toList.take idx) = some envIdx)
    {v : ValueId} {ty : TensorType} {t : TensorVal α}
    (hDef : v ∈ g.allDefinedIdsBefore idx)
    (hVT : g.valueType? v = some ty) (hEnv : envIdx v = some t) :
    t.shape = ty.shape.toList := by
  unfold SSAGraph.allDefinedIdsBefore at hDef
  rcases List.mem_append.mp hDef with hvIn | hvNd
  · obtain ⟨⟨vid, nm, ty1⟩, hmem, hvid⟩ := List.mem_map.mp hvIn
    dsimp only at hvid; subst vid
    have hTyEq : ty1 = ty := valueType?_of_mem_inputs hwf hmem hVT; subst hTyEq
    have hnotTake : v ∉ (g.nodes.toList.take idx).flatMap IRNode.outputIds := fun hmemTake =>
      nodup_append_disjoint hwf.uniqueIds v hvIn ((sublist_flatMap IRNode.outputIds (List.take_sublist idx _)).subset hmemTake)
    rw [evalNodes_not_mem_preserved sem _ _ _ v hnotTake hevPre] at hEnv
    obtain ⟨t0, ht0, hsh0⟩ := inputShapesMatch_typed hIn hmem
    rw [ht0] at hEnv; cases hEnv; exact hsh0
  · obtain ⟨nd, hndTake, hvOut⟩ := List.mem_flatMap.mp hvNd
    obtain ⟨j, hjTake, hjEq⟩ := List.mem_iff_getElem.mp hndTake
    have hjLt : j < idx := by simp at hjTake; omega
    have hjSz : j < g.nodes.size := by omega
    have hndEq : g.nodes[j] = nd := by simpa [List.getElem_take] using hjEq
    subst hndEq
    obtain ⟨⟨vid, ty1⟩, hoMem, hvid⟩ := List.mem_map.mp hvOut
    dsimp only at hvid; subst vid
    have hTyEq : ty1 = ty := valueType?_of_mem_node_outputs hwf hjSz hoMem hVT; subst hTyEq
    have hsplitPre : g.nodes.toList.take idx =
        g.nodes.toList.take j ++ [g.nodes[j]] ++ (g.nodes.toList.take idx).drop (j + 1) := by
      simpa [List.take_take, Nat.min_eq_left (Nat.le_of_lt hjLt), List.getElem_take] using
        list_split_at_idx (g.nodes.toList.take idx) hjTake
    rw [hsplitPre, evalNodes_append, evalNodes_append] at hevPre
    cases hevJPre : evalNodes sem env (g.nodes.toList.take j) with
    | none => simp [hevJPre] at hevPre
    | some envJ =>
      simp only [hevJPre] at hevPre
      cases hevJNd : evalNode sem envJ g.nodes[j] with
      | none => simp [evalNodes, hevJNd] at hevPre
      | some envAfterJ =>
        simp only [evalNodes, hevJNd] at hevPre
        have hnodupJ : (g.allDefinedIdsBefore (j + 1) ++
            (g.nodes.toList.drop (j + 1)).flatMap IRNode.outputIds).Nodup := by
          rw [← allDefinedIds_split g (j + 1)]; exact hwf.uniqueIds
        have hsubMid : ((g.nodes.toList.take idx).drop (j + 1)).Sublist (g.nodes.toList.drop (j + 1)) := by
          rw [List.drop_take]; exact List.take_sublist _ _
        have hnotDrop : v ∉ ((g.nodes.toList.take idx).drop (j + 1)).flatMap IRNode.outputIds := fun hmemD =>
          nodup_append_disjoint hnodupJ v
            (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g.nodes[j], by
              rw [← show (g.nodes.toList.take (j + 1))[j]'(by simp; omega) = g.nodes[j] by simp [List.getElem_take]]
              exact List.getElem_mem _, hvOut⟩))
            ((sublist_flatMap IRNode.outputIds hsubMid).subset hmemD)
        rw [evalNodes_not_mem_preserved sem _ _ _ v hnotDrop hevPre] at hEnv
        obtain ⟨_, outVals, _, _, hsm, rfl⟩ := evalNode_elim hevJNd
        obtain ⟨t0, ht0, hsh0⟩ := bindOutputs_typed_of_shapesMatch envJ _ outVals (node_outputIds_nodup hwf hjSz) hsm hoMem
        rw [ht0] at hEnv; cases hEnv; exact hsh0

private theorem valueType?_isSome_of_mem_allDefinedIds {Op : Type} {g : SSAGraph Op}
    {v : ValueId} (hv : v ∈ g.allDefinedIds) : (g.valueType? v).isSome = true := by
  unfold SSAGraph.valueType?
  cases hIn : g.inputs.find? (fun e => e.1 == v) with
  | some _ => rfl
  | none =>
    unfold SSAGraph.allDefinedIds SSAGraph.inputIds at hv
    rcases List.mem_append.mp hv with hvIn | hvNd
    · obtain ⟨e, heMem, heId⟩ := List.mem_map.mp hvIn
      have hnone := Array.find?_eq_none.mp hIn e (Array.mem_def.mpr heMem); simp [heId] at hnone
    · obtain ⟨nd, hndMem, hvOut⟩ := List.mem_flatMap.mp hvNd
      obtain ⟨o, hoMem, hoId⟩ := List.mem_map.mp hvOut
      rw [← Array.findSome?_toList]
      cases hfs : g.nodes.toList.findSome? (fun nd => (nd.outputs.find? fun o => o.1 == v).map Prod.snd) with
      | some _ => rfl
      | none =>
        have hnone := List.findSome?_eq_none_iff.mp hfs nd hndMem
        cases hof : nd.outputs.find? (fun o => o.1 == v) with
        | some _ => simp [hof] at hnone
        | none => have hno := Array.find?_eq_none.mp hof o (Array.mem_def.mpr hoMem); simp [hoId] at hno

private theorem findSoleProducerBefore_of_unique {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j limit : Nat} (hjLt : j < limit) (hjSz : j < g.nodes.size)
    {v : ValueId} {ty : TensorType} (hOut : g.nodes[j].outputs.toList = [(v, ty)]) :
    findSoleProducerBefore g.nodes.toList limit v = some g.nodes[j] := by
  unfold findSoleProducerBefore
  have hjTake : j < (g.nodes.toList.take limit).length := by simp; omega
  have hget : (g.nodes.toList.take limit)[j]'hjTake = g.nodes[j] := by simp [List.getElem_take]
  cases hf : (g.nodes.toList.take limit).find? (fun nd =>
      match nd.outputs.toList with | [(vid, _)] => vid == v | _ => false) with
  | none =>
    have hnone := List.find?_eq_none.mp hf g.nodes[j] (hget ▸ List.getElem_mem hjTake); simp [hOut] at hnone
  | some nd' =>
    have hpred' := List.find?_some hf
    obtain ⟨j', hj'Take, hj'Eq⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hf)
    have hj'Sz : j' < g.nodes.size := by simp at hj'Take; omega
    have hnd'Eq : g.nodes[j'] = nd' := by simpa [List.getElem_take] using hj'Eq
    have hvOut' : v ∈ nd'.outputIds := by
      rcases ho : nd'.outputs.toList with _ | ⟨⟨vid, oty⟩, _ | _⟩ <;> try (simp [ho] at hpred')
      unfold IRNode.outputIds; rw [ho, hpred']; exact List.mem_cons_self ..
    have hjEqJ' : j = j' := unique_node_index_of_outputId hwf hjSz hj'Sz
      (by unfold IRNode.outputIds; rw [hOut]; exact List.mem_cons_self ..) (hnd'Eq.symm ▸ hvOut')
    subst hjEqJ'; exact hf.trans (congrArg some hnd'Eq.symm)

private theorem findSoleProducerBefore_rewriteNodeInPlace_of_ne {Op : Type}
    {g : SSAGraph Op} (hwf : WellFormed g) {fIdx k : Nat}
    {newOp : Op} {newInputs : Array ValueId} {newName? : Option String}
    {v : ValueId} {nd : IRNode Op}
    (hfp : findSoleProducerBefore (rewriteNodeInPlace g fIdx newOp newInputs newName?).nodes.toList k v = some nd)
    (hne : ∀ (hfSz : fIdx < g.nodes.size),
      nd ≠ { g.nodes[fIdx]'hfSz with
        name := newName?.getD (g.nodes[fIdx]'hfSz).name, op := newOp, inputs := newInputs }) :
    findSoleProducerBefore g.nodes.toList k v = some nd := by
  obtain ⟨j, hjLt, hjLen, midTy, hgetJ', hJOut'⟩ := findSoleProducerBefore_some hfp
  have hjSz : j < g.nodes.size := by simpa [rewriteNodeInPlace] using hjLen
  have hndEq := (rewriteNodeInPlace_getElem g fIdx newOp newInputs newName?
    (k := j) (by simpa [rewriteNodeInPlace] using hjSz)).symm.trans hgetJ'
  by_cases hje : fIdx = j
  · subst hje; simp only [↓reduceIte] at hndEq; exact absurd hndEq.symm (hne hjSz)
  · simp only [hje, ↓reduceIte] at hndEq
    rw [← hndEq]; exact findSoleProducerBefore_of_unique hwf hjLt hjSz (hndEq.symm ▸ hJOut')

private theorem dceNodes_sublist_f {Op : Type} (nodes : List (IRNode Op)) (needed : List ValueId) :
    (dceNodes nodes needed).1.Sublist nodes := by
  induction nodes with
  | nil => simp [dceNodes]
  | cons nd rest ih =>
    unfold dceNodes; dsimp only; split
    · exact List.Sublist.cons_cons nd ih
    · exact List.Sublist.cons nd ih

private theorem sublist_lift_pair {α : Type} {xs ys : List α} (hsub : xs.Sublist ys) :
    ∀ {j k : Nat} (hj : j < k) (hk : k < xs.length),
      ∃ j' k', ∃ (_ : j' < k') (hk' : k' < ys.length),
        ys[j']'(by omega) = xs[j]'(by omega) ∧ ys[k']'hk' = xs[k]'hk := by
  induction hsub with
  | slnil => intro j k _ hk; simp at hk
  | @cons a l1 l2 _ ih =>
    intro j k hj hk
    obtain ⟨j', k', hjk', hk', heqJ, heqK⟩ := ih hj hk
    exact ⟨j' + 1, k' + 1, by omega, by simp; omega, by simpa using heqJ, by simpa using heqK⟩
  | @cons_cons l1 l2 a hsub' ih =>
    intro j k hj hk
    cases k with
    | zero => omega
    | succ k1 =>
      cases j with
      | zero =>
        obtain ⟨k', hk', heqK⟩ := List.mem_iff_getElem.mp (hsub'.subset (List.getElem_mem (by simpa using hk : k1 < l1.length)))
        exact ⟨0, k' + 1, by omega, by simp; omega, rfl, by simpa using heqK⟩
      | succ j1 =>
        obtain ⟨j', k', hjk', hk', heqJ, heqK⟩ := ih (by omega : j1 < k1) (by simpa using hk)
        exact ⟨j' + 1, k' + 1, by omega, by simp; omega, by simpa using heqJ, by simpa using heqK⟩

private theorem valueType?_dce_eq {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {v : ValueId} {ty : TensorType} (h : (dce g).valueType? v = some ty) :
    g.valueType? v = some ty := by
  unfold dce at h; unfold SSAGraph.valueType? at h ⊢; dsimp only at h ⊢
  cases hIn : g.inputs.find? (fun e => e.1 == v) with
  | some e => rw [hIn] at h; exact h
  | none =>
    rw [hIn] at h; rw [← Array.findSome?_toList] at h
    obtain ⟨nd, hndMem, hmap⟩ := List.exists_of_findSome?_eq_some h
    simp only [Option.map_eq_some_iff] at hmap
    obtain ⟨o, hoFind, rfl⟩ := hmap
    have hoMem := Array.mem_def.mp (Array.mem_of_find?_eq_some hoFind)
    have hoId : o.1 = v := beq_iff_eq.mp (Array.find?_some (p := fun x : ValueId × TensorType => x.1 == v) hoFind)
    have hndMemG : nd ∈ g.nodes.toList := (dceNodes_sublist_f _ _).subset (by simpa using hndMem)
    obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp hndMemG
    have hjSz : j < g.nodes.size := by simpa using hj
    have hSome := valueType?_isSome_of_mem_allDefinedIds (g := g) (v := v)
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨nd, hndMemG, List.mem_map.mpr ⟨o, hoMem, hoId⟩⟩))
    cases hG : g.valueType? v with
    | none => simp [hG] at hSome
    | some tyG =>
      have hoMemJ : (v, o.2) ∈ g.nodes[j].outputs.toList := by
        have : (v, o.2) = o := by cases o; simp at hoId; subst hoId; rfl
        rw [this]; change o ∈ g.nodes.toList[j].outputs.toList; rw [hjEq]; exact hoMem
      have hTyEq : o.2 = tyG := valueType?_of_mem_node_outputs hwf hjSz hoMemJ hG
      unfold SSAGraph.valueType? at hG; rw [hIn] at hG; rw [hTyEq]; exact hG

private theorem flat2D_lt {a b i j : Nat} (hi : i < a) (hj : j < b) : i * b + j < a * b := by
  have h1 : (i + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

private theorem flat3D_lt {h r c bi ri ci : Nat} (hbi : bi < h) (hri : ri < r) (hci : ci < c) :
    bi * (r * c) + ri * c + ci < h * (r * c) := by
  have := flat2D_lt hbi (flat2D_lt hri hci); omega

private theorem div_mul_add_eq {a b c : Nat} (hb : 0 < b) (hc : c < b) : (a * b + c) / b = a := by
  rw [Nat.mul_comm a b, Nat.mul_add_div hb, Nat.div_eq_of_lt hc, Nat.add_zero]

private theorem mod_mul_add_eq {a b c : Nat} (hc : c < b) : (a * b + c) % b = c := by
  rw [Nat.mul_comm a b, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]

private theorem evalTranspose_shape_eq {α : Type} {perm : Array Nat} {orig tT : TensorVal α}
    (hTr : evalTranspose perm orig = some tT) :
    tT.shape = transposeShape orig.shape perm ∧
    orig.shape.length = perm.size ∧
    (orig.shape.all (· > 0)) = true := by
  unfold evalTranspose at hTr
  cases hcond : (isValidPerm perm && perm.size == orig.shape.length && orig.shape.all (· > 0)) with
  | false => simp [hcond] at hTr
  | true =>
    simp only [hcond, ↓reduceIte] at hTr
    by_cases hn : 0 < shapeProd orig.shape
    · simp only [hn, ↓reduceDIte, Option.some.injEq] at hTr; subst hTr
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      exact ⟨rfl, hcond.1.2.symm, hcond.2⟩
    · simp [hn] at hTr

private theorem evalTranspose_0132_data_poly {α : Type} {h r c : Nat} (hh : 0 < h) (hr : 0 < r) (hc : 0 < c)
    {orig tT : TensorVal α} (hSh : orig.shape = [1, h, r, c])
    (hTr : evalTranspose #[0, 1, 3, 2] orig = some tT) :
    ∃ hTSh : tT.shape = [1, h, c, r],
      ∀ (bi : Fin h) (ci : Fin c) (ri : Fin r),
        tT.data ⟨flatIdx4D { c := h, h := c, w := r } bi.val ci.val ri.val,
          hTSh ▸ flatIdx4D_lt { c := h, h := c, w := r } bi ci ri⟩ =
        orig.data ⟨flatIdx4D { c := h, h := r, w := c } bi.val ri.val ci.val,
          hSh ▸ flatIdx4D_lt { c := h, h := r, w := c } bi ri ci⟩ := by
  cases orig with | mk oSh oData =>
  dsimp only at hSh; subst hSh; unfold evalTranspose at hTr
  have hPerm : isValidPerm #[0, 1, 3, 2] = true := by unfold isValidPerm; rw [← Array.all_toList]; decide
  have hPos : 0 < shapeProd [1, h, r, c] := by
    rw [shapeProd_dimsToShape4D { c := h, h := r, w := c }]; exact Nat.mul_pos hh (Nat.mul_pos hr hc)
  have hAll : ([1, h, r, c].all (· > 0)) = true := by simp [hh, hr, hc]
  simp only [hPerm, show (#[0, 1, 3, 2] : Array Nat).size == [1, h, r, c].length from rfl,
    hAll, Bool.and_self, ↓reduceIte, hPos, ↓reduceDIte, Option.some.injEq] at hTr
  subst hTr; refine ⟨rfl, fun bi ci ri => ?_⟩
  have hcrLt := flat2D_lt ci.isLt ri.isLt
  have hidxLt : bi.val * (c * r) + (ci.val * r + ri.val) < h * (c * r) := by have := flat3D_lt bi.isLt ci.isLt ri.isLt; omega
  have hUnf : unflatten (transposeShape [1, h, r, c] #[0, 1, 3, 2])
      (flatIdx4D { c := h, h := c, w := r } bi.val ci.val ri.val) = [0, bi.val, ci.val, ri.val] := by
    change unflatten [1, h, c, r] (bi.val * (c * r) + ci.val * r + ri.val) = _
    rw [Nat.add_assoc]
    simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_eq_of_lt hidxLt, Nat.mod_eq_of_lt hidxLt,
      div_mul_add_eq (Nat.mul_pos hc hr) hcrLt, mod_mul_add_eq hcrLt,
      div_mul_add_eq hr ri.isLt, mod_mul_add_eq ri.isLt, Nat.div_one]
  dsimp only
  rw [show invPerm #[0, 1, 3, 2] = #[0, 1, 3, 2] by decide, hUnf]
  have hFlat : flatIndex [1, h, r, c] [0, bi.val, ri.val, ci.val] = flatIdx4D { c := h, h := r, w := c } bi.val ri.val ci.val := by
    simp [flatIndex, flatIdx4D, shapeProd, Nat.mul_one, Nat.zero_add, Nat.add_assoc]
  change (if hf : flatIndex [1, h, r, c] [0, bi.val, ri.val, ci.val] < shapeProd [1, h, r, c] then
    oData ⟨flatIndex [1, h, r, c] [0, bi.val, ri.val, ci.val], hf⟩ else _) = _
  simp only [hFlat, flatIdx4D_lt { c := h, h := r, w := c } bi ri ci, ↓reduceDIte]

private theorem evalTranspose_0132_exists_4D {α : Type} {h r c : Nat} (hh : 0 < h) (hr : 0 < r) (hc : 0 < c)
    (t : TensorVal α) (hSh : t.shape = [1, h, r, c]) :
    ∃ tT, evalTranspose #[0, 1, 3, 2] t = some tT := by
  have hIsSome : (evalTranspose #[0, 1, 3, 2] t).isSome = true := by
    unfold evalTranspose
    have hPerm : isValidPerm #[0, 1, 3, 2] = true := by unfold isValidPerm; rw [← Array.all_toList]; decide
    have hnPos : 0 < shapeProd [1, h, r, c] := by simp [shapeProd]; exact Nat.mul_pos hh (Nat.mul_pos hr hc)
    simp [hSh, hPerm, hh, hr, hc, hnPos]
  exact ⟨(evalTranspose #[0, 1, 3, 2] t).get hIsSome, (Option.some_get hIsSome).symm⟩

private theorem ite_eq_some {α : Type} {c : Bool} {a : Option α} {y : α}
    (h : (if c = true then a else none) = some y) : c = true ∧ a = some y := by
  cases c with | false => cases h | true => exact ⟨rfl, h⟩

private theorem ite_false_eq_some {α : Type} {c : Bool} {a : Option α} {y : α}
    (h : (if c = true then none else a) = some y) : c = false ∧ a = some y := by
  cases c with | true => cases h | false => exact ⟨rfl, h⟩

private theorem ite_eq_ok_some {α β : Type} {c : Bool} {a : Except α (Option β)} {y : β}
    (h : (if c = true then a else pure none) = .ok (some y)) : c = true ∧ a = .ok (some y) := by
  cases c with | false => cases h | true => exact ⟨rfl, h⟩

private theorem ite_false_ok_some {α β : Type} {c : Bool} {a : Except α (Option β)} {y : β}
    (h : (if c = true then pure none else a) = .ok (some y)) : c = false ∧ a = .ok (some y) := by
  cases c with | false => exact ⟨rfl, h⟩ | true => cases h

-- ============================================================================
-- 2. Genuine Non-Degenerate Rational Evaluators & Witnesses
--    (`coreFusionAllLawsInhabited`, `highFusionLawsInhabited`)
-- ============================================================================

private def ratMapTensorF (f : Rat → Rat) (t : TensorVal Rat) : TensorVal Rat where
  shape := t.shape
  data := fun i => f (t.data i)

private def ratConstTensorF (sh : List Nat) (q : Rat) : TensorVal Rat where
  shape := sh
  data := fun _ => q

private def ratSigF (q : Rat) : Rat := 1 / (1 + q * q)

private def ratActFnF : ConvActivation → Rat → Rat
  | .none => id
  | .relu => fun q => if q < 0 then 0 else q
  | .lut .sigmoid => ratSigF
  | .lut .silu => fun q => q * ratSigF q
  | .lut .gelu => fun q => q * q
  | .lut _ => id

private def ratNeActFnF : NeActSpec → Rat → Rat
  | .relu => ratActFnF .relu
  | .copy => id
  | .lut s => ratActFnF (.lut s)

private def ratSum (n : Nat) (f : Fin n → Rat) : Rat :=
  (List.finRange n).foldl (fun acc i => acc + f i) 0

private theorem ratSum_mul_right (n : Nat) (f : Fin n → Rat) (c : Rat) :
    ratSum n (fun i => f i * c) = ratSum n f * c := by
  have haux : ∀ (xs : List (Fin n)) (init : Rat),
      xs.foldl (fun acc i => acc + f i * c) (init * c) =
      xs.foldl (fun acc i => acc + f i) init * c := by
    intro xs
    induction xs with
    | nil => intro init; rfl
    | cons x rest ih =>
      intro init
      simp only [List.foldl_cons, ← Rat.add_mul]
      exact ih (init + f x)
  unfold ratSum
  have h0 := haux (List.finRange n) 0
  rwa [Rat.zero_mul] at h0

private theorem ratSum_congr {n : Nat} {f g : Fin n → Rat} (h : ∀ i, f i = g i) :
    ratSum n f = ratSum n g := by
  unfold ratSum; congr 1; funext acc i; rw [h i]

private theorem nat_sqrt_mul_self (a : Nat) : Nat.sqrt (a * a) = a := by
  have h1 : Nat.sqrt (a * a) * Nat.sqrt (a * a) ≤ a * a := Nat.sqrt_le (a * a)
  have h2 : a * a < (Nat.sqrt (a * a) + 1) * (Nat.sqrt (a * a) + 1) := Nat.lt_succ_sqrt (a * a)
  by_cases hlt : Nat.sqrt (a * a) < a
  · have hsucc : Nat.sqrt (a * a) + 1 ≤ a := Nat.succ_le_of_lt hlt
    have := Nat.mul_le_mul hsucc hsucc; omega
  · by_cases hgt : a < Nat.sqrt (a * a)
    · have := Nat.mul_lt_mul_of_lt_of_lt hgt hgt; omega
    · omega

private theorem rat_sq_num_den (r : Rat) :
    (r * r).num = r.num * r.num ∧ (r * r).den = r.den * r.den := by
  rw [Rat.mul_def]
  unfold Rat.normalize
  have hcop : (r.num * r.num).natAbs.Coprime (r.den * r.den) := by
    rw [Int.natAbs_mul]
    exact (r.reduced.mul_left r.reduced).mul_right (r.reduced.mul_left r.reduced)
  have hgcd : (r.num * r.num).natAbs.gcd (r.den * r.den) = 1 := hcop
  simp [hgcd]

private theorem ratSqrt?_sq_of_pos (r : Rat) (hr : 0 < r) :
    ratSqrt? (r * r) = some r := by
  have hrNumPos : 0 < r.num := by
    have hlt := (Rat.lt_iff 0 r).mp hr
    change (0 : Int) * ↑r.den < r.num * ↑(1 : Nat) at hlt
    omega
  have ⟨hNum, hDen⟩ := rat_sq_num_den r
  have hNumNonNeg : ¬((r * r).num < 0) := by
    rw [hNum]
    have h1 : 0 ≤ r.num * r.num := Int.mul_nonneg (Int.le_of_lt hrNumPos) (Int.le_of_lt hrNumPos)
    omega
  have hToNat : (r * r).num.toNat = r.num.toNat * r.num.toNat := by
    rw [hNum]
    have heq : (r.num.toNat : Int) = r.num := Int.toNat_of_nonneg (Int.le_of_lt hrNumPos)
    have hmul : ((r.num.toNat * r.num.toNat : Nat) : Int) = r.num * r.num := by
      rw [Int.natCast_mul, heq]
    rw [← hmul]; rfl
  unfold ratSqrt?
  simp only [hNumNonNeg, ↓reduceIte, hToNat, hDen, nat_sqrt_mul_self, beq_self_eq_true, Bool.and_self]
  congr 1
  have heq : (r.num.toNat : Int) = r.num := Int.toNat_of_nonneg (Int.le_of_lt hrNumPos)
  rw [heq, Rat.mkRat_self]

private theorem f64ListToRat?_len {fs : List Float} {qs : List Rat}
    (h : f64ListToRat? fs = some qs) : qs.length = fs.length := by
  induction fs generalizing qs with
  | nil => cases h; rfl
  | cons f rest ih =>
    unfold f64ListToRat? at h
    cases hf : f64ToRat? f with
    | none => simp [hf] at h
    | some q =>
      cases hr : f64ListToRat? rest with
      | none => simp [hf, hr] at h
      | some qs' =>
        simp only [hf, hr, Option.some.injEq] at h; subst h
        simp [ih hr]

private theorem f64ListToRat?_getElem {fs : List Float} {qs : List Rat}
    (h : f64ListToRat? fs = some qs) :
    ∀ i (hi : i < fs.length), f64ToRat? fs[i] = some (qs[i]'(f64ListToRat?_len h ▸ hi)) := by
  induction fs generalizing qs with
  | nil => intro i hi; simp at hi
  | cons f rest ih =>
    unfold f64ListToRat? at h
    cases hf : f64ToRat? f with
    | none => simp [hf] at h
    | some q =>
      cases hr : f64ListToRat? rest with
      | none => simp [hf, hr] at h
      | some qs' =>
        simp only [hf, hr, Option.some.injEq] at h; subst h
        intro i hi
        cases i with
        | zero => exact hf
        | succ i' => exact ih hr i' (by simpa using hi)

private theorem f64ArrayToRat?_size {fs : Array Float} {qs : Array Rat}
    (h : f64ArrayToRat? fs = some qs) : qs.size = fs.size := by
  unfold f64ArrayToRat? at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨ql, hql, rfl⟩ := h
  simpa using f64ListToRat?_len hql

private theorem f64ArrayToRat?_getD {fs : Array Float} {qs : Array Rat}
    (h : f64ArrayToRat? fs = some qs) {i : Nat} (hi : i < fs.size) :
    f64ToRat? fs[i] = some (qs.getD i 0) := by
  unfold f64ArrayToRat? at h
  simp only [Option.map_eq_some_iff] at h
  obtain ⟨ql, hql, rfl⟩ := h
  have hget := f64ListToRat?_getElem hql i (by simpa using hi)
  have hiQ : i < ql.toArray.size := by rw [List.size_toArray, f64ListToRat?_len hql]; exact hi
  simp only [Array.getD, hiQ, ↓reduceDIte]
  exact hget

private theorem f64ArrayToRat?_replicate_zero (n : Nat) :
    f64ArrayToRat? (Array.replicate n 0.0) = some (Array.replicate n (0 : Rat)) := by
  have hList : f64ListToRat? (List.replicate n (0.0 : Float)) = some (List.replicate n (0 : Rat)) := by
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, f64ListToRat?, ih]
      have h0 : f64ToRat? (0.0 : Float) = some (0 : Rat) := rfl
      rw [h0]
  unfold f64ArrayToRat?
  simp [Array.toList_replicate, hList]

private theorem tensorVal_eq_of_data {α : Type} {a b : TensorVal α}
    (hsh : a.shape = b.shape)
    (hdata : ∀ (i : Fin (shapeProd a.shape)), a.data i = b.data ⟨i.val, hsh ▸ i.isLt⟩) :
    a = b := by
  cases a; cases b; dsimp only at hsh; subst hsh; congr; funext i; exact hdata i

private def ratChannelIdx (sh : List Nat) (flatIdx : Nat) : Nat :=
  match sh with
  | [_, c, h, w] => (flatIdx / (h * w)) % c
  | _ => 0

private theorem ratChannelIdx_lt {sh : List Nat} (hlen : sh.length = 4)
    (hcPos : 0 < sh[1]!) (flatIdx : Nat) : ratChannelIdx sh flatIdx < sh[1]! := by
  rcases sh with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> simp at hlen
  exact Nat.mod_lt _ hcPos

private def ratEvalConst (p : ConstPayload) (outTy : TensorType) : Option (TensorVal Rat) :=
  if !outTy.hasPositiveDims then none
  else match p.toFloat64? with
    | none => none
    | some fs =>
      match f64ArrayToRat? fs with
      | none => none
      | some qs =>
        if qs.size == shapeProd outTy.shape.toList then
          some { shape := outTy.shape.toList, data := fun i => qs.getD i.val 0 }
        else none

private def ratBiasOk (b? : Option (TensorVal Rat)) (cout : Nat) : Bool :=
  match b? with
  | none => true
  | some b => shapeProd b.shape == cout

private def ratBiasVal (b? : Option (TensorVal Rat)) (oc : Nat) : Rat :=
  match b? with
  | none => 0
  | some b => if hb : oc < shapeProd b.shape then b.data ⟨oc, hb⟩ else 0

private def ratEvalConv (act : ConvActivation)
    (x w : TensorVal Rat) (b? : Option (TensorVal Rat)) (outTy : TensorType) :
    Option (TensorVal Rat) :=
  if !(outTy.hasPositiveDims && outTy.shape.size == 4) then none
  else
    let cout := outTy.shape[1]!
    if hx : 0 < shapeProd x.shape then
      match w.shape with
      | [cW, d1, d2, d3] =>
        let perOut := d1 * (d2 * d3)
        if cW == cout && cout > 0 && perOut > 0 && ratBiasOk b? cout then
          some {
            shape := outTy.shape.toList
            data := fun i =>
              let oc := ratChannelIdx outTy.shape.toList i.val
              let lin : Rat := ratSum perOut fun k =>
                let xi := x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hx⟩
                let wIdx := oc * perOut + k.val
                let wi := if hw : wIdx < shapeProd w.shape then w.data ⟨wIdx, hw⟩ else 0
                xi * wi
              ratActFnF act (lin + ratBiasVal b? oc)
          }
        else none
      | _ => none
    else none

private def ratMatmulGrid (trA trB : Bool) (qSc : Rat) (h m k n : Nat)
    (a b : TensorVal Rat) : TensorVal Rat where
  shape := [1, h, m, n]
  data := fun outIdx =>
    let mn := m * n
    let bi := outIdx.val / mn
    let rem := outIdx.val % mn
    let mi := rem / n
    let ni := rem % n
    qSc * ratSum k fun ki =>
      let idxA := if trA then bi * (k * m) + ki.val * m + mi else bi * (m * k) + mi * k + ki.val
      let idxB := if trB then bi * (n * k) + ni * k + ki.val else bi * (k * n) + ki.val * n + ni
      let va := if hlt : idxA < shapeProd a.shape then a.data ⟨idxA, hlt⟩ else 0
      let vb := if hlt : idxB < shapeProd b.shape then b.data ⟨idxB, hlt⟩ else 0
      va * vb

private def ratMatmul4DSpec? (trA trB : Bool) (aSh bSh oSh : List Nat) :
    Option (Nat × Nat × Nat × Nat) :=
  match aSh with
  | [nA, cA, hA, wA] =>
    match bSh with
    | [nB, cB, hB, wB] =>
      match oSh with
      | [nO, cO, hO, wO] =>
        let (m, kA) := if trA then (wA, hA) else (hA, wA)
        let (kB, n) := if trB then (wB, hB) else (hB, wB)
        if nA == 1 && nB == 1 && nO == 1 && cA > 0 && m > 1 && kA > 1 && n > 1 &&
           cA == cB && kA == kB && cO == cA && hO == m && wO == n then
          some (cA, m, kA, n)
        else none
      | _ => none
    | _ => none
  | _ => none

private def ratEvalMatmul (trA trB : Bool) (scaleBits : UInt16)
    (a b : TensorVal Rat) (outTy : TensorType) : Option (TensorVal Rat) :=
  match f16ToRat? scaleBits with
  | none => none
  | some qSc =>
    match ratMatmul4DSpec? trA trB a.shape b.shape outTy.shape.toList with
    | none => none
    | some (h, m, k, n) => some (ratMatmulGrid trA trB qSc h m k n a b)

private def ratCoreAllEvalOp1 (op : CoreOp) (ins : List (TensorVal Rat)) (outTy : TensorType) :
    Option (TensorVal Rat) :=
  match op with
  | .const p => match ins with | [] => ratEvalConst p outTy | _ => none
  | .lut neAct => match ins with
    | [t] => if t.shape == outTy.shape.toList then some (ratMapTensorF (ratNeActFnF neAct) t) else none
    | _ => none
  | .elemUnary (.scalarMul bits) => match ins with
    | [m] =>
      if m.shape == outTy.shape.toList then
        (f16ToRat? bits).map fun qSc => ratMapTensorF (· * qSc) m
      else none
    | _ => none
  | .elemUnary (.scalarDiv bits) => match ins with
    | [m] =>
      if m.shape == outTy.shape.toList then
        match f16ToRat? bits with
        | some qSc => if qSc == 0 then none else some (ratMapTensorF (· / qSc) m)
        | none => none
      else none
    | _ => none
  | .elemBinary .mul => match ins with
    | [a, b] =>
      if h : a.shape = b.shape then
        if a.shape == outTy.shape.toList then
          some { shape := a.shape, data := fun i => a.data i * b.data ⟨i.val, h ▸ i.isLt⟩ }
        else none
      else if a.shape == outTy.shape.toList && shapeProd b.shape == 1 then
        if hb : 0 < shapeProd b.shape then some (ratMapTensorF (· * b.data ⟨0, hb⟩) a) else none
      else if b.shape == outTy.shape.toList && shapeProd a.shape == 1 then
        if ha : 0 < shapeProd a.shape then some (ratMapTensorF (a.data ⟨0, ha⟩ * ·) b) else none
      else none
    | _ => none
  | .elemBinary .div => match ins with
    | [a, b] =>
      if a.shape == outTy.shape.toList && shapeProd b.shape == 1 then
        if hb : 0 < shapeProd b.shape then
          let d := b.data ⟨0, hb⟩
          if d == 0 then none else some (ratMapTensorF (· / d) a)
        else none
      else none
    | _ => none
  | .elemBinary .add => match ins with
    | [a, b] =>
      if a.shape == outTy.shape.toList && isChannelBiasShapeCore b.shape.toArray outTy.shape then
        some { shape := a.shape, data := fun i => a.data i + ratBiasVal (some b) (ratChannelIdx a.shape i.val) }
      else if b.shape == outTy.shape.toList && isChannelBiasShapeCore a.shape.toArray outTy.shape then
        some { shape := b.shape, data := fun i => ratBiasVal (some a) (ratChannelIdx b.shape i.val) + b.data i }
      else if h : a.shape = b.shape then
        if a.shape == outTy.shape.toList then
          some { shape := a.shape, data := fun i => a.data i + b.data ⟨i.val, h ▸ i.isLt⟩ }
        else none
      else none
    | _ => none
  | .conv _ _ _ _ _ _ false act => match ins with | [x, w] => ratEvalConv act x w none outTy | _ => none
  | .conv _ _ _ _ _ _ true act => match ins with | [x, w, b] => ratEvalConv act x w (some b) outTy | _ => none
  | .transpose perm => match ins with | [x] => evalTranspose perm x | _ => none
  | .matmul trA trB scaleBits => match ins with | [a, b] => ratEvalMatmul trA trB scaleBits a b outTy | _ => none
  | _ => none

private def ratCoreAllEvalOp (op : CoreOp) (ins : List (TensorVal Rat)) :
    List TensorType → Option (List (TensorVal Rat))
  | [outTy] => (ratCoreAllEvalOp1 op ins outTy).map (fun r => [r])
  | _ => none

private theorem ratOptMap_singleton_eq {α : Type} {o : Option α} {x : α} :
    o.map (fun r => [r]) = some [x] ↔ o = some x := by
  cases o <;> simp

private theorem ratCoreAllSemantics_evalOp_len (op : CoreOp) (ins : List (TensorVal Rat))
    (outTys : List TensorType) (outs : List (TensorVal Rat))
    (h : ratCoreAllEvalOp op ins outTys = some outs) : outs.length = outTys.length := by
  rcases outTys with _ | ⟨outTy, _ | _⟩ <;> try cases h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

private def ratCoreAllSemantics : OpSemantics CoreOp Rat where
  evalOp := ratCoreAllEvalOp
  evalOp_len := ratCoreAllSemantics_evalOp_len

private theorem ratCoreAll_evalOp_eq {op : CoreOp} {ins : List (TensorVal Rat)} {ty : TensorType} {v : TensorVal Rat} :
    ratCoreAllSemantics.evalOp op ins [ty] = some [v] ↔ ratCoreAllEvalOp1 op ins ty = some v :=
  ratOptMap_singleton_eq

private theorem array_toList_getElem!_one (a : Array Nat) (h : a.size = 4) : a.toList[1]! = a[1]! := by
  have hlen : a.toList.length = 4 := by simpa using h
  rcases hs : a.toList with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩ <;> try (rw [hs] at hlen; simp at hlen)
  rw [← Array.toArray_toList (xs := a), hs]; rfl

private theorem ratChannelIdx_eq_of_selfBias {sh : Array Nat} (h4 : sh.size = 4)
    (hSelf : isChannelBiasShapeCore sh sh = true) {i : Nat} (hi : i < sh[1]!) :
    ratChannelIdx sh.toList i = i := by
  have hne0 : (sh[1]! == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  unfold isChannelBiasShapeCore at hSelf
  simp only [h4, show (4 == 2) = false from rfl, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hne0] at hSelf
  have hlen : sh.toList.length = 4 := by simpa using h4
  rcases hs : sh.toList with _ | ⟨n, _ | ⟨c, _ | ⟨h, _ | ⟨w, _ | _⟩⟩⟩⟩ <;> try (rw [hs] at hlen; simp at hlen)
  have hArr : sh = #[n, c, h, w] := by rw [← Array.toArray_toList (xs := sh), hs]
  rw [hArr] at hSelf
  change (#[n, c, h, w] == #[1, c, 1, 1] || #[n, c, h, w] == #[c, 1, 1] ||
    (c == 1 && (#[n, c, h, w].isEmpty || #[n, c, h, w] == #[1] || #[n, c, h, w] == #[1, 1]))) = true at hSelf
  have hhw1 : h = 1 ∧ w = 1 := by
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Array.isEmpty_iff] at hSelf
    rcases hSelf with (hEq | hEq) | ⟨_, (hE | hE) | hE⟩
    · have hsz := congrArg Array.toList hEq; simp at hsz; exact ⟨hsz.2.1, hsz.2.2⟩
    · have hsz := congrArg Array.size hEq; simp at hsz
    · have hsz := congrArg Array.size hE; simp at hsz
    · have hsz := congrArg Array.size hE; simp at hsz
    · have hsz := congrArg Array.size hE; simp at hsz
  rw [show sh[1]! = c by rw [hArr]; rfl] at hi
  simp [ratChannelIdx, hhw1.1, hhw1.2, Nat.mod_eq_of_lt hi]

private theorem ratEvalConv_elim {act : ConvActivation} {x w : TensorVal Rat}
    {b? : Option (TensorVal Rat)} {outTy : TensorType} {c : TensorVal Rat}
    (h : ratEvalConv act x w b? outTy = some c) :
    outTy.hasPositiveDims = true ∧ outTy.shape.size = 4 ∧
    ∃ (hx : 0 < shapeProd x.shape) (cW d1 d2 d3 : Nat),
      w.shape = [cW, d1, d2, d3] ∧
      cW = outTy.shape[1]! ∧ outTy.shape[1]! > 0 ∧ d1 * (d2 * d3) > 0 ∧
      ratBiasOk b? outTy.shape[1]! = true ∧
      c = {
        shape := outTy.shape.toList
        data := fun i =>
          let oc := ratChannelIdx outTy.shape.toList i.val
          let lin : Rat := ratSum (d1 * (d2 * d3)) fun k =>
            let xi := x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hx⟩
            let wIdx := oc * (d1 * (d2 * d3)) + k.val
            let wi := if hw : wIdx < shapeProd w.shape then w.data ⟨wIdx, hw⟩ else 0
            xi * wi
          ratActFnF act (lin + ratBiasVal b? oc)
      } := by
  apply withGoal; intro Q hQ
  cases w with | mk wSh wData =>
  unfold ratEvalConv at h
  cases hOut : (outTy.hasPositiveDims && outTy.shape.size == 4) with
  | false => simp [hOut] at h
  | true =>
    simp only [hOut, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hOut
    by_cases hx : 0 < shapeProd x.shape
    · simp only [hx, ↓reduceDIte] at h
      rcases wSh with _ | ⟨cW, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩ <;> try cases h
      dsimp only at h
      obtain ⟨hc, h⟩ := ite_eq_some h; cases h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      exact hQ ⟨hOut.1, hOut.2, hx, cW, d1, d2, d3, rfl, hc.1.1.1, hc.1.1.2, hc.1.2, hc.2, rfl⟩
    · simp [hx] at h

private theorem ratMatmul4DSpec?_elim {trA trB : Bool} {aSh bSh oSh : List Nat} {h m k n : Nat}
    (hSp : ratMatmul4DSpec? trA trB aSh bSh oSh = some (h, m, k, n)) :
    aSh = (if trA then [1, h, k, m] else [1, h, m, k]) ∧
    bSh = (if trB then [1, h, n, k] else [1, h, k, n]) ∧
    oSh = [1, h, m, n] ∧ h > 0 ∧ m > 1 ∧ k > 1 ∧ n > 1 := by
  apply withGoal; intro Q hQ
  unfold ratMatmul4DSpec? at hSp
  rcases aSh with _ | ⟨nA, _ | ⟨cA, _ | ⟨hA, _ | ⟨wA, _ | _⟩⟩⟩⟩ <;> try cases hSp
  rcases bSh with _ | ⟨nB, _ | ⟨cB, _ | ⟨hB, _ | ⟨wB, _ | _⟩⟩⟩⟩ <;> try cases hSp
  rcases oSh with _ | ⟨nO, _ | ⟨cO, _ | ⟨hO, _ | ⟨wO, _ | _⟩⟩⟩⟩ <;> try cases hSp
  dsimp only at hSp
  obtain ⟨hc, hEq⟩ := ite_eq_some hSp; cases hEq
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hcP⟩, hm⟩, hk⟩, hn⟩, rfl⟩, hK⟩, rfl⟩, hH⟩, hW⟩ := hc
  cases trA <;> cases trB <;> (simp only [Bool.false_eq_true, ↓reduceIte] at hm hk hn hK hH hW; subst hK hH hW; exact hQ ⟨rfl, rfl, rfl, hcP, hm, hk, hn⟩)

private theorem ratEvalMatmul_shape (trA trB : Bool) (scaleBits : UInt16) (a b m : TensorVal Rat)
    (outTy : TensorType) (h : ratEvalMatmul trA trB scaleBits a b outTy = some m) :
    m.shape = outTy.shape.toList := by
  unfold ratEvalMatmul at h
  generalize f16ToRat? scaleBits = oSc at h; rcases oSc with _ | qSc; · cases h
  dsimp only at h
  generalize hSp : ratMatmul4DSpec? trA trB a.shape b.shape outTy.shape.toList = oSp at h
  rcases oSp with _ | ⟨hh, mm, kk, nn⟩; · cases h
  cases h; exact (ratMatmul4DSpec?_elim hSp).2.2.1.symm

private theorem ratEvalMatmul_scale_eq (trA trB : Bool) (oldBits newBits : UInt16)
    (qOld qNew : Rat) (a b m : TensorVal Rat) (outTy : TensorType)
    (hOld : f16ToRat? oldBits = some qOld) (hNew : f16ToRat? newBits = some qNew)
    (hMm : ratEvalMatmul trA trB oldBits a b outTy = some m)
    (f : Rat → Rat) (hf : ∀ d : Rat, f (qOld * d) = qNew * d) :
    ratEvalMatmul trA trB newBits a b outTy = some (ratMapTensorF f m) := by
  unfold ratEvalMatmul at hMm ⊢; rw [hOld] at hMm; rw [hNew]
  generalize hSp : ratMatmul4DSpec? trA trB a.shape b.shape outTy.shape.toList = oSp at hMm ⊢
  rcases oSp with _ | ⟨h, m0, k, n⟩; · cases hMm
  cases hMm; exact congrArg some (tensorVal_eq_of_data rfl fun i => (hf _).symm)

private theorem ratMatmulGrid_trA_0132 (trB : Bool) (qSc : Rat) (h m k n : Nat)
    (hh : 0 < h) (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) (origA aT b : TensorVal Rat)
    (hOrigSh : origA.shape = [1, h, k, m]) (hTr : evalTranspose #[0, 1, 3, 2] origA = some aT) :
    ratMatmulGrid false trB qSc h m k n aT b = ratMatmulGrid true trB qSc h m k n origA b := by
  obtain ⟨haTSh, haTData⟩ := evalTranspose_0132_data_poly hh hk hm hOrigSh hTr
  refine tensorVal_eq_of_data rfl fun outIdx => ?_
  dsimp only [ratMatmulGrid]; congr 1; apply ratSum_congr; intro ki
  have hmnPos : 0 < m * n := Nat.mul_pos hm hn
  have hOutLt : outIdx.val < h * (m * n) := by
    have hlt := outIdx.isLt; simp only [ratMatmulGrid, shapeProd, Nat.one_mul, Nat.mul_one] at hlt; exact hlt
  have hbiLt : outIdx.val / (m * n) < h := (Nat.div_lt_iff_lt_mul hmnPos).mpr hOutLt
  have hmiLt : outIdx.val % (m * n) / n < m := (Nat.div_lt_iff_lt_mul hn).mpr (Nat.mod_lt _ hmnPos)
  have h1 : flatIdx4D { c := h, h := m, w := k } (outIdx.val / (m * n)) (outIdx.val % (m * n) / n) ki.val < shapeProd aT.shape :=
    haTSh ▸ flatIdx4D_lt { c := h, h := m, w := k } ⟨_, hbiLt⟩ ⟨_, hmiLt⟩ ki
  have h2 : flatIdx4D { c := h, h := k, w := m } (outIdx.val / (m * n)) ki.val (outIdx.val % (m * n) / n) < shapeProd origA.shape :=
    hOrigSh ▸ flatIdx4D_lt { c := h, h := k, w := m } ⟨_, hbiLt⟩ ki ⟨_, hmiLt⟩
  have hEq := haTData ⟨_, hbiLt⟩ ⟨_, hmiLt⟩ ki
  dsimp only [flatIdx4D] at h1 h2 hEq
  simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, ↓reduceDIte, hEq]

private theorem ratMatmulGrid_trB_0132 (trA : Bool) (qSc : Rat) (h m k n : Nat)
    (hh : 0 < h) (hm : 0 < m) (hk : 0 < k) (hn : 0 < n) (a origB bT : TensorVal Rat)
    (hOrigSh : origB.shape = [1, h, n, k]) (hTr : evalTranspose #[0, 1, 3, 2] origB = some bT) :
    ratMatmulGrid trA false qSc h m k n a bT = ratMatmulGrid trA true qSc h m k n a origB := by
  obtain ⟨hbTSh, hbTData⟩ := evalTranspose_0132_data_poly hh hn hk hOrigSh hTr
  refine tensorVal_eq_of_data rfl fun outIdx => ?_
  dsimp only [ratMatmulGrid]; congr 1; apply ratSum_congr; intro ki
  have hmnPos : 0 < m * n := Nat.mul_pos hm hn
  have hOutLt : outIdx.val < h * (m * n) := by
    have hlt := outIdx.isLt; simp only [ratMatmulGrid, shapeProd, Nat.one_mul, Nat.mul_one] at hlt; exact hlt
  have hbiLt : outIdx.val / (m * n) < h := (Nat.div_lt_iff_lt_mul hmnPos).mpr hOutLt
  have hniLt : outIdx.val % (m * n) % n < n := Nat.mod_lt _ hn
  have h1 : flatIdx4D { c := h, h := k, w := n } (outIdx.val / (m * n)) ki.val (outIdx.val % (m * n) % n) < shapeProd bT.shape :=
    hbTSh ▸ flatIdx4D_lt { c := h, h := k, w := n } ⟨_, hbiLt⟩ ki ⟨_, hniLt⟩
  have h2 : flatIdx4D { c := h, h := n, w := k } (outIdx.val / (m * n)) (outIdx.val % (m * n) % n) ki.val < shapeProd origB.shape :=
    hOrigSh ▸ flatIdx4D_lt { c := h, h := n, w := k } ⟨_, hbiLt⟩ ⟨_, hniLt⟩ ki
  have hEq := hbTData ⟨_, hbiLt⟩ ki ⟨_, hniLt⟩
  dsimp only [flatIdx4D] at h1 h2 hEq
  simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, ↓reduceDIte, hEq]

private theorem evalTranspose_0132_orig_shape {α : Type} {orig tT : TensorVal α} {b0 h r c : Nat}
    (hTr : evalTranspose #[0, 1, 3, 2] orig = some tT) (hTSh : tT.shape = [b0, h, r, c]) :
    orig.shape = [b0, h, c, r] := by
  obtain ⟨hsh, hlen, _⟩ := evalTranspose_shape_eq hTr
  rcases hs : orig.shape with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩ <;> try (rw [hs] at hlen; simp at hlen)
  rw [hTSh] at hsh; simp [transposeShape, hs] at hsh; rcases hsh with ⟨rfl, rfl, rfl, rfl⟩; rfl

private theorem ratEvalConst_elim {p : ConstPayload} {outTy : TensorType} {v : TensorVal Rat}
    (h : ratEvalConst p outTy = some v) :
    outTy.hasPositiveDims = true ∧ ∃ fs qs,
      p.toFloat64? = some fs ∧ f64ArrayToRat? fs = some qs ∧
      qs.size = shapeProd outTy.shape.toList ∧
      v = { shape := outTy.shape.toList, data := fun i => qs.getD i.val 0 } := by
  unfold ratEvalConst at h
  cases hpos : outTy.hasPositiveDims with
  | false => simp [hpos] at h
  | true =>
    simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hf : p.toFloat64? with
    | none => simp [hf] at h
    | some fs =>
      rw [hf] at h; dsimp only at h
      cases hq : f64ArrayToRat? fs with
      | none => simp [hq] at h
      | some qs =>
        rw [hq] at h; dsimp only at h
        obtain ⟨hsz, h⟩ := ite_eq_some h; cases h
        exact ⟨rfl, fs, qs, rfl, hq, beq_iff_eq.mp hsz, rfl⟩

private theorem ratEvalConst_elim_known {p : ConstPayload} {fs : Array Float} {qs : Array Rat}
    {ty : TensorType} {v : TensorVal Rat}
    (hpf : p.toFloat64? = some fs) (hq : f64ArrayToRat? fs = some qs)
    (hc : ratEvalConst p ty = some v) :
    ty.hasPositiveDims = true ∧ qs.size = shapeProd ty.shape.toList ∧
    v = { shape := ty.shape.toList, data := fun i => qs.getD i.val 0 } := by
  obtain ⟨hpos, fs', qs', hpf', hq', hsz, hv⟩ := ratEvalConst_elim hc
  rcases Option.some.inj (hpf.symm.trans hpf') with rfl
  rcases Option.some.inj (hq.symm.trans hq') with rfl
  exact ⟨hpos, hsz, hv⟩

private theorem ratEvalConst_singleton (f : Float) (q : Rat) (ty : TensorType)
    (hq : f64ToRat? f = some q) (hpos : ty.hasPositiveDims = true) (hsp : shapeProd ty.shape.toList = 1) :
    ratEvalConst (.f32 #[f]) ty = some (ratConstTensorF ty.shape.toList q) := by
  unfold ratEvalConst
  simp only [hpos, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ConstPayload.toFloat64?,
    f64ArrayToRat?, f64ListToRat?, hq, hsp, Option.map_some, List.size_toArray,
    List.length_cons, List.length_nil, beq_self_eq_true, Option.some.injEq]
  refine tensorVal_eq_of_data rfl fun i => ?_
  have hi0 : i.val = 0 := by have := i.isLt; dsimp only at this; omega
  simp [ratConstTensorF, hi0]

private theorem ratEvalConv_act_fuse {convAct : ConvActivation} {x w c y : TensorVal Rat}
    {b? : Option (TensorVal Rat)} {convTy : TensorType}
    (hC : ratEvalConv .none x w b? convTy = some c) (hy : y = ratMapTensorF (ratActFnF convAct) c) :
    ratEvalConv convAct x w b? convTy = some y := by
  obtain ⟨hPos, h4, hx, cW, d1, d2, d3, hW, hcW, hCout, hPer, hBias, rfl⟩ := ratEvalConv_elim hC
  cases w with | mk wSh wData =>
  dsimp only at hW; subst hW; subst hy; unfold ratEvalConv
  simp only [hPos, h4, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    hx, ↓reduceDIte, hcW, hCout, hPer, decide_true, hBias]; rfl

private theorem ratEvalConv_unit (qx qw : Rat) (b? : Option Rat) :
    ratEvalConv .none (ratConstTensorF [1, 1, 1, 1] qx) (ratConstTensorF [1, 1, 1, 1] qw)
      (b?.map (ratConstTensorF [1])) { shape := #[1, 1, 1, 1], dtype := .fp16 } =
    some (ratConstTensorF [1, 1, 1, 1] (qx * qw + b?.getD 0)) := by
  unfold ratEvalConv ratBiasOk
  have h1 : (({ shape := #[1, 1, 1, 1], dtype := .fp16 } : TensorType).hasPositiveDims &&
      ((#[1, 1, 1, 1] : Array Nat).size == 4)) = true := by simp [TensorType.hasPositiveDims]
  have hx : 0 < 1 := by omega
  cases b? <;>
    (simp only [Option.map_none, Option.map_some, Option.getD_none, Option.getD_some,
       h1, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ratConstTensorF, shapeProd, Nat.mul_one,
       hx, ↓reduceDIte, show (#[1, 1, 1, 1] : Array Nat)[1]! = 1 from rfl, beq_self_eq_true,
       decide_true, Bool.and_self, Option.some.injEq]
     refine tensorVal_eq_of_data rfl fun i => ?_
     have hi0 : i.val = 0 := by have := i.isLt; simp [shapeProd] at this; omega
     simp [ratChannelIdx, ratSum, List.finRange, ratActFnF, ratBiasVal, shapeProd, hi0, Rat.zero_add])

private theorem ratTensor_data0_eq {a b : TensorVal Rat} (heq : a = b)
    (ha : 0 < shapeProd a.shape) (hb : 0 < shapeProd b.shape) :
    a.data ⟨0, ha⟩ = b.data ⟨0, hb⟩ := by subst heq; rfl

private theorem ratConstTensorF_ne {sh : List Nat} {q1 q2 : Rat}
    (hpos : 0 < shapeProd sh) (hne : q1 ≠ q2) :
    ratConstTensorF sh q1 ≠ ratConstTensorF sh q2 :=
  fun heq => hne (ratTensor_data0_eq heq hpos hpos)

private theorem ratCoreAll_convAddBiasLaw : ConvAddBiasFusionLaw ratCoreAllSemantics := by
  intro kh kw sh sw pads groups bPay bTy convOutTy x w bOrig c y hShapeOk _ hConst hConv hAdd
  rw [ratCoreAll_evalOp_eq] at hConst hConv
  have ⟨hCoutPos, hbProd, _⟩ := isChannelBiasShapeCore_elim hShapeOk
  obtain ⟨_, fs, qs, hF64Val, hQVal, hQSz, rfl⟩ := ratEvalConst_elim hConst
  have hQSzEq : qs.size = convOutTy.shape[1]! := hQSz.trans hbProd
  obtain ⟨hOutPos, hOut4, hxPos, cW, d1, d2, d3, hWSh, hcW, _, hPerPos, _, rfl⟩ := ratEvalConv_elim hConv
  have hbShEq : bTy.shape.toList.toArray = bTy.shape := Array.toArray_toList
  have hocLtCout : ∀ i : Fin (shapeProd convOutTy.shape.toList),
      ratChannelIdx convOutTy.shape.toList i.val < convOutTy.shape[1]! := fun i => by
    have h1Eq := array_toList_getElem!_one convOutTy.shape hOut4
    have hlt := ratChannelIdx_lt (by simpa using hOut4) (h1Eq ▸ hCoutPos) i.val
    rwa [h1Eq] at hlt
  have hYEq : y = {
      shape := convOutTy.shape.toList
      data := fun i =>
        let oc := ratChannelIdx convOutTy.shape.toList i.val
        let lin : Rat := ratSum (d1 * (d2 * d3)) fun k =>
          let xi := x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hxPos⟩
          let wIdx := oc * (d1 * (d2 * d3)) + k.val
          let wi := if hw : wIdx < shapeProd w.shape then w.data ⟨wIdx, hw⟩ else 0
          xi * wi
        lin + qs.getD oc 0
    } := by
    have hocLt : ∀ i : Fin (shapeProd convOutTy.shape.toList),
        ratChannelIdx convOutTy.shape.toList i.val < shapeProd bTy.shape.toList := fun i => hbProd ▸ hocLtCout i
    rcases hAdd with hAdd | hAdd <;> rw [ratCoreAll_evalOp_eq] at hAdd <;> dsimp only [ratCoreAllEvalOp1] at hAdd
    · simp only [beq_self_eq_true, hbShEq, hShapeOk, Bool.and_self, ↓reduceIte, Option.some.injEq] at hAdd; subst hAdd
      refine tensorVal_eq_of_data rfl fun i => by simp only [ratActFnF, id, ratBiasVal, Rat.add_zero, hocLt i, ↓reduceDIte]
    · by_cases hSame : bTy.shape.toList = convOutTy.shape.toList
      · have hSameArr : bTy.shape = convOutTy.shape := by
          rw [← Array.toArray_toList (xs := bTy.shape), ← Array.toArray_toList (xs := convOutTy.shape), hSame]
        have hSelfOk : isChannelBiasShapeCore convOutTy.shape convOutTy.shape = true := hSameArr ▸ hShapeOk
        simp only [hSame, beq_self_eq_true, Array.toArray_toList, hSelfOk, Bool.and_self, ↓reduceIte, Option.some.injEq] at hAdd
        subst hAdd
        refine tensorVal_eq_of_data hSame fun i => ?_
        have hiSame := ratChannelIdx_eq_of_selfBias hOut4 hSelfOk (Nat.lt_of_lt_of_eq i.isLt hbProd)
        have hltI : i.val < shapeProd convOutTy.shape.toList := Nat.lt_of_lt_of_eq i.isLt (congrArg shapeProd hSame)
        dsimp only; simp only [ratActFnF, id, ratBiasVal, Rat.add_zero, hiSame, hltI, ↓reduceDIte]
        exact Rat.add_comm _ _
      · simp only [beq_eq_false_iff_ne.mpr hSame, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          beq_self_eq_true, hbShEq, hShapeOk, Bool.and_self, Option.some.injEq] at hAdd
        subst hAdd
        refine tensorVal_eq_of_data rfl fun i => by
          simp only [ratActFnF, id, ratBiasVal, Rat.add_zero, hocLt i, ↓reduceDIte]; exact Rat.add_comm _ _
  subst hYEq
  have hConvWithBias : ∀ (bSh : List Nat) (hbP : shapeProd bSh = convOutTy.shape[1]!),
      ratEvalConv .none x w (some { shape := bSh, data := fun i => qs.getD i.val 0 }) convOutTy =
      some { shape := convOutTy.shape.toList, data := fun i =>
        let oc := ratChannelIdx convOutTy.shape.toList i.val
        let lin : Rat := ratSum (d1 * (d2 * d3)) fun k =>
          let xi := x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hxPos⟩
          let wIdx := oc * (d1 * (d2 * d3)) + k.val
          let wi := if hw : wIdx < shapeProd w.shape then w.data ⟨wIdx, hw⟩ else 0
          xi * wi
        lin + qs.getD oc 0 } := fun bSh hbP => by
    unfold ratEvalConv ratBiasOk
    simp only [hOutPos, hOut4, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hxPos, ↓reduceDIte, hWSh, hcW, hCoutPos, hPerPos, decide_true, hbP, Option.some.injEq]
    refine tensorVal_eq_of_data rfl fun i => by simp only [ratBiasVal, hbP, hocLtCout i, ↓reduceDIte, ratActFnF, id]
  split
  · exact ratCoreAll_evalOp_eq.mpr (hConvWithBias bTy.shape.toList hbProd)
  · have hPos1D : ({ shape := #[convOutTy.shape[1]!], dtype := bTy.dtype } : TensorType).hasPositiveDims = true := by
      simp [TensorType.hasPositiveDims, hCoutPos]
    have hProd1D : shapeProd [convOutTy.shape[1]!] = convOutTy.shape[1]! := by simp [shapeProd]
    refine ⟨{ shape := [convOutTy.shape[1]!], data := fun i => qs.getD i.val 0 }, rfl, ?_,
      ratCoreAll_evalOp_eq.mpr (hConvWithBias [convOutTy.shape[1]!] hProd1D)⟩
    rw [ratCoreAll_evalOp_eq]; dsimp only [ratCoreAllEvalOp1]; unfold ratEvalConst
    simp only [hPos1D, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hF64Val, hQVal, hProd1D, hQSzEq, beq_self_eq_true]

private theorem ratCoreAll_matmulTransposeLaw : MatmulTransposeFusionLaw ratCoreAllSemantics := by
  have h4D_perm : ∀ {aTy bTy : TensorType} {perm : Array Nat} {trA trB : Bool} {cA hA wA cB hB wB : Nat},
      aTy.shape.toList = [1, cA, hA, wA] → bTy.shape.toList = [1, cB, hB, wB] → hA > 1 →
      isValidMatmulTrPerm aTy.shape bTy.shape perm trA trB = true → perm = #[0, 1, 3, 2] := by
    intro aTy bTy perm trA trB cA hA wA cB hB wB ha hb hGt hV
    have h4a : aTy.shape.size = 4 := by simpa using congrArg List.length ha
    have h4b : bTy.shape.size = 4 := by simpa using congrArg List.length hb
    have hA2 : aTy.shape[2]! = hA := by rw [← Array.toArray_toList (xs := aTy.shape), ha]; rfl
    unfold isValidMatmulTrPerm at hV
    simp only [h4a, h4b, show (4 == 3 && 4 == 3) = false from rfl, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, Bool.true_and, hA2, hGt, decide_true, Bool.true_or, beq_iff_eq] at hV
    exact hV
  constructor
  · -- LHS fold (`trA = false -> true`)
    intro trB scaleBits perm aTy bTy outTy origA aT b y haTSh hbSh hValid hTr hMm
    rw [ratCoreAll_evalOp_eq] at hTr hMm ⊢
    dsimp only [ratCoreAllEvalOp1, ratEvalMatmul] at hTr hMm ⊢
    generalize hSc : f16ToRat? scaleBits = oSc at hMm ⊢; rcases oSc with _ | qSc; · cases hMm
    dsimp only at hMm ⊢
    generalize hSp : ratMatmul4DSpec? false trB aT.shape b.shape outTy.shape.toList = oSp at hMm
    rcases oSp with _ | ⟨h, m, k, n⟩; · cases hMm
    cases hMm
    obtain ⟨hsA, hsB, hsO, hhP, hmGt1, hkGt1, hnGt1⟩ := ratMatmul4DSpec?_elim hSp
    simp only [Bool.false_eq_true, ↓reduceIte] at hsA
    have hPerm : perm = #[0, 1, 3, 2] := by
      cases trB
      · exact h4D_perm (haTSh.symm.trans hsA) (hbSh.symm.trans hsB) hmGt1 hValid
      · exact h4D_perm (haTSh.symm.trans hsA) (hbSh.symm.trans hsB) hmGt1 hValid
    subst hPerm
    have hOrigSh : origA.shape = [1, h, k, m] := evalTranspose_0132_orig_shape hTr hsA
    have hSp' : ratMatmul4DSpec? true trB origA.shape b.shape outTy.shape.toList = some (h, m, k, n) := by
      rw [hOrigSh, hsB, hsO]; cases trB <;>
        simp [ratMatmul4DSpec?, hhP, hmGt1, hkGt1, hnGt1]
    rw [hSp']; exact congrArg some (ratMatmulGrid_trA_0132 trB qSc h m k n hhP (by omega) (by omega) (by omega) origA aT b hOrigSh hTr).symm
  · -- RHS fold (`trB = false -> true`)
    intro trA scaleBits perm aTy bTy outTy a origB bT y haSh hbTSh hValid hTr hMm
    rw [ratCoreAll_evalOp_eq] at hTr hMm ⊢
    dsimp only [ratCoreAllEvalOp1, ratEvalMatmul] at hTr hMm ⊢
    generalize hSc : f16ToRat? scaleBits = oSc at hMm ⊢; rcases oSc with _ | qSc; · cases hMm
    dsimp only at hMm ⊢
    generalize hSp : ratMatmul4DSpec? trA false a.shape bT.shape outTy.shape.toList = oSp at hMm
    rcases oSp with _ | ⟨h, m, k, n⟩; · cases hMm
    cases hMm
    obtain ⟨hsA, hsB, hsO, hhP, hmGt1, hkGt1, hnGt1⟩ := ratMatmul4DSpec?_elim hSp
    simp only [Bool.false_eq_true, ↓reduceIte] at hsB
    have hPerm : perm = #[0, 1, 3, 2] := by
      cases trA
      · exact h4D_perm (haSh.symm.trans hsA) (hbTSh.symm.trans hsB) hmGt1 hValid
      · exact h4D_perm (haSh.symm.trans hsA) (hbTSh.symm.trans hsB) hkGt1 hValid
    subst hPerm
    have hOrigSh : origB.shape = [1, h, n, k] := evalTranspose_0132_orig_shape hTr hsB
    have hSp' : ratMatmul4DSpec? trA true a.shape origB.shape outTy.shape.toList = some (h, m, k, n) := by
      rw [hsA, hOrigSh, hsO]; cases trA <;>
        simp [ratMatmul4DSpec?, hhP, hmGt1, hkGt1, hnGt1]
    rw [hSp']; exact congrArg some (ratMatmulGrid_trB_0132 trA qSc h m k n hhP (by omega) (by omega) (by omega) a origB bT hOrigSh hTr).symm

private theorem ratCoreAll_matmulScaleLaw : MatmulScaleFusionLaw ratCoreAllSemantics := by
  have hConst1 : ∀ {cPay : ConstPayload} {vs : Array Float} {cTy : TensorType} {c : TensorVal Rat} {qSc : Rat},
      cPay.toFloat64? = some vs → vs.size = 1 → f64ToRat? vs[0]! = some qSc →
      ratEvalConst cPay cTy = some c →
      ∃ qs : Array Rat, shapeProd cTy.shape.toList = 1 ∧ qs.getD 0 0 = qSc ∧
        c = { shape := cTy.shape.toList, data := fun i => qs.getD i.val 0 } := by
    intro cPay vs cTy c qSc hF64 hVs1 hSc hConst
    obtain ⟨_, fs', qs, hF64', hQ, hQSz, hcEq⟩ := ratEvalConst_elim hConst
    rcases Option.some.inj (hF64.symm.trans hF64') with rfl
    have hQSz1 : qs.size = 1 := (f64ArrayToRat?_size hQ).trans hVs1
    have h0 := f64ArrayToRat?_getD hQ (by omega : 0 < vs.size)
    have hvs0 : vs[0]'(by omega) = vs[0]! := by
      simp [Array.getElem!_eq_getD, Array.getElem?_eq_getElem (by omega : 0 < vs.size)]
    rw [hvs0, hSc] at h0
    exact ⟨qs, hQSz.symm.trans hQSz1, (Option.some.inj h0).symm, hcEq⟩
  have hMulAlg : ∀ (qOld qSc qNew d : Rat), qNew = qOld * qSc → (qOld * d) * qSc = qNew * d := fun qOld qSc qNew d hEq => by
    rw [hEq, Rat.mul_comm (qOld * d) qSc, ← Rat.mul_assoc, Rat.mul_comm qSc qOld]
  have hDivAlg : ∀ (qOld qSc qNew d : Rat), qNew = qOld / qSc → (qOld * d) / qSc = qNew * d := fun qOld qSc qNew d hEq => by
    rw [hEq, Rat.div_def, Rat.div_def, Rat.mul_comm (qOld * d) qSc⁻¹, ← Rat.mul_assoc, Rat.mul_comm qSc⁻¹ qOld]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro trA trB oldBits scBits newBits qOld qSc qNew a b m y outTy hOld hSc hNew hEq hMm hUn
    rw [ratCoreAll_evalOp_eq] at hMm hUn ⊢; dsimp only [ratCoreAllEvalOp1] at hMm hUn ⊢
    obtain ⟨_, hUn⟩ := ite_eq_some hUn; rw [hSc] at hUn; cases hUn
    exact ratEvalMatmul_scale_eq trA trB oldBits newBits qOld qNew a b m outTy hOld hNew hMm (· * qSc) (hMulAlg _ _ _ · hEq)
  · intro trA trB oldBits scBits newBits qOld qSc qNew a b m y outTy hOld hSc hNew hScNe hEq hMm hUn
    rw [ratCoreAll_evalOp_eq] at hMm hUn ⊢; dsimp only [ratCoreAllEvalOp1] at hMm hUn ⊢
    obtain ⟨_, hUn⟩ := ite_eq_some hUn; rw [hSc] at hUn
    simp only [beq_eq_false_iff_ne.mpr hScNe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hUn; subst hUn
    exact ratEvalMatmul_scale_eq trA trB oldBits newBits qOld qNew a b m outTy hOld hNew hMm (· / qSc) (hDivAlg _ _ _ · hEq)
  · intro trA trB oldBits newBits qOld qSc qNew cPay vs cTy outTy a b m c y
      _ hF64 hVs1 hOld hSc hNew hScNe hEq hConst hMm hDiv
    rw [ratCoreAll_evalOp_eq] at hConst hMm hDiv ⊢; dsimp only [ratCoreAllEvalOp1] at hConst hMm hDiv ⊢
    obtain ⟨qs, _, hq0, rfl⟩ := hConst1 hF64 hVs1 hSc hConst
    obtain ⟨_, hDiv⟩ := ite_eq_some hDiv
    split at hDiv
    · simp only [hq0, beq_eq_false_iff_ne.mpr hScNe, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hDiv; subst hDiv
      exact ratEvalMatmul_scale_eq trA trB oldBits newBits qOld qNew a b m outTy hOld hNew hMm (· / qSc) (hDivAlg _ _ _ · hEq)
    · cases hDiv
  · intro trA trB oldBits newBits qOld qSc qNew cPay vs cTy outTy a b m c y
      _ hF64 hVs1 hOld hSc hNew hEq hConst hMm hMul
    rw [ratCoreAll_evalOp_eq] at hConst hMm ⊢; dsimp only [ratCoreAllEvalOp1] at hConst hMm ⊢
    obtain ⟨qs, hCProd1, hq0, rfl⟩ := hConst1 hF64 hVs1 hSc hConst
    have hYEq : y = ratMapTensorF (· * qSc) m := by
      rcases hMul with hMul | hMul <;> rw [ratCoreAll_evalOp_eq] at hMul <;> dsimp only [ratCoreAllEvalOp1] at hMul
      · by_cases hEqSh : m.shape = cTy.shape.toList
        · simp only [hEqSh, ↓reduceDIte] at hMul; obtain ⟨_, hMul⟩ := ite_eq_some hMul; cases hMul
          refine tensorVal_eq_of_data rfl fun ⟨iv, ilt⟩ => ?_
          have hi0 : iv = 0 := by have := Nat.lt_of_lt_of_eq ilt (by rw [hEqSh, hCProd1]); omega
          simp [ratMapTensorF, hi0, hq0]
        · simp only [hEqSh, ↓reduceDIte] at hMul
          by_cases h1 : (m.shape == outTy.shape.toList && shapeProd cTy.shape.toList == 1) = true
          · simp only [h1, ↓reduceIte, show 0 < shapeProd cTy.shape.toList by omega, ↓reduceDIte, Option.some.injEq] at hMul
            subst hMul; exact tensorVal_eq_of_data rfl fun ⟨_, _⟩ => by simp [ratMapTensorF, hq0]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hMul
            obtain ⟨hcond, _⟩ := ite_eq_some hMul; simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            exact absurd ((ratEvalMatmul_shape trA trB oldBits a b m outTy hMm).trans hcond.1.symm) hEqSh
      · by_cases hEqSh : cTy.shape.toList = m.shape
        · simp only [hEqSh, ↓reduceDIte] at hMul; obtain ⟨_, hMul⟩ := ite_eq_some hMul; cases hMul
          refine tensorVal_eq_of_data hEqSh fun i => ?_
          have hi0 : i.val = 0 := by have := Nat.lt_of_lt_of_eq i.isLt hCProd1; omega
          simp only [ratMapTensorF, hi0, hq0]; exact Rat.mul_comm qSc _
        · simp only [hEqSh, ↓reduceDIte] at hMul
          by_cases h1 : (cTy.shape.toList == outTy.shape.toList && shapeProd m.shape == 1) = true
          · simp only [Bool.and_eq_true, beq_iff_eq] at h1
            exact absurd (h1.1.trans (ratEvalMatmul_shape trA trB oldBits a b m outTy hMm).symm) hEqSh
          · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hMul
            obtain ⟨_, hMul⟩ := ite_eq_some hMul
            simp only [show 0 < shapeProd cTy.shape.toList by omega, ↓reduceDIte, Option.some.injEq] at hMul
            subst hMul; exact tensorVal_eq_of_data rfl fun _ => by simp only [ratMapTensorF, hq0]; exact Rat.mul_comm qSc _
    subst hYEq
    exact ratEvalMatmul_scale_eq trA trB oldBits newBits qOld qNew a b m outTy hOld hNew hMm (· * qSc) (hMulAlg _ _ _ · hEq)

private theorem ratEvalConv_nonDegen {Op : Type} (sem : OpSemantics Op Rat)
    (mkConv : Nat → Nat → Nat → Nat → Array Nat → Nat → Bool → ConvActivation → Op)
    (hEval : ∀ kh kw sh sw pads groups x w b ty,
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x, w, b] [ty] =
        (ratEvalConv .none x w (some b) ty).map (fun r => [r])) :
    ∃ (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat)
      (x1 x2 w1 w2 b1 b2 yx1 yx2 yw1 yw2 yb1 yb2 : TensorVal Rat) (ty : TensorType),
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x1, w1, b1] [ty] = some [yx1] ∧
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x2, w1, b1] [ty] = some [yx2] ∧ yx1 ≠ yx2 ∧
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x1, w1, b1] [ty] = some [yw1] ∧
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x1, w2, b1] [ty] = some [yw2] ∧ yw1 ≠ yw2 ∧
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x1, w1, b1] [ty] = some [yb1] ∧
      sem.evalOp (mkConv kh kw sh sw pads groups true .none) [x1, w1, b2] [ty] = some [yb2] ∧ yb1 ≠ yb2 := by
  let ty1 : TensorType := { shape := #[1, 1, 1, 1], dtype := .fp16 }
  refine ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1,
    ratConstTensorF [1, 1, 1, 1] 1, ratConstTensorF [1, 1, 1, 1] 2,
    ratConstTensorF [1, 1, 1, 1] 1, ratConstTensorF [1, 1, 1, 1] 3,
    ratConstTensorF [1] 0, ratConstTensorF [1] 5,
    ratConstTensorF [1, 1, 1, 1] (1 * 1 + 0), ratConstTensorF [1, 1, 1, 1] (2 * 1 + 0),
    ratConstTensorF [1, 1, 1, 1] (1 * 1 + 0), ratConstTensorF [1, 1, 1, 1] (1 * 3 + 0),
    ratConstTensorF [1, 1, 1, 1] (1 * 1 + 0), ratConstTensorF [1, 1, 1, 1] (1 * 1 + 5), ty1,
    ?_, ?_, ratConstTensorF_ne (by decide) (by simp [Rat.add_zero]),
    ?_, ?_, ratConstTensorF_ne (by decide) (by simp [Rat.add_zero]),
    ?_, ?_, ratConstTensorF_ne (by decide) (by simp [Rat.add_def, Rat.normalize])⟩ <;>
    (rw [hEval, ratOptMap_singleton_eq]; exact ratEvalConv_unit _ _ (some _))

private theorem ratEvalConv_act_step {convAct : ConvActivation} {x w c y : TensorVal Rat}
    {b? : Option (TensorVal Rat)} {convTy : TensorType}
    (hC : ratEvalConv .none x w b? convTy = some c)
    (hAct : (if c.shape == convTy.shape.toList then some (ratMapTensorF (ratActFnF convAct) c) else none) = some y) :
    ratEvalConv convAct x w b? convTy = some y := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := ratEvalConv_elim hC
  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hAct
  exact ratEvalConv_act_fuse hC hAct.symm

theorem coreFusionAllLawsInhabited : CoreFusionAllLawsInhabited := by
  let ty1 : TensorType := { shape := #[1, 1, 1, 1], dtype := .fp16 }
  let ty1f32 : TensorType := { shape := #[1], dtype := .f32 }
  let ty4 : TensorType := { shape := #[1, 1, 2, 2], dtype := .fp16 }
  let x1 := ratConstTensorF [1, 1, 1, 1] 1
  let w1 := ratConstTensorF [1, 1, 1, 1] 1
  refine ⟨ratCoreAllSemantics, ?_, ?_, ratCoreAll_convAddBiasLaw, ratCoreAll_matmulTransposeLaw,
    ratCoreAll_matmulScaleLaw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. SiluFusionLaw
    intro x s y sigTy outTy _ hsig hmul
    rw [ratCoreAll_evalOp_eq] at hsig ⊢; dsimp only [ratCoreAllEvalOp1] at hsig ⊢
    obtain ⟨_, hsig⟩ := ite_eq_some hsig; cases hsig
    have hsh : (ratMapTensorF (ratNeActFnF (.lut .sigmoid)) x).shape = x.shape := rfl
    rcases hmul with hmul | hmul <;>
      (rw [ratCoreAll_evalOp_eq] at hmul; dsimp only [ratCoreAllEvalOp1] at hmul; simp only [hsh, ↓reduceDIte] at hmul
       obtain ⟨hEqTy, hmul⟩ := ite_eq_some hmul; cases hmul
       simp only [hEqTy, ↓reduceIte, Option.some.injEq])
    · rfl
    · refine tensorVal_eq_of_data rfl fun i => Rat.mul_comm (x.data i) (ratSigF (x.data i))
  · -- 2. ConvActFusionLaw
    intro kh kw sh sw pads groups hasBias neAct convAct convIns c y convTy outTy hAct hTyEq hConv hLut
    subst hTyEq; rw [ratCoreAll_evalOp_eq] at hConv hLut ⊢
    have hfn : ratNeActFnF neAct = ratActFnF convAct := by
      cases neAct <;> simp [neActToConvAct] at hAct <;> subst hAct <;> rfl
    have hL' : (if c.shape == convTy.shape.toList then some (ratMapTensorF (ratActFnF convAct) c) else none) = some y := by
      simpa [ratCoreAllEvalOp1, hfn] using hLut
    cases hasBias with
    | false => rcases convIns with _ | ⟨x, _ | ⟨w, _ | _⟩⟩ <;> first | exact ratEvalConv_act_step hConv hL' | cases hConv
    | true => rcases convIns with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩ <;> first | exact ratEvalConv_act_step hConv hL' | cases hConv
  · -- Witness 1: SiluFusionLaw fires
    let s := ratMapTensorF (ratNeActFnF (.lut .sigmoid)) x1
    exact ⟨x1, s, { shape := [1, 1, 1, 1], data := fun i => x1.data i * s.data i }, ty1, rfl, rfl⟩
  · -- Witness 2: ConvActFusionLaw fires
    let c := ratConstTensorF [1, 1, 1, 1] 1
    refine ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, false, [x1, w1], c, ratMapTensorF (ratNeActFnF .relu) c, ty1, ?_, rfl⟩
    rw [ratCoreAll_evalOp_eq]
    simpa [ratCoreAllEvalOp1, x1, w1, c, ty1, Rat.mul_one, Rat.add_zero] using ratEvalConv_unit 1 1 none
  · -- Witness 3: ConvAddBiasFusionLaw fires
    let bPay : ConstPayload := .f32 #[1.0]
    let c := ratConstTensorF [1, 1, 1, 1] 1
    let bOrig := ratConstTensorF [1, 1, 1, 1] 1
    refine ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, bPay, ty1, ty1, x1, w1, bOrig, c, ratConstTensorF [1, 1, 1, 1] 2,
      by decide, rfl,
      ratCoreAll_evalOp_eq.mpr (ratEvalConst_singleton 1.0 1 ty1 rfl (by simp [ty1, TensorType.hasPositiveDims]) (by decide)),
      ratCoreAll_evalOp_eq.mpr (by simpa [ratCoreAllEvalOp1, x1, w1, c, ty1, Rat.mul_one, Rat.add_zero] using ratEvalConv_unit 1 1 none), ?_⟩
    rw [ratCoreAll_evalOp_eq]; dsimp only [ratCoreAllEvalOp1]
    simp only [c, bOrig, ty1, ratConstTensorF, beq_self_eq_true, show isChannelBiasShapeCore #[1, 1, 1, 1] #[1, 1, 1, 1] = true by decide,
      Bool.and_self, ↓reduceIte, Option.some.injEq]
    refine tensorVal_eq_of_data rfl fun i => ?_
    have hi0 : i.val = 0 := by have := i.isLt; simp [shapeProd] at this; omega
    simp [ratBiasVal, ratChannelIdx, hi0, shapeProd, Rat.add_def, Rat.normalize]
  · -- Witness 4: MatmulTransposeFusionLaw fires
    let a4 := ratConstTensorF [1, 1, 2, 2] 1
    obtain ⟨a4T, hTrA4⟩ := evalTranspose_0132_exists_4D (by omega) (by omega) (by omega) a4 rfl
    have hShT : a4T.shape = [1, 1, 2, 2] := (evalTranspose_0132_data_poly (by omega) (by omega) (by omega) rfl hTrA4).1
    refine ⟨0x3c00, #[0, 1, 3, 2], ty4, ty4, ty4, a4, a4T, a4, ratMatmulGrid false false 1 1 2 2 2 a4T a4,
      hShT, rfl, by decide, by rw [ratCoreAll_evalOp_eq]; exact hTrA4, ?_⟩
    rw [ratCoreAll_evalOp_eq]; dsimp only [ratCoreAllEvalOp1, ratEvalMatmul]
    rw [show f16ToRat? 0x3c00 = some 1 from rfl, hShT]; rfl
  · -- Witness 5: MatmulScaleFusionLaw fires
    let a4 := ratConstTensorF [1, 1, 2, 2] 1
    let m := ratMatmulGrid false false 1 1 2 2 2 a4 a4
    have hSc1 : f16ToRat? 0x3c00 = some 1 := rfl
    have hScHalf : f16ToRat? 0x3800 = some (mkRat 1 2) := rfl
    refine ⟨0x3c00, 0x3800, 0x3800, 1, mkRat 1 2, mkRat 1 2, a4, a4, m, ratMapTensorF (· * mkRat 1 2) m, ty4,
      hSc1, hScHalf, hScHalf, (Rat.one_mul _).symm,
      by rw [ratCoreAll_evalOp_eq]; dsimp only [ratCoreAllEvalOp1, ratEvalMatmul]; rw [hSc1]; rfl,
      by rw [ratCoreAll_evalOp_eq]; dsimp only [ratCoreAllEvalOp1]; rw [hScHalf]; rfl⟩
  · -- (a) `const` depends on payload
    exact ⟨ratConstTensorF [1] 1, ratConstTensorF [1] 2, ty1f32,
      ratCoreAll_evalOp_eq.mpr (ratEvalConst_singleton 1.0 1 ty1f32 rfl (by simp [ty1f32, TensorType.hasPositiveDims]) (by decide)),
      ratCoreAll_evalOp_eq.mpr (ratEvalConst_singleton 2.0 2 ty1f32 rfl (by simp [ty1f32, TensorType.hasPositiveDims]) (by decide)),
      ratConstTensorF_ne (by decide) (by decide)⟩
  · -- (b) `scalarMul 0x4000` (x2) and `scalarDiv 0x4000` (/2) change a non-zero tensor
    let y1 := ratMapTensorF (· * (2 : Rat)) x1
    let y2 := ratMapTensorF (· / (2 : Rat)) x1
    have h2 : f16ToRat? 0x4000 = some 2 := rfl
    refine ⟨x1, y1, y2, ty1,
      by rw [ratCoreAll_evalOp_eq]; dsimp only [ratCoreAllEvalOp1]; rw [h2]; rfl,
      by rw [ratCoreAll_evalOp_eq]; dsimp only [ratCoreAllEvalOp1]; rw [h2]; rfl,
      fun heq => by have h0 := ratTensor_data0_eq heq (by decide) (by decide); simp [y1, x1, ratMapTensorF, ratConstTensorF] at h0,
      fun heq => by
        have h0 := ratTensor_data0_eq heq (by decide) (by decide)
        simp only [y2, x1, ratMapTensorF, ratConstTensorF] at h0
        have hmul := congrArg (· * (2 : Rat)) h0
        rw [Rat.div_def, Rat.one_mul, Rat.mul_comm (2 : Rat)⁻¹, Rat.mul_inv_cancel _ (by decide), Rat.one_mul] at hmul
        cases congrArg Rat.num hmul⟩
  · -- (c) `transpose #[0, 1, 3, 2]` permutes a non-symmetric `[1, 1, 2, 2]` tensor
    let xNS : TensorVal Rat := { shape := [1, 1, 2, 2], data := fun i => (i.val : Rat) }
    obtain ⟨yNS, hTrNS⟩ := evalTranspose_0132_exists_4D (by omega) (by omega) (by omega) xNS rfl
    obtain ⟨hyNSSh, hyNSData⟩ := evalTranspose_0132_data_poly (by omega) (by omega) (by omega) rfl hTrNS
    refine ⟨xNS, yNS, rfl, by rw [ratCoreAll_evalOp_eq]; exact hTrNS, fun heq => ?_⟩
    have h1 := congrArg (fun t : TensorVal Rat => if h : 1 < shapeProd t.shape then t.data ⟨1, h⟩ else 0) heq
    have hltY : 1 < shapeProd yNS.shape := by rw [hyNSSh]; decide
    simp only [hltY, show 1 < shapeProd xNS.shape by decide, ↓reduceDIte] at h1
    have hLHS : yNS.data ⟨1, hltY⟩ = (2 : Rat) := by simpa [xNS, flatIdx4D] using hyNSData ⟨0, by omega⟩ ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [hLHS] at h1; cases congrArg Rat.num h1
  · -- (d) `matmul` depends on `trA`, `trB`, and `scaleBits`
    let matA : TensorVal Rat := { shape := [1, 1, 2, 2], data := fun i => match i.val with | 0 => 1 | 1 => 2 | 2 => 3 | _ => 4 }
    let matB : TensorVal Rat := { shape := [1, 1, 2, 2], data := fun i => match i.val with | 0 => 1 | 1 => 0 | 2 => 2 | _ => 1 }
    let yFF := ratMatmulGrid false false 1 1 2 2 2 matA matB
    let yTF := ratMatmulGrid true false 1 1 2 2 2 matA matB
    let yFT := ratMatmulGrid false true 1 1 2 2 2 matA matB
    let ySc := ratMatmulGrid false false 2 1 2 2 2 matA matB
    have h1 : f16ToRat? 0x3c00 = some 1 := rfl
    have h2 : f16ToRat? 0x4000 = some 2 := rfl
    have hSum2 : ∀ f : Fin 2 → Rat, ratSum 2 f = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := fun f => by
      unfold ratSum; rw [show List.finRange 2 = [⟨0, by decide⟩, ⟨1, by decide⟩] from rfl]
      simp only [List.foldl_cons, List.foldl_nil, Rat.zero_add]
    have hFF0 : yFF.data ⟨0, by decide⟩ = 5 := by simp only [yFF, ratMatmulGrid, hSum2, matA, matB, shapeProd]; simp [Rat.add_def, Rat.mul_def, Rat.normalize]
    have hTF0 : yTF.data ⟨0, by decide⟩ = 7 := by simp only [yTF, ratMatmulGrid, hSum2, matA, matB, shapeProd]; simp [Rat.add_def, Rat.mul_def, Rat.normalize]
    have hFT0 : yFT.data ⟨0, by decide⟩ = 1 := by simp only [yFT, ratMatmulGrid, hSum2, matA, matB, shapeProd]; simp [Rat.add_def, Rat.mul_def, Rat.normalize]
    have hSc0 : ySc.data ⟨0, by decide⟩ = 10 := by simp only [ySc, ratMatmulGrid, hSum2, matA, matB, shapeProd]; simp [Rat.add_def, Rat.mul_def, Rat.normalize]
    refine ⟨matA, matB, yFF, yTF, yFT, ySc, ty4,
      by rw [ratCoreAll_evalOp_eq]; dsimp only [ratCoreAllEvalOp1, ratEvalMatmul]; rw [h1]; rfl,
      by rw [ratCoreAll_evalOp_eq]; dsimp only [ratCoreAllEvalOp1, ratEvalMatmul]; rw [h1]; rfl,
      by rw [ratCoreAll_evalOp_eq]; dsimp only [ratCoreAllEvalOp1, ratEvalMatmul]; rw [h1]; rfl,
      by rw [ratCoreAll_evalOp_eq]; dsimp only [ratCoreAllEvalOp1, ratEvalMatmul]; rw [h2]; rfl,
      fun h => absurd (hFF0.symm.trans ((ratTensor_data0_eq h (by decide) (by decide)).trans hTF0)) (by decide),
      fun h => absurd (hFF0.symm.trans ((ratTensor_data0_eq h (by decide) (by decide)).trans hFT0)) (by decide),
      fun h => absurd (hTF0.symm.trans ((ratTensor_data0_eq h (by decide) (by decide)).trans hFT0)) (by decide),
      fun h => absurd (hFF0.symm.trans ((ratTensor_data0_eq h (by decide) (by decide)).trans hSc0)) (by decide)⟩
  · -- (e) `conv` depends on `x`, `w`, AND `b`
    exact ratEvalConv_nonDegen ratCoreAllSemantics CoreOp.conv fun _ _ _ _ _ _ _ _ _ _ => rfl

private def ratBnValidVar (cout : Nat) (qEps : Rat) (var : TensorVal Rat) : Bool :=
  (List.range cout).all fun oc =>
    let qVar := if hv : oc < shapeProd var.shape then var.data ⟨oc, hv⟩ else 0
    match ratSqrt? (qVar + qEps) with
    | some r => decide (0 < r)
    | none => false

private def ratEvalBatchNorm (eps : Float) (c sc bnB mean var : TensorVal Rat) (outTy : TensorType) :
    Option (TensorVal Rat) :=
  if !(c.shape == outTy.shape.toList && c.shape.length == 4) then none
  else
    let cout := c.shape[1]!
    if !(cout > 0 && shapeProd sc.shape == cout && shapeProd bnB.shape == cout &&
         shapeProd mean.shape == cout && shapeProd var.shape == cout) then none
    else match f64ToRat? eps with
      | none => none
      | some qEps =>
        if !ratBnValidVar cout qEps var then none
        else
          some {
            shape := c.shape
            data := fun i =>
              let oc := ratChannelIdx c.shape i.val
              let qSc := if hs : oc < shapeProd sc.shape then sc.data ⟨oc, hs⟩ else 0
              let qB := if hb : oc < shapeProd bnB.shape then bnB.data ⟨oc, hb⟩ else 0
              let qM := if hm : oc < shapeProd mean.shape then mean.data ⟨oc, hm⟩ else 0
              let qV := if hv : oc < shapeProd var.shape then var.data ⟨oc, hv⟩ else 0
              let qInv := match ratSqrt? (qV + qEps) with | some r => 1 / r | none => 0
              (c.data i - qM) * (qSc * qInv) + qB
          }

private def ratHighEvalOp1 (op : HighOp) (ins : List (TensorVal Rat)) (outTy : TensorType) :
    Option (TensorVal Rat) :=
  match op with
  | .core (.const p) => match ins with | [] => ratEvalConst p outTy | _ => none
  | .core (.conv _ _ _ _ _ _ false act) => match ins with | [x, w] => ratEvalConv act x w none outTy | _ => none
  | .core (.conv _ _ _ _ _ _ true act) => match ins with | [x, w, b] => ratEvalConv act x w (some b) outTy | _ => none
  | .gelu .exact => match ins with
    | [c] => if c.shape == outTy.shape.toList then some (ratMapTensorF (ratActFnF (.lut .gelu)) c) else none
    | _ => none
  | .batchNorm eps => match ins with | [c, sc, bnB, mean, var] => ratEvalBatchNorm eps c sc bnB mean var outTy | _ => none
  | _ => none

private def ratHighEvalOp (op : HighOp) (ins : List (TensorVal Rat)) :
    List TensorType → Option (List (TensorVal Rat))
  | [outTy] => (ratHighEvalOp1 op ins outTy).map (fun r => [r])
  | _ => none

private theorem ratHighSemantics_evalOp_len (op : HighOp) (ins : List (TensorVal Rat))
    (outTys : List TensorType) (outs : List (TensorVal Rat))
    (h : ratHighEvalOp op ins outTys = some outs) : outs.length = outTys.length := by
  rcases outTys with _ | ⟨outTy, _ | _⟩ <;> try cases h
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

private def ratHighSemantics : OpSemantics HighOp Rat where
  evalOp := ratHighEvalOp
  evalOp_len := ratHighSemantics_evalOp_len

private theorem ratHigh_evalOp_eq {op : HighOp} {ins : List (TensorVal Rat)} {ty : TensorType} {v : TensorVal Rat} :
    ratHighSemantics.evalOp op ins [ty] = some [v] ↔ ratHighEvalOp1 op ins ty = some v :=
  ratOptMap_singleton_eq

private theorem rat_sub_mul_f (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]

private theorem rat_bn_algebra (lin qBOrig qMean qFac qBnB : Rat) :
    (lin + qBOrig - qMean) * qFac + qBnB =
    lin * qFac + (qBOrig * qFac + (qBnB - qMean * qFac)) := by
  rw [rat_sub_mul_f, Rat.add_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_assoc]
  congr 1; congr 1; exact Rat.add_comm _ _

private theorem ratEvalBatchNorm_unit :
    ratEvalBatchNorm 0.0 (ratConstTensorF [1, 1, 1, 1] 1) (ratConstTensorF [1] 2)
      (ratConstTensorF [1] 3) (ratConstTensorF [1] 1) (ratConstTensorF [1] 4)
      { shape := #[1, 1, 1, 1], dtype := .fp16 } =
    some (ratConstTensorF [1, 1, 1, 1] 3) := by
  let vVal := ratConstTensorF [1] 4
  change ratEvalBatchNorm 0.0 (ratConstTensorF [1, 1, 1, 1] 1) (ratConstTensorF [1] 2)
    (ratConstTensorF [1] 3) (ratConstTensorF [1] 1) vVal { shape := #[1, 1, 1, 1], dtype := .fp16 } = _
  unfold ratEvalBatchNorm
  have h0 : f64ToRat? (0.0 : Float) = some 0 := rfl
  have hSq4 : ratSqrt? (4 : Rat) = some 2 := by
    rw [show (4 : Rat) = 2 * 2 by simp [Rat.mul_def, Rat.normalize]]; exact ratSqrt?_sq_of_pos 2 (by decide)
  have hval : ratBnValidVar 1 0 vVal = true := by
    simp [ratBnValidVar, vVal, ratConstTensorF, shapeProd, Rat.add_zero, hSq4, Rat.lt_iff]
  have hvSh : vVal.shape = [1] := rfl
  simp only [h0, hvSh, hval, ratConstTensorF, shapeProd, Nat.mul_one, beq_self_eq_true, Bool.and_self,
    Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil,
    List.getElem!_cons_succ, List.getElem!_cons_zero, show decide ((1 : Nat) > 0) = true from rfl,
    Option.some.injEq]
  refine tensorVal_eq_of_data rfl fun i => ?_
  have hi0 : i.val = 0 := by have := i.isLt; simp [shapeProd] at this; omega
  simp [vVal, ratConstTensorF, ratChannelIdx, hi0, Rat.sub_self, Rat.zero_mul, Rat.zero_add]

private theorem rat_inv_sq_sqrt {inv v : Rat} (hPos : 0 < inv) (hSq : inv * inv * v = 1) :
    ratSqrt? v = some inv⁻¹ ∧ 1 / inv⁻¹ = inv := by
  have hNe : inv ≠ 0 := Rat.ne_of_gt hPos
  have hrSq : inv⁻¹ * inv⁻¹ = v := by
    have h2 : inv⁻¹ * inv⁻¹ * (inv * inv) = 1 := by
      calc inv⁻¹ * inv⁻¹ * (inv * inv)
          = (inv⁻¹ * inv) * (inv⁻¹ * inv) := by
            rw [Rat.mul_assoc, ← Rat.mul_assoc inv⁻¹ inv, Rat.mul_comm inv⁻¹ inv,
              Rat.mul_assoc inv, ← Rat.mul_assoc, Rat.mul_comm inv⁻¹ inv]
        _ = 1 * 1 := by rw [Rat.mul_comm inv⁻¹, Rat.mul_inv_cancel _ hNe]
        _ = 1 := Rat.mul_one 1
    calc inv⁻¹ * inv⁻¹ = (inv⁻¹ * inv⁻¹) * 1 := (Rat.mul_one _).symm
      _ = (inv⁻¹ * inv⁻¹) * ((inv * inv) * v) := by rw [hSq]
      _ = (inv⁻¹ * inv⁻¹ * (inv * inv)) * v := (Rat.mul_assoc _ _ _).symm
      _ = v := by rw [h2, Rat.one_mul]
  exact ⟨hrSq ▸ ratSqrt?_sq_of_pos inv⁻¹ (Rat.inv_pos.mpr hPos), by rw [Rat.div_def, Rat.one_mul]; exact Rat.inv_inv _⟩

private theorem ratEvalBatchNorm_elim {eps : Float} {c sc bnB mean var y : TensorVal Rat} {outTy : TensorType}
    {qEps : Rat} (hEps : f64ToRat? eps = some qEps)
    (h : ratEvalBatchNorm eps c sc bnB mean var outTy = some y) :
    y = {
      shape := c.shape
      data := fun i =>
        let oc := ratChannelIdx c.shape i.val
        let qSc := if hs : oc < shapeProd sc.shape then sc.data ⟨oc, hs⟩ else 0
        let qB := if hb : oc < shapeProd bnB.shape then bnB.data ⟨oc, hb⟩ else 0
        let qM := if hm : oc < shapeProd mean.shape then mean.data ⟨oc, hm⟩ else 0
        let qV := if hv : oc < shapeProd var.shape then var.data ⟨oc, hv⟩ else 0
        let qInv := match ratSqrt? (qV + qEps) with | some r => 1 / r | none => 0
        (c.data i - qM) * (qSc * qInv) + qB
    } := by
  unfold ratEvalBatchNorm at h
  obtain ⟨_, h⟩ := ite_false_eq_some h
  obtain ⟨_, h⟩ := ite_false_eq_some h
  rw [hEps] at h; dsimp only at h
  obtain ⟨_, h⟩ := ite_false_eq_some h
  exact (Option.some.inj h).symm

private theorem ratHigh_convBatchNormLaw : ConvBatchNormFusionLaw ratHighSemantics := by
  intro kh kw sh sw pads groups hasBias eps
    wPay scalePay bnBPay meanPay varPay wTy scaleTy bnBTy meanTy varTy outTy
    wF64Orig convBiasOrig scaleF64 bVecF64 meanF64 varF64 wF64New bF64New
    qEps wOrig bOrig scale bnB mean var invStd factor bnShift wNew bNew
    x wVal scaleVal bnBVal meanVal varVal c y convIns
    hWShape4 cout perOut hEps hWF64 hWOrigR hBOrigR hWConst hIns
    hScF64 hBF64 hMF64 hVF64 hScR hBR hMR hVR hWNewR hBNewR hAff
    hScConst hBConst hMConst hVConst hConv hBn
  rw [ratHigh_evalOp_eq] at hWConst hScConst hBConst hMConst hVConst hConv hBn
  obtain ⟨hCoutPos, hPerPos, hWOrigSz, hBOrigSz, hScSz, hBnBSz, hMeanSz, hVarSz,
    hInvSz, hFacSz, hShSz, hWNewSz, hBNewSz, hChanEqs⟩ := hAff
  obtain ⟨hWPos, hWProd, rfl⟩ := ratEvalConst_elim_known hWF64 hWOrigR hWConst
  obtain ⟨_, hScProd, rfl⟩ := ratEvalConst_elim_known hScF64 hScR hScConst
  obtain ⟨_, hBProd, rfl⟩ := ratEvalConst_elim_known hBF64 hBR hBConst
  obtain ⟨_, hMProd, rfl⟩ := ratEvalConst_elim_known hMF64 hMR hMConst
  obtain ⟨_, hVProd, rfl⟩ := ratEvalConst_elim_known hVF64 hVR hVConst
  have hWLen4 : wTy.shape.toList.length = 4 := by simpa using hWShape4
  rcases hsW : wTy.shape.toList with _ | ⟨cW, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | _⟩⟩⟩⟩ <;> simp [hsW] at hWLen4
  have hcWEq : cW = cout := by dsimp only [cout]; rw [← Array.toArray_toList (xs := wTy.shape), hsW]; rfl
  subst hcWEq
  have hPerEq : d1 * (d2 * d3) = perOut := by
    have hsp : shapeProd wTy.shape.toList = cout * (d1 * (d2 * d3)) := by rw [hsW]; simp [shapeProd, Nat.mul_one]
    exact (Nat.mul_left_cancel hCoutPos (hWOrigSz.symm.trans (hWProd.trans hsp))).symm
  have hConvUnf : ∃ (b? : Option (TensorVal Rat)),
      ratEvalConv .none x { shape := wTy.shape.toList, data := fun i => wOrig.getD i.val 0 } b? outTy = some c ∧
      (∀ oc, oc < cout → ratBiasVal b? oc = bOrig.getD oc 0) := by
    rcases hIns with ⟨rfl, hZeroB⟩ | ⟨bPay, bTy, bVal, hBF, _, hBConst', rfl⟩
    · cases hasBias with
      | true => cases hConv
      | false => exact ⟨none, hConv, fun oc hoc => (hZeroB oc hoc).symm⟩
    · cases hasBias with
      | false => cases hConv
      | true =>
        rw [ratHigh_evalOp_eq] at hBConst'
        obtain ⟨_, hBiProd, rfl⟩ := ratEvalConst_elim_known hBF hBOrigR hBConst'
        exact ⟨some { shape := bTy.shape.toList, data := fun i => bOrig.getD i.val 0 }, hConv,
          fun oc hoc => by simp only [ratBiasVal, show oc < shapeProd bTy.shape.toList by omega, ↓reduceDIte]⟩
  obtain ⟨b?, hConv', hBiasEq⟩ := hConvUnf
  obtain ⟨hOutPos, hOut4, hxPos, cW', d1', d2', d3', hWSh', hcW', _, hPerPos', _, rfl⟩ := ratEvalConv_elim hConv'
  have hWListEq : [cout, d1, d2, d3] = [cW', d1', d2', d3'] := hsW.symm.trans hWSh'
  simp only [List.cons.injEq, and_true] at hWListEq; obtain ⟨rfl, rfl, rfl, rfl⟩ := hWListEq
  have hCoutOut : outTy.shape[1]! = cout := hcW'.symm
  have hCShLen : outTy.shape.toList.length = 4 := by simpa using hOut4
  have hC1Eq : outTy.shape.toList[1]! = cout := (array_toList_getElem!_one outTy.shape hOut4).trans hCoutOut
  have hYEq := ratEvalBatchNorm_elim hEps hBn
  subst hYEq
  let wNewVal : TensorVal Rat := { shape := wTy.shape.toList, data := fun i => wNew.getD i.val 0 }
  let bNewVal : TensorVal Rat := { shape := [cout], data := fun i => bNew.getD i.val 0 }
  refine ⟨wNewVal, bNewVal, hsW, rfl, ?_, ?_, ?_⟩
  · rw [ratHigh_evalOp_eq]; dsimp only [ratHighEvalOp1]; unfold ratEvalConst
    simp only [show ({ shape := wTy.shape, dtype := .f32 } : TensorType).hasPositiveDims = true from hWPos,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, ConstPayload.toFloat64?, hWNewR,
      show wNew.size = shapeProd wTy.shape.toList by omega, beq_self_eq_true]; rfl
  · rw [ratHigh_evalOp_eq]; dsimp only [ratHighEvalOp1]; unfold ratEvalConst
    simp only [show ({ shape := #[cout], dtype := .f32 } : TensorType).hasPositiveDims = true by simp [TensorType.hasPositiveDims, hCoutPos],
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, ConstPayload.toFloat64?, hBNewR,
      show bNew.size = shapeProd [cout] by simp [shapeProd, hBNewSz], beq_self_eq_true]; rfl
  · rw [ratHigh_evalOp_eq]; dsimp only [ratHighEvalOp1]; unfold ratEvalConv ratBiasOk
    simp only [hOutPos, hOut4, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hxPos, ↓reduceDIte, wNewVal, bNewVal, hsW, hCoutOut, hCoutPos, hPerPos', decide_true,
      show shapeProd [cout] = cout by simp [shapeProd], Option.some.injEq]
    refine tensorVal_eq_of_data rfl fun i => ?_
    let oc := ratChannelIdx outTy.shape.toList i.val
    have hocLt : oc < cout := by have := ratChannelIdx_lt hCShLen (hC1Eq ▸ hCoutPos) i.val; rwa [hC1Eq] at this
    obtain ⟨hInvPos, hInvSq, hFacEq, hShEq, hBNewEq, hWNewEq⟩ := hChanEqs oc hocLt
    obtain ⟨hSqrt, hOneDivR⟩ := rat_inv_sq_sqrt hInvPos hInvSq
    have hocEq : ratChannelIdx outTy.shape.toList i.val = oc := rfl
    simp only [ratActFnF, id, hocEq,
      show oc < shapeProd scaleTy.shape.toList from Nat.lt_of_lt_of_eq hocLt (hScSz.symm.trans hScProd),
      show oc < shapeProd bnBTy.shape.toList from Nat.lt_of_lt_of_eq hocLt (hBnBSz.symm.trans hBProd),
      show oc < shapeProd meanTy.shape.toList from Nat.lt_of_lt_of_eq hocLt (hMeanSz.symm.trans hMProd),
      show oc < shapeProd varTy.shape.toList from Nat.lt_of_lt_of_eq hocLt (hVarSz.symm.trans hVProd),
      ↓reduceDIte, hSqrt, hOneDivR]
    rw [show ratBiasVal (some { shape := [cout], data := fun i => bNew.getD i.val 0 }) oc = bNew.getD oc 0 by
      simp [ratBiasVal, shapeProd, hocLt], hBiasEq oc hocLt, ← hFacEq, hBNewEq, hShEq]
    have hSumEq :
        (ratSum (d1 * (d2 * d3)) fun k =>
          x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hxPos⟩ *
          if hw : oc * (d1 * (d2 * d3)) + k.val < shapeProd [cout, d1, d2, d3] then
            wNew.getD (oc * (d1 * (d2 * d3)) + k.val) 0 else 0) =
        (ratSum (d1 * (d2 * d3)) fun k =>
          x.data ⟨(i.val + k.val) % shapeProd x.shape, Nat.mod_lt _ hxPos⟩ *
          if hw : oc * (d1 * (d2 * d3)) + k.val < shapeProd [cout, d1, d2, d3] then
            wOrig.getD (oc * (d1 * (d2 * d3)) + k.val) 0 else 0) * factor.getD oc 0 := by
      rw [← ratSum_mul_right]; apply ratSum_congr; intro k
      have hltW : oc * (d1 * (d2 * d3)) + k.val < shapeProd [cout, d1, d2, d3] := by
        simp only [shapeProd, Nat.mul_one]; exact flat2D_lt hocLt k.isLt
      simp only [hltW, ↓reduceDIte]
      have hwk := hWNewEq k.val (hPerEq ▸ k.isLt); rw [← hPerEq] at hwk; rw [hwk, ← Rat.mul_assoc]
    rw [hSumEq]; exact (rat_bn_algebra _ _ _ _ _).symm

private theorem bnAffineRat_unit (bOrig bNew : Rat) (hB : bNew = bOrig * 1 + 2) :
    ExactBnAffineRat 1 1 0 #[1] #[bOrig] #[2] #[3] #[1] #[4] #[mkRat 1 2] #[1] #[2] #[1] #[bNew] := by
  refine ⟨by decide, by decide, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun oc hoc => ?_⟩
  have hoc0 : oc = 0 := by omega
  subst hoc0
  have hHalf : (mkRat 1 2) = { num := 1, den := 2, den_nz := by decide, reduced := by decide } := rfl
  refine ⟨by decide, by simp [hHalf, Rat.add_zero, Rat.mul_def, Rat.normalize],
    by simp [hHalf, Rat.mul_def, Rat.normalize], by simp [Rat.mul_one, Rat.sub_def, Rat.normalize],
    by simpa using hB, fun k hk => ?_⟩
  have hk0 : k = 0 := by omega
  subst hk0; simp [Rat.mul_one]

theorem highFusionLawsInhabited : HighFusionLawsInhabited := by
  let ty1 : TensorType := { shape := #[1, 1, 1, 1], dtype := .fp16 }
  let ty1f32 : TensorType := { shape := #[1], dtype := .f32 }
  let x1 := ratConstTensorF [1, 1, 1, 1] 1
  let w1 := ratConstTensorF [1, 1, 1, 1] 1
  have hPos1 : ty1f32.hasPositiveDims = true := by simp [ty1f32, TensorType.hasPositiveDims]
  refine ⟨ratHighSemantics, ?_, ratHigh_convBatchNormLaw, ?_, ?_, ?_, ?_, ?_⟩
  · -- ConvGeluFusionLaw
    intro kh kw sh sw pads groups hasBias convIns c y convTy outTy hTyEq hConv hGelu
    subst hTyEq; rw [ratHigh_evalOp_eq] at hConv hGelu ⊢
    cases hasBias with
    | false => rcases convIns with _ | ⟨x, _ | ⟨w, _ | _⟩⟩ <;> first | exact ratEvalConv_act_step hConv hGelu | cases hConv
    | true => rcases convIns with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩ <;> first | exact ratEvalConv_act_step hConv hGelu | cases hConv
  · -- Witness 1: ConvGelu fires
    let c := ratConstTensorF [1, 1, 1, 1] 1
    exact ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, false, [x1, w1], c, ratMapTensorF (ratActFnF (.lut .gelu)) c, ty1,
      ratHigh_evalOp_eq.mpr (by simpa [ratHighEvalOp1, x1, w1, c, ty1, Rat.mul_one, Rat.add_zero] using ratEvalConv_unit 1 1 none), rfl⟩
  · -- Witness 2: ConvBatchNorm fires
    let wTy4 : TensorType := { shape := #[1, 1, 1, 1], dtype := .f32 }
    refine ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1,
      .f32 #[1.0], .f32 #[2.0], .f32 #[3.0], .f32 #[1.0], .f32 #[4.0],
      wTy4, ty1f32, ty1f32, ty1f32, ty1f32, ty1,
      #[1.0], #[0.0], #[2.0], #[3.0], #[1.0], #[4.0], #[1.0], #[2.0],
      0, #[1], #[0], #[2], #[3], #[1], #[4], #[mkRat 1 2], #[1], #[2], #[1], #[2],
      x1, w1, ratConstTensorF [1] 2, ratConstTensorF [1] 3, ratConstTensorF [1] 1, ratConstTensorF [1] 4,
      ratConstTensorF [1, 1, 1, 1] 1, ratConstTensorF [1, 1, 1, 1] 3,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, fun oc hoc => by have : oc = 0 := by have : wTy4.shape[0]! = 1 := rfl; omega
                                 subst this; rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, by simpa [wTy4] using bnAffineRat_unit 0 2 (by simp [Rat.zero_add]),
      ratHigh_evalOp_eq.mpr (ratEvalConst_singleton 1.0 1 wTy4 rfl (by simp [wTy4, TensorType.hasPositiveDims]) (by decide)),
      ratHigh_evalOp_eq.mpr (ratEvalConst_singleton 2.0 2 ty1f32 rfl hPos1 (by decide)),
      ratHigh_evalOp_eq.mpr (ratEvalConst_singleton 3.0 3 ty1f32 rfl hPos1 (by decide)),
      ratHigh_evalOp_eq.mpr (ratEvalConst_singleton 1.0 1 ty1f32 rfl hPos1 (by decide)),
      ratHigh_evalOp_eq.mpr (ratEvalConst_singleton 4.0 4 ty1f32 rfl hPos1 (by decide)),
      ratHigh_evalOp_eq.mpr (by simpa [ratHighEvalOp1, x1, w1, ty1, Rat.mul_one, Rat.add_zero] using ratEvalConv_unit 1 1 none),
      ratHigh_evalOp_eq.mpr ratEvalBatchNorm_unit⟩
  · -- (a) `const` depends on payload
    exact ⟨ratConstTensorF [1] 1, ratConstTensorF [1] 2, ty1f32,
      ratHigh_evalOp_eq.mpr (ratEvalConst_singleton 1.0 1 ty1f32 rfl hPos1 (by decide)),
      ratHigh_evalOp_eq.mpr (ratEvalConst_singleton 2.0 2 ty1f32 rfl hPos1 (by decide)),
      ratConstTensorF_ne (by decide) (by decide)⟩
  · -- (b) `conv` depends on `x`, `w`, AND `b`
    exact ratEvalConv_nonDegen ratHighSemantics (fun kh kw sh sw pads groups hb act => .core (.conv kh kw sh sw pads groups hb act))
      fun _ _ _ _ _ _ _ _ _ _ => rfl
  · -- (c) `batchNorm` is genuinely non-identity
    exact ⟨x1, ratConstTensorF [1] 2, ratConstTensorF [1] 3, ratConstTensorF [1] 1, ratConstTensorF [1] 4,
      ratConstTensorF [1, 1, 1, 1] 3, rfl,
      ratHigh_evalOp_eq.mpr (ratEvalConst_singleton 2.0 2 ty1f32 rfl hPos1 (by decide)),
      ratHigh_evalOp_eq.mpr (ratEvalConst_singleton 3.0 3 ty1f32 rfl hPos1 (by decide)),
      ratHigh_evalOp_eq.mpr (ratEvalConst_singleton 1.0 1 ty1f32 rfl hPos1 (by decide)),
      ratHigh_evalOp_eq.mpr (ratEvalConst_singleton 4.0 4 ty1f32 rfl hPos1 (by decide)),
      ratHigh_evalOp_eq.mpr ratEvalBatchNorm_unit, ratConstTensorF_ne (by decide) (by decide)⟩

-- ============================================================================
-- 3. `fuseConvAddBiasCore` WF Preservation & Soundness
-- ============================================================================

private inductive ConvAddBiasSideData (g : SSAGraph CoreOp) (idx : Nat)
    (addOutTy : TensorType) (convOutId biasId : ValueId) (g' : SSAGraph CoreOp) : Prop where
  | mk (j1 j2 : Nat) (hj1Lt : j1 < idx) (hj2Lt : j2 < idx)
      (hj1Sz : j1 < g.nodes.size) (hj2Sz : j2 < g.nodes.size)
      (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat)
      (xId wId : ValueId) (bPay : ConstPayload) (bTy : TensorType)
      (hJ1Op : (g.nodes[j1]'hj1Sz).op = .conv kh kw sh sw pads groups false .none)
      (hJ1In : (g.nodes[j1]'hj1Sz).inputs.toList = [xId, wId])
      (hJ1Out : (g.nodes[j1]'hj1Sz).outputs.toList = [(convOutId, addOutTy)])
      (hJ2Op : (g.nodes[j2]'hj2Sz).op = .const bPay)
      (hJ2In : (g.nodes[j2]'hj2Sz).inputs.toList = [])
      (hJ2Out : (g.nodes[j2]'hj2Sz).outputs.toList = [(biasId, bTy)])
      (hShOk : isChannelBiasShapeCore bTy.shape addOutTy.shape = true)
      (hF64 : bPay.toFloat64?.isSome = true)
      (hgEq : g' = (if bTy.shape == #[addOutTy.shape[1]!] then
          rewriteNodeInPlace g idx (.conv kh kw sh sw pads groups true .none)
            #[xId, wId, biasId] (some (g.nodes[j1]'hj1Sz).name)
        else
          insertBeforeAndRewriteNode g idx
            [{ name := s!"{(g.nodes[j1]'hj1Sz).name}_bias_1d", op := .const bPay, inputs := #[],
               outputs := #[(g.nextValueId, { shape := #[addOutTy.shape[1]!], dtype := bTy.dtype })] }]
            (.conv kh kw sh sw pads groups true .none)
            #[xId, wId, g.nextValueId] (some (g.nodes[j1]'hj1Sz).name))) :
      ConvAddBiasSideData g idx addOutTy convOutId biasId g'

private theorem convAddBiasCheckSide_elim {g : SSAGraph CoreOp} {idx : Nat}
    {convOutId biasId : ValueId} {addOutTy : TensorType} {g' : SSAGraph CoreOp}
    (h : convAddBiasCheckSide g idx addOutTy convOutId biasId = some g') :
    ConvAddBiasSideData g idx addOutTy convOutId biasId g' := by
  unfold convAddBiasCheckSide at h
  obtain ⟨_, h⟩ := ite_eq_some h
  generalize hfp1 : findSoleProducerBefore g.nodes.toList idx convOutId = o1 at h
  generalize hfp2 : findSoleProducerBefore g.nodes.toList idx biasId = o2 at h
  rcases o1 with _ | convNd; · cases h
  rcases o2 with _ | biasNd; · cases h
  dsimp only at h
  obtain ⟨j1, hj1Lt, hj1Len, midTy1, hgetJ1, hJ1Out0⟩ := findSoleProducerBefore_some hfp1
  obtain ⟨j2, hj2Lt, hj2Len, midTy2, hgetJ2, hJ2Out0⟩ := findSoleProducerBefore_some hfp2
  have hj1Sz : j1 < g.nodes.size := by simpa using hj1Len
  have hj2Sz : j2 < g.nodes.size := by simpa using hj2Len
  have hgetJ1' : g.nodes[j1]'hj1Sz = convNd := hgetJ1
  have hgetJ2' : g.nodes[j2]'hj2Sz = biasNd := hgetJ2
  generalize hJ1Op : convNd.op = j1op at h
  generalize hJ1In : convNd.inputs.toList = j1in at h
  generalize hJ1Out : convNd.outputs.toList = j1out at h
  generalize hJ2Op : biasNd.op = j2op at h
  generalize hJ2In : biasNd.inputs.toList = j2in at h
  generalize hJ2Out : biasNd.outputs.toList = j2out at h
  cases j1op with
  | conv kh kw sh sw pads groups hasBias act =>
    cases hasBias with
    | true => cases h
    | false =>
      cases act with
      | none =>
        rcases j1in with _ | ⟨xId, _ | ⟨wId, _ | _⟩⟩ <;> try cases h
        rcases j1out with _ | ⟨⟨_, midTy1'⟩, _ | _⟩ <;> try cases h
        cases j2op with
        | const bPay =>
          rcases j2in with _ | _ <;> try cases h
          rcases j2out with _ | ⟨⟨_, midTy2'⟩, _ | _⟩ <;> try cases h
          dsimp only at h
          obtain ⟨hcond, hBody⟩ := ite_eq_some h
          simp only [Bool.and_eq_true] at hcond
          have h1 : midTy1' = midTy1 := by rw [hJ1Out0] at hJ1Out; cases hJ1Out; rfl
          have h2 : midTy2' = midTy2 := by rw [hJ2Out0] at hJ2Out; cases hJ2Out; rfl
          subst midTy1'; subst midTy2'
          have hTyEq : midTy1 = addOutTy := tensorType_eq_of_beq_f hcond.1.1
          subst addOutTy
          cases hShape : (midTy2.shape == #[midTy1.shape[1]!]) <;> (
            simp only [hShape, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hBody; subst hBody
            exact .mk j1 j2 hj1Lt hj2Lt hj1Sz hj2Sz kh kw sh sw pads groups xId wId bPay midTy2
              (hgetJ1'.symm ▸ hJ1Op) (hgetJ1'.symm ▸ hJ1In) (hgetJ1'.symm ▸ hJ1Out0)
              (hgetJ2'.symm ▸ hJ2Op) (hgetJ2'.symm ▸ hJ2In) (hgetJ2'.symm ▸ hJ2Out0)
              hcond.1.2 hcond.2 (by simp [hShape, hgetJ1']))
        | _ => cases h
      | _ => cases h
  | _ => cases h

private theorem convAddBiasCheckSide_wf {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {convOutId biasId : ValueId} {addOutTy : TensorType} {g' : SSAGraph CoreOp}
    (h : convAddBiasCheckSide g idx addOutTy convOutId biasId = some g') :
    WellFormed g' := by
  obtain ⟨j1, j2, hj1Lt, hj2Lt, hj1Sz, hj2Sz, kh, kw, sh, sw, pads, groups, xId, wId, bPay, bTy,
    _, hJ1In, _, _, _, hJ2Out, hShOk, _, rfl⟩ := convAddBiasCheckSide_elim h
  have hxDef : xId ∈ g.allDefinedIdsBefore idx := defBeforeUse_of_lt hwf hj1Lt hj1Sz (by rw [hJ1In]; simp)
  have hwDef : wId ∈ g.allDefinedIdsBefore idx := defBeforeUse_of_lt hwf hj1Lt hj1Sz (by rw [hJ1In]; simp)
  split
  · have hbDef : biasId ∈ g.allDefinedIdsBefore idx :=
      List.mem_append_right _ (List.mem_flatMap.mpr ⟨g.nodes[j2]'hj2Sz, by
        have : (g.nodes.toList.take idx)[j2]'(by simp; omega) = g.nodes[j2]'hj2Sz := by simp [List.getElem_take]
        rw [← this]; exact List.getElem_mem _, by unfold IRNode.outputIds; rw [hJ2Out]; exact List.mem_cons_self ..⟩)
    apply rewriteNodeInPlace_preservesWF hwf hidx (.conv kh kw sh sw pads groups true .none) #[xId, wId, biasId]
      (some (g.nodes[j1]'hj1Sz).name)
    intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  · unfold insertBeforeAndRewriteNode; rw [Array.getElem?_eq_getElem hidx]
    exact insertBeforeAndRewrite_preservesWF hwf hidx _ _ rfl
      (by intro p hp; simp at hp; subst hp; rfl)
      (by simp [IRNode.outputIds])
      (by intro v hv; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, IRNode.outputIds,
            List.map_cons, List.map_nil, List.mem_singleton] at hv; subst hv
          exact not_mem_allDefinedIds_of_ge_nextValueId g (Nat.le_refl _))
      (by intro p hp o ho d hd
          simp only [List.mem_singleton] at hp; subst hp
          simp only [List.mem_singleton] at ho; subst ho
          simp only [List.mem_singleton] at hd; subst hd
          exact (isChannelBiasShapeCore_elim hShOk).1)
      (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl
          · exact List.mem_append_left _ hxDef
          · exact List.mem_append_left _ hwDef
          · exact List.mem_append_right _ (by simp [IRNode.outputIds]))

private theorem convAddBiasCheckSide_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : ConvAddBiasFusionLaw sem)
    {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {convOutId biasId addOutId : ValueId} {addOutTy : TensorType} {g' : SSAGraph CoreOp}
    (hOp : g.nodes[idx].op = .elemBinary .add)
    (hIn : g.nodes[idx].inputs.toList = [convOutId, biasId] ∨ g.nodes[idx].inputs.toList = [biasId, convOutId])
    (hOut : g.nodes[idx].outputs.toList = [(addOutId, addOutTy)])
    (h : convAddBiasCheckSide g idx addOutTy convOutId biasId = some g') :
    SemRefines sem g g' := by
  obtain ⟨j1, j2, hj1Lt, hj2Lt, hj1Sz, hj2Sz, kh, kw, sh, sw, pads, groups, xId, wId, bPay, bTy,
    hJ1Op, hJ1In, hJ1Out, hJ2Op, hJ2In, hJ2Out, hShOk, hF64, rfl⟩ := convAddBiasCheckSide_elim h
  have hStepData : ∀ {env envIdx envAfter : Env α},
      evalNodes sem env (g.nodes.toList.take idx) = some envIdx →
      evalNode sem envIdx g.nodes[idx] = some envAfter →
      ∃ tx tw tb y,
        envIdx xId = some tx ∧ envIdx wId = some tw ∧ envIdx biasId = some tb ∧
        shapesMatch [(addOutId, addOutTy)] [y] = true ∧
        envAfter = bindOutputs envIdx [(addOutId, addOutTy)] [y] ∧
        (if bTy.shape == #[addOutTy.shape[1]!] then
          sem.evalOp (.conv kh kw sh sw pads groups true .none) [tx, tw, tb] [addOutTy] = some [y]
        else
          ∃ b1D : TensorVal α,
            b1D.shape = [addOutTy.shape[1]!] ∧
            sem.evalOp (.const bPay) [] [{ shape := #[addOutTy.shape[1]!], dtype := bTy.dtype }] = some [b1D] ∧
            sem.evalOp (.conv kh kw sh sw pads groups true .none) [tx, tw, b1D] [addOutTy] = some [y]) := by
    intro env envIdx envAfter hevPre hevI
    obtain ⟨cIns, tc, hlu1, hEnvC, hop1⟩ := evalNodes_take_node_at_j sem hwf hj1Lt hidx hJ1Out hevPre
    obtain ⟨tb, hEnvB, hop2⟩ := evalNodes_take_const_at_j sem hwf hj2Lt hidx hJ2In hJ2Out hevPre
    rw [hJ1In] at hlu1; rw [hJ1Op] at hop1; rw [hJ2Op] at hop2
    obtain ⟨tx, tw, hEnvX, hEnvW, rfl⟩ := lookupAll_two_elim hlu1
    obtain ⟨addIns, y, hluI, hopI, hsmI, hAfterEq⟩ := evalNode_singleOut_elim hOut hevI
    rw [hOp] at hopI
    have haddOp : sem.evalOp (.elemBinary .add) [tc, tb] [addOutTy] = some [y] ∨
        sem.evalOp (.elemBinary .add) [tb, tc] [addOutTy] = some [y] := by
      rcases hIn with hIn1 | hIn2
      · rw [hIn1] at hluI; simp only [lookupAll, hEnvC, hEnvB, Option.some.injEq] at hluI; subst hluI; exact Or.inl hopI
      · rw [hIn2] at hluI; simp only [lookupAll, hEnvC, hEnvB, Option.some.injEq] at hluI; subst hluI; exact Or.inr hopI
    exact ⟨tx, tw, tb, y, hEnvX, hEnvW, hEnvB, hsmI, hAfterEq,
      hlaw kh kw sh sw pads groups bPay bTy addOutTy tx tw tb tc y hShOk hF64 hop2 hop1 haddOp⟩
  split
  · rename_i hShape1D
    apply rewriteNodeInPlace_preservesSem sem hidx
      (.conv kh kw sh sw pads groups true .none) #[xId, wId, biasId] (some (g.nodes[j1]'hj1Sz).name)
    intro env envIdx envAfter _ hevPre hevI
    obtain ⟨tx, tw, tb, y, hEnvX, hEnvW, hEnvB, hsmI, hAfterEq, hlawApp⟩ := hStepData hevPre hevI
    simp only [hShape1D, ↓reduceIte] at hlawApp
    rw [hAfterEq]
    exact evalNode_singleOut_intro (by simpa using hOut)
      (by simp [lookupAll, hEnvX, hEnvW, hEnvB]) hlawApp hsmI
  · rename_i hShapeNot1D
    unfold insertBeforeAndRewriteNode; rw [Array.getElem?_eq_getElem hidx]
    apply insertBeforeAndRewrite_preservesSem sem hwf hidx
    intro env envIdx envAfter _ hevPre hevI
    obtain ⟨tx, tw, tb, y, hEnvX, hEnvW, _, hsmI, hAfterEq, hlawApp⟩ := hStepData hevPre hevI
    simp only [hShapeNot1D, Bool.false_eq_true, ↓reduceIte] at hlawApp
    obtain ⟨b1D, hb1DSh, hb1DConst, hFusedConv⟩ := hlawApp
    have hxNe : (xId == g.nextValueId) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt
      (nextValueId_gt_allDefinedIds g (allDefinedIdsBefore_sub_all (hwf.defBeforeUse j1 hj1Sz xId (by rw [hJ1In]; simp)))))
    have hwNe : (wId == g.nextValueId) = false := beq_eq_false_iff_ne.mpr (Nat.ne_of_lt
      (nextValueId_gt_allDefinedIds g (allDefinedIdsBefore_sub_all (hwf.defBeforeUse j1 hj1Sz wId (by rw [hJ1In]; simp)))))
    let envPre' := Env.set envIdx g.nextValueId b1D
    refine ⟨envPre', bindOutputs envPre' [(addOutId, addOutTy)] [y], ?_, ?_, ?_⟩
    · simp only [evalNodes, evalNode, lookupAll, List.map_cons, List.map_nil,
        hb1DConst, shapesMatch, hb1DSh, beq_self_eq_true, Bool.and_self, ↓reduceIte, bindOutputs, envPre']
    · exact evalNode_singleOut_intro (by simpa using hOut)
        (by simp [lookupAll, envPre', Env.set, hxNe, hwNe, hEnvX, hEnvW]) hFusedConv hsmI
    · intro v hv
      rw [hAfterEq]
      exact bindOutputs_agree envIdx envPre' [(addOutId, addOutTy)] [y] v
        (by simp [envPre', Env.set, beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (nextValueId_gt_allDefinedIds g hv))])

private theorem ruleFuseConvAddBias_elim {g g' : SSAGraph CoreOp}
    (happ : ruleFuseConvAddBias.apply g = some g') :
    ∃ (idx : Nat) (hidx : idx < g.nodes.size) (convOutId biasId outId : ValueId) (outTy : TensorType),
      (g.nodes[idx]'hidx).op = .elemBinary .add ∧
      ((g.nodes[idx]'hidx).inputs.toList = [convOutId, biasId] ∨
       (g.nodes[idx]'hidx).inputs.toList = [biasId, convOutId]) ∧
      (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)] ∧
      convAddBiasCheckSide g idx outTy convOutId biasId = some g' := by
  apply withGoal; intro Q hQ
  unfold ruleFuseConvAddBias at happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := by simpa using hidx
  rw [Nat.zero_add, show g.nodes.toList[idx] = g.nodes[idx]'hidx' from rfl] at hmatch
  generalize hOp : (g.nodes[idx]'hidx').op = iop at hmatch
  generalize hIn : (g.nodes[idx]'hidx').inputs.toList = iin at hmatch
  generalize hOut : (g.nodes[idx]'hidx').outputs.toList = iout at hmatch
  cases iop with
  | elemBinary bop =>
    cases bop with
    | add =>
      rcases iin with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try cases hmatch
      rcases iout with _ | ⟨⟨outId, outTy⟩, _ | _⟩ <;> try cases hmatch
      dsimp only at hmatch
      cases h1 : convAddBiasCheckSide g idx outTy a b with
      | some g1 =>
        rw [h1] at hmatch; cases hmatch
        exact hQ ⟨idx, hidx', a, b, outId, outTy, hOp, Or.inl hIn, hOut, h1⟩
      | none =>
        rw [h1] at hmatch
        exact hQ ⟨idx, hidx', b, a, outId, outTy, hOp, Or.inr hIn, hOut, hmatch⟩
    | _ => cases hmatch
  | _ => cases hmatch

theorem ruleFuseConvAddBias_preservesWF : ruleFuseConvAddBias.PreservesWF := by
  intro g g' hwf happ
  obtain ⟨idx, hidx, _, _, _, _, _, _, _, hside⟩ := ruleFuseConvAddBias_elim happ
  exact convAddBiasCheckSide_wf hwf hidx hside

theorem ruleFuseConvAddBias_preservesSem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : ConvAddBiasFusionLaw sem) : ruleFuseConvAddBias.PreservesSem sem := by
  intro g g' hwf happ
  obtain ⟨idx, hidx, _, _, _, _, hOp, hIn, hOut, hside⟩ := ruleFuseConvAddBias_elim happ
  exact convAddBiasCheckSide_sem sem hlaw hwf hidx hOp hIn hOut hside

theorem fuseConvAddBiasCore_wf : WF_fuseConvAddBiasCore := by
  intro g hwf; unfold fuseConvAddBiasCore
  obtain ⟨sem, _, _, hlaw, _⟩ := coreFusionAllLawsInhabited
  have hrules : ∀ r ∈ [ruleFuseConvAddBias], r.PreservesWF ∧ r.PreservesSem sem := by
    rintro r hr; simp only [List.mem_singleton] at hr; subst hr
    exact ⟨ruleFuseConvAddBias_preservesWF, ruleFuseConvAddBias_preservesSem sem hlaw⟩
  exact wellFormed_dce _ ((evalGraph_applyRewrites sem (g.nodes.size + 1) [ruleFuseConvAddBias] hrules).1 g hwf)

theorem fuseConvAddBiasCore_sound : S_fuseConvAddBiasCore := by
  intro α sem hlaw g hwf; unfold fuseConvAddBiasCore
  have hrules : ∀ r ∈ [ruleFuseConvAddBias], r.PreservesWF ∧ r.PreservesSem sem := by
    rintro r hr; simp only [List.mem_singleton] at hr; subst hr
    exact ⟨ruleFuseConvAddBias_preservesWF, ruleFuseConvAddBias_preservesSem sem hlaw⟩
  have hrew := evalGraph_applyRewrites sem (g.nodes.size + 1) [ruleFuseConvAddBias] hrules
  intro env outs hout; exact evalGraph_dce sem _ (hrew.1 g hwf) env outs (hrew.2 g hwf env outs hout)

-- ============================================================================
-- 4. `fuseMatmulCore` & Full `coreFuse` WF Preservation & Soundness
-- ============================================================================

private theorem matmulCheckTransposeSide_elim {g : SSAGraph CoreOp} {idx : Nat}
    {ndName : String} {trA trB isLHS : Bool} {aTy bTy : TensorType} {inpId origInId : ValueId}
    (h : matmulCheckTransposeSide g idx ndName trA trB aTy bTy isLHS inpId = .ok (some origInId)) :
    (if isLHS then trA else trB) = false ∧
    ∃ j, ∃ (_ : j < idx), ∃ (hjSz : j < g.nodes.size), ∃ (perm : Array Nat) (trOutTy : TensorType),
      (g.nodes[j]'hjSz).op = .transpose perm ∧
      (g.nodes[j]'hjSz).inputs.toList = [origInId] ∧
      (g.nodes[j]'hjSz).outputs.toList = [(inpId, trOutTy)] ∧
      isValidMatmulTrPerm aTy.shape bTy.shape perm trA trB = true := by
  apply withGoal; intro Q hQ
  unfold matmulCheckTransposeSide at h
  obtain ⟨hCond0, h⟩ := ite_false_ok_some h
  have ⟨hAlreadyFalse, _⟩ := Bool.or_eq_false_iff.mp hCond0
  generalize hfp : findSoleProducerBefore g.nodes.toList idx inpId = otr at h
  rcases otr with _ | trNd; · cases h
  dsimp only at h
  obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
  have hjSz : j < g.nodes.size := by simpa using hjLen
  have hgetJ' : g.nodes[j]'hjSz = trNd := hgetJ
  generalize hJOp : trNd.op = jop at h
  generalize hJIn : trNd.inputs.toList = jin at h
  generalize hJOut : trNd.outputs.toList = jout at h
  cases jop with
  | transpose perm =>
    rcases jin with _ | ⟨origId', _ | _⟩ <;> try cases h
    rcases jout with _ | ⟨⟨_, _⟩, _ | _⟩ <;> try cases h
    dsimp only at h
    cases hValid : isValidMatmulTrPerm aTy.shape bTy.shape perm trA trB with
    | true =>
      simp only [hValid, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq, Option.some.injEq] at h; subst h
      exact hQ ⟨hAlreadyFalse, j, hjLt, hjSz, perm, midTy,
        hgetJ'.symm ▸ hJOp, hgetJ'.symm ▸ hJIn, hgetJ'.symm ▸ hJOut0, hValid⟩
    | false =>
      simp only [hValid, Bool.false_eq_true, ↓reduceIte] at h
      cases h4 : (aTy.shape.size == 4 && bTy.shape.size == 4 &&
          (decide (aTy.shape[2]! > 1) || decide (bTy.shape[2]! > 1)) && perm == #[0, 3, 2, 1]) with
      | false => simp only [h4, Bool.false_eq_true, ↓reduceIte] at h; cases h
      | true =>
        simp only [h4, ↓reduceIte] at h
        cases isLHS <;> (
          simp only [↓reduceIte, Bool.false_eq_true] at h
          split at h
          · cases h
          · cases h)
  | _ => cases h

private theorem fuseMatmulTransposeStep_elim {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) :
    ∃ (idx : Nat) (hidx : idx < g.nodes.size) (trA trB : Bool) (scaleBits : UInt16)
      (aId bId outId : ValueId) (outTy aTy bTy : TensorType),
      (g.nodes[idx]'hidx).op = .matmul trA trB scaleBits ∧
      (g.nodes[idx]'hidx).inputs.toList = [aId, bId] ∧
      (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)] ∧
      g.valueType? aId = some aTy ∧ g.valueType? bId = some bTy ∧
      ((trA = false ∧ ∃ (j : Nat) (_ : j < idx) (hjSz : j < g.nodes.size) (perm : Array Nat) (newA : ValueId),
          (g.nodes[j]'hjSz).op = .transpose perm ∧
          (g.nodes[j]'hjSz).inputs.toList = [newA] ∧
          (g.nodes[j]'hjSz).outputs.toList = [(aId, aTy)] ∧
          isValidMatmulTrPerm aTy.shape bTy.shape perm false trB = true ∧
          g' = dce (rewriteNodeInPlace g idx (.matmul true trB scaleBits) #[newA, bId])) ∨
       (trB = false ∧ ∃ (j : Nat) (_ : j < idx) (hjSz : j < g.nodes.size) (perm : Array Nat) (newB : ValueId),
          (g.nodes[j]'hjSz).op = .transpose perm ∧
          (g.nodes[j]'hjSz).inputs.toList = [newB] ∧
          (g.nodes[j]'hjSz).outputs.toList = [(bId, bTy)] ∧
          isValidMatmulTrPerm aTy.shape bTy.shape perm trA false = true ∧
          g' = dce (rewriteNodeInPlace g idx (.matmul trA true scaleBits) #[aId, newB]))) := by
  apply withGoal; intro Q hQ
  unfold fuseMatmulTransposeStep at h
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatchExcept_some h
  have hidx' : idx < g.nodes.size := by simpa using hidx
  rw [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx]'hidx' from rfl] at hmatch
  generalize hIOp : (g.nodes[idx]'hidx').op = iop at hmatch
  generalize hIIn : (g.nodes[idx]'hidx').inputs.toList = iin at hmatch
  generalize hIOut : (g.nodes[idx]'hidx').outputs.toList = iout at hmatch
  cases iop with
  | matmul trA trB scaleBits =>
    rcases iin with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩ <;> try cases hmatch
    rcases iout with _ | ⟨⟨outId, outTy⟩, _ | _⟩ <;> try cases hmatch
    dsimp only at hmatch
    generalize haTy : g.valueType? aId = oa at hmatch
    generalize hbTy : g.valueType? bId = ob at hmatch
    rcases oa with _ | aTy; · cases hmatch
    rcases ob with _ | bTy; · cases hmatch
    dsimp only at hmatch
    obtain ⟨optA, hchkA, hrestA⟩ := except_bind_ok hmatch
    cases optA with
    | some newA =>
      cases hrestA
      obtain ⟨hTrAF, j, hjLt, hjSz, perm, trOutTy, hJOp, hJIn, hJOut, hValid⟩ := matmulCheckTransposeSide_elim hchkA
      subst hTrAF
      have hTyEq : trOutTy = aTy := valueType_eq_of_soleProducer hwf hjSz hJOut haTy
      subst hTyEq
      exact hQ ⟨idx, hidx', false, trB, scaleBits, aId, bId, outId, outTy, trOutTy, bTy,
        hIOp, hIIn, hIOut, haTy, hbTy, Or.inl ⟨rfl, j, hjLt, hjSz, perm, newA, hJOp, hJIn, hJOut, hValid, rfl⟩⟩
    | none =>
      obtain ⟨optB, hchkB, hrestB⟩ := except_bind_ok hrestA
      cases optB with
      | none => cases hrestB
      | some newB =>
        cases hrestB
        obtain ⟨hTrBF, j, hjLt, hjSz, perm, trOutTy, hJOp, hJIn, hJOut, hValid⟩ := matmulCheckTransposeSide_elim hchkB
        subst hTrBF
        have hTyEq : trOutTy = bTy := valueType_eq_of_soleProducer hwf hjSz hJOut hbTy
        subst hTyEq
        exact hQ ⟨idx, hidx', trA, false, scaleBits, aId, bId, outId, outTy, aTy, trOutTy,
          hIOp, hIIn, hIOut, haTy, hbTy, Or.inr ⟨rfl, j, hjLt, hjSz, perm, newB, hJOp, hJIn, hJOut, hValid, rfl⟩⟩
  | _ => cases hmatch

private theorem matmulTranspose_rewrite_wf {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx j : Nat} (hidx : idx < g.nodes.size) (hjLt : j < idx) (hjSz : j < g.nodes.size)
    (newOp : CoreOp) (in1 in2 : ValueId)
    (h1 : in1 ∈ (g.nodes[idx]'hidx).inputs.toList ∨ in1 ∈ (g.nodes[j]'hjSz).inputs.toList)
    (h2 : in2 ∈ (g.nodes[idx]'hidx).inputs.toList ∨ in2 ∈ (g.nodes[j]'hjSz).inputs.toList) :
    WellFormed (rewriteNodeInPlace g idx newOp #[in1, in2]) := by
  apply rewriteNodeInPlace_preservesWF hwf hidx newOp #[in1, in2]
  intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  have hdef : ∀ u, u ∈ (g.nodes[idx]'hidx).inputs.toList ∨ u ∈ (g.nodes[j]'hjSz).inputs.toList →
      u ∈ g.allDefinedIdsBefore idx := fun u hu => hu.elim (hwf.defBeforeUse idx hidx u) (defBeforeUse_of_lt hwf hjLt hjSz)
  rcases hv with rfl | rfl
  · exact hdef _ h1
  · exact hdef _ h2

private theorem fuseMatmulTransposeStep_wf {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) : WellFormed g' := by
  obtain ⟨idx, hidx, trA, trB, scaleBits, aId, bId, outId, outTy, aTy, bTy,
    _, hIIn, _, _, _, hSide⟩ := fuseMatmulTransposeStep_elim hwf h
  rcases hSide with ⟨rfl, j, hjLt, hjSz, _, newA, _, hJIn, _, _, rfl⟩ |
                    ⟨rfl, j, hjLt, hjSz, _, newB, _, hJIn, _, _, rfl⟩
  · exact wellFormed_dce _ (matmulTranspose_rewrite_wf hwf hidx hjLt hjSz (.matmul true trB scaleBits) newA bId
      (Or.inr (by rw [hJIn]; simp)) (Or.inl (by rw [hIIn]; simp)))
  · exact wellFormed_dce _ (matmulTranspose_rewrite_wf hwf hidx hjLt hjSz (.matmul trA true scaleBits) aId newB
      (Or.inl (by rw [hIIn]; simp)) (Or.inr (by rw [hJIn]; simp)))

private theorem fuseMatmulTransposeStep_sem_gen {α : Type} (sem : OpSemantics CoreOp α)
    {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeStep g = .ok (some g'))
    (hL : ∀ {idx j : Nat} {trB : Bool} {scaleBits : UInt16} {aId bId outId newA : ValueId}
        {perm : Array Nat} {outTy aTy bTy origATy : TensorType} {origA aT bVal y : TensorVal α}
        (hidx : idx < g.nodes.size) (_ : j < idx) (hjSz : j < g.nodes.size),
        (g.nodes[idx]'hidx).op = .matmul false trB scaleBits →
        (g.nodes[idx]'hidx).inputs.toList = [aId, bId] →
        (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)] →
        g.valueType? aId = some aTy → g.valueType? bId = some bTy → g.valueType? newA = some origATy →
        (g.nodes[j]'hjSz).op = .transpose perm →
        (g.nodes[j]'hjSz).inputs.toList = [newA] →
        (g.nodes[j]'hjSz).outputs.toList = [(aId, aTy)] →
        isValidMatmulTrPerm aTy.shape bTy.shape perm false trB = true →
        origA.shape = origATy.shape.toList → aT.shape = aTy.shape.toList → bVal.shape = bTy.shape.toList →
        sem.evalOp (.transpose perm) [origA] [aTy] = some [aT] →
        sem.evalOp (.matmul false trB scaleBits) [aT, bVal] [outTy] = some [y] →
        sem.evalOp (.matmul true trB scaleBits) [origA, bVal] [outTy] = some [y])
    (hR : ∀ {idx j : Nat} {trA : Bool} {scaleBits : UInt16} {aId bId outId newB : ValueId}
        {perm : Array Nat} {outTy aTy bTy origBTy : TensorType} {aVal origB bT y : TensorVal α}
        (hidx : idx < g.nodes.size) (_ : j < idx) (hjSz : j < g.nodes.size),
        (g.nodes[idx]'hidx).op = .matmul trA false scaleBits →
        (g.nodes[idx]'hidx).inputs.toList = [aId, bId] →
        (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)] →
        g.valueType? aId = some aTy → g.valueType? bId = some bTy → g.valueType? newB = some origBTy →
        (g.nodes[j]'hjSz).op = .transpose perm →
        (g.nodes[j]'hjSz).inputs.toList = [newB] →
        (g.nodes[j]'hjSz).outputs.toList = [(bId, bTy)] →
        isValidMatmulTrPerm aTy.shape bTy.shape perm trA false = true →
        aVal.shape = aTy.shape.toList → origB.shape = origBTy.shape.toList → bT.shape = bTy.shape.toList →
        sem.evalOp (.transpose perm) [origB] [bTy] = some [bT] →
        sem.evalOp (.matmul trA false scaleBits) [aVal, bT] [outTy] = some [y] →
        sem.evalOp (.matmul trA true scaleBits) [aVal, origB] [outTy] = some [y]) :
    SemRefines sem g g' := by
  obtain ⟨idx, hidx, trA, trB, scaleBits, aId, bId, outId, outTy, aTy, bTy,
    hIOp, hIIn, hIOut, haTy, hbTy, hSide⟩ := fuseMatmulTransposeStep_elim hwf h
  have haDef : aId ∈ g.allDefinedIdsBefore idx := hwf.defBeforeUse idx hidx aId (by rw [hIIn]; simp)
  have hbDef : bId ∈ g.allDefinedIdsBefore idx := hwf.defBeforeUse idx hidx bId (by rw [hIIn]; simp)
  rcases hSide with ⟨rfl, j, hjLt, hjSz, perm, newA, hJOp, hJIn, hJOut, hValid, rfl⟩ |
                    ⟨rfl, j, hjLt, hjSz, perm, newB, hJOp, hJIn, hJOut, hValid, rfl⟩
  · have hNewDef := defBeforeUse_of_lt hwf hjLt hjSz (by rw [hJIn]; exact List.mem_cons_self ..)
    have hNewSome := valueType?_isSome_of_mem_allDefinedIds (allDefinedIdsBefore_sub_all hNewDef)
    cases hOrigTy : g.valueType? newA with
    | none => simp [hOrigTy] at hNewSome
    | some origATy =>
      have hwfR := matmulTranspose_rewrite_wf hwf hidx hjLt hjSz (.matmul true trB scaleBits) newA bId
        (Or.inr (by rw [hJIn]; simp)) (Or.inl (by rw [hIIn]; simp))
      have hsemR : SemRefines sem g (rewriteNodeInPlace g idx (.matmul true trB scaleBits) #[newA, bId]) := by
        apply rewriteNodeInPlace_preservesSem sem hidx (.matmul true trB scaleBits) #[newA, bId]
        intro env envIdx envAfter hInMatch hevPre hevI
        obtain ⟨_, aT, hluJ, hEnvA, hopJ⟩ := evalNodes_take_node_at_j sem hwf hjLt hidx hJOut hevPre
        rw [hJIn] at hluJ; rw [hJOp] at hopJ
        obtain ⟨origA, hEnvOrig, rfl⟩ := lookupAll_one_elim hluJ
        obtain ⟨_, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
        rw [hIIn] at hluI; rw [hIOp] at hopI
        obtain ⟨aT', bVal, hEnvA', hEnvB, rfl⟩ := lookupAll_two_elim hluI
        rcases Option.some.inj (hEnvA.symm.trans hEnvA') with rfl
        exact evalNode_singleOut_intro (by simpa using hIOut) (by simp [lookupAll, hEnvOrig, hEnvB])
          (hL hidx hjLt hjSz hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut hValid
            (evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hNewDef hOrigTy hEnvOrig)
            (evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre haDef haTy hEnvA)
            (evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hbDef hbTy hEnvB) hopJ hopI) hsmI
      exact fun env outs hout => evalGraph_dce sem _ hwfR env outs (hsemR env outs hout)
  · have hNewDef := defBeforeUse_of_lt hwf hjLt hjSz (by rw [hJIn]; exact List.mem_cons_self ..)
    have hNewSome := valueType?_isSome_of_mem_allDefinedIds (allDefinedIdsBefore_sub_all hNewDef)
    cases hOrigTy : g.valueType? newB with
    | none => simp [hOrigTy] at hNewSome
    | some origBTy =>
      have hwfR := matmulTranspose_rewrite_wf hwf hidx hjLt hjSz (.matmul trA true scaleBits) aId newB
        (Or.inl (by rw [hIIn]; simp)) (Or.inr (by rw [hJIn]; simp))
      have hsemR : SemRefines sem g (rewriteNodeInPlace g idx (.matmul trA true scaleBits) #[aId, newB]) := by
        apply rewriteNodeInPlace_preservesSem sem hidx (.matmul trA true scaleBits) #[aId, newB]
        intro env envIdx envAfter hInMatch hevPre hevI
        obtain ⟨_, bT, hluJ, hEnvB, hopJ⟩ := evalNodes_take_node_at_j sem hwf hjLt hidx hJOut hevPre
        rw [hJIn] at hluJ; rw [hJOp] at hopJ
        obtain ⟨origB, hEnvOrig, rfl⟩ := lookupAll_one_elim hluJ
        obtain ⟨_, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
        rw [hIIn] at hluI; rw [hIOp] at hopI
        obtain ⟨aVal, bT', hEnvA, hEnvB', rfl⟩ := lookupAll_two_elim hluI
        rcases Option.some.inj (hEnvB.symm.trans hEnvB') with rfl
        exact evalNode_singleOut_intro (by simpa using hIOut) (by simp [lookupAll, hEnvA, hEnvOrig])
          (hR hidx hjLt hjSz hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut hValid
            (evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre haDef haTy hEnvA)
            (evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hNewDef hOrigTy hEnvOrig)
            (evalNodes_take_typed sem hwf (Nat.le_of_lt hidx) hInMatch hevPre hbDef hbTy hEnvB) hopJ hopI) hsmI
      exact fun env outs hout => evalGraph_dce sem _ hwfR env outs (hsemR env outs hout)

private theorem fuseMatmulTransposeStep_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulTransposeFusionLaw sem)
    {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) : SemRefines sem g g' :=
  fuseMatmulTransposeStep_sem_gen sem hwf h
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hValid _ haT hb hTr hMm => hlaw.1 _ _ _ _ _ _ _ _ _ _ haT hb hValid hTr hMm)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ hValid ha _ hbT hTr hMm => hlaw.2 _ _ _ _ _ _ _ _ _ _ ha hbT hValid hTr hMm)

private theorem fuseMatmulTransposeLoop_ind
    (P : SSAGraph CoreOp → Prop) (R : SSAGraph CoreOp → SSAGraph CoreOp → Prop)
    (hRRefl : ∀ g, R g g)
    (hRTrans : ∀ g1 g2 g3, R g1 g2 → R g2 g3 → R g1 g3)
    (hStepP : ∀ g g', P g → fuseMatmulTransposeStep g = .ok (some g') → P g')
    (hStepR : ∀ g g', P g → fuseMatmulTransposeStep g = .ok (some g') → R g g')
    (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hP : P g) (h : fuseMatmulTransposeLoop fuel g acc = .ok (g', cnt)) :
    P g' ∧ R g g' := by
  induction fuel generalizing g acc with
  | zero => cases h; exact ⟨hP, hRRefl _⟩
  | succ f ih =>
    unfold fuseMatmulTransposeLoop at h
    obtain ⟨opt, hstep, hrest⟩ := except_bind_ok h
    cases opt with
    | none => cases hrest; exact ⟨hP, hRRefl _⟩
    | some g1 =>
      have ⟨hP', hR2⟩ := ih g1 (acc + 1) (hStepP g g1 hP hstep) hrest
      exact ⟨hP', hRTrans g g1 g' (hStepR g g1 hP hstep) hR2⟩

private theorem fuseMatmulTransposeLoop_wf (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (h : fuseMatmulTransposeLoop fuel g acc = .ok (g', cnt)) :
    WellFormed g' :=
  (fuseMatmulTransposeLoop_ind WellFormed (fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ hwf h => fuseMatmulTransposeStep_wf hwf h) (fun _ _ _ _ => trivial) fuel g g' acc cnt hwf h).1

private theorem fuseMatmulTransposeLoop_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulTransposeFusionLaw sem)
    (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (h : fuseMatmulTransposeLoop fuel g acc = .ok (g', cnt)) :
    SemRefines sem g g' :=
  (fuseMatmulTransposeLoop_ind WellFormed (SemRefines sem) (fun _ _ _ h => h)
    (fun _ _ _ h1 h2 env outs hout => h2 env outs (h1 env outs hout))
    (fun _ _ hwf h => fuseMatmulTransposeStep_wf hwf h)
    (fun _ _ hwf h => fuseMatmulTransposeStep_sem sem hlaw hwf h)
    fuel g g' acc cnt hwf h).2

theorem fuseMatmulTransposeLoop_sound : S_fuseMatmulTransposeLoop :=
  fun sem hlaw fuel g g' acc cnt hwf h => fuseMatmulTransposeLoop_sem sem hlaw fuel g g' acc cnt hwf h

private theorem matmulScale_rewrite_wf {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx j : Nat} (hidx : idx < g.nodes.size) (hjLt : j < idx) (hjSz : j < g.nodes.size)
    {trA trB : Bool} {newBits : UInt16} {aId bId : ValueId} {nm : String}
    (hJIn : (g.nodes[j]'hjSz).inputs.toList = [aId, bId]) :
    WellFormed (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some nm)) := by
  apply rewriteNodeInPlace_preservesWF hwf hidx (.matmul trA trB newBits) #[aId, bId] (some nm)
  intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl <;> exact defBeforeUse_of_lt hwf hjLt hjSz (by rw [hJIn]; simp)

private theorem matmulScale_unary_sem {α : Type} (sem : OpSemantics CoreOp α)
    {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx j : Nat} (hidx : idx < g.nodes.size) (hjLt : j < idx) (hjSz : j < g.nodes.size)
    {trA trB : Bool} {oldBits newBits : UInt16} {aId bId mmId outId : ValueId} {mmOutTy : TensorType}
    {unOp : CoreOp}
    (hIOp : (g.nodes[idx]'hidx).op = unOp)
    (hIIn : (g.nodes[idx]'hidx).inputs.toList = [mmId])
    (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, mmOutTy)])
    (hJOp : (g.nodes[j]'hjSz).op = .matmul trA trB oldBits)
    (hJIn : (g.nodes[j]'hjSz).inputs.toList = [aId, bId])
    (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(mmId, mmOutTy)])
    (hFuse : ∀ ta tb tm y,
      sem.evalOp (.matmul trA trB oldBits) [ta, tb] [mmOutTy] = some [tm] →
      sem.evalOp unOp [tm] [mmOutTy] = some [y] →
      sem.evalOp (.matmul trA trB newBits) [ta, tb] [mmOutTy] = some [y]) :
    SemRefines sem g (dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j]'hjSz).name))) := by
  have hwfR := matmulScale_rewrite_wf hwf hidx hjLt hjSz (trA := trA) (trB := trB) (newBits := newBits)
    (nm := (g.nodes[j]'hjSz).name) hJIn
  have hsemR : SemRefines sem g (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j]'hjSz).name)) := by
    apply rewriteNodeInPlace_preservesSem sem hidx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j]'hjSz).name)
    intro env envIdx envAfter _ hevPre hevI
    obtain ⟨mmIns, tm, hluJ, hEnvM, hopJ⟩ := evalNodes_take_node_at_j sem hwf hjLt hidx hJOut hevPre
    rw [hJIn] at hluJ; rw [hJOp] at hopJ
    obtain ⟨ta, tb, hEnvA, hEnvB, rfl⟩ := lookupAll_two_elim hluJ
    obtain ⟨unIns, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
    rw [hIIn] at hluI; rw [hIOp] at hopI
    simp only [lookupAll, hEnvM, Option.some.injEq] at hluI; subst hluI
    exact evalNode_singleOut_intro (by simpa using hIOut)
      (by simp [lookupAll, hEnvA, hEnvB]) (hFuse ta tb tm y hopJ hopI) hsmI
  exact fun env outs hout => evalGraph_dce sem _ hwfR env outs (hsemR env outs hout)

private theorem matmulScale_constBin_sem {α : Type} (sem : OpSemantics CoreOp α)
    {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx j1 j2 : Nat} (hidx : idx < g.nodes.size)
    (hj1Lt : j1 < idx) (hj1Sz : j1 < g.nodes.size) (hj2Lt : j2 < idx) (hj2Sz : j2 < g.nodes.size)
    {trA trB rev : Bool} {oldBits newBits : UInt16} {aId bId mmId cId outId : ValueId}
    {mmOutTy cTy : TensorType} {binOp : CoreOp} {cPay : ConstPayload}
    (hIOp : (g.nodes[idx]'hidx).op = binOp)
    (hIIn : (g.nodes[idx]'hidx).inputs.toList = if rev then [cId, mmId] else [mmId, cId])
    (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, mmOutTy)])
    (hJ1Op : (g.nodes[j1]'hj1Sz).op = .matmul trA trB oldBits)
    (hJ1In : (g.nodes[j1]'hj1Sz).inputs.toList = [aId, bId])
    (hJ1Out : (g.nodes[j1]'hj1Sz).outputs.toList = [(mmId, mmOutTy)])
    (hJ2Op : (g.nodes[j2]'hj2Sz).op = .const cPay)
    (hJ2In : (g.nodes[j2]'hj2Sz).inputs.toList = [])
    (hJ2Out : (g.nodes[j2]'hj2Sz).outputs.toList = [(cId, cTy)])
    (hFuse : ∀ ta tb tm tc y,
      sem.evalOp (.const cPay) [] [cTy] = some [tc] →
      sem.evalOp (.matmul trA trB oldBits) [ta, tb] [mmOutTy] = some [tm] →
      sem.evalOp binOp (if rev then [tc, tm] else [tm, tc]) [mmOutTy] = some [y] →
      sem.evalOp (.matmul trA trB newBits) [ta, tb] [mmOutTy] = some [y]) :
    SemRefines sem g (dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j1]'hj1Sz).name))) := by
  have hwfR := matmulScale_rewrite_wf hwf hidx hj1Lt hj1Sz (trA := trA) (trB := trB) (newBits := newBits)
    (nm := (g.nodes[j1]'hj1Sz).name) hJ1In
  have hsemR : SemRefines sem g (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j1]'hj1Sz).name)) := by
    apply rewriteNodeInPlace_preservesSem sem hidx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j1]'hj1Sz).name)
    intro env envIdx envAfter _ hevPre hevI
    obtain ⟨mmIns, tm, hlu1, hEnvM, hop1⟩ := evalNodes_take_node_at_j sem hwf hj1Lt hidx hJ1Out hevPre
    obtain ⟨tc, hEnvC, hop2⟩ := evalNodes_take_const_at_j sem hwf hj2Lt hidx hJ2In hJ2Out hevPre
    rw [hJ1In] at hlu1; rw [hJ1Op] at hop1; rw [hJ2Op] at hop2
    obtain ⟨ta, tb, hEnvA, hEnvB, rfl⟩ := lookupAll_two_elim hlu1
    obtain ⟨binIns, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
    rw [hIOp] at hopI; rw [hIIn] at hluI
    have hbinOp : sem.evalOp binOp (if rev then [tc, tm] else [tm, tc]) [mmOutTy] = some [y] := by
      cases rev <;> (simp only [Bool.false_eq_true, ↓reduceIte, lookupAll, hEnvM, hEnvC, Option.some.injEq] at hluI; subst hluI; exact hopI)
    exact evalNode_singleOut_intro (by simpa using hIOut)
      (by simp [lookupAll, hEnvA, hEnvB]) (hFuse ta tb tm tc y hop2 hop1 hbinOp) hsmI
  exact fun env outs hout => evalGraph_dce sem _ hwfR env outs (hsemR env outs hout)

private inductive MatmulScaleUnaryData (g : SSAGraph CoreOp) (idx : Nat) (scName : String)
    (scBits : UInt16) (mmId : ValueId) (scOutTy : TensorType) (isDiv : Bool) (g' : SSAGraph CoreOp) : Prop where
  | mk (j : Nat) (hjLt : j < idx) (hjSz : j < g.nodes.size)
      (trA trB : Bool) (oldBits newBits : UInt16) (aId bId : ValueId)
      (hfp : findSoleProducerBefore g.nodes.toList idx mmId = some (g.nodes[j]'hjSz))
      (hJOp : (g.nodes[j]'hjSz).op = .matmul trA trB oldBits)
      (hJIn : (g.nodes[j]'hjSz).inputs.toList = [aId, bId])
      (hJOut : (g.nodes[j]'hjSz).outputs.toList = [(mmId, scOutTy)])
      (hSc : computeFoldedScale scName oldBits (f16ToFloat scBits) isDiv = .ok (some newBits))
      (hgEq : g' = dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j]'hjSz).name))) :
      MatmulScaleUnaryData g idx scName scBits mmId scOutTy isDiv g'

private theorem matmulScale_unary_elim {g g' : SSAGraph CoreOp} {idx : Nat} {scName : String}
    {scBits : UInt16} {mmId : ValueId} {scOutTy : TensorType} {isDiv : Bool}
    (h : (if g.consumerCount mmId == 1 then
            match findSoleProducerBefore g.nodes.toList idx mmId with
            | some mmNd =>
              match mmNd.op, mmNd.inputs.toList, mmNd.outputs.toList with
              | .matmul trA trB oldBits, [aId, bId], [(_, mmOutTy)] =>
                if mmOutTy == scOutTy then do
                  match ← computeFoldedScale scName oldBits (f16ToFloat scBits) isDiv with
                  | some newBits =>
                    pure (some (dce (rewriteNodeInPlace g idx
                      (.matmul trA trB newBits) #[aId, bId] (some mmNd.name))))
                  | none => pure none
                else pure none
              | _, _, _ => pure none
            | none => pure none
          else pure none) = .ok (some g')) :
    MatmulScaleUnaryData g idx scName scBits mmId scOutTy isDiv g' := by
  obtain ⟨_, h⟩ := ite_eq_ok_some h
  generalize hfp : findSoleProducerBefore g.nodes.toList idx mmId = omm at h
  rcases omm with _ | mmNd; · cases h
  dsimp only at h
  obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
  have hjSz : j < g.nodes.size := by simpa using hjLen
  have hgetJ' : g.nodes[j]'hjSz = mmNd := hgetJ
  generalize hJOp : mmNd.op = jop at h
  generalize hJIn : mmNd.inputs.toList = jin at h
  generalize hJOut : mmNd.outputs.toList = jout at h
  cases jop with
  | matmul trA trB oldBits =>
    rcases jin with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩ <;> try cases h
    rcases jout with _ | ⟨⟨_, midTy'⟩, _ | _⟩ <;> try cases h
    dsimp only at h
    obtain ⟨hTyBeq, hBody⟩ := ite_eq_ok_some h
    have hm : midTy' = midTy := by rw [hJOut0] at hJOut; cases hJOut; rfl
    subst midTy'
    have hTyEq : midTy = scOutTy := tensorType_eq_of_beq_f hTyBeq
    subst scOutTy
    obtain ⟨opt, hSc, hrest⟩ := except_bind_ok hBody
    cases opt with
    | none => cases hrest
    | some newBits =>
      cases hrest
      exact .mk j hjLt hjSz trA trB oldBits newBits aId bId
        (hgetJ'.symm ▸ hfp) (hgetJ'.symm ▸ hJOp) (hgetJ'.symm ▸ hJIn)
        (hgetJ'.symm ▸ hJOut0) hSc (by simp [hgetJ'])
  | _ => cases h

private inductive MatmulScaleConstBinData (g : SSAGraph CoreOp) (idx : Nat) (scName : String)
    (scOutTy : TensorType) (mmId cId : ValueId) (isDiv : Bool) (g' : SSAGraph CoreOp) : Prop where
  | mk (j1 j2 : Nat) (hj1Lt : j1 < idx) (hj1Sz : j1 < g.nodes.size)
      (hj2Lt : j2 < idx) (hj2Sz : j2 < g.nodes.size)
      (trA trB : Bool) (oldBits newBits : UInt16) (aId bId : ValueId)
      (cTy : TensorType) (cPay : ConstPayload) (vs : Array Float)
      (hfp1 : findSoleProducerBefore g.nodes.toList idx mmId = some (g.nodes[j1]'hj1Sz))
      (hfp2 : findSoleProducerBefore g.nodes.toList idx cId = some (g.nodes[j2]'hj2Sz))
      (hJ1Op : (g.nodes[j1]'hj1Sz).op = .matmul trA trB oldBits)
      (hJ1In : (g.nodes[j1]'hj1Sz).inputs.toList = [aId, bId])
      (hJ1Out : (g.nodes[j1]'hj1Sz).outputs.toList = [(mmId, scOutTy)])
      (hJ2Op : (g.nodes[j2]'hj2Sz).op = .const cPay)
      (hJ2In : (g.nodes[j2]'hj2Sz).inputs.toList = [])
      (hJ2Out : (g.nodes[j2]'hj2Sz).outputs.toList = [(cId, cTy)])
      (hNum1 : cTy.numElems = 1)
      (hF64 : cPay.toFloat64? = some vs)
      (hVs1 : vs.size = 1)
      (hSc : computeFoldedScale scName oldBits vs[0]! isDiv = .ok (some newBits))
      (hgEq : g' = dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j1]'hj1Sz).name))) :
      MatmulScaleConstBinData g idx scName scOutTy mmId cId isDiv g'

private theorem matmulScale_constBin_elim {g g' : SSAGraph CoreOp} {idx : Nat} {scName : String}
    {scOutTy : TensorType} {mmId cId : ValueId} {isDiv : Bool}
    (h : (if g.consumerCount mmId == 1 then
            match findSoleProducerBefore g.nodes.toList idx mmId,
                  findSoleProducerBefore g.nodes.toList idx cId with
            | some mmNd, some cNd =>
              match mmNd.op, mmNd.inputs.toList, mmNd.outputs.toList,
                    cNd.op, cNd.inputs.toList, cNd.outputs.toList with
              | .matmul trA trB oldBits, [aId, bId], [(_, mmOutTy)],
                .const cPay, [], [(_, cTy)] =>
                if cTy.numElems == 1 then
                  match cPay.toFloat64? with
                  | some vs =>
                    if mmOutTy == scOutTy && vs.size == 1 then do
                      match ← computeFoldedScale scName oldBits vs[0]! isDiv with
                      | some newBits =>
                        pure (some (dce (rewriteNodeInPlace g idx
                          (.matmul trA trB newBits) #[aId, bId] (some mmNd.name))))
                      | none => pure none
                    else pure none
                  | none => pure none
                else pure none
              | _, _, _, _, _, _ => pure none
            | _, _ => pure none
          else pure none) = .ok (some g')) :
    MatmulScaleConstBinData g idx scName scOutTy mmId cId isDiv g' := by
  obtain ⟨_, h⟩ := ite_eq_ok_some h
  generalize hfp1 : findSoleProducerBefore g.nodes.toList idx mmId = o1 at h
  generalize hfp2 : findSoleProducerBefore g.nodes.toList idx cId = o2 at h
  rcases o1 with _ | mmNd; · cases h
  rcases o2 with _ | cNd; · cases h
  dsimp only at h
  obtain ⟨j1, hj1Lt, hj1Len, midTy1, hgetJ1, hJ1Out0⟩ := findSoleProducerBefore_some hfp1
  obtain ⟨j2, hj2Lt, hj2Len, midTy2, hgetJ2, hJ2Out0⟩ := findSoleProducerBefore_some hfp2
  have hj1Sz : j1 < g.nodes.size := by simpa using hj1Len
  have hj2Sz : j2 < g.nodes.size := by simpa using hj2Len
  have hgetJ1' : g.nodes[j1]'hj1Sz = mmNd := hgetJ1
  have hgetJ2' : g.nodes[j2]'hj2Sz = cNd := hgetJ2
  generalize hJ1Op : mmNd.op = j1op at h
  generalize hJ1In : mmNd.inputs.toList = j1in at h
  generalize hJ1Out : mmNd.outputs.toList = j1out at h
  generalize hJ2Op : cNd.op = j2op at h
  generalize hJ2In : cNd.inputs.toList = j2in at h
  generalize hJ2Out : cNd.outputs.toList = j2out at h
  cases j1op with
  | matmul trA trB oldBits =>
    rcases j1in with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩ <;> try cases h
    rcases j1out with _ | ⟨⟨_, midTy1'⟩, _ | _⟩ <;> try cases h
    cases j2op with
    | const cPay =>
      rcases j2in with _ | _ <;> try cases h
      rcases j2out with _ | ⟨⟨_, midTy2'⟩, _ | _⟩ <;> try cases h
      dsimp only at h
      obtain ⟨hNum1, h⟩ := ite_eq_ok_some h
      generalize hF64 : cPay.toFloat64? = ovs at h
      rcases ovs with _ | vs; · cases h
      dsimp only at h
      obtain ⟨hcond, hBody⟩ := ite_eq_ok_some h
      simp only [Bool.and_eq_true] at hcond
      have h1 : midTy1' = midTy1 := by rw [hJ1Out0] at hJ1Out; cases hJ1Out; rfl
      have h2 : midTy2' = midTy2 := by rw [hJ2Out0] at hJ2Out; cases hJ2Out; rfl
      subst midTy1'; subst midTy2'
      have hTyEq : midTy1 = scOutTy := tensorType_eq_of_beq_f hcond.1
      subst scOutTy
      obtain ⟨opt, hSc, hrest⟩ := except_bind_ok hBody
      cases opt with
      | none => cases hrest
      | some newBits =>
        cases hrest
        exact .mk j1 j2 hj1Lt hj1Sz hj2Lt hj2Sz trA trB oldBits newBits aId bId midTy2 cPay vs
          (hgetJ1'.symm ▸ hfp1) (hgetJ2'.symm ▸ hfp2) (hgetJ1'.symm ▸ hJ1Op) (hgetJ1'.symm ▸ hJ1In)
          (hgetJ1'.symm ▸ hJ1Out0) (hgetJ2'.symm ▸ hJ2Op) (hgetJ2'.symm ▸ hJ2In) (hgetJ2'.symm ▸ hJ2Out0)
          (beq_iff_eq.mp hNum1) hF64 (beq_iff_eq.mp hcond.2) hSc (by simp [hgetJ1'])
    | _ => cases h
  | _ => cases h

private theorem matmulScaleMulCheckSide_wf {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {scName : String} {scOutTy : TensorType} {mmId cId : ValueId} {g' : SSAGraph CoreOp}
    (h : matmulScaleMulCheckSide g idx scName scOutTy mmId cId = .ok (some g')) :
    WellFormed g' := by
  obtain ⟨j1, _, hj1Lt, hj1Sz, _, _, trA, trB, _, newBits, aId, bId, _, _, _,
    _, _, _, hJ1In, _, _, _, _, _, _, _, _, rfl⟩ := matmulScale_constBin_elim h
  exact wellFormed_dce _ (matmulScale_rewrite_wf hwf hidx hj1Lt hj1Sz
    (trA := trA) (trB := trB) (newBits := newBits) (nm := (g.nodes[j1]'hj1Sz).name) hJ1In)

private theorem matmulScaleMulCheckSide_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulScaleFusionLaw sem)
    {g : SSAGraph CoreOp} (hwf : WellFormed g) (hExact : GraphStepExactMatmulScale g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {mmId cId outId : ValueId} {scOutTy : TensorType} {g' : SSAGraph CoreOp}
    (hOp : g.nodes[idx].op = .elemBinary .mul)
    (hIn : g.nodes[idx].inputs.toList = [mmId, cId] ∨ g.nodes[idx].inputs.toList = [cId, mmId])
    (hOut : g.nodes[idx].outputs.toList = [(outId, scOutTy)])
    (h : matmulScaleMulCheckSide g idx g.nodes[idx].name scOutTy mmId cId = .ok (some g')) :
    SemRefines sem g g' := by
  obtain ⟨j1, j2, hj1Lt, hj1Sz, hj2Lt, hj2Sz, trA, trB, oldBits, newBits, aId, bId,
    cTy, cPay, vs, hfp1, hfp2, hJ1Op, hJ1In, hJ1Out,
    hJ2Op, hJ2In, hJ2Out, hNum1, hF64, hVs1, hSc, rfl⟩ := matmulScale_constBin_elim h
  obtain ⟨qSc, hqSc, qOld, qNew, hqOld, hqNew, hqEq⟩ :=
    (hExact idx hidx).2.2.2 mmId cId outId scOutTy (g.nodes[j1]'hj1Sz) (g.nodes[j2]'hj2Sz)
      trA trB oldBits newBits aId bId mmId cId scOutTy cTy cPay vs
      hOp hIn hOut hfp1 hfp2 hJ1Op hJ1In hJ1Out hJ2Op hJ2In hJ2Out hF64 hVs1 hSc
  have hStep : ∀ (rev : Bool), (g.nodes[idx]'hidx).inputs.toList = (if rev then [cId, mmId] else [mmId, cId]) →
      SemRefines sem g (dce (rewriteNodeInPlace g idx (.matmul trA trB newBits) #[aId, bId] (some (g.nodes[j1]'hj1Sz).name))) :=
    fun rev hInR => matmulScale_constBin_sem sem hwf hidx hj1Lt hj1Sz hj2Lt hj2Sz (rev := rev)
      hOp hInR hOut hJ1Op hJ1In hJ1Out hJ2Op hJ2In hJ2Out fun ta tb tm tc y hop2 hop1 hmulOp =>
        hlaw.2.2.2 trA trB oldBits newBits qOld qSc qNew cPay vs cTy scOutTy ta tb tm tc y
          hNum1 hF64 hVs1 hqOld hqSc hqNew hqEq hop2 hop1 (by cases rev with | false => exact Or.inl hmulOp | true => exact Or.inr hmulOp)
  exact hIn.elim (hStep false) (hStep true)

private inductive FuseMatmulScaleStepKind (g g' : SSAGraph CoreOp) : Prop where
  | scalarMul (idx : Nat) (hidx : idx < g.nodes.size) (scBits : UInt16) (mmId outId : ValueId) (scOutTy : TensorType)
      (hIOp : (g.nodes[idx]'hidx).op = .elemUnary (.scalarMul scBits))
      (hIIn : (g.nodes[idx]'hidx).inputs.toList = [mmId])
      (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, scOutTy)])
      (hData : MatmulScaleUnaryData g idx (g.nodes[idx]'hidx).name scBits mmId scOutTy false g') :
      FuseMatmulScaleStepKind g g'
  | scalarDiv (idx : Nat) (hidx : idx < g.nodes.size) (scBits : UInt16) (mmId outId : ValueId) (scOutTy : TensorType)
      (hIOp : (g.nodes[idx]'hidx).op = .elemUnary (.scalarDiv scBits))
      (hIIn : (g.nodes[idx]'hidx).inputs.toList = [mmId])
      (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, scOutTy)])
      (hData : MatmulScaleUnaryData g idx (g.nodes[idx]'hidx).name scBits mmId scOutTy true g') :
      FuseMatmulScaleStepKind g g'
  | constDiv (idx : Nat) (hidx : idx < g.nodes.size) (mmId cId outId : ValueId) (scOutTy : TensorType)
      (hIOp : (g.nodes[idx]'hidx).op = .elemBinary .div)
      (hIIn : (g.nodes[idx]'hidx).inputs.toList = [mmId, cId])
      (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, scOutTy)])
      (hData : MatmulScaleConstBinData g idx (g.nodes[idx]'hidx).name scOutTy mmId cId true g') :
      FuseMatmulScaleStepKind g g'
  | constMul (idx : Nat) (hidx : idx < g.nodes.size) (mmId cId outId : ValueId) (scOutTy : TensorType)
      (hIOp : (g.nodes[idx]'hidx).op = .elemBinary .mul)
      (hIIn : (g.nodes[idx]'hidx).inputs.toList = [mmId, cId] ∨ (g.nodes[idx]'hidx).inputs.toList = [cId, mmId])
      (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(outId, scOutTy)])
      (hSide : matmulScaleMulCheckSide g idx (g.nodes[idx]'hidx).name scOutTy mmId cId = .ok (some g')) :
      FuseMatmulScaleStepKind g g'

private theorem fuseMatmulScaleStep_elim {g g' : SSAGraph CoreOp}
    (h : fuseMatmulScaleStep g = .ok (some g')) : FuseMatmulScaleStepKind g g' := by
  unfold fuseMatmulScaleStep at h
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatchExcept_some h
  have hidx' : idx < g.nodes.size := by simpa using hidx
  rw [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx]'hidx' from rfl] at hmatch
  generalize hIOp : (g.nodes[idx]'hidx').op = iop at hmatch
  generalize hIIn : (g.nodes[idx]'hidx').inputs.toList = iin at hmatch
  generalize hIOut : (g.nodes[idx]'hidx').outputs.toList = iout at hmatch
  cases iop with
  | elemUnary uop =>
    cases uop with
    | scalarMul scBits =>
      rcases iin with _ | ⟨mmId, _ | _⟩ <;> try cases hmatch
      rcases iout with _ | ⟨⟨outId, scOutTy⟩, _ | _⟩ <;> try cases hmatch
      exact .scalarMul idx hidx' scBits mmId outId scOutTy hIOp hIIn hIOut (matmulScale_unary_elim hmatch)
    | scalarDiv scBits =>
      rcases iin with _ | ⟨mmId, _ | _⟩ <;> try cases hmatch
      rcases iout with _ | ⟨⟨outId, scOutTy⟩, _ | _⟩ <;> try cases hmatch
      exact .scalarDiv idx hidx' scBits mmId outId scOutTy hIOp hIIn hIOut (matmulScale_unary_elim hmatch)
    | _ => cases hmatch
  | elemBinary bop =>
    cases bop with
    | div =>
      rcases iin with _ | ⟨mmId, _ | ⟨cId, _ | _⟩⟩ <;> try cases hmatch
      rcases iout with _ | ⟨⟨outId, scOutTy⟩, _ | _⟩ <;> try cases hmatch
      exact .constDiv idx hidx' mmId cId outId scOutTy hIOp hIIn hIOut (matmulScale_constBin_elim hmatch)
    | mul =>
      rcases iin with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩ <;> try cases hmatch
      rcases iout with _ | ⟨⟨outId, scOutTy⟩, _ | _⟩ <;> try cases hmatch
      dsimp only at hmatch
      obtain ⟨opt, hchk1, hrest⟩ := except_bind_ok hmatch
      cases opt with
      | some _ => cases hrest; exact .constMul idx hidx' aId bId outId scOutTy hIOp (Or.inl hIIn) hIOut hchk1
      | none => exact .constMul idx hidx' bId aId outId scOutTy hIOp (Or.inr hIIn) hIOut hrest
    | _ => cases hmatch
  | _ => cases hmatch

private theorem fuseMatmulScaleStep_wf {g g' : SSAGraph CoreOp} (hwf : WellFormed g)
    (h : fuseMatmulScaleStep g = .ok (some g')) : WellFormed g' := by
  cases fuseMatmulScaleStep_elim h with
  | scalarMul idx hidx _ _ _ _ _ _ _ hData | scalarDiv idx hidx _ _ _ _ _ _ _ hData =>
    obtain ⟨j, hjLt, hjSz, trA, trB, _, newBits, aId, bId, _, _, hJIn, _, _, rfl⟩ := hData
    exact wellFormed_dce _ (matmulScale_rewrite_wf hwf hidx hjLt hjSz
      (trA := trA) (trB := trB) (newBits := newBits) (nm := (g.nodes[j]'hjSz).name) hJIn)
  | constDiv idx hidx _ _ _ _ _ _ _ hData =>
    obtain ⟨j1, _, hj1Lt, hj1Sz, _, _, trA, trB, _, newBits, aId, bId, _, _, _,
      _, _, _, hJ1In, _, _, _, _, _, _, _, _, rfl⟩ := hData
    exact wellFormed_dce _ (matmulScale_rewrite_wf hwf hidx hj1Lt hj1Sz
      (trA := trA) (trB := trB) (newBits := newBits) (nm := (g.nodes[j1]'hj1Sz).name) hJ1In)
  | constMul idx hidx _ _ _ _ _ _ _ hSide => exact matmulScaleMulCheckSide_wf hwf hidx hSide

private theorem fuseMatmulScaleStep_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulScaleFusionLaw sem)
    {g g' : SSAGraph CoreOp} (hwf : WellFormed g) (hExact : GraphStepExactMatmulScale g)
    (h : fuseMatmulScaleStep g = .ok (some g')) : SemRefines sem g g' := by
  cases fuseMatmulScaleStep_elim h with
  | scalarMul idx hidx scBits mmId outId scOutTy hIOp hIIn hIOut hData =>
    obtain ⟨j, hjLt, hjSz, trA, trB, oldBits, newBits, aId, bId, hfp, hJOp, hJIn, hJOut, hSc, rfl⟩ := hData
    obtain ⟨qSc, hqSc, qOld, qNew, hqOld, hqNew, hqEq⟩ :=
      (hExact idx hidx).1 scBits mmId outId scOutTy (g.nodes[j]'hjSz) trA trB oldBits newBits
        aId bId mmId scOutTy hIOp hIIn hIOut hfp hJOp hJIn hJOut hSc
    exact matmulScale_unary_sem sem hwf hidx hjLt hjSz hIOp hIIn hIOut hJOp hJIn hJOut
      (fun ta tb tm y hopJ hopI => hlaw.1 trA trB oldBits scBits newBits qOld qSc qNew ta tb tm y scOutTy hqOld hqSc hqNew hqEq hopJ hopI)
  | scalarDiv idx hidx scBits mmId outId scOutTy hIOp hIIn hIOut hData =>
    obtain ⟨j, hjLt, hjSz, trA, trB, oldBits, newBits, aId, bId, hfp, hJOp, hJIn, hJOut, hSc, rfl⟩ := hData
    obtain ⟨qSc, hqSc, qOld, qNew, hqOld, hqNew, hqNe, hqEq⟩ :=
      (hExact idx hidx).2.1 scBits mmId outId scOutTy (g.nodes[j]'hjSz) trA trB oldBits newBits
        aId bId mmId scOutTy hIOp hIIn hIOut hfp hJOp hJIn hJOut hSc
    exact matmulScale_unary_sem sem hwf hidx hjLt hjSz hIOp hIIn hIOut hJOp hJIn hJOut
      (fun ta tb tm y hopJ hopI => hlaw.2.1 trA trB oldBits scBits newBits qOld qSc qNew ta tb tm y scOutTy hqOld hqSc hqNew hqNe hqEq hopJ hopI)
  | constDiv idx hidx mmId cId outId scOutTy hIOp hIIn hIOut hData =>
    obtain ⟨j1, j2, hj1Lt, hj1Sz, hj2Lt, hj2Sz, trA, trB, oldBits, newBits, aId, bId,
      cTy, cPay, vs, hfp1, hfp2, hJ1Op, hJ1In, hJ1Out,
      hJ2Op, hJ2In, hJ2Out, hNum1, hF64, hVs1, hSc, rfl⟩ := hData
    obtain ⟨qSc, hqSc, qOld, qNew, hqOld, hqNew, hqNe, hqEq⟩ :=
      (hExact idx hidx).2.2.1 mmId cId outId scOutTy (g.nodes[j1]'hj1Sz) (g.nodes[j2]'hj2Sz)
        trA trB oldBits newBits aId bId mmId cId scOutTy cTy cPay vs
        hIOp hIIn hIOut hfp1 hfp2 hJ1Op hJ1In hJ1Out hJ2Op hJ2In hJ2Out hF64 hVs1 hSc
    exact matmulScale_constBin_sem sem hwf hidx hj1Lt hj1Sz hj2Lt hj2Sz (rev := false)
      hIOp hIIn hIOut hJ1Op hJ1In hJ1Out hJ2Op hJ2In hJ2Out
      (fun ta tb tm tc y hop2 hop1 hopI =>
        hlaw.2.2.1 trA trB oldBits newBits qOld qSc qNew cPay vs cTy scOutTy ta tb tm tc y
          hNum1 hF64 hVs1 hqOld hqSc hqNew hqNe hqEq hop2 hop1 hopI)
  | constMul idx hidx _ _ _ _ hIOp hIIn hIOut hSide =>
    exact matmulScaleMulCheckSide_sem sem hlaw hwf hExact hidx hIOp hIIn hIOut hSide

private theorem fuseMatmulScaleLoop_wf (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (h : fuseMatmulScaleLoop fuel g acc = .ok (g', cnt)) :
    WellFormed g' := by
  induction fuel generalizing g acc with
  | zero => cases h; exact hwf
  | succ f ih =>
    unfold fuseMatmulScaleLoop at h
    obtain ⟨opt, hstep, hrest⟩ := except_bind_ok h
    cases opt with
    | none => cases hrest; exact hwf
    | some g1 => exact ih g1 (acc + 1) (fuseMatmulScaleStep_wf hwf hstep) hrest

private theorem fuseMatmulScaleLoop_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : MatmulScaleFusionLaw sem)
    (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (hExact : GraphExactMatmulScalesAux fuel g)
    (h : fuseMatmulScaleLoop fuel g acc = .ok (g', cnt)) :
    SemRefines sem g g' := by
  induction fuel generalizing g acc with
  | zero => cases h; exact fun _ _ h => h
  | succ f ih =>
    unfold fuseMatmulScaleLoop at h
    obtain ⟨opt, hstep, hrest⟩ := except_bind_ok h
    cases opt with
    | none => cases hrest; exact fun _ _ h => h
    | some g1 =>
      have hsem1 := fuseMatmulScaleStep_sem sem hlaw hwf hExact.1 hstep
      have hsem2 := ih g1 (acc + 1) (fuseMatmulScaleStep_wf hwf hstep) (hExact.2 g1 hstep) hrest
      exact fun env outs hout => hsem2 env outs (hsem1 env outs hout)

theorem fuseMatmulCore_wf : WF_fuseMatmulCore := by
  intro g g' cnt hwf h
  unfold fuseMatmulCore at h
  obtain ⟨⟨g1, cnt1⟩, h1, h2⟩ := except_bind_ok h
  exact fuseMatmulScaleLoop_wf _ g1 g' cnt1 cnt (fuseMatmulTransposeLoop_wf _ g g1 0 cnt1 hwf h1) h2

theorem fuseMatmulCore_sound : S_fuseMatmulCore := by
  intro α sem hTr hSc g g' cnt hwf hExact h
  unfold fuseMatmulCore at h
  obtain ⟨⟨g1, cnt1⟩, h1, h2⟩ := except_bind_ok h
  have hwf1 := fuseMatmulTransposeLoop_wf _ g g1 0 cnt1 hwf h1
  have hsem1 := fuseMatmulTransposeLoop_sem sem hTr _ g g1 0 cnt1 hwf h1
  have hsem2 := fuseMatmulScaleLoop_sem sem hSc _ g1 g' cnt1 cnt hwf1 (hExact g1 cnt1 h1) h2
  exact fun env outs hout => hsem2 env outs (hsem1 env outs hout)

theorem coreFuse_wf : WF_coreFuse := by
  intro g g' actCnt mmCnt hwf h
  unfold coreFuse at h
  obtain ⟨⟨g4, mm4⟩, h4, hret⟩ := except_bind_ok h; cases hret
  exact fuseMatmulCore_wf _ g' mmCnt (wellFormed_fuseConvActCore _ (fuseConvAddBiasCore_wf _ (wellFormed_fuseSiluCore g hwf))) h4

theorem coreFuse_sound : S_coreFuse := by
  intro α sem hSilu hBias hAct hTr hSc g g' actCnt mmCnt hwf hExact h
  unfold coreFuse at h
  obtain ⟨⟨g4, mm4⟩, h4, hret⟩ := except_bind_ok h; cases hret
  have hwf1 := wellFormed_fuseSiluCore g hwf
  have hwf2 := fuseConvAddBiasCore_wf _ hwf1
  have hwf3 := wellFormed_fuseConvActCore _ hwf2
  have h1 := s_fuseSiluCore_unfolded sem hSilu g hwf
  have h2 := fuseConvAddBiasCore_sound sem hBias _ hwf1
  have h3 := s_fuseConvActCore_unfolded sem hAct _ hwf2
  have h4s := fuseMatmulCore_sound sem hTr hSc _ g' mmCnt hwf3 hExact h4
  exact fun env outs hout => h4s env outs (h3 env outs (h2 env outs (h1 env outs hout)))

-- ============================================================================
-- 5. `highFuse` (`Conv + BatchNorm` & `Conv + Gelu`) WF Preservation & Soundness
-- ============================================================================

private theorem readBnConstBefore_elim {g : SSAGraph HighOp} {idx : Nat} {vid : ValueId}
    {ctx label : String} {p : ConstPayload} {vs : Array Float}
    (h : readBnConstBefore g idx vid ctx label = .ok (p, vs)) :
    ∃ j, ∃ (_ : j < idx), ∃ (hjSz : j < g.nodes.size), ∃ (cTy : TensorType),
      (g.nodes[j]'hjSz).op = .core (.const p) ∧
      (g.nodes[j]'hjSz).inputs.toList = [] ∧
      (g.nodes[j]'hjSz).outputs.toList = [(vid, cTy)] ∧
      p.toFloat64? = some vs := by
  unfold readBnConstBefore at h
  generalize hfp : findSoleProducerBefore g.nodes.toList idx vid = oc at h
  rcases oc with _ | cNd; · cases h
  dsimp only at h
  obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
  have hjSz : j < g.nodes.size := by simpa using hjLen
  have hgetJ' : g.nodes[j]'hjSz = cNd := hgetJ
  generalize hJOp : cNd.op = jop at h
  generalize hJIn : cNd.inputs.toList = jin at h
  generalize hJOut : cNd.outputs.toList = jout at h
  cases jop with
  | core cop =>
    cases cop with
    | const p' =>
      rcases jin with _ | _ <;> try cases h
      rcases jout with _ | ⟨⟨_, _⟩, _ | _⟩ <;> try cases h
      dsimp only at h
      generalize hF64 : p'.toFloat64? = ovs at h
      rcases ovs with _ | vs'; · cases h
      cases h
      exact ⟨j, hjLt, hjSz, midTy, hgetJ'.symm ▸ hJOp, hgetJ'.symm ▸ hJIn, hgetJ'.symm ▸ hJOut0, hF64⟩
    | _ => cases h
  | _ => cases h

private theorem readConvBiasBefore_elim {g : SSAGraph HighOp} {idx : Nat}
    {biasId? : Option ValueId} {cout : Nat} {ctx : String} {convBiasOrig : Array Float}
    (h : readConvBiasBefore g idx biasId? cout ctx = .ok convBiasOrig) :
    (biasId? = none ∧ convBiasOrig = Array.replicate cout 0.0) ∨
    ∃ (bid : ValueId) (jBi : Nat) (_ : jBi < idx) (hjBiSz : jBi < g.nodes.size)
      (bPay : ConstPayload) (bTy : TensorType),
      biasId? = some bid ∧
      findSoleProducerBefore g.nodes.toList idx bid = some (g.nodes[jBi]'hjBiSz) ∧
      (g.nodes[jBi]'hjBiSz).op = .core (.const bPay) ∧
      (g.nodes[jBi]'hjBiSz).inputs.toList = [] ∧
      (g.nodes[jBi]'hjBiSz).outputs.toList = [(bid, bTy)] ∧
      bPay.toFloat64? = some convBiasOrig ∧
      convBiasOrig.size = cout := by
  unfold readConvBiasBefore at h
  cases biasId? with
  | none => cases h; exact Or.inl ⟨rfl, rfl⟩
  | some bid =>
    dsimp only at h
    generalize hfpBi : findSoleProducerBefore g.nodes.toList idx bid = ob at h
    rcases ob with _ | biasNd; · cases h
    dsimp only at h
    obtain ⟨jBi, hjBiLt, hjBiLen, midTyBi, hgetJBi, hJBiOut0⟩ := findSoleProducerBefore_some hfpBi
    have hjBiSz : jBi < g.nodes.size := by simpa using hjBiLen
    have hgetJBi' : g.nodes[jBi]'hjBiSz = biasNd := hgetJBi
    generalize hBiOp : biasNd.op = bop at h
    generalize hBiIn : biasNd.inputs.toList = bin at h
    generalize hBiOut : biasNd.outputs.toList = bout at h
    cases bop with
    | core cop =>
      cases cop with
      | const bPay =>
        rcases bin with _ | _ <;> try cases h
        rcases bout with _ | ⟨⟨_, _⟩, _ | _⟩ <;> try cases h
        dsimp only at h
        generalize hBiF : bPay.toFloat64? = obv at h
        rcases obv with _ | bv; · cases h
        dsimp only at h
        cases hNe : (bv.size != cout) with
        | true => simp only [hNe, ↓reduceIte] at h; cases h
        | false =>
          simp only [hNe, Bool.false_eq_true, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at h; subst h
          exact Or.inr ⟨bid, jBi, hjBiLt, hjBiSz, bPay, midTyBi, rfl, hgetJBi'.symm ▸ hfpBi,
            hgetJBi'.symm ▸ hBiOp, hgetJBi'.symm ▸ hBiIn, hgetJBi'.symm ▸ hJBiOut0,
            hBiF, by simpa [bne_eq_false_iff_eq] using hNe⟩
      | _ => cases h
    | _ => cases h

private theorem convBn_insert_wf {g : SSAGraph HighOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {inXId : ValueId}
    {wTy : TensorType} {wF64 bF64 : Array Float} {convName : String}
    (hinXDef : inXId ∈ g.allDefinedIdsBefore idx)
    (hWPos : ∀ d ∈ wTy.shape.toList, d > 0)
    (hCoutPos : wTy.shape[0]! > 0) :
    WellFormed (insertBeforeAndRewriteHigh g idx
      [{ name := s!"{convName}_bn_w", op := .core (.const (.f32 wF64)), inputs := #[],
         outputs := #[(g.nextValueId, { shape := wTy.shape, dtype := .f32 })] },
       { name := s!"{convName}_bn_b", op := .core (.const (.f32 bF64)), inputs := #[],
         outputs := #[(g.nextValueId + 1, { shape := #[wTy.shape[0]!], dtype := .f32 })] }]
      (.core (.conv kh kw sh sw pads groups true .none))
      #[inXId, g.nextValueId, g.nextValueId + 1] (some convName)) := by
  unfold insertBeforeAndRewriteHigh; rw [Array.getElem?_eq_getElem hidx]
  exact insertBeforeAndRewrite_preservesWF hwf hidx _ _ rfl
    (by intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> rfl)
    (by simp [IRNode.outputIds])
    (by intro v hv; simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, IRNode.outputIds,
          List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl
        · exact not_mem_allDefinedIds_of_ge_nextValueId g (Nat.le_refl _)
        · exact not_mem_allDefinedIds_of_ge_nextValueId g (Nat.le_succ _))
    (by intro p hp o ho d hd; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · cases List.mem_singleton.mp ho; exact hWPos d hd
        · cases List.mem_singleton.mp ho; cases List.mem_singleton.mp hd; exact hCoutPos)
    (by intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl
        · exact List.mem_append_left _ hinXDef
        · exact List.mem_append_right _ (by simp [IRNode.outputIds])
        · exact List.mem_append_right _ (by simp [IRNode.outputIds]))

private inductive FuseConvBnStepData (g g' : SSAGraph HighOp) : Prop where
  | mk (idx : Nat) (hidx : idx < g.nodes.size) (eps : Float)
      (xId scaleId bId meanId varId bnOutId : ValueId) (outTy : TensorType)
      (jC : Nat) (hjCLt : jC < idx) (hjCSz : jC < g.nodes.size)
      (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool)
      (inXId wId : ValueId) (biasId? : Option ValueId)
      (jW : Nat) (hjWLt : jW < idx) (hjWSz : jW < g.nodes.size)
      (wPay : ConstPayload) (wTy : TensorType)
      (wF64Orig convBiasOrig : Array Float)
      (scalePay bnBPay meanPay varPay : ConstPayload)
      (scale bVec mean variance factor bnBiasShift : Array Float)
      (hIOp : (g.nodes[idx]'hidx).op = .batchNorm eps)
      (hIIn : (g.nodes[idx]'hidx).inputs.toList = [xId, scaleId, bId, meanId, varId])
      (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(bnOutId, outTy)])
      (hccEq : g.consumerCount xId = 1)
      (hfpC : findSoleProducerBefore g.nodes.toList idx xId = some (g.nodes[jC]'hjCSz))
      (hJCOp : (g.nodes[jC]'hjCSz).op = .core (.conv kh kw sh sw pads groups hasBias .none))
      (hJCOut : (g.nodes[jC]'hjCSz).outputs.toList = [(xId, outTy)])
      (hConvInsForm :
        (biasId? = none ∧ (g.nodes[jC]'hjCSz).inputs.toList = [inXId, wId]) ∨
        (∃ bid, biasId? = some bid ∧ (g.nodes[jC]'hjCSz).inputs.toList = [inXId, wId, bid]))
      (hfpW : findSoleProducerBefore g.nodes.toList idx wId = some (g.nodes[jW]'hjWSz))
      (hJWOp : (g.nodes[jW]'hjWSz).op = .core (.const wPay))
      (hJWIn : (g.nodes[jW]'hjWSz).inputs.toList = [])
      (hJWOut : (g.nodes[jW]'hjWSz).outputs.toList = [(wId, wTy)])
      (hWShape4 : wTy.shape.size = 4)
      (hCoutPos : wTy.shape[0]! > 0)
      (hWF64 : wPay.toFloat64? = some wF64Orig)
      (hWSizePos : wF64Orig.size > 0)
      (hMod0 : wF64Orig.size % wTy.shape[0]! = 0)
      (hBiasRead : readConvBiasBefore g idx biasId? wTy.shape[0]! s!"node '{(g.nodes[idx]'hidx).name}' (Conv+BatchNormalization)" = .ok convBiasOrig)
      (hScR : readBnConstBefore g idx scaleId s!"node '{(g.nodes[idx]'hidx).name}' (Conv+BatchNormalization)" "scale" = .ok (scalePay, scale))
      (hBR : readBnConstBefore g idx bId s!"node '{(g.nodes[idx]'hidx).name}' (Conv+BatchNormalization)" "B" = .ok (bnBPay, bVec))
      (hMR : readBnConstBefore g idx meanId s!"node '{(g.nodes[idx]'hidx).name}' (Conv+BatchNormalization)" "mean" = .ok (meanPay, mean))
      (hVR : readBnConstBefore g idx varId s!"node '{(g.nodes[idx]'hidx).name}' (Conv+BatchNormalization)" "var" = .ok (varPay, variance))
      (hAff : computeBNAffineF64 scale bVec mean variance eps wTy.shape[0]! s!"node '{(g.nodes[idx]'hidx).name}' (Conv+BatchNormalization)" = .ok (factor, bnBiasShift))
      (hgEq :
        let folded := foldBNAffineWeights wF64Orig convBiasOrig factor bnBiasShift wTy.shape[0]!
        g' = dce (insertBeforeAndRewriteHigh g idx
          [{ name := s!"{(g.nodes[jC]'hjCSz).name}_bn_w", op := .core (.const (.f32 folded.1)), inputs := #[],
             outputs := #[(g.nextValueId, { shape := wTy.shape, dtype := .f32 })] },
           { name := s!"{(g.nodes[jC]'hjCSz).name}_bn_b", op := .core (.const (.f32 folded.2)), inputs := #[],
             outputs := #[(g.nextValueId + 1, { shape := #[wTy.shape[0]!], dtype := .f32 })] }]
          (.core (.conv kh kw sh sw pads groups true .none))
          #[inXId, g.nextValueId, g.nextValueId + 1] (some (g.nodes[jC]'hjCSz).name))) :
      FuseConvBnStepData g g'

private def fuseConvBnTail (g : SSAGraph HighOp) (idx : Nat) (bnName convName : String)
    (eps : Float) (scaleId bId meanId varId : ValueId)
    (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat)
    (inXId : ValueId) (biasId? : Option ValueId) (wPay : ConstPayload) (wTy : TensorType)
    : Except String (Option (SSAGraph HighOp)) := do
  let ctx := s!"node '{bnName}' (Conv+BatchNormalization)"
  if wTy.shape.size != 4 then
    throw s!"{ctx}: Conv weight must be 4D, got {wTy.shape.toList}"
  let cout := wTy.shape[0]!
  let some wF64Orig := wPay.toFloat64?
    | throw s!"{ctx}: Conv weight must be float"
  if cout == 0 || wF64Orig.isEmpty || wF64Orig.size % cout != 0 then
    throw s!"{ctx}: invalid Conv weight length {wF64Orig.size} for Cout={cout}"
  let convBiasOrig ← readConvBiasBefore g idx biasId? cout ctx
  let (_, scale) ← readBnConstBefore g idx scaleId ctx "scale"
  let (_, bVec) ← readBnConstBefore g idx bId ctx "B"
  let (_, mean) ← readBnConstBefore g idx meanId ctx "mean"
  let (_, variance) ← readBnConstBefore g idx varId ctx "var"
  let (factor, bnBiasShift) ← computeBNAffineF64 scale bVec mean variance eps cout ctx
  let (wF64, convBias) := foldBNAffineWeights wF64Orig convBiasOrig factor bnBiasShift cout
  let newWId := g.nextValueId
  let newBId := newWId + 1
  let newWNode : IRNode HighOp :=
    { name := s!"{convName}_bn_w", op := .core (.const (.f32 wF64)), inputs := #[],
      outputs := #[(newWId, { shape := wTy.shape, dtype := .f32 })] }
  let newBNode : IRNode HighOp :=
    { name := s!"{convName}_bn_b", op := .core (.const (.f32 convBias)), inputs := #[],
      outputs := #[(newBId, { shape := #[cout], dtype := .f32 })] }
  pure (some (dce (insertBeforeAndRewriteHigh g idx [newWNode, newBNode]
    (.core (.conv kh kw sh sw pads groups true .none))
    #[inXId, newWId, newBId] (some convName))))

private theorem fuseConvBn_tail_elim {g g' : SSAGraph HighOp}
    {idx : Nat} {hidx : idx < g.nodes.size} {eps : Float}
    {xId scaleId bId meanId varId bnOutId : ValueId} {outTy : TensorType}
    {jC : Nat} {hjCLt : jC < idx} {hjCSz : jC < g.nodes.size}
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {hasBias : Bool}
    {inXId wId : ValueId} {biasId? : Option ValueId}
    {jW : Nat} {hjWLt : jW < idx} {hjWSz : jW < g.nodes.size}
    {wPay : ConstPayload} {wTy : TensorType}
    (hIOp : (g.nodes[idx]'hidx).op = .batchNorm eps)
    (hIIn : (g.nodes[idx]'hidx).inputs.toList = [xId, scaleId, bId, meanId, varId])
    (hIOut : (g.nodes[idx]'hidx).outputs.toList = [(bnOutId, outTy)])
    (hccEq : g.consumerCount xId = 1)
    (hfpC : findSoleProducerBefore g.nodes.toList idx xId = some (g.nodes[jC]'hjCSz))
    (hJCOp : (g.nodes[jC]'hjCSz).op = .core (.conv kh kw sh sw pads groups hasBias .none))
    (hJCOut : (g.nodes[jC]'hjCSz).outputs.toList = [(xId, outTy)])
    (hConvInsForm :
      (biasId? = none ∧ (g.nodes[jC]'hjCSz).inputs.toList = [inXId, wId]) ∨
      (∃ bid, biasId? = some bid ∧ (g.nodes[jC]'hjCSz).inputs.toList = [inXId, wId, bid]))
    (hfpW : findSoleProducerBefore g.nodes.toList idx wId = some (g.nodes[jW]'hjWSz))
    (hJWOp : (g.nodes[jW]'hjWSz).op = .core (.const wPay))
    (hJWIn : (g.nodes[jW]'hjWSz).inputs.toList = [])
    (hJWOut : (g.nodes[jW]'hjWSz).outputs.toList = [(wId, wTy)])
    (hmatch : fuseConvBnTail g idx (g.nodes[idx]'hidx).name (g.nodes[jC]'hjCSz).name eps
      scaleId bId meanId varId kh kw sh sw pads groups inXId biasId? wPay wTy = .ok (some g')) :
    FuseConvBnStepData g g' := by
  unfold fuseConvBnTail at hmatch
  cases hSh4 : (wTy.shape.size != 4) with
  | true => simp only [hSh4, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hmatch; cases hmatch
  | false =>
    simp only [hSh4, Bool.false_eq_true, ↓reduceIte] at hmatch
    have hWShape4 : wTy.shape.size = 4 := by simpa [bne_eq_false_iff_eq] using hSh4
    generalize hWF64 : wPay.toFloat64? = owf at hmatch
    rcases owf with _ | wF64Orig; · cases hmatch
    dsimp only at hmatch
    cases hBad : (wTy.shape[0]! == 0 || wF64Orig.isEmpty || wF64Orig.size % wTy.shape[0]! != 0) with
    | true => simp only [hBad, ↓reduceIte, throw, throwThe, MonadExceptOf.throw] at hmatch; cases hmatch
    | false =>
      simp only [hBad, Bool.false_eq_true, ↓reduceIte] at hmatch
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hBad
      have hWSizePos : wF64Orig.size > 0 := by
        cases hsz : wF64Orig.size with
        | zero => rw [Array.isEmpty_iff_size_eq_zero.mpr hsz] at hBad; cases hBad.1.2
        | succ _ => omega
      obtain ⟨convBiasOrig, ⟨scalePay, scale⟩, ⟨bnBPay, bVec⟩, ⟨meanPay, mean⟩,
        ⟨varPay, variance⟩, ⟨factor, bnBiasShift⟩,
        hBiasR, hScR, hBR, hMR, hVR, hAff, hEnd⟩ := except_bind_6 hmatch
      cases hEnd
      exact .mk idx hidx eps xId scaleId bId meanId varId bnOutId outTy
        jC hjCLt hjCSz kh kw sh sw pads groups hasBias inXId wId biasId?
        jW hjWLt hjWSz wPay wTy wF64Orig convBiasOrig
        scalePay bnBPay meanPay varPay scale bVec mean variance factor bnBiasShift
        hIOp hIIn hIOut hccEq hfpC hJCOp hJCOut hConvInsForm
        hfpW hJWOp hJWIn hJWOut hWShape4 (by omega) hWF64 hWSizePos hBad.2 hBiasR hScR hBR hMR hVR hAff rfl

private theorem fuseConvBatchNormStep_elim {g g' : SSAGraph HighOp}
    (h : fuseConvBatchNormStep g = .ok (some g')) :
    FuseConvBnStepData g g' := by
  unfold fuseConvBatchNormStep at h
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatchExceptHigh_some h
  have hidx' : idx < g.nodes.size := by simpa using hidx
  rw [Nat.zero_add, show g.nodes.toList[idx] = g.nodes[idx]'hidx' from rfl] at hmatch
  generalize hIOp : (g.nodes[idx]'hidx').op = iop at hmatch
  generalize hIIn : (g.nodes[idx]'hidx').inputs.toList = iin at hmatch
  generalize hIOut : (g.nodes[idx]'hidx').outputs.toList = iout at hmatch
  cases iop with
  | batchNorm eps =>
    rcases iin with _ | ⟨xId, _ | ⟨scaleId, _ | ⟨bId, _ | ⟨meanId, _ | ⟨varId, _ | _⟩⟩⟩⟩⟩ <;> try cases hmatch
    rcases iout with _ | ⟨⟨bnOutId, bnOutTy⟩, _ | _⟩ <;> try cases hmatch
    dsimp -zeta -zetaDelta -zetaHave only at hmatch
    obtain ⟨hcc, hmatch⟩ := ite_eq_ok_some hmatch
    generalize hfpC : findSoleProducerBefore g.nodes.toList idx xId = oc at hmatch
    rcases oc with _ | convNd; · cases hmatch
    dsimp -zeta -zetaDelta -zetaHave only at hmatch
    obtain ⟨jC, hjCLt, hjCLen, midTyC, hgetJC, hJCOut0⟩ := findSoleProducerBefore_some hfpC
    have hjCSz : jC < g.nodes.size := by simpa using hjCLen
    have hgetJC' : g.nodes[jC]'hjCSz = convNd := hgetJC
    generalize hJCOp : convNd.op = jcop at hmatch
    generalize hJCOut : convNd.outputs.toList = jcout at hmatch
    cases jcop with
    | core cop =>
      cases cop with
      | conv kh kw sh sw pads groups hasBias act =>
        cases act with
        | none =>
          rcases jcout with _ | ⟨⟨_, midTyC'⟩, _ | _⟩ <;> try cases hmatch
          dsimp -zeta -zetaDelta -zetaHave only at hmatch
          obtain ⟨hTyBeq, hBodyC⟩ := ite_eq_ok_some hmatch
          have hmC : midTyC' = midTyC := by rw [hJCOut0] at hJCOut; cases hJCOut; rfl
          subst midTyC'
          have hTyEq : midTyC = bnOutTy := tensorType_eq_of_beq_f hTyBeq
          subst bnOutTy
          extract_lets parsed? at hBodyC
          generalize hParsed : parsed? = oparsed at hBodyC
          rcases oparsed with _ | ⟨inXId, wId, biasId?⟩; · cases hBodyC
          dsimp -zeta -zetaDelta -zetaHave only at hBodyC
          have hCI : (biasId? = none ∧ convNd.inputs.toList = [inXId, wId]) ∨
              (∃ bid, biasId? = some bid ∧ convNd.inputs.toList = [inXId, wId, bid]) := by
            rcases hInC : convNd.inputs.toList with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | _⟩⟩⟩ <;> simp [parsed?, hInC] at hParsed
            · obtain ⟨rfl, rfl, rfl⟩ := hParsed; exact Or.inl ⟨rfl, rfl⟩
            · obtain ⟨rfl, rfl, rfl⟩ := hParsed; exact Or.inr ⟨c, rfl, rfl⟩
          generalize hfpW : findSoleProducerBefore g.nodes.toList idx wId = ow at hBodyC
          rcases ow with _ | wNd; · cases hBodyC
          dsimp -zeta -zetaDelta -zetaHave only at hBodyC
          obtain ⟨jW, hjWLt, hjWLen, midTyW, hgetJW, hJWOut0⟩ := findSoleProducerBefore_some hfpW
          have hjWSz : jW < g.nodes.size := by simpa using hjWLen
          have hgetJW' : g.nodes[jW]'hjWSz = wNd := hgetJW
          generalize hJWOp : wNd.op = jwop at hBodyC
          generalize hJWIn : wNd.inputs.toList = jwin at hBodyC
          generalize hJWOut : wNd.outputs.toList = jwout at hBodyC
          cases jwop with
          | core wcop =>
            cases wcop with
            | const wPay =>
              rcases jwin with _ | _ <;> try cases hBodyC
              rcases jwout with _ | ⟨⟨_, midTyW'⟩, _ | _⟩ <;> try cases hBodyC
              dsimp -zeta -zetaDelta -zetaHave only at hBodyC
              have hmW : midTyW' = midTyW := by rw [hJWOut0] at hJWOut; cases hJWOut; rfl
              subst midTyW'
              have hTail : fuseConvBnTail g idx (g.nodes[idx]'hidx').name convNd.name eps
                  scaleId bId meanId varId kh kw sh sw pads groups inXId biasId? wPay midTyW = .ok (some g') := by
                cases wPay with | quant _ => cases hBodyC | f32 _ | fp16 _ => exact hBodyC
              exact fuseConvBn_tail_elim
                (hidx := hidx') (hjCLt := hjCLt) (hjCSz := hjCSz) (hjWLt := hjWLt) (hjWSz := hjWSz)
                hIOp hIIn hIOut (beq_iff_eq.mp hcc) (hgetJC'.symm ▸ hfpC) (hgetJC'.symm ▸ hJCOp)
                (hgetJC'.symm ▸ hJCOut0) (hgetJC'.symm ▸ hCI)
                (hgetJW'.symm ▸ hfpW) (hgetJW'.symm ▸ hJWOp) (hgetJW'.symm ▸ hJWIn)
                (hgetJW'.symm ▸ hJWOut0) (hgetJC'.symm ▸ hTail)
            | _ => cases hBodyC
          | _ => cases hBodyC
        | _ => cases hmatch
      | _ => cases hmatch
    | _ => cases hmatch
  | _ => cases hmatch

private theorem fuseConvBatchNormStep_wf {g g' : SSAGraph HighOp} (hwf : WellFormed g)
    (h : fuseConvBatchNormStep g = .ok (some g')) : WellFormed g' := by
  obtain ⟨idx, hidx, _, _, _, _, _, _, _, _, jC, hjCLt, hjCSz, _, _, _, _, _, _, _, inXId, wId, _,
    jW, _, hjWSz, _, wTy, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hConvInsForm, _, _, _, hJWOut, _, hCoutPos, _, _, _, _, _, _, _, _, _, rfl⟩ :=
    fuseConvBatchNormStep_elim h
  have hinXDef : inXId ∈ g.allDefinedIdsBefore idx :=
    defBeforeUse_of_lt hwf hjCLt hjCSz (by rcases hConvInsForm with ⟨_, hCI⟩ | ⟨_, _, hCI⟩ <;> rw [hCI] <;> simp)
  have hWPos : ∀ d ∈ wTy.shape.toList, d > 0 :=
    hwf.nodeOutputsPositive jW hjWSz (wId, wTy) (by rw [hJWOut]; exact List.mem_cons_self ..)
  exact wellFormed_dce _ (convBn_insert_wf hwf hidx hinXDef hWPos hCoutPos)

private theorem fuseConvBatchNormStep_sem {α : Type} (sem : OpSemantics HighOp α)
    (hlaw : ConvBatchNormFusionLaw sem)
    {g g' : SSAGraph HighOp} (hwf : WellFormed g) (hExact : GraphStepExactBnFold g)
    (h : fuseConvBatchNormStep g = .ok (some g')) : SemRefines sem g g' := by
  obtain ⟨idx, hidx, eps, xId, scaleId, bId, meanId, varId, bnOutId, outTy,
    jC, hjCLt, hjCSz, kh, kw, sh, sw, pads, groups, hasBias, inXId, wId, biasId?,
    jW, hjWLt, hjWSz, wPay, wTy, wF64Orig, convBiasOrig,
    scalePay, bnBPay, meanPay, varPay, scale, bVec, mean, variance, factor, bnBiasShift,
    hIOp, hIIn, hIOut, hccEq, hfpC, hJCOp, hJCOut, hConvInsForm,
    hfpW, hJWOp, hJWIn, hJWOut, hWShape4, hCoutPos, hWF64, hWSizePos, hMod0,
    hBiasRead, hScR, hBR, hMR, hVR, hAff, rfl⟩ := fuseConvBatchNormStep_elim h
  have hinXDefIdx : inXId ∈ g.allDefinedIdsBefore idx :=
    defBeforeUse_of_lt hwf hjCLt hjCSz (by rcases hConvInsForm with ⟨_, hCI⟩ | ⟨_, _, hCI⟩ <;> rw [hCI] <;> simp)
  have hinXDef : inXId ∈ g.allDefinedIds := allDefinedIdsBefore_sub_all hinXDefIdx
  have hWPos : ∀ d ∈ wTy.shape.toList, d > 0 :=
    hwf.nodeOutputsPositive jW hjWSz (wId, wTy) (by rw [hJWOut]; exact List.mem_cons_self ..)
  obtain ⟨jS, hjSLt, hjSSz, scTy, hJSOp, hJSIn, hJSOut, hScF64⟩ := readBnConstBefore_elim hScR
  obtain ⟨jB, hjBLt, hjBSz, bnBTy, hJBOp, hJBIn, hJBOut, hBF64⟩ := readBnConstBefore_elim hBR
  obtain ⟨jM, hjMLt, hjMSz, mTy, hJMOp, hJMIn, hJMOut, hMF64⟩ := readBnConstBefore_elim hMR
  obtain ⟨jV, hjVLt, hjVSz, vTy, hJVOp, hJVIn, hJVOut, hVF64⟩ := readBnConstBefore_elim hVR
  have hBiasE := readConvBiasBefore_elim hBiasRead
  have hFindConst : ∀ {j : Nat} {vid : ValueId} {p : ConstPayload} {vs : Array Float} {ty : TensorType}
      (hjLt : j < idx) (hjSz : j < g.nodes.size),
      (g.nodes[j]'hjSz).op = .core (.const p) → (g.nodes[j]'hjSz).inputs.toList = [] →
      (g.nodes[j]'hjSz).outputs.toList = [(vid, ty)] → p.toFloat64? = some vs →
      ∃ nd oId oTy, findSoleProducerBefore g.nodes.toList idx vid = some nd ∧
        nd.op = .core (.const p) ∧ nd.inputs.toList = [] ∧ nd.outputs.toList = [(oId, oTy)] ∧ p.toFloat64? = some vs :=
    fun hjLt hjSz hOp hIn hOut hF => ⟨g.nodes[_]'hjSz, _, _, findSoleProducerBefore_of_unique hwf hjLt hjSz hOut, hOp, hIn, hOut, hF⟩
  obtain ⟨qEps, wOrig, bOrig, scaleR, bnBR, meanR, varR, invStdR, factorR, bnShiftR, wNewR, bNewR,
    hEpsR, hWOrigR, hBOrigR, hScR', hBR', hMR', hVR', hWNewR, hBNewR, hAffRat⟩ :=
    hExact idx hidx eps xId scaleId bId meanId varId bnOutId outTy (g.nodes[jC]'hjCSz) (g.nodes[jW]'hjWSz)
      kh kw sh sw pads groups hasBias xId outTy inXId wId biasId?
      wPay wId wTy wF64Orig convBiasOrig scale bVec mean variance factor bnBiasShift
      scalePay bnBPay meanPay varPay
      hIOp hIIn hIOut hccEq hfpC hJCOp hJCOut rfl
      (by rcases hConvInsForm with ⟨rfl, hCI⟩ | ⟨bid, rfl, hCI⟩ <;> simp [hCI])
      hfpW hJWOp hJWIn hJWOut hWShape4 hCoutPos hWF64 hWSizePos hMod0
      (hBiasE.imp id fun ⟨bid, jBi, _, hjBiSz, bPay, bTy, hbi, hfpBi, hBiOp, hBiIn, hBiOut, hBiF, hBvEq⟩ =>
        ⟨bid, g.nodes[jBi]'hjBiSz, bPay, bid, bTy, hbi, hfpBi, hBiOp, hBiIn, hBiOut, hBiF, hBvEq⟩)
      (hFindConst hjSLt hjSSz hJSOp hJSIn hJSOut hScF64)
      (hFindConst hjBLt hjBSz hJBOp hJBIn hJBOut hBF64)
      (hFindConst hjMLt hjMSz hJMOp hJMIn hJMOut hMF64)
      (hFindConst hjVLt hjVSz hJVOp hJVIn hJVOut hVF64) hAff
  let folded := foldBNAffineWeights wF64Orig convBiasOrig factor bnBiasShift wTy.shape[0]!
  let cName := (g.nodes[jC]'hjCSz).name
  let preNds : List (IRNode HighOp) :=
    [{ name := s!"{cName}_bn_w", op := .core (.const (.f32 folded.1)), inputs := #[],
       outputs := #[(g.nextValueId, { shape := wTy.shape, dtype := .f32 })] },
     { name := s!"{cName}_bn_b", op := .core (.const (.f32 folded.2)), inputs := #[],
       outputs := #[(g.nextValueId + 1, { shape := #[wTy.shape[0]!], dtype := .f32 })] }]
  have hwfPre : WellFormed (insertBeforeAndRewriteHigh g idx preNds
      (.core (.conv kh kw sh sw pads groups true .none))
      #[inXId, g.nextValueId, g.nextValueId + 1] (some cName)) :=
    convBn_insert_wf hwf hidx (kh := kh) (kw := kw) (sh := sh) (sw := sw) (pads := pads)
      (groups := groups) (wF64 := folded.1) (bF64 := folded.2) (convName := cName)
      hinXDefIdx hWPos hCoutPos
  have hsemPre : SemRefines sem g (insertBeforeAndRewriteHigh g idx preNds
      (.core (.conv kh kw sh sw pads groups true .none))
      #[inXId, g.nextValueId, g.nextValueId + 1] (some cName)) := by
    unfold insertBeforeAndRewriteHigh; rw [Array.getElem?_eq_getElem hidx]
    apply insertBeforeAndRewrite_preservesSem sem hwf hidx
    intro env envIdx envAfter _ hevPre hevI
    obtain ⟨cIns, tc, hluC, hEnvC, hopC⟩ := evalNodes_take_node_at_j sem hwf hjCLt hidx hJCOut hevPre
    obtain ⟨tw, hEnvW, hopW⟩ := evalNodes_take_const_at_j sem hwf hjWLt hidx hJWIn hJWOut hevPre
    obtain ⟨tS, hEnvS, hopS⟩ := evalNodes_take_const_at_j sem hwf hjSLt hidx hJSIn hJSOut hevPre
    obtain ⟨tB, hEnvB, hopB⟩ := evalNodes_take_const_at_j sem hwf hjBLt hidx hJBIn hJBOut hevPre
    obtain ⟨tM, hEnvM, hopM⟩ := evalNodes_take_const_at_j sem hwf hjMLt hidx hJMIn hJMOut hevPre
    obtain ⟨tV, hEnvV, hopV⟩ := evalNodes_take_const_at_j sem hwf hjVLt hidx hJVIn hJVOut hevPre
    rw [hJCOp] at hopC; rw [hJWOp] at hopW; rw [hJSOp] at hopS; rw [hJBOp] at hopB; rw [hJMOp] at hopM; rw [hJVOp] at hopV
    have hxAndIns : ∃ tx, envIdx inXId = some tx ∧
        (cIns = [tx, tw] ∧ (∀ oc, oc < wTy.shape[0]! → bOrig.getD oc 0 = 0) ∨
          ∃ (bPay : ConstPayload) (bTy : TensorType) (bVal : TensorVal α),
            bPay.toFloat64? = some convBiasOrig ∧ convBiasOrig.size = wTy.shape[0]! ∧
            sem.evalOp (.core (.const bPay)) [] [bTy] = some [bVal] ∧ cIns = [tx, tw, bVal]) := by
      rcases hConvInsForm with ⟨hbiN, hCI⟩ | ⟨bid, hbiS, hCI⟩
      · rcases hBiasE with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, hEq, _⟩
        · rw [hCI] at hluC; obtain ⟨tx, tw', hEnvX, hEnvW', rfl⟩ := lookupAll_two_elim hluC
          rcases Option.some.inj (hEnvW.symm.trans hEnvW') with rfl
          have hB0 : bOrig = Array.replicate wTy.shape[0]! (0 : Rat) := by
            rw [f64ArrayToRat?_replicate_zero] at hBOrigR; exact (Option.some.inj hBOrigR).symm
          exact ⟨tx, hEnvX, Or.inl ⟨rfl, fun oc hoc => by rw [hB0]; simp [Array.getD, hoc]⟩⟩
        · rw [hbiN] at hEq; cases hEq
      · rcases hBiasE with ⟨hEq, _⟩ | ⟨bid', jBi, hjBiLt, hjBiSz, bPay, bTy, hEq, _, hBiOp, hBiIn, hBiOut, hBiF, hBvEq⟩
        · rw [hbiS] at hEq; cases hEq
        · rw [hbiS] at hEq; cases hEq
          obtain ⟨tBi, hEnvBi, hopBi⟩ := evalNodes_take_const_at_j sem hwf hjBiLt hidx hBiIn hBiOut hevPre
          rw [hBiOp] at hopBi; rw [hCI] at hluC
          obtain ⟨tx, rest, hEnvX, hluR, rfl⟩ := lookupAll_cons_elim hluC
          simp only [lookupAll, hEnvW, hEnvBi, Option.some.injEq] at hluR; subst hluR
          exact ⟨tx, hEnvX, Or.inr ⟨bPay, bTy, tBi, hBiF, hBvEq, hopBi, rfl⟩⟩
    obtain ⟨tx, hEnvX, hInsSpec⟩ := hxAndIns
    obtain ⟨bnIns, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
    rw [hIIn] at hluI; rw [hIOp] at hopI
    simp only [lookupAll, hEnvC, hEnvS, hEnvB, hEnvM, hEnvV, Option.some.injEq] at hluI; subst hluI
    obtain ⟨wNew, bNew, hwNewSh, hbNewSh, hwNewEv, hbNewEv, hFusedConv⟩ :=
      hlaw kh kw sh sw pads groups hasBias eps wPay scalePay bnBPay meanPay varPay wTy scTy bnBTy mTy vTy outTy
        wF64Orig convBiasOrig scale bVec mean variance folded.1 folded.2
        qEps wOrig bOrig scaleR bnBR meanR varR invStdR factorR bnShiftR wNewR bNewR
        tx tw tS tB tM tV tc y cIns
        hWShape4 hEpsR hWF64 hWOrigR hBOrigR hopW hInsSpec
        hScF64 hBF64 hMF64 hVF64 hScR' hBR' hMR' hVR' hWNewR hBNewR hAffRat hopS hopB hopM hopV hopC hopI
    let envPre1 := Env.set envIdx g.nextValueId wNew
    let envPre2 := Env.set envPre1 (g.nextValueId + 1) bNew
    have hNe : ∀ {v}, v ∈ g.allDefinedIds → (v == g.nextValueId) = false ∧ (v == g.nextValueId + 1) = false := fun hv =>
      ⟨beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (nextValueId_gt_allDefinedIds g hv)),
       beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_succ_of_lt (nextValueId_gt_allDefinedIds g hv)))⟩
    refine ⟨envPre2, bindOutputs envPre2 [(bnOutId, outTy)] [y], ?_, ?_, ?_⟩
    · simp only [preNds, evalNodes, evalNode, lookupAll, List.map_cons, List.map_nil, hwNewEv, hbNewEv,
        shapesMatch, hwNewSh, hbNewSh, beq_self_eq_true, Bool.and_self, ↓reduceIte, bindOutputs, envPre2, envPre1]
    · have ⟨hx1, hx2⟩ := hNe hinXDef
      exact evalNode_singleOut_intro (by simpa using hIOut)
        (by simp [lookupAll, envPre2, envPre1, Env.set, hx1, hx2, hEnvX,
            beq_eq_false_iff_ne.mpr (Nat.ne_of_lt (Nat.lt_succ_self g.nextValueId))]) hFusedConv hsmI
    · intro v hv; have ⟨hv1, hv2⟩ := hNe hv
      exact bindOutputs_agree envIdx envPre2 [(bnOutId, outTy)] [y] v (by simp [envPre2, envPre1, Env.set, hv1, hv2])
  exact fun env outs hout => evalGraph_dce sem _ hwfPre env outs (hsemPre env outs hout)

private theorem fuseConvBatchNormLoop_wf (fuel : Nat) (g g' : SSAGraph HighOp) (acc cnt : Nat)
    (hwf : WellFormed g) (h : fuseConvBatchNormLoop fuel g acc = .ok (g', cnt)) :
    WellFormed g' := by
  induction fuel generalizing g acc with
  | zero => cases h; exact hwf
  | succ f ih =>
    unfold fuseConvBatchNormLoop at h
    obtain ⟨opt, hstep, hrest⟩ := except_bind_ok h
    cases opt with
    | none => cases hrest; exact hwf
    | some g1 => exact ih g1 (acc + 1) (fuseConvBatchNormStep_wf hwf hstep) hrest

private theorem fuseConvBatchNormLoop_sem {α : Type} (sem : OpSemantics HighOp α)
    (hlaw : ConvBatchNormFusionLaw sem)
    (fuel : Nat) (g g' : SSAGraph HighOp) (acc cnt : Nat)
    (hwf : WellFormed g) (hExact : GraphExactBnFoldsAux fuel g)
    (h : fuseConvBatchNormLoop fuel g acc = .ok (g', cnt)) :
    SemRefines sem g g' := by
  induction fuel generalizing g acc with
  | zero => cases h; exact fun _ _ h => h
  | succ f ih =>
    unfold fuseConvBatchNormLoop at h
    obtain ⟨opt, hstep, hrest⟩ := except_bind_ok h
    cases opt with
    | none => cases hrest; exact fun _ _ h => h
    | some g1 =>
      have hsem1 := fuseConvBatchNormStep_sem sem hlaw hwf hExact.1 hstep
      have hsem2 := ih g1 (acc + 1) (fuseConvBatchNormStep_wf hwf hstep) (hExact.2 g1 hstep) hrest
      exact fun env outs hout => hsem2 env outs (hsem1 env outs hout)

private theorem ruleFuseConvGelu_elim {g g' : SSAGraph HighOp} (happ : ruleFuseConvGelu.apply g = some g') :
    ∃ (idx : Nat) (hidx : idx < g.nodes.size) (inId outId : ValueId) (outTy : TensorType)
      (j : Nat) (_ : j < idx) (hjSz : j < g.nodes.size)
      (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool),
      (g.nodes[idx]'hidx).op = .gelu .exact ∧
      (g.nodes[idx]'hidx).inputs.toList = [inId] ∧
      (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)] ∧
      (g.nodes[j]'hjSz).op = .core (.conv kh kw sh sw pads groups hasBias .none) ∧
      (g.nodes[j]'hjSz).outputs.toList = [(inId, outTy)] ∧
      g' = rewriteNodeInPlace g idx (.core (.conv kh kw sh sw pads groups hasBias (.lut .gelu)))
        (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name) := by
  apply withGoal; intro Q hQ
  unfold ruleFuseConvGelu at happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := by simpa using hidx
  rw [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx]'hidx' from rfl] at hmatch
  generalize hIOp : (g.nodes[idx]'hidx').op = iop at hmatch
  generalize hIIn : (g.nodes[idx]'hidx').inputs.toList = iin at hmatch
  generalize hIOut : (g.nodes[idx]'hidx').outputs.toList = iout at hmatch
  cases iop with
  | gelu m =>
    cases m
    rcases iin with _ | ⟨inId, _ | _⟩ <;> try cases hmatch
    rcases iout with _ | ⟨⟨outId, geluOutTy⟩, _ | _⟩ <;> try cases hmatch
    dsimp only at hmatch
    obtain ⟨_, hmatch⟩ := ite_eq_some hmatch
    generalize hfp : findSoleProducerBefore g.nodes.toList idx inId = oc at hmatch
    rcases oc with _ | convNd; · cases hmatch
    dsimp only at hmatch
    obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
    have hjSz : j < g.nodes.size := by simpa using hjLen
    have hgetJ' : g.nodes[j]'hjSz = convNd := hgetJ
    generalize hJOp : convNd.op = jop at hmatch
    generalize hJOut : convNd.outputs.toList = jout at hmatch
    cases jop with
    | core cop =>
      cases cop with
      | conv kh kw sh sw pads groups hasBias act =>
        cases act with
        | none =>
          rcases jout with _ | ⟨⟨_, midTy'⟩, _ | _⟩ <;> try cases hmatch
          dsimp only at hmatch
          obtain ⟨hcond, hmatch⟩ := ite_eq_some hmatch
          cases hmatch
          have hm : midTy' = midTy := by rw [hJOut0] at hJOut; cases hJOut; rfl
          subst midTy'
          simp only [Bool.and_eq_true] at hcond
          have hTyEq : midTy = geluOutTy := tensorType_eq_of_beq_f hcond.1
          exact hQ ⟨idx, hidx', inId, outId, geluOutTy, j, hjLt, hjSz, kh, kw, sh, sw, pads, groups, hasBias,
            hIOp, hIIn, hIOut, hgetJ'.symm ▸ hJOp, hgetJ'.symm ▸ hTyEq ▸ hJOut0, by rw [hgetJ']⟩
        | _ => cases hmatch
      | _ => cases hmatch
    | _ => cases hmatch
  | _ => cases hmatch

private theorem ruleFuseConvGelu_preservesWF : ruleFuseConvGelu.PreservesWF := by
  intro g g' hwf happ
  obtain ⟨idx, hidx, _, _, _, j, hjLt, hjSz, kh, kw, sh, sw, pads, groups, hasBias,
    _, _, _, _, _, rfl⟩ := ruleFuseConvGelu_elim happ
  exact rewriteNodeInPlace_preservesWF hwf hidx _ _ _ (fun v hv => defBeforeUse_of_lt hwf hjLt hjSz hv)

private theorem ruleFuseConvGelu_preservesSem {α : Type} (sem : OpSemantics HighOp α)
    (hlaw : ConvGeluFusionLaw sem) : ruleFuseConvGelu.PreservesSem sem := by
  intro g g' hwf happ
  obtain ⟨idx, hidx, inId, outId, outTy, j, hjLt, hjSz, kh, kw, sh, sw, pads, groups, hasBias,
    hIOp, hIIn, hIOut, hJOp, hJOut, rfl⟩ := ruleFuseConvGelu_elim happ
  apply rewriteNodeInPlace_preservesSem sem hidx _ _ (some (g.nodes[j]'hjSz).name)
  intro env envIdx envAfter _ hevPre hevI
  obtain ⟨convIns, c, hluJ, hEnvIn, hopJ⟩ := evalNodes_take_node_at_j sem hwf hjLt hidx hJOut hevPre
  rw [hJOp] at hopJ
  obtain ⟨gIns, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
  rw [hIIn] at hluI; rw [hIOp] at hopI
  simp only [lookupAll, hEnvIn, Option.some.injEq] at hluI; subst hluI
  exact evalNode_singleOut_intro (by simpa using hIOut) hluJ
    (hlaw kh kw sh sw pads groups hasBias convIns c y outTy outTy rfl hopJ hopI) hsmI

theorem fuseConvGeluPass_sound : S_fuseConvGeluPass := by
  intro α sem hGelu g hwf
  rw [show (fuseConvGeluPass g).1 = dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvGelu] g) by
    unfold fuseConvGeluPass; dsimp only; rw [applyRewritesCounted_fst]]
  have hrules : ∀ r ∈ [ruleFuseConvGelu], r.PreservesWF ∧ r.PreservesSem sem := by
    rintro r hr; simp only [List.mem_singleton] at hr; subst hr
    exact ⟨ruleFuseConvGelu_preservesWF, ruleFuseConvGelu_preservesSem sem hGelu⟩
  have hrew := evalGraph_applyRewrites sem (g.nodes.size + 1) [ruleFuseConvGelu] hrules
  exact fun env outs hout => evalGraph_dce sem _ (hrew.1 g hwf) env outs (hrew.2 g hwf env outs hout)

theorem highFuse_wf : WF_highFuse := by
  intro g g' bnCnt geluCnt hwf h
  unfold highFuse at h
  obtain ⟨⟨g1, bn1⟩, h1, hret⟩ := except_bind_ok h; dsimp only at hret
  cases h2 : fuseConvGeluPass g1 with
  | mk g2 gelu2 =>
    rw [h2] at hret; cases hret
    have hwf1 := fuseConvBatchNormLoop_wf _ g g1 0 bnCnt hwf h1
    have hg2 : g2 = dce (applyRewrites (g1.nodes.size + 1) [ruleFuseConvGelu] g1) := by
      simpa [fuseConvGeluPass, applyRewritesCounted_fst] using congrArg Prod.fst h2.symm
    rw [hg2]
    obtain ⟨sem, hGelu, _⟩ := highFusionLawsInhabited
    have hrules : ∀ r ∈ [ruleFuseConvGelu], r.PreservesWF ∧ r.PreservesSem sem := by
      rintro r hr; simp only [List.mem_singleton] at hr; subst hr
      exact ⟨ruleFuseConvGelu_preservesWF, ruleFuseConvGelu_preservesSem sem hGelu⟩
    exact wellFormed_dce _ ((evalGraph_applyRewrites sem (g1.nodes.size + 1) [ruleFuseConvGelu] hrules).1 g1 hwf1)

theorem highFuse_sound : S_highFuse := by
  intro α sem hBn hGelu g g' bnCnt geluCnt hwf hExact h
  unfold highFuse at h
  obtain ⟨⟨g1, bn1⟩, h1, hret⟩ := except_bind_ok h; dsimp only at hret
  cases h2 : fuseConvGeluPass g1 with
  | mk g2 gelu2 =>
    rw [h2] at hret; cases hret
    have hwf1 := fuseConvBatchNormLoop_wf _ g g1 0 bnCnt hwf h1
    have hsem1 := fuseConvBatchNormLoop_sem sem hBn _ g g1 0 bnCnt hwf hExact h1
    have hsem2 : SemRefines sem g1 g2 := by
      rw [show g2 = (fuseConvGeluPass g1).1 from congrArg Prod.fst h2.symm]
      exact fuseConvGeluPass_sound sem hGelu g1 hwf1
    exact fun env outs hout => hsem2 env outs (hsem1 env outs hout)

-- ============================================================================
-- 6. Bit-Exact `coreFp16Sem` Proofs (Group 1) & E2E Concurrent HWX Composition
-- ============================================================================

-- 6a. `q15ToFp16` normalization & non-NaN properties

private abbrev ValidFp16Bits (u : UInt16) : Prop :=
  u = 0x0000 ∨ u = 0x7c00 ∨ u = 0xfc00 ∨ ((u &&& 0x7c00) ≠ 0x7c00 ∧ u ≠ 0x8000)

private theorem uint16_eq_of_toNat_eq {a b : UInt16} (h : a.toNat = b.toNat) : a = b :=
  UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem nat_log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · subst ha; simp
  · exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le ha) h)

private theorem round_shift_bounds {m k : Nat} (hk : 10 < k) (hmLo : 2 ^ k ≤ m) (hmHi : m < 2 ^ (k + 1)) :
    1024 ≤ (m + (1 <<< (k - 10 - 1))) >>> (k - 10) ∧ (m + (1 <<< (k - 10 - 1))) >>> (k - 10) ≤ 2048 := by
  let s := k - 10
  have h2sPos : 0 < 2 ^ s := Nat.pow_pos (by omega)
  have hpowLo : 1024 * 2 ^ s = 2 ^ k := by
    rw [show (1024 : Nat) = 2 ^ 10 by decide, ← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
  have hpowHi : 2048 * 2 ^ s = 2 ^ (k + 1) := by
    rw [show (2048 : Nat) = 2 ^ 11 by decide, ← Nat.pow_add, show 11 + s = k + 1 by omega]
  have hhalfLt : 1 <<< (s - 1) < 2 ^ s := by
    rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  refine ⟨?_, ?_⟩
  · rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.le_div_iff_mul_le h2sPos).mpr (by
      calc 1024 * 2 ^ s = 2 ^ k := hpowLo
        _ ≤ m := hmLo
        _ ≤ m + (1 <<< (s - 1)) := Nat.le_add_right _ _)
  · rw [Nat.shiftRight_eq_div_pow]
    have hlt : (m + (1 <<< (s - 1))) / 2 ^ s < 2049 :=
      (Nat.div_lt_iff_lt_mul h2sPos).mpr (by
        have h2049 : 2049 * 2 ^ s = 2048 * 2 ^ s + 2 ^ s := by
          show (2048 + 1) * 2 ^ s = _; rw [Nat.add_mul, Nat.one_mul]
        omega)
    dsimp only [s] at hlt; omega

private theorem uint16_exp_ne_31_of_and_ne {v : UInt16} (hfin : (v &&& 0x7c00) ≠ 0x7c00) :
    ((v >>> 10) &&& 0x1f).toNat ≠ 31 := by
  intro h31; apply hfin; apply uint16_eq_of_toNat_eq
  rw [UInt16.toNat_and]; change (v.toNat &&& 0x7c00) = 0x7c00
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and]
  by_cases h10 : 10 ≤ i ∧ i < 15
  · have hbit : Nat.testBit (((v >>> 10) &&& 0x1f).toNat) (i - 10) = true := by
      rw [h31]; exact (show ∀ j : Nat, j < 5 → Nat.testBit 31 j = true by decide) (i - 10) (by omega)
    have hvBit : Nat.testBit v.toNat i = true := by
      simp only [UInt16.toNat_and, UInt16.toNat_shiftRight, Nat.testBit_and,
        Nat.testBit_shiftRight, Bool.and_eq_true] at hbit
      have hadd : 10 + (i - 10) = i := by omega
      rw [← hadd]; exact hbit.1
    have hmask : Nat.testBit 0x7c00 i = true :=
      (show ∀ j : Nat, j < 15 → 10 ≤ j → Nat.testBit 0x7c00 j = true by decide) i h10.2 h10.1
    rw [hvBit, hmask]; rfl
  · have hmask : Nat.testBit 0x7c00 i = false := by
      by_cases hlt16 : i < 16
      · exact (show ∀ j : Nat, j < 16 → ¬(10 ≤ j ∧ j < 15) → Nat.testBit 0x7c00 j = false by decide) i hlt16 h10
      · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show 0x7c00 < 2 ^ 16 by decide)
          (Nat.pow_le_pow_right (by omega) (by omega : 16 ≤ i)))
    rw [hmask, Bool.and_false]

private theorem uint16_and_0x7c00_of_lt_1024 {f : Nat} (hf : f < 1024) :
    f.toUInt16 &&& 0x7c00 = 0 := by
  apply uint16_eq_of_toNat_eq; rw [UInt16.toNat_and, UInt16.toNat_ofNat]
  change (f % 65536 &&& 0x7c00) = 0
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_and, Nat.zero_testBit, Nat.mod_eq_of_lt (by omega)]
  by_cases hlt10 : i < 10
  · rw [(show ∀ j : Nat, j < 10 → Nat.testBit 0x7c00 j = false by decide) i hlt10, Bool.and_false]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hf (Nat.le_trans (show 1024 ≤ 2 ^ 10 by decide)
      (Nat.pow_le_pow_right (by omega) (by omega : 10 ≤ i)))), Bool.false_and]

private theorem uint16_or_and_0x7c00_of_zero {a b : UInt16} (ha : (a &&& 0x7c00) = 0) :
    ((a ||| b) &&& 0x7c00) = (b &&& 0x7c00) := by
  apply uint16_eq_of_toNat_eq; apply Nat.eq_of_testBit_eq; intro i
  simp only [UInt16.toNat_and, UInt16.toNat_or, Nat.testBit_and, Nat.testBit_or]
  have ha0 : (Nat.testBit a.toNat i && Nat.testBit (0x7c00 : UInt16).toNat i) = false := by
    simpa [UInt16.toNat_and, Nat.testBit_and] using congrArg (fun x : UInt16 => Nat.testBit x.toNat i) ha
  cases hbit : Nat.testBit (0x7c00 : UInt16).toNat i <;> simp_all

private theorem uint16_sign_and_0x7c00 (sign : Bool) :
    ((if sign then (0x8000 : UInt16) else 0x0000) &&& 0x7c00) = 0 := by cases sign <;> decide

private theorem uint16_exp_shift_and_0x7c00 {e : Nat} (he1 : 1 ≤ e) (he2 : e < 31) :
    ((e.toUInt16 <<< 10) &&& 0x7c00) ≠ 0x7c00 ∧ ((e.toUInt16 <<< 10) &&& 0x7c00) ≠ 0 :=
  (show ∀ n : Nat, n < 31 → 1 ≤ n →
    ((n.toUInt16 <<< 10) &&& 0x7c00) ≠ 0x7c00 ∧ ((n.toUInt16 <<< 10) &&& 0x7c00) ≠ 0 by decide) e he2 he1

private theorem uint16_normal_fp16_valid (sign : Bool) {e f : Nat}
    (he1 : 1 ≤ e) (he2 : e < 31) (hf : f < 1024) :
    let u := (if sign then (0x8000 : UInt16) else 0x0000) ||| (e.toUInt16 <<< 10) ||| f.toUInt16
    (u &&& 0x7c00) ≠ 0x7c00 ∧ u ≠ 0x8000 := by
  have hMask : (((if sign then (0x8000 : UInt16) else 0x0000) |||
      (e.toUInt16 <<< 10) ||| f.toUInt16) &&& (0x7c00 : UInt16)) =
      ((e.toUInt16 <<< 10) &&& (0x7c00 : UInt16)) := by
    have h1 := uint16_or_and_0x7c00_of_zero (b := (if sign then (0x8000 : UInt16) else 0x0000) ||| (e.toUInt16 <<< 10))
      (uint16_and_0x7c00_of_lt_1024 hf)
    have hcomm : ((if sign then (0x8000 : UInt16) else 0x0000) ||| (e.toUInt16 <<< 10) ||| f.toUInt16) =
        (f.toUInt16 ||| ((if sign then (0x8000 : UInt16) else 0x0000) ||| (e.toUInt16 <<< 10))) := by
      apply uint16_eq_of_toNat_eq; simp [UInt16.toNat_or, Nat.or_comm]
    rw [hcomm, h1, uint16_or_and_0x7c00_of_zero (uint16_sign_and_0x7c00 sign)]
  have ⟨hNeInf, hNeZero⟩ := uint16_exp_shift_and_0x7c00 he1 he2
  refine ⟨by rw [hMask]; exact hNeInf, fun hEqNeg0 => ?_⟩
  have hAnd := congrArg (fun x : UInt16 => x &&& 0x7c00) hEqNeg0
  rw [hMask] at hAnd; exact hNeZero (hAnd.trans (by decide))

private theorem q15ToFp16_valid (a : MacAcc) : ValidFp16Bits (q15ToFp16 a) := by
  unfold q15ToFp16; dsimp only
  split; · exact Or.inl rfl
  split; · exact Or.inr (Or.inl rfl)
  split; · exact Or.inr (Or.inr (Or.inl rfl))
  split; · exact Or.inl rfl
  rename_i _ _ _ hValNe
  have hmPos : 0 < a.val.natAbs := Int.natAbs_pos.mpr (by simpa [beq_iff_eq] using hValNe)
  split
  · rename_i hmLt4
    apply Or.inr ∘ Or.inr ∘ Or.inr
    have hmCases : a.val.natAbs = 1 ∨ a.val.natAbs = 2 ∨ a.val.natAbs = 3 := by omega
    by_cases hneg : a.val < 0 <;> (simp only [hneg, ↓reduceIte]; rcases hmCases with h | h | h <;> (rw [h]; decide))
  · rename_i hmGe4
    let m := a.val.natAbs
    let k := Nat.log2 m
    have hkGe2 : 2 ≤ k := Nat.le_trans (show 2 ≤ Nat.log2 4 by decide) (nat_log2_mono (by omega : 4 ≤ m))
    have hmLo : 2 ^ k ≤ m := Nat.log2_self_le (by omega)
    have hmHi : m < 2 ^ (k + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self k)
    let pair : Nat × Nat :=
      if k ≤ 10 then (k - 1, m <<< (10 - k))
      else
        let s := k - 10
        let rounded := (m + (1 <<< (s - 1))) >>> s
        if rounded == 2048 then (k - 1 + 1, 1024) else (k - 1, rounded)
    have hPairBounds : 1 ≤ pair.1 ∧ 1024 ≤ pair.2 ∧ pair.2 < 2048 := by
      dsimp only [pair]; split
      · rename_i hkLe10
        refine ⟨by omega, ?_, ?_⟩
        · rw [Nat.shiftLeft_eq]
          have hpow : 2 ^ k * 2 ^ (10 - k) = 1024 := by rw [← Nat.pow_add, Nat.add_sub_cancel' hkLe10]
          have := Nat.mul_le_mul_right (2 ^ (10 - k)) hmLo; omega
        · rw [Nat.shiftLeft_eq]
          have hpow : 2 ^ (k + 1) * 2 ^ (10 - k) = 2048 := by rw [← Nat.pow_add, show k + 1 + (10 - k) = 11 by omega]
          have := Nat.mul_lt_mul_of_pos_right hmHi (Nat.pow_pos (a := 2) (n := 10 - k) (by omega)); omega
      · rename_i hkGt10
        have ⟨hRGe, hRLe⟩ := round_shift_bounds (by omega) hmLo hmHi
        split
        · exact ⟨by omega, by omega, by omega⟩
        · rename_i hne2048
          exact ⟨by omega, hRGe, Nat.lt_of_le_of_ne hRLe (by simpa using hne2048)⟩
    change ValidFp16Bits (let sign : UInt16 := if a.val < 0 then 0x8000 else 0x0000
      if pair.1 ≥ 31 then sign ||| 0x7c00 else sign ||| (pair.1.toUInt16 <<< 10) ||| (pair.2 - 1024).toUInt16)
    dsimp only; split
    · by_cases hneg : a.val < 0 <;> simp only [hneg, ↓reduceIte]
      · exact Or.inr (Or.inr (Or.inl (by decide)))
      · exact Or.inr (Or.inl (by decide))
    · rename_i hexpLt31
      apply Or.inr ∘ Or.inr ∘ Or.inr
      simpa [decide_eq_true_eq] using
        uint16_normal_fp16_valid (decide (a.val < 0)) hPairBounds.1 (by omega) (by omega : pair.2 - 1024 < 1024)

private theorem neNorm_eq_of_valid {u : UInt16} (hu : ValidFp16Bits u) : neNorm u = u := by
  unfold neNorm
  rcases hu with rfl | rfl | rfl | ⟨hfin, hne⟩
  · decide
  · decide
  · decide
  · simp [beq_eq_false_iff_ne.mpr hne, beq_eq_false_iff_ne.mpr hfin]

private theorem f16ToExtRaw_eq_f16ToExt_of_fin_norm {v : UInt16}
    (hfin : (v &&& 0x7c00) ≠ 0x7c00) (hneNeg0 : v ≠ 0x8000) :
    f16ToExtRaw v = f16ToExt v := by
  have hnorm : neNorm v = v := neNorm_eq_of_valid (Or.inr (Or.inr (Or.inr ⟨hfin, hneNeg0⟩)))
  unfold f16ToExtRaw f16ToExt; rw [hnorm]
  have hZeroIff : ((v &&& 0x7fff) == 0) = (v == 0) := by
    by_cases hv0 : v = 0
    · subst hv0; decide
    · have h2 : ((v &&& 0x7fff) == 0) = false := by
        simp only [beq_eq_false_iff_ne]; intro hand
        have hlo : v.toNat % 32768 = 0 := by
          simpa [UInt16.toNat_and, Nat.and_two_pow_sub_one_eq_mod (n := 15)] using congrArg UInt16.toNat hand
        have hlt := v.toNat_lt
        rcases (show v.toNat = 0 ∨ v.toNat = 32768 by omega) with h0 | h8
        · exact hv0 (uint16_eq_of_toNat_eq h0)
        · exact hneNeg0 (uint16_eq_of_toNat_eq h8)
      rw [beq_eq_false_iff_ne.mpr hv0, h2]
  rw [hZeroIff]; dsimp only
  by_cases hv0 : (v == 0) = true
  · simp only [hv0, ↓reduceIte]
  · simp only [hv0, beq_eq_false_iff_ne.mpr (uint16_exp_ne_31_of_and_ne hfin), Bool.false_eq_true, ↓reduceIte]

private theorem preScale_ge_one_props {p : UInt16}
    (hfin : isFiniteNormF16 p = true) (hge : (p &&& 0x7fff) ≥ 0x3c00) :
    (p &&& 0x7c00) ≠ 0x7c00 ∧ p ≠ 0x8000 ∧
    (f16ToExt p).isInf = false ∧ 1024 ≤ (f16ToExt p).mant ∧ (-10 : Int) ≤ (f16ToExt p).exp := by
  unfold isFiniteNormF16 f16IsFinite at hfin
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hfin
  have ⟨hneInf, hnorm⟩ := hfin
  have hneNeg0 : p ≠ 0x8000 := fun heq => by subst heq; exact absurd hnorm (by decide)
  have hpNe0 : p ≠ 0 := fun heq => by subst heq; exact absurd hge (by decide)
  have hexpMod : ((p >>> 10) &&& 0x1f).toNat = (p >>> 10).toNat % 32 := by
    simpa [UInt16.toNat_and] using Nat.and_two_pow_sub_one_eq_mod (p >>> 10).toNat 5
  have hexpGe15 : 15 ≤ ((p >>> 10) &&& 0x1f).toNat := by
    have hmagGe : 0x3c00 ≤ (p &&& 0x7fff).toNat := hge
    have hmagEq : (p &&& 0x7fff).toNat = p.toNat % 32768 := by
      simpa [UInt16.toNat_and] using Nat.and_two_pow_sub_one_eq_mod p.toNat 15
    have h1 : (p >>> 10).toNat = p.toNat / 1024 := by simp [UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    omega
  have hexpLt31 : ((p >>> 10) &&& 0x1f).toNat < 31 := by
    have hlt32 : ((p >>> 10) &&& 0x1f).toNat < 32 := by rw [hexpMod]; exact Nat.mod_lt _ (by omega)
    have := uint16_exp_ne_31_of_and_ne hneInf; omega
  refine ⟨hneInf, hneNeg0, ?_, ?_, ?_⟩
  all_goals
    unfold f16ToExt; rw [hnorm]
    simp only [beq_eq_false_iff_ne.mpr hpNe0, beq_eq_false_iff_ne.mpr (by omega : ((p >>> 10) &&& 0x1f).toNat ≠ 31),
      beq_eq_false_iff_ne.mpr (by omega : ((p >>> 10) &&& 0x1f).toNat ≠ 0), Bool.false_eq_true, ↓reduceIte]
    try omega

private theorem clampExt_extMul_inf_raw_eq (s : Bool) {p : ExtF16}
    (hfin : p.isInf = false) (hmant : 1024 ≤ p.mant) (hexp : (-10 : Int) ≤ p.exp) :
    clampExt (extMul (extInf s) p) =
      clampExt (extMul { sign := s, isInf := false, mant := 1024, exp := 6 } p) := by
  have hmNe0 : p.mant ≠ 0 := by omega
  rw [show clampExt (extMul (extInf s) p) = extInf (s != p.sign) by simp [extMul, extInf, clampExt, hfin, hmNe0]]
  unfold extMul
  simp only [hfin, Bool.false_eq_true, ↓reduceIte, show (1024 == 0) = false from rfl,
    beq_eq_false_iff_ne.mpr hmNe0, Bool.or_false]
  unfold normRtaz
  have hprodGe : 1048576 ≤ 1024 * p.mant := by omega
  simp only [show (1024 * p.mant == 0) = false by simp; omega, Bool.false_eq_true, ↓reduceIte]
  let m := 1024 * p.mant
  let msb := Nat.log2 m
  have hmsbGe20 : 20 ≤ msb := Nat.le_trans (show 20 ≤ Nat.log2 1048576 by decide) (nat_log2_mono hprodGe)
  simp only [show ¬(Nat.log2 (1024 * p.mant) ≤ 10) from by change ¬(msb ≤ 10); omega, ↓reduceIte]
  have ⟨hqGe, _⟩ := round_shift_bounds (m := m) (k := msb) (by omega)
    (Nat.log2_self_le (by omega)) ((Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _))
  split
  · rename_i hq2048
    have hqShiftNe : ((m + (1 <<< (msb - 10 - 1))) >>> (msb - 10) >>> 1) ≠ 0 := by
      rw [Nat.shiftRight_eq_div_pow]; omega
    have hge6 : (6 + p.exp + ((msb - 10 : Nat) : Int) + 1) ≥ 6 := by omega
    dsimp only [msb, m] at hqShiftNe hge6
    unfold clampExt; simp [hqShiftNe, hge6]
  · have hqNe : (m + (1 <<< (msb - 10 - 1))) >>> (msb - 10) ≠ 0 := by omega
    have hge6 : (6 + p.exp + ((msb - 10 : Nat) : Int)) ≥ 6 := by omega
    dsimp only [msb, m] at hqNe hge6
    unfold clampExt; simp [hqNe, hge6]

private theorem lutTable_eval_fromConv_eq_of_valid (tbl : LutTable) (preScale u : UInt16)
    (hu : ValidFp16Bits u)
    (hSc : (preScale == 0x3c00 || (isFiniteNormF16 preScale && (preScale &&& 0x7fff) >= 0x3c00)) = true) :
    tbl.eval preScale none u true = tbl.eval preScale none u false := by
  have hxEq :
      (if true = true then
        let x0 := f16ToExt (neNorm u)
        if preScale == 0x3c00 then x0 else clampExt (extMul x0 (f16ToExt preScale))
      else
        match (none : Option UInt16) with
        | some sh =>
          let xRaw := q15ToFp16 (macAdd (biasToQ15 (neNorm u)) (biasToQ15 (neNorm sh)))
          let x0 := f16ToExt xRaw
          if preScale == 0x3c00 then x0 else clampExt (extMul x0 (f16ToExt preScale))
        | none =>
          if preScale == 0x3c00 then f16ToExt u
          else clampExt (extMul (f16ToExtRaw u) (f16ToExtRaw preScale))) =
      (if false = true then
        let x0 := f16ToExt (neNorm u)
        if preScale == 0x3c00 then x0 else clampExt (extMul x0 (f16ToExt preScale))
      else
        match (none : Option UInt16) with
        | some sh =>
          let xRaw := q15ToFp16 (macAdd (biasToQ15 (neNorm u)) (biasToQ15 (neNorm sh)))
          let x0 := f16ToExt xRaw
          if preScale == 0x3c00 then x0 else clampExt (extMul x0 (f16ToExt preScale))
        | none =>
          if preScale == 0x3c00 then f16ToExt u
          else clampExt (extMul (f16ToExtRaw u) (f16ToExtRaw preScale))) := by
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [neNorm_eq_of_valid hu]
    by_cases h1 : preScale == 0x3c00
    · simp [h1]
    · simp only [h1, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hSc
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have ⟨hpFin, hpNeNeg0, hpNotInf, hpMant, hpExp⟩ := preScale_ge_one_props hSc.1 hSc.2
      rw [f16ToExtRaw_eq_f16ToExt_of_fin_norm hpFin hpNeNeg0]
      rcases hu with rfl | rfl | rfl | ⟨huFin, huNeNeg0⟩
      · rw [show f16ToExtRaw 0x0000 = f16ToExt 0x0000 by decide]
      · rw [show f16ToExt 0x7c00 = extInf false by decide,
            show f16ToExtRaw 0x7c00 = { sign := false, isInf := false, mant := 1024, exp := 6 } by decide]
        exact clampExt_extMul_inf_raw_eq false hpNotInf hpMant hpExp
      · rw [show f16ToExt 0xfc00 = extInf true by decide,
            show f16ToExtRaw 0xfc00 = { sign := true, isInf := false, mant := 1024, exp := 6 } by decide]
        exact clampExt_extMul_inf_raw_eq true hpNotInf hpMant hpExp
      · rw [f16ToExtRaw_eq_f16ToExt_of_fin_norm huFin huNeNeg0]
  unfold LutTable.eval; rw [hxEq]

-- 6b. `convAct_bitExact_coreFp16Sem`

private theorem extractNeActOp?_lut_body {lspec : LutSpec} {actOp : NeActOpDesc}
    (h : (match buildLutTable lspec with
      | .error _ => none
      | .ok lp =>
        if !isFiniteNormF16 lp.preScaleBits then none
        else if !(match lp.inputShiftBits with | none => true | some sh => isFiniteNormF16 sh) then none
        else match decodeLutBytes lp.bytes 0 with
          | .error _ => none
          | .ok tbl => some (.generalLut tbl lp.preScaleBits lp.inputShiftBits)) = some actOp) :
    ∃ lp tbl, buildLutTable lspec = .ok lp ∧ actOp = .generalLut tbl lp.preScaleBits lp.inputShiftBits := by
  cases hB : buildLutTable lspec with
  | error _ => rw [hB] at h; cases h
  | ok lp =>
    rw [hB] at h; dsimp only at h
    cases h1 : (!isFiniteNormF16 lp.preScaleBits) with
    | true => simp [h1] at h
    | false =>
      simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
      cases h2 : (!(match lp.inputShiftBits with | none => true | some sh => isFiniteNormF16 sh)) with
      | true => simp [h2] at h
      | false =>
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
        cases h3 : decodeLutBytes lp.bytes 0 with
        | error _ => rw [h3] at h; cases h
        | ok tbl => rw [h3] at h; cases h; exact ⟨lp, tbl, rfl, rfl⟩

private theorem extractNeActOp?_lut_elim {lspec : LutSpec} {actOp : NeActOpDesc}
    (h : extractNeActOp? (.lut lspec) = some actOp) :
    actOp ≠ .relu ∧ actOp ≠ .copy ∧
    (∀ tbl preSc sh?, actOp = .generalLut tbl preSc sh? →
      ∃ lp, buildLutTable lspec = .ok lp ∧ preSc = lp.preScaleBits ∧ sh? = lp.inputShiftBits) := by
  have hGen : (match buildLutTable lspec with
      | .error _ => none
      | .ok lp =>
        if !isFiniteNormF16 lp.preScaleBits then none
        else if !(match lp.inputShiftBits with | none => true | some sh => isFiniteNormF16 sh) then none
        else match decodeLutBytes lp.bytes 0 with
          | .error _ => none
          | .ok tbl => some (.generalLut tbl lp.preScaleBits lp.inputShiftBits)) = some actOp →
      actOp ≠ .relu ∧ actOp ≠ .copy ∧
      (∀ tbl preSc sh?, actOp = .generalLut tbl preSc sh? →
        ∃ lp, buildLutTable lspec = .ok lp ∧ preSc = lp.preScaleBits ∧ sh? = lp.inputShiftBits) := by
    intro hb
    obtain ⟨lp, tbl, hB, rfl⟩ := extractNeActOp?_lut_body hb
    refine ⟨(fun hc => by cases hc), (fun hc => by cases hc), fun _ _ _ he => ?_⟩
    injection he with _ h1 h2; exact ⟨lp, hB, h1.symm, h2.symm⟩
  cases lspec with
  | relu6 => simp [extractNeActOp?] at h; subst h; exact ⟨(fun hc => by cases hc), (fun hc => by cases hc), (fun _ _ _ he => by cases he)⟩
  | abs => simp [extractNeActOp?] at h; subst h; exact ⟨(fun hc => by cases hc), (fun hc => by cases hc), (fun _ _ _ he => by cases he)⟩
  | sign => simp [extractNeActOp?] at h; subst h; exact ⟨(fun hc => by cases hc), (fun hc => by cases hc), (fun _ _ _ he => by cases he)⟩
  | clip lo hi =>
    unfold extractNeActOp? at h
    by_cases hgt : lo > hi
    · simp [hgt] at h
    · simp only [hgt, ↓reduceIte] at h
      cases hlo : floatToFiniteNormF16? lo "clip.lo" with
      | none => rw [hlo] at h; cases h
      | some loH =>
        cases hhi : floatToFiniteNormF16? hi "clip.hi" with
        | none => rw [hlo, hhi] at h; cases h
        | some hiH =>
          rw [hlo, hhi] at h; dsimp only at h
          cases hle : decide (f16Ord loH ≤ f16Ord hiH) with
          | false => simp [hle] at h
          | true =>
            simp only [hle, ↓reduceIte, Option.some.injEq] at h; subst h
            exact ⟨(fun hc => by cases hc), (fun hc => by cases hc), (fun _ _ _ he => by cases he)⟩
  | threshold a | thresholdedRelu a | clampMax a | clampMin a =>
    unfold extractNeActOp? at h
    simp only [Option.map_eq_some_iff] at h
    rcases h with ⟨v, _, rfl⟩
    exact ⟨(fun hc => by cases hc), (fun hc => by cases hc), (fun _ _ _ he => by cases he)⟩
  | _ => exact hGen h

private theorem bitExact_convAct_desc_valid {neAct : NeActSpec} {convAct : ConvActivation} {actOp : NeActOpDesc}
    (hAct : neActToConvAct neAct = some convAct)
    (hBit : isBitExactConvAct neAct = true)
    (hExt : extractNeActOp? neAct = some actOp) :
    ∃ actDesc : ConvActDesc,
      extractConvAct? convAct = some actDesc ∧
      actDesc.inputShift? = none ∧
      ∀ u : UInt16, ValidFp16Bits u → actDesc.eval u = actOp.eval u := by
  unfold isBitExactConvAct at hBit; rw [hExt] at hBit
  cases neAct with
  | copy => simp [neActToConvAct] at hAct
  | relu =>
    simp only [neActToConvAct, Option.some.injEq] at hAct; subst hAct
    simp only [extractNeActOp?, Option.some.injEq] at hExt; subst hExt
    exact ⟨.relu, rfl, rfl, fun _ _ => rfl⟩
  | lut lspec =>
    simp only [neActToConvAct, Option.some.injEq] at hAct; subst hAct
    have ⟨hNeRelu, _, _⟩ := extractNeActOp?_lut_elim hExt
    cases hOp : actOp with
    | copy => rw [hOp] at hBit; cases hBit
    | relu => exact absurd hOp hNeRelu
    | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _ =>
      exact ⟨.lut actOp, by simp [extractConvAct?, hExt, hOp], by rw [hOp]; rfl, fun _ _ => by rw [hOp]; rfl⟩
    | generalLut tbl preScale shift? =>
      rw [hOp] at hBit; cases shift? with
      | some _ => cases hBit
      | none =>
        exact ⟨.lut (.generalLut tbl preScale none), by simp [extractConvAct?, hExt, hOp], rfl,
          fun u hu => lutTable_eval_fromConv_eq_of_valid tbl preScale u hu hBit⟩

private theorem evalCoreConvVal_bitExact_act
    (kh kw sy sx : Nat) (pads : Array Nat) (groups : Nat)
    (neAct : NeActSpec) (convAct : ConvActivation)
    (x w : TensorVal UInt16) (b? : Option (TensorVal UInt16))
    (c y : TensorVal UInt16) (outTy : TensorType)
    (hAct : neActToConvAct neAct = some convAct)
    (hBit : isBitExactConvAct neAct = true)
    (hConv : evalCoreConvVal kh kw sy sx pads groups .none x w b? outTy = some [c])
    (hLut : coreFp16EvalCompute (.lut neAct) [c] [outTy] = some [y]) :
    evalCoreConvVal kh kw sy sx pads groups convAct x w b? outTy = some [y] := by
  unfold evalCoreConvVal at hConv ⊢
  cases hdt : outTy.dtype != .fp16 with
  | true => simp [hdt] at hConv
  | false =>
    cases hPair : convShapePairOk x.shape outTy.shape.toList kh kw sy sx pads groups with
    | false => simp [hdt, hPair] at hConv
    | true =>
      simp only [hdt, hPair, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hConv ⊢
      split at hConv
      · rename_i inD outD actD0 hxD hoD hAct0
        simp only [extractConvAct?, Option.some.injEq] at hAct0; subst hAct0
        cases hGeom : checkCoreConvGeom? inD outD kh kw sy sx pads groups with
        | none => simp [hGeom] at hConv
        | some geom =>
          rcases geom with ⟨pt, pl, isDw⟩
          simp only [hGeom] at hConv
          obtain ⟨hWB, hConv⟩ := ite_eq_some hConv
          simp only [effectiveConvBias?, ConvActDesc.inputShift?, ConvActDesc.eval,
            Option.some.injEq, List.cons.injEq, and_true] at hConv
          subst hConv
          dsimp only [coreFp16EvalCompute] at hLut
          simp only [hdt, Bool.false_eq_true, ↓reduceIte] at hLut
          cases hExt : extractNeActOp? neAct with
          | none => rw [hExt] at hLut; cases hLut
          | some actOp =>
            rw [hExt] at hLut
            split at hLut
            · rename_i actOp' outD' hActEq hoD'
              cases hActEq
              rcases Option.some.inj (hoD.symm.trans hoD') with rfl
              have hShapeL : ∀ t, (tensorToTensorValLogical outTy.shape.toList outD hoD t).shape = outTy.shape.toList := fun _ => rfl
              simp only [hShapeL, ↓reduceDIte, Option.some.injEq, List.cons.injEq, and_true] at hLut
              subst hLut
              obtain ⟨actDesc, hExtC, hNoShift, hEvalEq⟩ := bitExact_convAct_desc_valid hAct hBit hExt
              split
              · rename_i inD2 outD2 actDesc2 hxD2 hoD2 hExtC2
                rcases Option.some.inj (hxD.symm.trans hxD2) with rfl
                rcases Option.some.inj (hoD.symm.trans hoD2) with rfl
                rcases Option.some.inj (hExtC.symm.trans hExtC2) with rfl
                simp only [hGeom, hWB, ↓reduceIte, effectiveConvBias?, hNoShift]
                congr 2; congr 1; funext ch r col
                rw [tensorValToTensorLogical_tensorToTensorValLogical]
                exact hEvalEq _ (q15ToFp16_valid _)
              · rename_i hN; exact False.elim (hN inD outD actDesc hxD hoD hExtC)
            · cases hLut
      · cases hConv

theorem convAct_bitExact_coreFp16Sem : S_convAct_bitExact_coreFp16Sem := by
  intro kh kw sh sw pads groups hasBias neAct convAct convIns c y convTy outTy hAct hBit hTyEq hConv hLut
  subst hTyEq
  change coreFp16EvalCompute (.conv kh kw sh sw pads groups hasBias .none) convIns [convTy] = some [c] at hConv
  change coreFp16EvalCompute (.lut neAct) [c] [convTy] = some [y] at hLut
  change coreFp16EvalCompute (.conv kh kw sh sw pads groups hasBias convAct) convIns [convTy] = some [y]
  unfold coreFp16EvalCompute at hConv ⊢
  cases hasBias with
  | false =>
    rcases convIns with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩
    · cases hConv
    · cases hConv
    · exact evalCoreConvVal_bitExact_act kh kw sh sw pads groups neAct convAct x w none c y convTy hAct hBit hConv hLut
    · simp at hConv
    · cases hConv
  | true =>
    rcases convIns with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩
    · cases hConv
    · cases hConv
    · simp at hConv
    · exact evalCoreConvVal_bitExact_act kh kw sh sw pads groups neAct convAct x w (some b) c y convTy hAct hBit hConv hLut
    · cases hConv

-- 6c. `fuseConvActCore_bitExact_coreFp16Sem` (narrowed `GraphBitExactConvActs`)

private theorem ruleFuseConvAct_elim {g g' : SSAGraph CoreOp}
    (happ : ruleFuseConvAct.apply g = some g') :
    ∃ (idx : Nat) (hidx : idx < g.nodes.size) (j : Nat) (_ : j < idx) (hjSz : j < g.nodes.size)
      (neAct : NeActSpec) (convAct : ConvActivation) (inId actOutId : ValueId) (actOutTy : TensorType)
      (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool),
      (g.nodes[idx]'hidx).op = .lut neAct ∧
      (g.nodes[idx]'hidx).inputs.toList = [inId] ∧
      (g.nodes[idx]'hidx).outputs.toList = [(actOutId, actOutTy)] ∧
      neActToConvAct neAct = some convAct ∧
      convAct ≠ .none ∧
      findSoleProducerBefore g.nodes.toList idx inId = some (g.nodes[j]'hjSz) ∧
      (g.nodes[j]'hjSz).op = .conv kh kw sh sw pads groups hasBias .none ∧
      (g.nodes[j]'hjSz).outputs.toList = [(inId, actOutTy)] ∧
      isConvActQuantLegalCore g (g.nodes[j]'hjSz) convAct = true ∧
      g' = rewriteNodeInPlace g idx (.conv kh kw sh sw pads groups hasBias convAct)
        (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name) := by
  apply withGoal; intro Q hQ
  unfold ruleFuseConvAct at happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := by simpa using hidx
  rw [Nat.zero_add] at hmatch
  rw [show g.nodes.toList[idx] = g.nodes[idx]'hidx' from rfl] at hmatch
  generalize hIOp : (g.nodes[idx]'hidx').op = iop at hmatch
  generalize hIIn : (g.nodes[idx]'hidx').inputs.toList = iin at hmatch
  generalize hIOut : (g.nodes[idx]'hidx').outputs.toList = iout at hmatch
  cases iop with
  | lut neAct =>
    rcases iin with _ | ⟨inId, _ | _⟩ <;> try cases hmatch
    rcases iout with _ | ⟨⟨actOutId, actOutTy⟩, _ | _⟩ <;> try cases hmatch
    dsimp only at hmatch
    generalize hna : neActToConvAct neAct = oa at hmatch
    rcases oa with _ | convAct; · cases hmatch
    dsimp only at hmatch
    have hNeNone : convAct ≠ .none := by
      cases neAct <;> simp [neActToConvAct] at hna <;> subst hna <;> intro h <;> cases h
    obtain ⟨_, hmatch⟩ := ite_eq_some hmatch
    generalize hfp : findSoleProducerBefore g.nodes.toList idx inId = oc at hmatch
    rcases oc with _ | convNd; · cases hmatch
    dsimp only at hmatch
    obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
    have hjSz : j < g.nodes.size := by simpa using hjLen
    have hgetJ' : g.nodes[j]'hjSz = convNd := hgetJ
    generalize hJOp : convNd.op = jop at hmatch
    generalize hJOut : convNd.outputs.toList = jout at hmatch
    cases jop with
    | conv kh kw sh sw pads groups hasBias act =>
      cases act with
      | none =>
        rcases jout with _ | ⟨⟨_, midTy'⟩, _ | _⟩ <;> try cases hmatch
        dsimp only at hmatch
        obtain ⟨hcond, hmatch⟩ := ite_eq_some hmatch
        cases hmatch
        have hm : midTy' = midTy := by rw [hJOut0] at hJOut; cases hJOut; rfl
        subst midTy'
        simp only [Bool.and_eq_true] at hcond
        have hTyEq : midTy = actOutTy := tensorType_eq_of_beq_f hcond.1
        exact hQ ⟨idx, hidx', j, hjLt, hjSz, neAct, convAct, inId, actOutId, actOutTy,
          kh, kw, sh, sw, pads, groups, hasBias, hIOp, hIIn, hIOut, hna, hNeNone,
          hgetJ'.symm ▸ hfp, hgetJ'.symm ▸ hJOp, hgetJ'.symm ▸ hTyEq ▸ hJOut0,
          hgetJ'.symm ▸ hcond.2, by rw [hgetJ']⟩
      | _ => cases hmatch
    | _ => cases hmatch
  | _ => cases hmatch

private theorem applyRewrites_single_ind {Op : Type} (r : RewriteRule Op)
    (P : SSAGraph Op → Prop) (R : SSAGraph Op → SSAGraph Op → Prop)
    (hRRefl : ∀ g, R g g)
    (hRTrans : ∀ g1 g2 g3, R g1 g2 → R g2 g3 → R g1 g3)
    (hStepP : ∀ g g', P g → r.apply g = some g' → P g')
    (hStepR : ∀ g g', P g → r.apply g = some g' → R g g')
    (fuel : Nat) (g : SSAGraph Op) (hP : P g) :
    P (applyRewrites fuel [r] g) ∧ R g (applyRewrites fuel [r] g) := by
  induction fuel generalizing g with
  | zero => exact ⟨hP, hRRefl g⟩
  | succ f ih =>
    unfold applyRewrites applyFirstRule
    cases happ : r.apply g with
    | none => exact ⟨hP, hRRefl g⟩
    | some g1 =>
      have ⟨hP', hR2⟩ := ih g1 (hStepP g g1 hP happ)
      exact ⟨hP', hRTrans g g1 _ (hStepR g g1 hP happ) hR2⟩

private theorem ruleFuseConvAct_preserves_bitExact {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactConvActs g)
    (happ : ruleFuseConvAct.apply g = some g') :
    GraphBitExactConvActs g' := by
  obtain ⟨fIdx, hfIdx, j0, _, hj0Sz, _, convAct0, _, _, _, kh0, kw0, sh0, sw0, pads0, groups0, hasBias0,
    _, _, _, _, hConvActNeNone, _, _, _, _, rfl⟩ := ruleFuseConvAct_elim happ
  intro k hk neAct inId convNd kh kw sh sw pads groups hasBias hOp hIn hFus hProd hConvOp
  have hkSz : k < g.nodes.size := by simpa [rewriteNodeInPlace] using hk
  have hgetK := rewriteNodeInPlace_getElem g fIdx (.conv kh0 kw0 sh0 sw0 pads0 groups0 hasBias0 convAct0)
    (g.nodes[j0]'hj0Sz).inputs (some (g.nodes[j0]'hj0Sz).name) hk
  by_cases hke : fIdx = k
  · subst hke; simp only [↓reduceIte] at hgetK; rw [hgetK] at hOp; cases hOp
  · simp only [hke, ↓reduceIte] at hgetK
    have hProdG := findSoleProducerBefore_rewriteNodeInPlace_of_ne hwf hProd fun _ hEq => by
      rw [hEq] at hConvOp; exact hConvActNeNone (by injection hConvOp)
    exact hBit k hkSz neAct inId convNd kh kw sh sw pads groups hasBias
      (hgetK ▸ hOp) (hgetK ▸ hIn) hFus hProdG hConvOp

private theorem ruleFuseConvAct_bitExact_sem {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactConvActs g)
    (happ : ruleFuseConvAct.apply g = some g') :
    SemRefines coreFp16Sem g g' := by
  obtain ⟨idx, hidx, j, hjLt, hjSz, neAct, convAct, inId, actOutId, actOutTy,
    kh, kw, sh, sw, pads, groups, hasBias, hIOp, hIIn, hIOut, hna, _, hfp, hJOp, hJOut, _, rfl⟩ :=
    ruleFuseConvAct_elim happ
  have hBitAct : isBitExactConvAct neAct = true :=
    hBit idx hidx neAct inId (g.nodes[j]'hjSz) kh kw sh sw pads groups hasBias
      hIOp hIIn (by rw [hna]; simp) hfp hJOp
  apply rewriteNodeInPlace_preservesSem coreFp16Sem hidx
    (.conv kh kw sh sw pads groups hasBias convAct) (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name)
  intro env envIdx envAfter _ hevPre hevI
  obtain ⟨convIns, c, hluJ, hEnvIn, hopJ⟩ :=
    evalNodes_take_node_at_j coreFp16Sem hwf hjLt hidx hJOut hevPre
  rw [hJOp] at hopJ
  obtain ⟨lutIns, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
  rw [hIIn] at hluI; rw [hIOp] at hopI
  simp only [lookupAll, hEnvIn, Option.some.injEq] at hluI; subst hluI
  exact evalNode_singleOut_intro (by simpa using hIOut) hluJ
    (convAct_bitExact_coreFp16Sem kh kw sh sw pads groups hasBias
      neAct convAct convIns c y actOutTy actOutTy hna hBitAct rfl hopJ hopI) hsmI

theorem fuseConvActCore_bitExact_coreFp16Sem : S_fuseConvActCore_bitExact_coreFp16Sem := by
  intro g hwf hBit
  rw [show (fuseConvActCore g).1 = dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvAct] g) by
    unfold fuseConvActCore; dsimp only; rw [applyRewritesCounted_fst]]
  have ⟨⟨hwf1, _⟩, hsem1⟩ := applyRewrites_single_ind ruleFuseConvAct
    (fun g => WellFormed g ∧ GraphBitExactConvActs g) (SemRefines coreFp16Sem)
    (fun _ _ _ h => h) (fun _ _ _ h1 h2 env outs hout => h2 env outs (h1 env outs hout))
    (fun g0 g1 hP happ => ⟨ruleFuseConvAct_preservesWF g0 g1 hP.1 happ, ruleFuseConvAct_preserves_bitExact hP.1 hP.2 happ⟩)
    (fun _ _ hP happ => ruleFuseConvAct_bitExact_sem hP.1 hP.2 happ)
    (g.nodes.size + 1) g ⟨hwf, hBit⟩
  exact fun env outs hout => evalGraph_dce coreFp16Sem _ hwf1 env outs (hsem1 env outs hout)

-- 6d. `matmulTranspose4D_bitExact_coreFp16Sem`

private theorem evalTranspose_0132_pos_4D {α : Type} {h r c : Nat} {orig tT : TensorVal α}
    (hSh : orig.shape = [1, h, r, c]) (hTr : evalTranspose #[0, 1, 3, 2] orig = some tT) :
    0 < h ∧ 0 < r ∧ 0 < c := by
  have ⟨_, _, hAll⟩ := evalTranspose_shape_eq hTr
  simp only [hSh, List.all_cons, List.all_nil, Bool.and_eq_true, Bool.and_true, decide_eq_true_eq] at hAll
  exact ⟨hAll.2.1, hAll.2.2.1, hAll.2.2.2⟩

private theorem parseCoreMatmulModeLogical_4D (trA trB : Bool) (scaleBits : UInt16)
    (aD bD outD : Vane.Pe.TensorDims) :
    parseCoreMatmulModeLogical? trA trB scaleBits
      [1, aD.c, aD.h, aD.w] [1, bD.c, bD.h, bD.w] [1, outD.c, outD.h, outD.w] aD bD outD =
    parseCoreMatmulMode? trA trB scaleBits aD bD outD := by
  unfold parseCoreMatmulModeLogical? parseCoreMatmulMode?
  cases (!f16IsFinite scaleBits || (scaleBits &&& 0x7fff) == 0) with
  | true => rfl
  | false =>
    dsimp only
    cases (decide (aD.c == bD.c) && decide (bD.c == outD.c) &&
      decide ((if trA then aD.w else aD.h) == outD.h) &&
      decide ((if trA then aD.h else aD.w) == (if trB then bD.w else bD.h)) &&
      decide ((if trB then bD.h else bD.w) == outD.w)) <;> rfl

private theorem parseCoreMatmulMode?_4D_exact (trA trB : Bool) (scaleBits : UInt16) (h m k n : Nat) :
    parseCoreMatmulMode? trA trB scaleBits
      (if trA then { c := h, h := k, w := m } else { c := h, h := m, w := k })
      (if trB then { c := h, h := n, w := k } else { c := h, h := k, w := n })
      { c := h, h := m, w := n } =
    if !f16IsFinite scaleBits || (scaleBits &&& 0x7fff) == 0 then none
    else if (decide (h > 0) && decide (h ≤ 65535) && decide (m > 0) && decide (m ≤ 2048) &&
             decide (k > 0) && decide (k ≤ 65535) && decide (n > 0) && decide (n ≤ 65535) &&
             decide (Vane.Binary.alignUp (2 * k) 64 ≤ 0x10000) &&
             (!trA || decide (k ≤ 128)) && (!trB || decide (n ≤ 128))) then
      some (true, h, m, k, n)
    else none := by
  unfold parseCoreMatmulMode?
  cases (!f16IsFinite scaleBits || (scaleBits &&& 0x7fff) == 0) <;> cases trA <;> cases trB <;>
    simp only [Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self, Bool.or_true,
      Bool.true_and, Bool.not_false, Bool.not_true, Bool.false_or, Bool.true_or]

private theorem evalCoreMatmulVal_4D_eq_none_of_out {trA trB : Bool} {scaleBits : UInt16}
    {a b : TensorVal UInt16} {outTy : TensorType}
    (ho : logicalToDims? outTy.shape.toList = none) :
    evalCoreMatmulVal trA trB scaleBits a b outTy = none := by
  unfold evalCoreMatmulVal
  cases (outTy.dtype != .fp16) with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i _ _ _ _ _ hOut; rw [ho] at hOut; cases hOut
    · rfl

private theorem evalCoreMatmulVal_4D_eq {trA trB : Bool} {scaleBits : UInt16}
    {a b : TensorVal UInt16} {outTy : TensorType}
    (hdt : (outTy.dtype != .fp16) = false)
    {aD bD outD : Vane.Pe.TensorDims}
    (haD : logicalToDims? a.shape = some aD)
    (hbD : logicalToDims? b.shape = some bD)
    (hoD : logicalToDims? outTy.shape.toList = some outD)
    (haSh : a.shape = [1, aD.c, aD.h, aD.w])
    (hbSh : b.shape = [1, bD.c, bD.h, bD.w])
    (hoSh : outTy.shape.toList = [1, outD.c, outD.h, outD.w])
    {opt : Option (Nat × Nat × Nat × Nat)}
    (hMode : parseCoreMatmulMode? trA trB scaleBits aD bD outD =
      opt.map fun p => (true, p.1, p.2.1, p.2.2.1, p.2.2.2)) :
    evalCoreMatmulVal trA trB scaleBits a b outTy =
      opt.map fun p => [tensorToTensorValLogical outTy.shape.toList outD hoD fun ch r col =>
        let ta := tensorValToTensorLogical aD a haD
        let tb := tensorValToTensorLogical bD b hbD
        let normA : Bool := (true && aD.h != 1) || trA
        let normB : Bool := (true && bD.h != 1) || trB
        let readA (bi mi ki : Nat) : UInt16 :=
          let rr := if trA then ki else mi
          let cc := if trA then mi else ki
          let v := if hc : bi < aD.c ∧ rr < aD.h ∧ cc < aD.w then ta ⟨bi, hc.1⟩ ⟨rr, hc.2.1⟩ ⟨cc, hc.2.2⟩ else 0
          if normA then neNorm v else v
        let readB (bi ki ni : Nat) : UInt16 :=
          let rr := if trB then ni else ki
          let cc := if trB then ki else ni
          let v := if hc : bi < bD.c ∧ rr < bD.h ∧ cc < bD.w then tb ⟨bi, hc.1⟩ ⟨rr, hc.2.1⟩ ⟨cc, hc.2.2⟩ else 0
          if normB then neNorm v else v
        evalNeMatmulCell p.2.2.1 scaleBits (readA ch.val r.val) (fun ki => readB ch.val ki col.val)] := by
  unfold evalCoreMatmulVal; simp only [hdt, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i aD' bD' outD' hA' hB' hOut'
    rcases Option.some.inj (haD.symm.trans hA') with rfl
    rcases Option.some.inj (hbD.symm.trans hB') with rfl
    rcases Option.some.inj (hoD.symm.trans hOut') with rfl
    have hML : parseCoreMatmulModeLogical? trA trB scaleBits a.shape b.shape outTy.shape.toList aD bD outD =
        parseCoreMatmulMode? trA trB scaleBits aD bD outD :=
      haSh.symm ▸ hbSh.symm ▸ hoSh.symm ▸ parseCoreMatmulModeLogical_4D trA trB scaleBits aD bD outD
    rw [hML, hMode]
    cases opt with
    | none => rfl
    | some p => simp only [Option.map_some, ↓reduceIte]
  · rename_i hN; exact False.elim (hN aD bD outD haD hbD hoD)

private theorem parseCoreMatmulMode?_4D_some {trA trB : Bool} {scaleBits : UInt16} {h m k n : Nat}
    {res : Bool × Nat × Nat × Nat × Nat}
    (hMode : parseCoreMatmulMode? trA trB scaleBits
      (if trA then { c := h, h := k, w := m } else { c := h, h := m, w := k })
      (if trB then { c := h, h := n, w := k } else { c := h, h := k, w := n })
      { c := h, h := m, w := n } = some res) :
    res = (true, h, m, k, n) := by
  rw [parseCoreMatmulMode?_4D_exact] at hMode
  obtain ⟨_, hMode⟩ := ite_false_eq_some hMode
  obtain ⟨_, hMode⟩ := ite_eq_some hMode
  exact (Option.some.inj hMode).symm

theorem matmulTranspose4D_bitExact_coreFp16Sem : S_matmulTranspose4D_bitExact_coreFp16Sem := by
  constructor
  · intro trA scaleBits h m k n a origB bT outTy hkGt1 hnLe128 haSh hbSh houtSh hTr
    obtain ⟨bT', hTr', hEqT⟩ := Option.map_eq_some_iff.mp hTr; cases (List.cons.inj hEqT).1
    change evalCoreMatmulVal trA false scaleBits a bT outTy = evalCoreMatmulVal trA true scaleBits a origB outTy
    obtain ⟨hhPos, hnPos, hkPos⟩ := evalTranspose_0132_pos_4D hbSh hTr'
    obtain ⟨hbTSh, hbTData⟩ := evalTranspose_0132_data_poly hhPos hnPos hkPos hbSh hTr'
    cases hdt : outTy.dtype != .fp16 with
    | true => unfold evalCoreMatmulVal; simp [hdt]
    | false =>
      have hoShL : outTy.shape.toList = [1, h, m, n] := by rw [houtSh]
      by_cases hmPos : 0 < m
      · let aDims : Vane.Pe.TensorDims := if trA then { c := h, h := k, w := m } else { c := h, h := m, w := k }
        let bTDims : Vane.Pe.TensorDims := { c := h, h := k, w := n }
        let bDims : Vane.Pe.TensorDims := { c := h, h := n, w := k }
        let oDims : Vane.Pe.TensorDims := { c := h, h := m, w := n }
        have haEq : a.shape = [1, aDims.c, aDims.h, aDims.w] := by rw [haSh]; cases trA <;> rfl
        have haD : logicalToDims? a.shape = some aDims :=
          haEq ▸ logicalToDims_of_4D (d := aDims) (by cases trA <;> simp only [aDims, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨hhPos, by omega, by omega⟩)
        have hbTD : logicalToDims? bT.shape = some bTDims := hbTSh ▸ logicalToDims_of_4D (d := bTDims) ⟨hhPos, hkPos, hnPos⟩
        have hbD : logicalToDims? origB.shape = some bDims := hbSh ▸ logicalToDims_of_4D (d := bDims) ⟨hhPos, hnPos, hkPos⟩
        have hoD : logicalToDims? outTy.shape.toList = some oDims := hoShL ▸ logicalToDims_of_4D (d := oDims) ⟨hhPos, hmPos, hnPos⟩
        have hModeEq : parseCoreMatmulMode? trA false scaleBits aDims bTDims oDims =
            parseCoreMatmulMode? trA true scaleBits aDims bDims oDims := by
          have hF := parseCoreMatmulMode?_4D_exact trA false scaleBits h m k n
          have hT := parseCoreMatmulMode?_4D_exact trA true scaleBits h m k n
          simp only [Bool.false_eq_true, ↓reduceIte] at hF hT
          dsimp only [aDims, bTDims, bDims, oDims]; rw [hF, hT]; simp [hnLe128]
        cases hMode : parseCoreMatmulMode? trA true scaleBits aDims bDims oDims with
        | none =>
          rw [evalCoreMatmulVal_4D_eq hdt haD hbTD hoD haEq hbTSh hoShL (opt := none) (hModeEq.trans hMode),
              evalCoreMatmulVal_4D_eq hdt haD hbD hoD haEq hbSh hoShL (opt := none) hMode]
          simp only [Option.map_none]
        | some res =>
          obtain rfl := parseCoreMatmulMode?_4D_some hMode
          rw [evalCoreMatmulVal_4D_eq hdt haD hbTD hoD haEq hbTSh hoShL (opt := some (h, m, k, n)) (hModeEq.trans hMode),
              evalCoreMatmulVal_4D_eq hdt haD hbD hoD haEq hbSh hoShL (opt := some (h, m, k, n)) hMode]
          simp only [Option.map_some]
          refine congrArg (fun t => some [tensorToTensorValLogical outTy.shape.toList oDims hoD t]) ?_
          funext ch r col; congr 1; funext ki
          rw [show ((true && bTDims.h != 1) || false) = ((true && bDims.h != 1) || true) by simp [bTDims, show (k != 1) = true by simp; omega]]
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hc : ch.val < h ∧ ki < k ∧ col.val < n
          · simp only [bTDims, bDims, hc, and_self, ↓reduceDIte, tensorValToTensorLogical]
            rw [hbTData ⟨ch.val, hc.1⟩ ⟨ki, hc.2.1⟩ ⟨col.val, hc.2.2⟩]
          · simp only [bTDims, bDims, hc, show ¬(ch.val < h ∧ col.val < n ∧ ki < k) from fun h2 => hc ⟨h2.1, h2.2.2, h2.2.1⟩, ↓reduceDIte]
      · have hoNone : logicalToDims? outTy.shape.toList = none := by rw [hoShL]; unfold logicalToDims?; simp [hmPos]
        rw [evalCoreMatmulVal_4D_eq_none_of_out hoNone, evalCoreMatmulVal_4D_eq_none_of_out hoNone]
  · intro trB scaleBits h m k n origA aT b outTy hmGt1 hkLe128 haSh hbSh houtSh hTr
    obtain ⟨aT', hTr', hEqT⟩ := Option.map_eq_some_iff.mp hTr; cases (List.cons.inj hEqT).1
    change evalCoreMatmulVal false trB scaleBits aT b outTy = evalCoreMatmulVal true trB scaleBits origA b outTy
    obtain ⟨hhPos, hkPos, hmPos⟩ := evalTranspose_0132_pos_4D haSh hTr'
    obtain ⟨haTSh, haTData⟩ := evalTranspose_0132_data_poly hhPos hkPos hmPos haSh hTr'
    cases hdt : outTy.dtype != .fp16 with
    | true => unfold evalCoreMatmulVal; simp [hdt]
    | false =>
      have hoShL : outTy.shape.toList = [1, h, m, n] := by rw [houtSh]
      by_cases hnPos : 0 < n
      · let aTDims : Vane.Pe.TensorDims := { c := h, h := m, w := k }
        let aDims : Vane.Pe.TensorDims := { c := h, h := k, w := m }
        let bDims : Vane.Pe.TensorDims := if trB then { c := h, h := n, w := k } else { c := h, h := k, w := n }
        let oDims : Vane.Pe.TensorDims := { c := h, h := m, w := n }
        have hbEq : b.shape = [1, bDims.c, bDims.h, bDims.w] := by rw [hbSh]; cases trB <;> rfl
        have haTD : logicalToDims? aT.shape = some aTDims := haTSh ▸ logicalToDims_of_4D (d := aTDims) ⟨hhPos, hmPos, hkPos⟩
        have haD : logicalToDims? origA.shape = some aDims := haSh ▸ logicalToDims_of_4D (d := aDims) ⟨hhPos, hkPos, hmPos⟩
        have hbD : logicalToDims? b.shape = some bDims :=
          hbEq ▸ logicalToDims_of_4D (d := bDims) (by cases trB <;> simp only [bDims, Bool.false_eq_true, ↓reduceIte] <;> exact ⟨hhPos, by omega, by omega⟩)
        have hoD : logicalToDims? outTy.shape.toList = some oDims := hoShL ▸ logicalToDims_of_4D (d := oDims) ⟨hhPos, hmPos, hnPos⟩
        have hModeEq : parseCoreMatmulMode? false trB scaleBits aTDims bDims oDims =
            parseCoreMatmulMode? true trB scaleBits aDims bDims oDims := by
          have hF := parseCoreMatmulMode?_4D_exact false trB scaleBits h m k n
          have hT := parseCoreMatmulMode?_4D_exact true trB scaleBits h m k n
          simp only [Bool.false_eq_true, ↓reduceIte] at hF hT
          dsimp only [aTDims, aDims, bDims, oDims]; rw [hF, hT]; simp [hkLe128]
        cases hMode : parseCoreMatmulMode? true trB scaleBits aDims bDims oDims with
        | none =>
          rw [evalCoreMatmulVal_4D_eq hdt haTD hbD hoD haTSh hbEq hoShL (opt := none) (hModeEq.trans hMode),
              evalCoreMatmulVal_4D_eq hdt haD hbD hoD haSh hbEq hoShL (opt := none) hMode]
          simp only [Option.map_none]
        | some res =>
          obtain rfl := parseCoreMatmulMode?_4D_some hMode
          rw [evalCoreMatmulVal_4D_eq hdt haTD hbD hoD haTSh hbEq hoShL (opt := some (h, m, k, n)) (hModeEq.trans hMode),
              evalCoreMatmulVal_4D_eq hdt haD hbD hoD haSh hbEq hoShL (opt := some (h, m, k, n)) hMode]
          simp only [Option.map_some]
          refine congrArg (fun t => some [tensorToTensorValLogical outTy.shape.toList oDims hoD t]) ?_
          funext ch r col; congr 2; funext ki
          rw [show ((true && aTDims.h != 1) || false) = ((true && aDims.h != 1) || true) by simp [aTDims, show (m != 1) = true by simp; omega]]
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hc : ch.val < h ∧ r.val < m ∧ ki < k
          · simp only [aTDims, aDims, hc, and_self, ↓reduceDIte, tensorValToTensorLogical]
            rw [haTData ⟨ch.val, hc.1⟩ ⟨r.val, hc.2.1⟩ ⟨ki, hc.2.2⟩]
          · simp only [aTDims, aDims, hc, show ¬(ch.val < h ∧ ki < k ∧ r.val < m) from fun h2 => hc ⟨h2.1, h2.2.2, h2.2.1⟩, ↓reduceDIte]
      · have hoNone : logicalToDims? outTy.shape.toList = none := by rw [hoShL]; unfold logicalToDims?; simp [hnPos]
        rw [evalCoreMatmulVal_4D_eq_none_of_out hoNone, evalCoreMatmulVal_4D_eq_none_of_out hoNone]

-- 6e. Whole-Graph `fuseMatmulTranspose4D_bitExact_coreFp16Sem` & Upgraded E2E Concurrent HWX Composition

private theorem valueType?_rewriteNodeInPlace {Op : Type} (g : SSAGraph Op) (fIdx : Nat)
    (newOp : Op) (newInputs : Array ValueId) (newName? : Option String) (v : ValueId) :
    (rewriteNodeInPlace g fIdx newOp newInputs newName?).valueType? v = g.valueType? v := by
  unfold SSAGraph.valueType? rewriteNodeInPlace; dsimp only
  cases g.inputs.find? (fun e => e.1 == v) with
  | some _ => rfl
  | none =>
    rw [← Array.findSome?_toList, ← Array.findSome?_toList]
    have haux : ∀ (l1 l2 : List (IRNode Op)), l1.length = l2.length →
        (∀ i (h1 : i < l1.length) (h2 : i < l2.length), l1[i].outputs = l2[i].outputs) →
        l1.findSome? (fun nd => (nd.outputs.find? fun o => o.1 == v).map Prod.snd) =
        l2.findSome? (fun nd => (nd.outputs.find? fun o => o.1 == v).map Prod.snd) := by
      intro l1; induction l1 with
      | nil => intro l2 hlen _; cases l2 with | nil => rfl | cons _ _ => simp at hlen
      | cons a1 r1 ih =>
        intro l2 hlen hall; cases l2 with
        | nil => simp at hlen
        | cons a2 r2 =>
          have h0 : a1.outputs = a2.outputs := hall 0 (by simp) (by simp)
          simp only [List.findSome?_cons]; rw [h0]
          cases (a2.outputs.find? fun o => o.1 == v).map Prod.snd with
          | some _ => rfl
          | none => exact ih r2 (by simpa using hlen) (fun i h1 h2 => hall (i + 1) (by simp; omega) (by simp; omega))
    apply haux _ _ (by simp)
    intro i _ h2
    have hiSz : i < g.nodes.size := by simpa using h2
    change ((g.nodes.modify fIdx _)[i]'(by simp [hiSz])).outputs = g.nodes[i].outputs
    rw [Array.getElem_modify]; split <;> rfl

private theorem dce_preserves_bitExactMatmul4D {g : SSAGraph CoreOp} (hwf : WellFormed g)
    (hBit : GraphBitExactMatmul4D g) : GraphBitExactMatmul4D (dce g) := by
  intro k hk trA trB scaleBits aId bId outId outTy aTy bTy hOp hIn hOut haTy hbTy
  have hsub : (dce g).nodes.toList.Sublist g.nodes.toList := dceNodes_sublist_f _ _
  have haTyG := valueType?_dce_eq hwf haTy
  have hbTyG := valueType?_dce_eq hwf hbTy
  have hLift : ∀ {vId : ValueId} {trNd : IRNode CoreOp},
      findSoleProducerBefore (dce g).nodes.toList k vId = some trNd →
      ∃ (k' : Nat) (hk'Sz : k' < g.nodes.size), g.nodes[k']'hk'Sz = (dce g).nodes[k]'hk ∧
        findSoleProducerBefore g.nodes.toList k' vId = some trNd := by
    intro vId trNd hfp
    obtain ⟨j, hjLt, _, _, hgetJ, hJOut⟩ := findSoleProducerBefore_some hfp
    obtain ⟨j', k', hjk', hk'Len, heqJ, heqK⟩ := sublist_lift_pair hsub hjLt (by simpa using hk)
    have hk'Sz : k' < g.nodes.size := by simpa using hk'Len
    have hj'Sz : j' < g.nodes.size := by omega
    have hndJ : g.nodes[j']'hj'Sz = trNd := heqJ.trans hgetJ
    exact ⟨k', hk'Sz, heqK, by rw [← hndJ]; exact findSoleProducerBefore_of_unique hwf hjk' hj'Sz (hndJ.symm ▸ hJOut)⟩
  constructor
  · intro trNd perm origAId origATy hTrAF hfp hTrOp hTrIn hOrigTy
    obtain ⟨k', hk'Sz, hndK, hfpG⟩ := hLift hfp
    exact (hBit k' hk'Sz trA trB scaleBits aId bId outId outTy aTy bTy
      (hndK.symm ▸ hOp) (hndK.symm ▸ hIn) (hndK.symm ▸ hOut) haTyG hbTyG).1
      trNd perm origAId origATy hTrAF hfpG hTrOp hTrIn (valueType?_dce_eq hwf hOrigTy)
  · intro trNd perm origBId origBTy hTrBF hfp hTrOp hTrIn hOrigTy
    obtain ⟨k', hk'Sz, hndK, hfpG⟩ := hLift hfp
    exact (hBit k' hk'Sz trA trB scaleBits aId bId outId outTy aTy bTy
      (hndK.symm ▸ hOp) (hndK.symm ▸ hIn) (hndK.symm ▸ hOut) haTyG hbTyG).2
      trNd perm origBId origBTy hTrBF hfpG hTrOp hTrIn (valueType?_dce_eq hwf hOrigTy)

private theorem rewriteNodeInPlace_bitExactMatmul4D_ne {g : SSAGraph CoreOp} (hwf : WellFormed g)
    (hBit : GraphBitExactMatmul4D g) {fIdx : Nat} {newOp : CoreOp} {newIns : Array ValueId}
    {newName? : Option String} (hNotTr : ∀ p, newOp ≠ .transpose p)
    {k : Nat} (hk : k < (rewriteNodeInPlace g fIdx newOp newIns newName?).nodes.size)
    (hne : fIdx ≠ k) {trA trB scaleBits aId bId outId outTy aTy bTy}
    (hOp : ((rewriteNodeInPlace g fIdx newOp newIns newName?).nodes[k]'hk).op = .matmul trA trB scaleBits)
    (hIn : ((rewriteNodeInPlace g fIdx newOp newIns newName?).nodes[k]'hk).inputs.toList = [aId, bId])
    (hOut : ((rewriteNodeInPlace g fIdx newOp newIns newName?).nodes[k]'hk).outputs.toList = [(outId, outTy)])
    (haTy : (rewriteNodeInPlace g fIdx newOp newIns newName?).valueType? aId = some aTy)
    (hbTy : (rewriteNodeInPlace g fIdx newOp newIns newName?).valueType? bId = some bTy) :
    (∀ trNd perm origAId origATy, trA = false →
      findSoleProducerBefore (rewriteNodeInPlace g fIdx newOp newIns newName?).nodes.toList k aId = some trNd →
      trNd.op = .transpose perm → trNd.inputs.toList = [origAId] →
      (rewriteNodeInPlace g fIdx newOp newIns newName?).valueType? origAId = some origATy →
      perm = #[0, 1, 3, 2] ∧ ∃ h m k' n, m > 1 ∧ k' ≤ 128 ∧ origATy.shape = #[1, h, k', m] ∧
        aTy.shape = #[1, h, m, k'] ∧ bTy.shape = (if trB then #[1, h, n, k'] else #[1, h, k', n]) ∧ outTy.shape = #[1, h, m, n]) ∧
    (∀ trNd perm origBId origBTy, trB = false →
      findSoleProducerBefore (rewriteNodeInPlace g fIdx newOp newIns newName?).nodes.toList k bId = some trNd →
      trNd.op = .transpose perm → trNd.inputs.toList = [origBId] →
      (rewriteNodeInPlace g fIdx newOp newIns newName?).valueType? origBId = some origBTy →
      perm = #[0, 1, 3, 2] ∧ ∃ h m k' n, k' > 1 ∧ n ≤ 128 ∧
        aTy.shape = (if trA then #[1, h, k', m] else #[1, h, m, k']) ∧ origBTy.shape = #[1, h, n, k'] ∧
        bTy.shape = #[1, h, k', n] ∧ outTy.shape = #[1, h, m, n]) := by
  have hkSz : k < g.nodes.size := by simpa [rewriteNodeInPlace] using hk
  rw [valueType?_rewriteNodeInPlace] at haTy hbTy
  have hgetK := rewriteNodeInPlace_getElem g fIdx newOp newIns newName? hk
  simp only [hne, ↓reduceIte] at hgetK
  have hK := hBit k hkSz trA trB scaleBits aId bId outId outTy aTy bTy (hgetK ▸ hOp) (hgetK ▸ hIn) (hgetK ▸ hOut) haTy hbTy
  exact ⟨fun trNd perm origAId origATy hTrAF hfp hTrOp hTrIn hOrigTy =>
      hK.1 trNd perm origAId origATy hTrAF
        (findSoleProducerBefore_rewriteNodeInPlace_of_ne hwf hfp fun _ hEq => hNotTr perm (by rw [hEq] at hTrOp; exact hTrOp))
        hTrOp hTrIn (valueType?_rewriteNodeInPlace .. ▸ hOrigTy),
    fun trNd perm origBId origBTy hTrBF hfp hTrOp hTrIn hOrigTy =>
      hK.2 trNd perm origBId origBTy hTrBF
        (findSoleProducerBefore_rewriteNodeInPlace_of_ne hwf hfp fun _ hEq => hNotTr perm (by rw [hEq] at hTrOp; exact hTrOp))
        hTrOp hTrIn (valueType?_rewriteNodeInPlace .. ▸ hOrigTy)⟩

private theorem ruleFuseConvAct_preserves_bitExactMatmul4D {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (happ : ruleFuseConvAct.apply g = some g') : GraphBitExactMatmul4D g' := by
  obtain ⟨fIdx, _, j0, _, hj0Sz, _, convAct0, _, _, _, kh0, kw0, sh0, sw0, pads0, groups0, hasBias0,
    _, _, _, _, _, _, _, _, _, rfl⟩ := ruleFuseConvAct_elim happ
  intro k hk trA trB scaleBits aId bId outId outTy aTy bTy hOp hIn hOut haTy hbTy
  by_cases hke : fIdx = k
  · subst hke
    have hgetK := rewriteNodeInPlace_getElem g fIdx (.conv kh0 kw0 sh0 sw0 pads0 groups0 hasBias0 convAct0)
      (g.nodes[j0]'hj0Sz).inputs (some (g.nodes[j0]'hj0Sz).name) hk
    simp only [↓reduceIte] at hgetK; rw [hgetK] at hOp; cases hOp
  · exact rewriteNodeInPlace_bitExactMatmul4D_ne hwf hBit (fun _ hc => by cases hc) hk hke hOp hIn hOut haTy hbTy

private theorem fuseConvActCore_preserves_bitExactMatmul4D (g : SSAGraph CoreOp)
    (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g) :
    GraphBitExactMatmul4D (fuseConvActCore g).1 := by
  rw [show (fuseConvActCore g).1 = dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvAct] g) by
    unfold fuseConvActCore; dsimp only; rw [applyRewritesCounted_fst]]
  have ⟨⟨hwf1, hBit1⟩, _⟩ := applyRewrites_single_ind ruleFuseConvAct
    (fun g => WellFormed g ∧ GraphBitExactMatmul4D g) (fun _ _ => True)
    (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun g0 g1 hP happ => ⟨ruleFuseConvAct_preservesWF g0 g1 hP.1 happ, ruleFuseConvAct_preserves_bitExactMatmul4D hP.1 hP.2 happ⟩)
    (fun _ _ _ _ => trivial) (g.nodes.size + 1) g ⟨hwf, hBit⟩
  exact dce_preserves_bitExactMatmul4D hwf1 hBit1

private theorem fuseMatmulTransposeStep_preserves_bitExactMatmul4D {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) : GraphBitExactMatmul4D g' := by
  obtain ⟨fIdx, hfIdx, trA0, trB0, scaleBits0, aId0, bId0, outId0, outTy0, aTy0, bTy0,
    hIOp, hIIn, hIOut, haTy0, hbTy0, hSides⟩ := fuseMatmulTransposeStep_elim hwf h
  rcases hSides with ⟨rfl, j0, hj0Lt, hj0Sz, perm0, newA, hJ0Op, hJ0In, hJ0Out, _, rfl⟩ |
                     ⟨rfl, j0, hj0Lt, hj0Sz, perm0, newB, hJ0Op, hJ0In, hJ0Out, _, rfl⟩
  · have hwfR := matmulTranspose_rewrite_wf hwf hfIdx hj0Lt hj0Sz (.matmul true trB0 scaleBits0) newA bId0
      (Or.inr (by rw [hJ0In]; simp)) (Or.inl (by rw [hIIn]; simp))
    apply dce_preserves_bitExactMatmul4D hwfR
    intro k hk trA trB scaleBits aId bId outId outTy aTy bTy hOp hIn hOut haTy hbTy
    by_cases hke : fIdx = k
    · subst hke
      rw [valueType?_rewriteNodeInPlace] at haTy hbTy
      have hgetK := rewriteNodeInPlace_getElem g fIdx (.matmul true trB0 scaleBits0) #[newA, bId0] none hk
      simp only [↓reduceIte] at hgetK; rw [hgetK] at hOp hIn hOut
      injection hOp with hTrAEq hTrBEq hScEq; subst hTrAEq hTrBEq hScEq
      simp only [List.cons.injEq, and_true] at hIn; rcases hIn with ⟨rfl, rfl⟩
      rw [hIOut] at hOut; simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hOut; rcases hOut with ⟨rfl, rfl⟩
      rw [hbTy0] at hbTy; cases hbTy
      refine ⟨(fun _ _ _ _ hF => nomatch hF), fun trNd perm origBId origBTy hTrBF hfp hTrOp hTrIn hOrigTy => ?_⟩
      rw [valueType?_rewriteNodeInPlace] at hOrigTy
      have hfpBG := findSoleProducerBefore_rewriteNodeInPlace_of_ne hwf hfp fun _ hEq => by rw [hEq] at hTrOp; cases hTrOp
      have hB0 := hBit fIdx hfIdx false trB0 scaleBits0 aId0 bId0 outId0 outTy0 aTy0 bTy0 hIOp hIIn hIOut haTy0 hbTy0
      rcases hB0.1 (g.nodes[j0]'hj0Sz) perm0 newA aTy rfl (findSoleProducerBefore_of_unique hwf hj0Lt hj0Sz hJ0Out) hJ0Op hJ0In haTy with
        ⟨_, h1, m1, k1, n1, _, _, hOrigASh, hATy1, _, _⟩
      rcases hB0.2 trNd perm origBId origBTy hTrBF hfpBG hTrOp hTrIn hOrigTy with
        ⟨hPermB, h2, m2, k2, n2, hk2Gt, hn2Le, hATy2, hOrigBSh, hBTy2, hOut2⟩
      have hListA := congrArg Array.toList (hATy1.symm.trans hATy2); simp at hListA
      obtain ⟨rfl, rfl, rfl⟩ := hListA
      exact ⟨hPermB, h1, m1, k1, n2, hk2Gt, hn2Le, hOrigASh, hOrigBSh, hBTy2, hOut2⟩
    · exact rewriteNodeInPlace_bitExactMatmul4D_ne hwf hBit (fun _ hc => by cases hc) hk hke hOp hIn hOut haTy hbTy
  · have hwfR := matmulTranspose_rewrite_wf hwf hfIdx hj0Lt hj0Sz (.matmul trA0 true scaleBits0) aId0 newB
      (Or.inl (by rw [hIIn]; simp)) (Or.inr (by rw [hJ0In]; simp))
    apply dce_preserves_bitExactMatmul4D hwfR
    intro k hk trA trB scaleBits aId bId outId outTy aTy bTy hOp hIn hOut haTy hbTy
    by_cases hke : fIdx = k
    · subst hke
      rw [valueType?_rewriteNodeInPlace] at haTy hbTy
      have hgetK := rewriteNodeInPlace_getElem g fIdx (.matmul trA0 true scaleBits0) #[aId0, newB] none hk
      simp only [↓reduceIte] at hgetK; rw [hgetK] at hOp hIn hOut
      injection hOp with hTrAEq hTrBEq hScEq; subst hTrAEq hTrBEq hScEq
      simp only [List.cons.injEq, and_true] at hIn; rcases hIn with ⟨rfl, rfl⟩
      rw [hIOut] at hOut; simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hOut; rcases hOut with ⟨rfl, rfl⟩
      rw [haTy0] at haTy; cases haTy
      refine ⟨fun trNd perm origAId origATy hTrAF hfp hTrOp hTrIn hOrigTy => ?_, fun _ _ _ _ hF => nomatch hF⟩
      rw [valueType?_rewriteNodeInPlace] at hOrigTy
      have hfpAG := findSoleProducerBefore_rewriteNodeInPlace_of_ne hwf hfp fun _ hEq => by rw [hEq] at hTrOp; cases hTrOp
      have hB0 := hBit fIdx hfIdx trA0 false scaleBits0 aId0 bId0 outId0 outTy0 aTy0 bTy0 hIOp hIIn hIOut haTy0 hbTy0
      rcases hB0.1 trNd perm origAId origATy hTrAF hfpAG hTrOp hTrIn hOrigTy with
        ⟨hPermA, h1, m1, k1, n1, hm1Gt, hk1Le, hOrigASh, hATy1, hBTy1, hOut1⟩
      rcases hB0.2 (g.nodes[j0]'hj0Sz) perm0 newB bTy rfl (findSoleProducerBefore_of_unique hwf hj0Lt hj0Sz hJ0Out) hJ0Op hJ0In hbTy with
        ⟨_, h2, m2, k2, n2, _, _, _, hOrigBSh, hBTy2, _⟩
      have hListB := congrArg Array.toList (hBTy1.symm.trans hBTy2); simp at hListB
      obtain ⟨rfl, rfl, rfl⟩ := hListB
      exact ⟨hPermA, h1, m1, k1, n1, hm1Gt, hk1Le, hOrigASh, hATy1, hOrigBSh, hOut1⟩
    · exact rewriteNodeInPlace_bitExactMatmul4D_ne hwf hBit (fun _ hc => by cases hc) hk hke hOp hIn hOut haTy hbTy

private theorem fuseMatmulTransposeStep_bitExact_of_laws {α : Type} (sem : OpSemantics CoreOp α)
    (hLHS : ∀ (trB : Bool) (scaleBits : UInt16) (h m k n : Nat) (origA aT b y : TensorVal α) (aTy outTy : TensorType),
      m > 1 → k ≤ 128 → origA.shape = [1, h, k, m] →
      b.shape = (if trB then [1, h, n, k] else [1, h, k, n]) → outTy.shape = #[1, h, m, n] →
      sem.evalOp (.transpose #[0, 1, 3, 2]) [origA] [aTy] = some [aT] →
      sem.evalOp (.matmul false trB scaleBits) [aT, b] [outTy] = some [y] →
      sem.evalOp (.matmul true trB scaleBits) [origA, b] [outTy] = some [y])
    (hRHS : ∀ (trA : Bool) (scaleBits : UInt16) (h m k n : Nat) (a origB bT y : TensorVal α) (bTy outTy : TensorType),
      k > 1 → n ≤ 128 → a.shape = (if trA then [1, h, k, m] else [1, h, m, k]) →
      origB.shape = [1, h, n, k] → outTy.shape = #[1, h, m, n] →
      sem.evalOp (.transpose #[0, 1, 3, 2]) [origB] [bTy] = some [bT] →
      sem.evalOp (.matmul trA false scaleBits) [a, bT] [outTy] = some [y] →
      sem.evalOp (.matmul trA true scaleBits) [a, origB] [outTy] = some [y])
    {g g' : SSAGraph CoreOp} (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (h : fuseMatmulTransposeStep g = .ok (some g')) : SemRefines sem g g' :=
  fuseMatmulTransposeStep_sem_gen sem hwf h
    (fun hidx hjLt hjSz hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut _ hOrigSh _ hbSh hTr hMm => by
      obtain ⟨rfl, hH, m, k, n, hmGt1, hkLe128, hOrigASh, _, hbTySh, houtSh⟩ :=
        (hBit _ hidx false _ _ _ _ _ _ _ _ hIOp hIIn hIOut haTy hbTy).1
          (g.nodes[_]'hjSz) _ _ _ rfl (findSoleProducerBefore_of_unique hwf hjLt hjSz hJOut) hJOp hJIn hOrigTy
      exact hLHS _ _ hH m k n _ _ _ _ _ _ hmGt1 hkLe128 (hOrigSh.trans (by rw [hOrigASh]))
        (by rw [hbSh, hbTySh]; cases ‹Bool› <;> rfl) houtSh hTr hMm)
    (fun hidx hjLt hjSz hIOp hIIn hIOut haTy hbTy hOrigTy hJOp hJIn hJOut _ haSh hOrigSh _ hTr hMm => by
      obtain ⟨rfl, hH, m, k, n, hkGt1, hnLe128, haTySh, hOrigBSh, _, houtSh⟩ :=
        (hBit _ hidx _ false _ _ _ _ _ _ _ hIOp hIIn hIOut haTy hbTy).2
          (g.nodes[_]'hjSz) _ _ _ rfl (findSoleProducerBefore_of_unique hwf hjLt hjSz hJOut) hJOp hJIn hOrigTy
      exact hRHS _ _ hH m k n _ _ _ _ _ _ hkGt1 hnLe128 (by rw [haSh, haTySh]; cases ‹Bool› <;> rfl)
        (hOrigSh.trans (by rw [hOrigBSh])) houtSh hTr hMm)

private theorem fuseMatmulTransposeLoop_bitExact_of_laws {α : Type} (sem : OpSemantics CoreOp α)
    (hStep : ∀ g g', WellFormed g → GraphBitExactMatmul4D g →
      fuseMatmulTransposeStep g = .ok (some g') → SemRefines sem g g')
    (fuel : Nat) (g g' : SSAGraph CoreOp) (acc cnt : Nat)
    (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (h : fuseMatmulTransposeLoop fuel g acc = .ok (g', cnt)) : SemRefines sem g g' :=
  (fuseMatmulTransposeLoop_ind (fun g => WellFormed g ∧ GraphBitExactMatmul4D g) (SemRefines sem)
    (fun _ _ _ h => h) (fun _ _ _ h1 h2 env outs hout => h2 env outs (h1 env outs hout))
    (fun _ _ hP hs => ⟨fuseMatmulTransposeStep_wf hP.1 hs, fuseMatmulTransposeStep_preserves_bitExactMatmul4D hP.1 hP.2 hs⟩)
    (fun g0 g1 hP hs => hStep g0 g1 hP.1 hP.2 hs) fuel g g' acc cnt ⟨hwf, hBit⟩ h).2

theorem fuseMatmulTranspose4D_bitExact_coreFp16Sem : S_fuseMatmulTranspose4D_bitExact_coreFp16Sem :=
  fun g g' cnt hwf hBit h =>
    fuseMatmulTransposeLoop_bitExact_of_laws coreFp16Sem
      (fun _ _ hwf0 hBit0 hs => fuseMatmulTransposeStep_bitExact_of_laws coreFp16Sem
        (fun trB sb hh m k n origA aT b _ _ outTy hm hk hO hB hOut hTr hMm =>
          matmulTranspose4D_bitExact_coreFp16Sem.2 trB sb hh m k n origA aT b outTy hm hk hO hB hOut hTr ▸ hMm)
        (fun trA sb hh m k n a origB bT _ _ outTy hk hn hA hO hOut hTr hMm =>
          matmulTranspose4D_bitExact_coreFp16Sem.1 trA sb hh m k n a origB bT outTy hk hn hA hO hOut hTr ▸ hMm)
        hwf0 hBit0 hs)
      _ g g' 0 cnt hwf hBit h

-- ============================================================================
-- 7b. Quantized/Palettized Bit-Exact Fusion (`coreFp16QuantSem`) & E2E Theorem
-- ============================================================================

private def isFp16Scalar : CoreQuantScalar → Bool
  | .fp16 _ => true
  | _ => false

private theorem isFp16Scalar_lift (t : TensorVal UInt16) (i : Fin (shapeProd (liftFp16Tensor t).shape)) :
    isFp16Scalar ((liftFp16Tensor t).data i) = true := rfl

private theorem eq_liftFp16Tensor_of_all_fp16 {t : TensorVal CoreQuantScalar}
    (h : ∀ i, isFp16Scalar (t.data i) = true) :
    ∃ tF : TensorVal UInt16, t = liftFp16Tensor tF := by
  refine ⟨{ shape := t.shape, data := fun i => match t.data i with | .fp16 u => u | _ => 0x0000 }, ?_⟩
  cases t with | mk sh d =>
  unfold liftFp16Tensor; congr 1; funext i
  specialize h i; cases hd : d i <;> simp [isFp16Scalar, hd] at h ⊢

private theorem findProducerNode?_of_nodup {Op : Type} {nds : List (IRNode Op)} {nd : IRNode Op} {v : ValueId}
    (hnd : (nds.flatMap IRNode.outputIds).Nodup) (hmem : nd ∈ nds) (hv : v ∈ nd.outputIds) :
    findProducerNode? nds v = some nd := by
  induction nds with
  | nil => cases hmem
  | cons a rest ih =>
    simp only [List.flatMap_cons] at hnd
    have ⟨_, hRestNd, hDisj⟩ := List.nodup_append.mp hnd
    unfold findProducerNode?
    rcases List.mem_cons.mp hmem with rfl | hInRest
    · have hany : nd.outputs.any (fun o => o.1 == v) = true := by
        rw [← Array.any_toList, List.any_eq_true]
        obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hv
        exact ⟨o, ho, beq_self_eq_true _⟩
      simp [hany]
    · have hvNotA : v ∉ a.outputIds := fun hvA => hDisj v hvA v (List.mem_flatMap.mpr ⟨nd, hInRest, hv⟩) rfl
      have hany : a.outputs.any (fun o => o.1 == v) = false := by
        cases h : a.outputs.any (fun o => o.1 == v) with
        | false => rfl
        | true =>
          rw [← Array.any_toList, List.any_eq_true] at h
          obtain ⟨o, ho, heq⟩ := h
          exact absurd (List.mem_map.mpr ⟨o, ho, beq_iff_eq.mp heq⟩) hvNotA
      simp [hany, ih hRestNd hInRest]

private theorem bindOutputs_mem_or_prev {α : Type} {envP : Env α} {ps : List (ValueId × TensorType)}
    {vs : List (TensorVal α)} {v : ValueId} {qv : TensorVal α}
    (hlen : ps.length = vs.length) (h : bindOutputs envP ps vs v = some qv) :
    (v ∉ ps.map Prod.fst ∧ envP v = some qv) ∨ (v ∈ ps.map Prod.fst ∧ qv ∈ vs) := by
  induction ps generalizing envP vs with
  | nil => cases vs with | nil => exact Or.inl ⟨by simp, h⟩ | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases vs with
    | nil => simp at hlen
    | cons val vs =>
      rcases p with ⟨pId, _⟩
      unfold bindOutputs at h
      rcases ih (by simpa using hlen) h with ⟨hNot, hSet⟩ | ⟨hIn, hMem⟩
      · by_cases hvp : v = pId
        · subst hvp; simp only [Env.set, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hSet
          subst hSet; exact Or.inr ⟨by simp, List.mem_cons_self ..⟩
        · simp [Env.set, hvp] at hSet; exact Or.inl ⟨by simp [hvp, hNot], hSet⟩
      · exact Or.inr ⟨List.mem_cons_of_mem _ hIn, List.mem_cons_of_mem _ hMem⟩

private theorem shapesMatch_len {α : Type} {ps : List (ValueId × TensorType)} {vs : List (TensorVal α)}
    (h : shapesMatch ps vs = true) : ps.length = vs.length := by
  induction ps generalizing vs with
  | nil => cases vs with | nil => rfl | cons _ _ => simp [shapesMatch] at h
  | cons _ ps ih =>
    cases vs with
    | nil => simp [shapesMatch] at h
    | cons _ vs => unfold shapesMatch at h; simp only [Bool.and_eq_true] at h; exact congrArg Nat.succ (ih h.2)

private theorem lookupAll_forall_mem {α : Type} {P : TensorVal α → Prop} {env : Env α}
    {ids : List ValueId} {vals : List (TensorVal α)}
    (h : lookupAll env ids = some vals)
    (hP : ∀ id ∈ ids, ∀ t, env id = some t → P t) : ∀ t ∈ vals, P t := by
  induction ids generalizing vals with
  | nil => cases h; intro _ ht; cases ht
  | cons id rest ih =>
    unfold lookupAll at h
    cases h1 : env id with
    | none => simp [h1] at h
    | some t =>
      cases h2 : lookupAll env rest with
      | none => simp [h1, h2] at h
      | some ts =>
        simp only [h1, h2, Option.some.injEq] at h; subst h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxRest
        · exact hP id (List.mem_cons_self ..) x h1
        · exact ih h2 (fun u hu => hP u (List.mem_cons_of_mem _ hu)) x hxRest

private theorem concatLookup_mem {α : Type} (axis : Nat) {ts : List (TensorVal α)}
    {coord : Nat} {src : TensorVal α} {loc : Nat}
    (h : concatLookup axis ts coord = some (src, loc)) : src ∈ ts := by
  induction ts generalizing coord with
  | nil => cases h
  | cons t rest ih =>
    unfold concatLookup at h; dsimp only at h
    split at h
    · cases h; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

private theorem evalReshape_all_fp16 {sh : Array Nat} {t out : TensorVal CoreQuantScalar}
    (ht : ∀ i, isFp16Scalar (t.data i) = true) (h : evalReshape sh t = some out) :
    ∀ i, isFp16Scalar (out.data i) = true := by
  unfold evalReshape at h
  by_cases hp : shapeProd sh.toList = shapeProd t.shape
  · simp only [hp, ↓reduceDIte] at h; obtain ⟨_, h⟩ := ite_eq_some h; cases h; exact fun _ => ht _
  · simp [hp] at h

private theorem evalTranspose_all_fp16 {perm : Array Nat} {t out : TensorVal CoreQuantScalar}
    (ht : ∀ i, isFp16Scalar (t.data i) = true) (h : evalTranspose perm t = some out) :
    ∀ i, isFp16Scalar (out.data i) = true := by
  unfold evalTranspose at h; obtain ⟨_, h⟩ := ite_eq_some h
  by_cases hp : 0 < shapeProd t.shape
  · simp only [hp, ↓reduceDIte, Option.some.injEq] at h; subst h; intro i; dsimp only; split <;> exact ht _
  · simp [hp] at h

private theorem evalSlice_all_fp16 {b e s : Array Nat} {t out : TensorVal CoreQuantScalar}
    (ht : ∀ i, isFp16Scalar (t.data i) = true) (h : evalSlice b e s t = some out) :
    ∀ i, isFp16Scalar (out.data i) = true := by
  unfold evalSlice at h; obtain ⟨_, h⟩ := ite_eq_some h
  by_cases hp : 0 < shapeProd t.shape
  · simp only [hp, ↓reduceDIte, Option.some.injEq] at h; subst h; intro i; dsimp only; split <;> exact ht _
  · simp [hp] at h

private theorem evalConcat_all_fp16 {axis : Nat} {ts : List (TensorVal CoreQuantScalar)}
    {out : TensorVal CoreQuantScalar}
    (hts : ∀ t ∈ ts, ∀ i, isFp16Scalar (t.data i) = true) (h : evalConcat axis ts = some out) :
    ∀ i, isFp16Scalar (out.data i) = true := by
  unfold evalConcat at h
  cases ts with
  | nil => cases h
  | cons t0 rest =>
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
          intro i; dsimp only
          cases hlu : concatLookup axis (t0 :: rest) _ with
          | none => exact hts t0 (List.mem_cons_self ..) _
          | some p =>
            rcases p with ⟨src, loc⟩
            dsimp only
            split
            · exact hts src (concatLookup_mem axis hlu) _
            · exact hts t0 (List.mem_cons_self ..) _
        · cases h

private theorem evalNodes_take_succ_elim {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} {env envNext : Env α} {k : Nat} (hkLt : k < g.nodes.size)
    (hev : evalNodes sem env (g.nodes.toList.take (k + 1)) = some envNext) :
    ∃ envPre ins outs,
      evalNodes sem env (g.nodes.toList.take k) = some envPre ∧
      lookupAll envPre (g.nodes[k]'hkLt).inputs.toList = some ins ∧
      sem.evalOp (g.nodes[k]'hkLt).op ins ((g.nodes[k]'hkLt).outputs.toList.map Prod.snd) = some outs ∧
      shapesMatch (g.nodes[k]'hkLt).outputs.toList outs = true ∧
      envNext = bindOutputs envPre (g.nodes[k]'hkLt).outputs.toList outs := by
  have htake : g.nodes.toList.take (k + 1) = g.nodes.toList.take k ++ [g.nodes[k]'hkLt] := by
    rw [List.take_succ_eq_append_getElem (by simpa using hkLt)]; rfl
  rw [htake, evalNodes_append] at hev
  cases hevPre : evalNodes sem env (g.nodes.toList.take k) with
  | none => simp [hevPre] at hev
  | some envPre =>
    simp only [hevPre, evalNodes] at hev
    cases hevK : evalNode sem envPre (g.nodes[k]'hkLt) with
    | none => simp [hevK] at hev
    | some envAfter =>
      simp only [hevK, Option.some.injEq] at hev; subst hev
      obtain ⟨ins, outs, hlu, hop, hsm, hEq⟩ := evalNode_elim hevK
      exact ⟨envPre, ins, outs, rfl, hlu, hop, hsm, hEq⟩

private theorem mem_allDefinedIdsBefore_prev {Op : Type} {g : SSAGraph Op} {k : Nat}
    (hkLt : k < g.nodes.size) {v : ValueId}
    (hvDef : v ∈ g.allDefinedIdsBefore (k + 1))
    (hNotOut : v ∉ (g.nodes[k]'hkLt).outputs.toList.map Prod.fst) :
    v ∈ g.allDefinedIdsBefore k := by
  have htake : g.nodes.toList.take (k + 1) = g.nodes.toList.take k ++ [g.nodes[k]'hkLt] := by
    rw [List.take_succ_eq_append_getElem (by simpa using hkLt)]; rfl
  unfold SSAGraph.allDefinedIdsBefore at hvDef ⊢
  rw [htake, List.flatMap_append, List.flatMap_singleton] at hvDef
  rcases List.mem_append.mp hvDef with hIn | hNds
  · exact List.mem_append_left _ hIn
  · rcases List.mem_append.mp hNds with hPrev | hCur
    · exact List.mem_append_right _ hPrev
    · exact absurd hCur hNotOut

private theorem findProducerNode?_at_k {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {k : Nat} (hkLt : k < g.nodes.size) {v : ValueId}
    (hIsOut : v ∈ (g.nodes[k]'hkLt).outputs.toList.map Prod.fst) :
    findProducerNode? g.nodes.toList v = some (g.nodes[k]'hkLt) :=
  findProducerNode?_of_nodup (List.nodup_append.mp hwf.uniqueIds).2.1
    (List.getElem_mem (l := g.nodes.toList) (by simpa using hkLt)) hIsOut

private theorem coreFp16Quant_fallback_fp16 {op : CoreOp} {ins outs : List (TensorVal CoreQuantScalar)}
    {outTys : List TensorType} {qv : TensorVal CoreQuantScalar}
    (hMem : qv ∈ outs)
    (h : (match unliftFp16Tensors? ins with
          | some insF => (coreFp16EvalCompute op insF outTys).map (·.map liftFp16Tensor)
          | none => none) = some outs) :
    ∃ tF : TensorVal UInt16, qv = liftFp16Tensor tF := by
  cases hUnl : unliftFp16Tensors? ins with
  | none => simp [hUnl] at h
  | some insF =>
    simp only [hUnl, Option.map_eq_some_iff] at h
    rcases h with ⟨outsF, _, rfl⟩
    obtain ⟨tF, _, rfl⟩ := List.mem_map.mp hMem
    exact ⟨tF, rfl⟩

private theorem coreFp16Quant_unary_fp16 {op : CoreOp} {ins outs : List (TensorVal CoreQuantScalar)}
    {outTys : List TensorType} {qv : TensorVal CoreQuantScalar}
    {f : TensorVal CoreQuantScalar → Option (TensorVal CoreQuantScalar)}
    (hMem : qv ∈ outs)
    (hIns : ∀ t ∈ ins, ∀ i, isFp16Scalar (t.data i) = true)
    (hPres : ∀ t out, (∀ i, isFp16Scalar (t.data i) = true) → f t = some out →
      ∀ i, isFp16Scalar (out.data i) = true)
    (h1 : ∀ t ty, coreFp16QuantSem.evalOp op [t] [ty] = (f t).map (fun r => [r]))
    (hFallback : ∀ is ots, (is.length ≠ 1 ∨ ots.length ≠ 1) →
      coreFp16QuantSem.evalOp op is ots =
        match unliftFp16Tensors? is with
        | some insF => (coreFp16EvalCompute op insF ots).map (·.map liftFp16Tensor)
        | none => none)
    (h : coreFp16QuantSem.evalOp op ins outTys = some outs) :
    ∃ tF : TensorVal UInt16, qv = liftFp16Tensor tF := by
  rcases ins with _ | ⟨t, _ | ⟨t2, rest2⟩⟩
  · rw [hFallback _ _ (Or.inl (by simp))] at h; exact coreFp16Quant_fallback_fp16 (op := op) (ins := []) (outTys := outTys) hMem h
  · rcases outTys with _ | ⟨ty, _ | ⟨ty2, restTy2⟩⟩
    · rw [hFallback _ _ (Or.inr (by simp))] at h; exact coreFp16Quant_fallback_fp16 (op := op) (ins := [t]) (outTys := []) hMem h
    · rw [h1] at h
      obtain ⟨out, hf, hEq⟩ := Option.map_eq_some_iff.mp h; subst hEq
      rcases List.mem_singleton.mp hMem with rfl
      exact eq_liftFp16Tensor_of_all_fp16 (hPres t qv (hIns t (List.mem_cons_self ..)) hf)
    · rw [hFallback _ _ (Or.inr (by simp))] at h; exact coreFp16Quant_fallback_fp16 (op := op) (ins := [t]) (outTys := ty :: ty2 :: restTy2) hMem h
  · rw [hFallback _ _ (Or.inl (by simp))] at h; exact coreFp16Quant_fallback_fp16 (op := op) (ins := t :: t2 :: rest2) (outTys := outTys) hMem h

private theorem evalCoreConvQuantVal_all_fp16 {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat}
    {act : ConvActivation} {xF : TensorVal UInt16} {w : TensorVal CoreQuantScalar}
    {b? : Option (TensorVal UInt16)} {outTy : TensorType} {outs : List (TensorVal CoreQuantScalar)}
    {qv : TensorVal CoreQuantScalar} (hMem : qv ∈ outs)
    (hQ : evalCoreConvQuantVal kh kw sh sw pads groups act xF w b? outTy = some outs) :
    ∃ tF, qv = liftFp16Tensor tF := by
  unfold evalCoreConvQuantVal at hQ
  obtain ⟨_, hQ⟩ := ite_false_eq_some hQ
  split at hQ
  · rename_i inD outD _ _ _ _
    generalize checkCoreConvGeom? inD outD kh kw 1 1 pads 1 = og at hQ
    rcases og with _ | ⟨_, _, isDw⟩; · cases hQ
    cases isDw with
    | true => cases hQ
    | false =>
      dsimp only at hQ
      obtain ⟨_, hQ⟩ := ite_eq_some hQ
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hQ
      rcases List.mem_singleton.mp hMem with rfl; exact ⟨_, rfl⟩
  · cases hQ

private theorem evalNodes_nonQuantCarrier_fp16 {g : SSAGraph CoreOp} (hwf : WellFormed g)
    (env : Env UInt16) :
    ∀ (idx : Nat) (_hidx : idx ≤ g.nodes.size) (envIdx : Env CoreQuantScalar),
      evalNodes coreFp16QuantSem (liftFp16Env env) (g.nodes.toList.take idx) = some envIdx →
      ∀ (v : ValueId) (qv : TensorVal CoreQuantScalar) (fuel : Nat),
        idx + 1 ≤ fuel →
        v ∈ g.allDefinedIdsBefore idx →
        envIdx v = some qv →
        isQuantWeightCarrierCore fuel g v = false →
        ∃ tF16 : TensorVal UInt16, qv = liftFp16Tensor tF16 := by
  intro idx
  induction idx with
  | zero =>
    intro _ envIdx hev v qv _ _ _ hEnv _
    simp only [List.take_zero, evalNodes, Option.some.injEq] at hev; subst hev
    unfold liftFp16Env at hEnv
    cases h0 : env v with
    | none => simp [h0] at hEnv
    | some tF => simp only [h0, Option.map_some, Option.some.injEq] at hEnv; exact ⟨tF, hEnv.symm⟩
  | succ k ih =>
    intro hkLe envNext hev v qv fuel hFuel hvDef hEnv hNotQ
    have hkLt : k < g.nodes.size := Nat.lt_of_succ_le hkLe
    obtain ⟨envPre, ins, outs, hevPre, hlu, hop, hSm, rfl⟩ := evalNodes_take_succ_elim coreFp16QuantSem hkLt hev
    let nd := g.nodes[k]
    rcases bindOutputs_mem_or_prev (shapesMatch_len hSm) hEnv with ⟨hNotOut, hPre⟩ | ⟨hIsOut, hMemOut⟩
    · exact ih (Nat.le_of_lt hkLt) envPre hevPre v qv fuel (by omega)
        (mem_allDefinedIdsBefore_prev hkLt hvDef hNotOut) hPre hNotQ
    · have hProd : findProducerNode? g.nodes.toList v = some nd := findProducerNode?_at_k hwf hkLt hIsOut
      cases fuel with
      | zero => omega
      | succ fuel' =>
        unfold isQuantWeightCarrierCore at hNotQ; rw [hProd] at hNotQ
        have hInsFp16 : (nd.inputs.any (isQuantWeightCarrierCore fuel' g) = false) →
            ∀ t ∈ ins, ∀ i, isFp16Scalar (t.data i) = true := by
          intro hAny t ht
          have hAllF : ∀ u ∈ nd.inputs.toList, isQuantWeightCarrierCore fuel' g u = false := by
            intro u hu
            cases hq : isQuantWeightCarrierCore fuel' g u with
            | false => rfl
            | true =>
              have hTrue : nd.inputs.any (isQuantWeightCarrierCore fuel' g) = true := by
                rw [← Array.any_toList, List.any_eq_true]; exact ⟨u, hu, hq⟩
              rw [hTrue] at hAny; cases hAny
          obtain ⟨tF, rfl⟩ := lookupAll_forall_mem hlu (fun u hu x hx =>
            ih (Nat.le_of_lt hkLt) envPre hevPre u x fuel' (by omega)
              (hwf.defBeforeUse k hkLt u hu) hx (hAllF u hu)) t ht
          exact isFp16Scalar_lift tF
        cases hOp : (g.nodes[k]'hkLt).op with
        | const payload =>
          cases payload with
          | quant _ => simp [nd, hOp] at hNotQ
          | f32 _ | fp16 _ => rw [hOp] at hop; exact coreFp16Quant_fallback_fp16 hMemOut hop
        | dequantize _ => simp [nd, hOp] at hNotQ
        | reshape targetShape =>
          simp only [nd, hOp] at hNotQ hop
          exact coreFp16Quant_unary_fp16 (f := evalReshape targetShape) hMemOut (hInsFp16 hNotQ)
            (fun _ _ => evalReshape_all_fp16) (fun _ _ => rfl)
            (fun is ots hne => by rcases is with _ | ⟨_, _ | _⟩ <;> rcases ots with _ | ⟨_, _ | _⟩ <;> first | rfl | (simp at hne)) hop
        | transpose perm =>
          simp only [nd, hOp] at hNotQ hop
          exact coreFp16Quant_unary_fp16 (f := evalTranspose perm) hMemOut (hInsFp16 hNotQ)
            (fun _ _ => evalTranspose_all_fp16) (fun _ _ => rfl)
            (fun is ots hne => by rcases is with _ | ⟨_, _ | _⟩ <;> rcases ots with _ | ⟨_, _ | _⟩ <;> first | rfl | (simp at hne)) hop
        | slice b e s =>
          simp only [nd, hOp] at hNotQ hop
          exact coreFp16Quant_unary_fp16 (f := evalSlice b e s) hMemOut (hInsFp16 hNotQ)
            (fun _ _ => evalSlice_all_fp16) (fun _ _ => rfl)
            (fun is ots hne => by rcases is with _ | ⟨_, _ | _⟩ <;> rcases ots with _ | ⟨_, _ | _⟩ <;> first | rfl | (simp at hne)) hop
        | concat axis =>
          simp only [nd, hOp] at hNotQ hop; unfold coreFp16QuantSem mkCoreSemantics at hop; dsimp only at hop
          rcases hOT : (g.nodes[k]'hkLt).outputs.toList.map Prod.snd with _ | ⟨_, _ | _⟩ <;> rw [hOT] at hop
          · exact coreFp16Quant_fallback_fp16 hMemOut hop
          · dsimp only at hop
            cases hC : evalConcat axis ins with
            | none => simp [hC] at hop
            | some out =>
              simp only [hC, Option.map_some, Option.some.injEq] at hop; subst hop
              rcases List.mem_singleton.mp hMemOut with rfl
              exact eq_liftFp16Tensor_of_all_fp16 (evalConcat_all_fp16 (hInsFp16 hNotQ) hC)
          · exact coreFp16Quant_fallback_fp16 hMemOut hop
        | conv kh kw sh sw pads groups hasBias act =>
          rw [hOp] at hop; unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hop; dsimp only at hop
          rcases hOT : (g.nodes[k]'hkLt).outputs.toList.map Prod.snd with _ | ⟨outTy, _ | _⟩ <;> rw [hOT] at hop
          · exact coreFp16Quant_fallback_fp16 hMemOut hop
          · have hDisp : ∀ {xF : TensorVal UInt16} {w : TensorVal CoreQuantScalar} {b? : Option (TensorVal UInt16)},
                (match unliftFp16Tensor? w with
                 | some wF => (evalCoreConvVal kh kw sh sw pads groups act xF wF b? outTy).map (·.map liftFp16Tensor)
                 | none => evalCoreConvQuantVal kh kw sh sw pads groups act xF w b? outTy) = some outs →
                ∃ tF, qv = liftFp16Tensor tF := by
              intro xF w b? hD; cases hw : unliftFp16Tensor? w with
              | some wF =>
                rw [hw] at hD; obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hD
                obtain ⟨tF, _, rfl⟩ := List.mem_map.mp hMemOut; exact ⟨tF, rfl⟩
              | none => rw [hw] at hD; exact evalCoreConvQuantVal_all_fp16 hMemOut hD
            rcases ins with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩ <;> try cases hop
            · dsimp only at hop; cases hasBias with
              | true => simp at hop
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hop
                cases hx : unliftFp16Tensor? x with | none => simp [hx] at hop | some xF => rw [hx] at hop; exact hDisp hop
            · dsimp only at hop; cases hasBias with
              | false => simp at hop
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hop
                cases hx : unliftFp16Tensor? x with
                | none => simp [hx] at hop
                | some xF => cases hb : unliftFp16Tensor? b with | none => simp [hx, hb] at hop | some bF => rw [hx, hb] at hop; exact hDisp hop
          · exact coreFp16Quant_fallback_fp16 hMemOut hop
        | elemUnary _ | elemBinary _ | lut _ | pool _ _ _ _ _ _ _ | reduce _ _ _ _ | matmul _ _ _ =>
          rw [hOp] at hop; exact coreFp16Quant_fallback_fp16 hMemOut hop

private theorem evalNeConvQuantTensor_act {inD outD : Vane.Pe.TensorDims} {kh kw pt pl : Nat}
    {qW : QuantConvWeights} {bWords? : Option (Array UInt16)} {act : ConvActDesc}
    {tx : Tensor UInt16 inD} {outT : Tensor UInt16 outD}
    (h : evalNeConvQuantTensor inD outD kh kw pt pl qW bWords? .none tx = some outT) :
    evalNeConvQuantTensor inD outD kh kw pt pl qW bWords? act tx =
      some (fun ch r col => act.eval (outT ch r col)) := by
  unfold evalNeConvQuantTensor at h ⊢
  cases qW with
  | pal _ _ _ => cases h; rfl
  | int _ _ storedScales scalePexp _ fbs? =>
    cases bWords? with
    | none => cases h; rfl
    | some bWords =>
      cases hFold : Vane.Quant.foldQuantBiasesExact storedScales scalePexp bWords fbs? with
      | error _ => simp [hFold] at h
      | ok bf => rcases bf with ⟨bShift, folded⟩; simp only [hFold] at h ⊢; cases h; rfl

private theorem normRtaz_mant_lt (sign : Bool) (m : Nat) (e : Int) :
    (normRtaz sign m e).mant < 2048 := by
  unfold normRtaz; split
  · decide
  · rename_i hm0
    have hmPos : m ≠ 0 := fun h => by subst h; simp at hm0
    have hmLo : 2 ^ Nat.log2 m ≤ m := Nat.log2_self_le hmPos
    have hmHi : m < 2 ^ (Nat.log2 m + 1) := (Nat.log2_lt hmPos).mp (Nat.lt_succ_self _)
    dsimp only; split
    · rename_i hLe; dsimp only; rw [Nat.shiftLeft_eq]
      have hPow : 2 ^ (Nat.log2 m + 1) * 2 ^ (10 - Nat.log2 m) = 2048 := by
        rw [← Nat.pow_add, show Nat.log2 m + 1 + (10 - Nat.log2 m) = 11 by omega]
      exact Nat.lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hmHi (Nat.pow_pos (by omega))) hPow
    · rename_i hGt
      have ⟨_, hRLe⟩ := round_shift_bounds (by omega) hmLo hmHi
      split
      · dsimp only; rw [Nat.shiftRight_eq_div_pow]; omega
      · rename_i hQLt; dsimp only; omega

private theorem extMul_mant_lt (a b : ExtF16) : (extMul a b).mant < 2048 := by
  unfold extMul; split
  · split <;> simp [extZero, extInf]
  · split
    · decide
    · exact normRtaz_mant_lt _ _ _

private theorem extToF16_valid (x : ExtF16) (hm : x.mant < 2048) : ValidFp16Bits (extToF16 x) := by
  unfold extToF16; dsimp only
  split; · cases x.sign <;> simp [ValidFp16Bits]
  split; · exact Or.inl rfl
  split
  · cases x.sign <;> simp [ValidFp16Bits, show (0x8000 : UInt16) ||| 0x7c00 = 0xfc00 by decide,
      show (0x0000 : UInt16) ||| 0x7c00 = 0x7c00 by decide]
  rename_i _ _ hexpLt31
  split
  · rename_i hexpGe1; exact Or.inr (Or.inr (Or.inr (uint16_normal_fp16_valid x.sign (by omega) (by omega) (by omega))))
  split; · exact Or.inl rfl
  split; · exact Or.inl rfl
  rename_i _ _ _ hqNe0
  split
  · apply Or.inr ∘ Or.inr ∘ Or.inr; cases x.sign <;> decide
  · rename_i hqLt; apply Or.inr ∘ Or.inr ∘ Or.inr
    let q := (x.mant + (1 <<< ((-24 - x.exp).toNat - 1))) >>> (-24 - x.exp).toNat
    have hqLt' : q < 1024 := by omega
    have hqNe0' : q ≠ 0 := by simpa [beq_iff_eq] using hqNe0
    change (((if x.sign then (0x8000 : UInt16) else 0x0000) ||| q.toUInt16) &&& 0x7c00 ≠ 0x7c00 ∧
      ((if x.sign then (0x8000 : UInt16) else 0x0000) ||| q.toUInt16) ≠ 0x8000)
    have hMask0 : (((if x.sign then (0x8000 : UInt16) else 0x0000) ||| q.toUInt16) &&& 0x7c00) = 0 := by
      rw [uint16_or_and_0x7c00_of_zero (uint16_sign_and_0x7c00 x.sign), uint16_and_0x7c00_of_lt_1024 hqLt']
    refine ⟨by rw [hMask0]; decide, fun hEq => hqNe0' ?_⟩
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.zero_testBit]
    by_cases hi : i < 10
    · have h0 : Nat.testBit (0x8000 : UInt16).toNat i = false :=
        (show ∀ j : Nat, j < 10 → Nat.testBit (0x8000 : UInt16).toNat j = false by decide) i hi
      have hs0 : Nat.testBit (if x.sign then (0x8000 : UInt16) else 0x0000).toNat i = false := by
        cases x.sign with
        | false => simp
        | true => exact h0
      have hT := congrArg (fun v : UInt16 => Nat.testBit v.toNat i) hEq
      simp only [UInt16.toNat_or, Nat.testBit_or, hs0, Bool.false_or, h0] at hT
      simpa [UInt16.toNat_ofNat, Nat.mod_eq_of_lt (by omega : q < 65536)] using hT
    · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show q < 2 ^ 10 from hqLt')
        (Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 10 ≤ i)))

private theorem evalNeConvQuantTensor_valid {inD outD : Vane.Pe.TensorDims} {kh kw pt pl : Nat}
    {qW : QuantConvWeights} {bWords? : Option (Array UInt16)} {tx : Tensor UInt16 inD} {outT : Tensor UInt16 outD}
    (h : evalNeConvQuantTensor inD outD kh kw pt pl qW bWords? .none tx = some outT) :
    ∀ ch r col, ValidFp16Bits (outT ch r col) := by
  unfold evalNeConvQuantTensor at h
  cases qW with
  | pal _ _ _ => cases h; intro ch r col; exact q15ToFp16_valid _
  | int _ _ storedScales scalePexp _ fbs? =>
    cases bWords? with
    | none =>
      cases h; intro ch r col
      unfold ConvActDesc.eval evalNeConvQuantIntPixel; simp only [Bool.false_eq_true, ↓reduceIte]
      exact extToF16_valid _ (extMul_mant_lt _ _)
    | some bWords =>
      cases hFold : Vane.Quant.foldQuantBiasesExact storedScales scalePexp bWords fbs? with
      | error _ => simp [hFold] at h
      | ok bf =>
        rcases bf with ⟨bShift, folded⟩; simp only [hFold] at h; cases h; intro ch r col
        unfold ConvActDesc.eval evalNeConvQuantIntPixel; simp only [Bool.false_eq_true, ↓reduceIte]
        exact extToF16_valid _ (extMul_mant_lt _ _)

private theorem evalCoreConvQuantOutTensor_valid {kh kw pt pl : Nat} {inD outD : Vane.Pe.TensorDims}
    {tx : Tensor UInt16 inD} {w : TensorVal CoreQuantScalar}
    {bWords? : Option (Array UInt16)} {outT : Tensor UInt16 outD}
    (h : evalCoreConvQuantOutTensor? kh kw pt pl .none inD outD tx w bWords? = some outT) :
    ∀ ch r col, ValidFp16Bits (outT ch r col) := by
  unfold evalCoreConvQuantOutTensor? at h; dsimp only at h
  obtain ⟨_, h⟩ := ite_false_eq_some h
  by_cases hPos : 0 < shapeProd w.shape
  · simp only [hPos, ↓reduceDIte] at h
    cases hw0 : w.data ⟨0, hPos⟩ with
    | deqPal _ _ _ =>
      rw [hw0] at h; dsimp only at h; obtain ⟨_, h⟩ := ite_false_eq_some h
      cases h; intro ch r col; exact q15ToFp16_valid _
    | deqInt _ _ _ _ _ _ =>
      rw [hw0] at h; dsimp only at h; obtain ⟨_, h⟩ := ite_false_eq_some h
      exact evalNeConvQuantTensor_valid h
    | fp16 _ | quantPal _ _ _ | quantInt _ _ _ _ _ _ => rw [hw0] at h; cases h
  · simp only [hPos, ↓reduceDIte] at h; cases h

private theorem evalCoreConvQuantOutTensor_act {kh kw pt pl : Nat} {inD outD : Vane.Pe.TensorDims}
    {act : ConvActDesc} {tx : Tensor UInt16 inD} {w : TensorVal CoreQuantScalar}
    {bWords? : Option (Array UInt16)} {outT : Tensor UInt16 outD}
    (h : evalCoreConvQuantOutTensor? kh kw pt pl .none inD outD tx w bWords? = some outT)
    (hSup : ∀ (hPos : 0 < shapeProd w.shape),
      match w.data ⟨0, hPos⟩ with
      | .deqPal _ _ _ => act.quantSupported true = true
      | .deqInt _ _ _ _ _ _ => act.quantSupported false = true
      | _ => True) :
    evalCoreConvQuantOutTensor? kh kw pt pl act inD outD tx w bWords? =
      some (fun ch r col => act.eval (outT ch r col)) := by
  unfold evalCoreConvQuantOutTensor? at h ⊢; dsimp only at h ⊢
  obtain ⟨hFin, h⟩ := ite_false_eq_some h
  rw [hFin]; simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hPos : 0 < shapeProd w.shape
  · simp only [hPos, ↓reduceDIte] at h ⊢
    have hSup0 := hSup hPos
    cases hw0 : w.data ⟨0, hPos⟩ with
    | deqPal wWidth c0 v0 =>
      rw [hw0] at h hSup0; dsimp only at h hSup0 ⊢
      obtain ⟨hPal, h⟩ := ite_false_eq_some h
      simp only [Bool.or_eq_false_iff] at hPal
      simp only [hPal.1, hSup0, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      cases h; rfl
    | deqInt wKind c0 zp0? sc0 scalePexp fbs? =>
      rw [hw0] at h hSup0; dsimp only at h hSup0 ⊢
      obtain ⟨hMeta, h⟩ := ite_false_eq_some h
      simp only [Bool.or_eq_false_iff] at hMeta
      simp only [hMeta.1, hSup0, Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      exact evalNeConvQuantTensor_act h
    | fp16 _ | quantPal _ _ _ | quantInt _ _ _ _ _ _ => rw [hw0] at h; cases h
  · simp only [hPos, ↓reduceDIte] at h; cases h

private theorem quantSupported_of_quantFormatSupportsLut {lspec : LutSpec}
    {actDesc : ConvActDesc} {isPal : Bool}
    (hExt : extractConvAct? (.lut lspec) = some actDesc)
    (hSup : Vane.Quant.quantFormatSupportsLut (if isPal then .pal 4 else .int8) lspec = true) :
    actDesc.quantSupported isPal = true := by
  unfold extractConvAct? at hExt
  cases hNe : extractNeActOp? (.lut lspec) with
  | none => simp [hNe] at hExt
  | some actOp =>
    have ⟨_, _, hGen⟩ := extractNeActOp?_lut_elim hNe
    cases hOp : actOp with
    | copy | relu => simp [hNe, hOp] at hExt
    | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _ =>
      simp only [hNe, hOp, Option.some.injEq] at hExt; subst hExt
      cases isPal <;> simp [ConvActDesc.quantSupported, NeActOpDesc.inputShift?, NeActOpDesc.preScale]
    | generalLut tbl preSc sh? =>
      simp only [hNe, hOp, Option.some.injEq] at hExt; subst hExt
      obtain ⟨lp, hB, rfl, rfl⟩ := hGen tbl preSc sh? hOp
      unfold Vane.Quant.quantFormatSupportsLut at hSup; rw [hB] at hSup; dsimp only at hSup
      cases hSh : lp.inputShiftBits with
      | some _ => simp [hSh] at hSup
      | none =>
        cases isPal with
        | true => simp [ConvActDesc.quantSupported, NeActOpDesc.inputShift?]
        | false =>
          simp only [hSh, Option.isNone_none, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            Vane.Quant.QuantFormat.isPalette, Bool.false_or, beq_iff_eq] at hSup
          simp [ConvActDesc.quantSupported, NeActOpDesc.inputShift?, NeActOpDesc.preScale,
            hSup, Vane.Float16.f16PosOne]

private theorem map_liftFp16_notDeqInt {o : Option (List (TensorVal UInt16))}
    {outs : List (TensorVal CoreQuantScalar)}
    (h : o.map (·.map liftFp16Tensor) = some outs)
    {qv : TensorVal CoreQuantScalar} (hm : qv ∈ outs) (hPos : 0 < shapeProd qv.shape) :
    match qv.data ⟨0, hPos⟩ with
    | .deqInt _ _ _ _ _ _ => False
    | _ => True := by
  obtain ⟨outsF, _, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨tF, _, rfl⟩ := List.mem_map.mp hm
  trivial

private theorem coreFp16QuantEvalCompute_constQuant_notDeqInt
    (q : Vane.Quant.QuantWeightSpec) (ins : List (TensorVal CoreQuantScalar))
    (outTys : List TensorType) (outs : List (TensorVal CoreQuantScalar))
    (h : coreFp16QuantEvalCompute (.const (.quant q)) ins outTys = some outs)
    (qv : TensorVal CoreQuantScalar) (hm : qv ∈ outs) (hPos : 0 < shapeProd qv.shape) :
    match qv.data ⟨0, hPos⟩ with
    | .deqInt _ _ _ _ _ _ => False
    | _ => True := by
  unfold coreFp16QuantEvalCompute at h
  rcases ins with _ | ⟨x, xs⟩
  · rcases outTys with _ | ⟨outTy, _ | _⟩
    · dsimp only [unliftFp16Tensors?] at h; exact map_liftFp16_notDeqInt h hm hPos
    · dsimp only at h
      split at h
      · cases h
      · split at h
        · split at h
          · rename_i qW _
            simp only [Option.some.injEq] at h; subst h
            rcases List.mem_singleton.mp hm with rfl; cases qW <;> trivial
          · cases h
        · cases h
    · dsimp only [unliftFp16Tensors?] at h; exact map_liftFp16_notDeqInt h hm hPos
  · dsimp only at h
    generalize unliftFp16Tensors? (x :: xs) = ou at h
    rcases ou with _ | insF; · cases h
    exact map_liftFp16_notDeqInt h hm hPos

private theorem coreFp16QuantEvalCompute_deqPal_notDeqInt
    (fmt : Vane.Quant.QuantFormat) (ins : List (TensorVal CoreQuantScalar))
    (outTys : List TensorType) (outs : List (TensorVal CoreQuantScalar))
    (hPal : fmt.isPalette = true)
    (h : coreFp16QuantEvalCompute (.dequantize fmt) ins outTys = some outs)
    (qv : TensorVal CoreQuantScalar) (hm : qv ∈ outs) (hPos : 0 < shapeProd qv.shape) :
    match qv.data ⟨0, hPos⟩ with
    | .deqInt _ _ _ _ _ _ => False
    | _ => True := by
  unfold coreFp16QuantEvalCompute at h
  rcases ins with _ | ⟨qVal, _ | ⟨x, xs⟩⟩
  · dsimp only [unliftFp16Tensors?] at h; exact map_liftFp16_notDeqInt h hm hPos
  · rcases outTys with _ | ⟨outTy, _ | _⟩
    · dsimp only at h; generalize unliftFp16Tensors? [qVal] = ou at h; rcases ou with _ | insF; · cases h
      exact map_liftFp16_notDeqInt h hm hPos
    · dsimp only at h; unfold evalCoreDeqVal at h
      split at h
      · cases h
      · rename_i hCond
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hCond
        have hFmt : isQuantTensorOfFormat fmt qVal = true := by
          cases hb : isQuantTensorOfFormat fmt qVal with
          | true => rfl
          | false => exact absurd hb hCond.2
        simp only [Option.some.injEq] at h; subst h
        rcases List.mem_singleton.mp hm with rfl
        dsimp only
        unfold isQuantTensorOfFormat at hFmt
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hFmt
        have h0 := hFmt.2 0 hPos
        simp only [hPos, ↓reduceDIte] at h0
        cases hq0 : qVal.data ⟨0, hPos⟩ with
        | quantPal _ _ _ => trivial
        | quantInt _ _ _ _ _ _ =>
          rw [hq0] at h0
          cases fmt <;> simp [Vane.Quant.QuantFormat.isPalette] at hPal
          simp [Vane.Quant.QuantFormat.isInteger] at h0
        | fp16 _ | deqPal _ _ _ | deqInt _ _ _ _ _ _ =>
          rw [hq0] at h0; cases h0
    · dsimp only at h; generalize unliftFp16Tensors? [qVal] = ou at h; rcases ou with _ | insF; · cases h
      exact map_liftFp16_notDeqInt h hm hPos
  · dsimp only at h; generalize unliftFp16Tensors? (qVal :: x :: xs) = ou at h; rcases ou with _ | insF; · cases h
    exact map_liftFp16_notDeqInt h hm hPos

private theorem evalNodes_directPalWeight_notDeqInt {g : SSAGraph CoreOp} (hwf : WellFormed g)
    (env : Env UInt16) :
    ∀ (idx : Nat) (_hidx : idx ≤ g.nodes.size) (envIdx : Env CoreQuantScalar),
      evalNodes coreFp16QuantSem (liftFp16Env env) (g.nodes.toList.take idx) = some envIdx →
      ∀ (v : ValueId) (qv : TensorVal CoreQuantScalar),
        v ∈ g.allDefinedIdsBefore idx →
        envIdx v = some qv →
        isDirectPalWeightCore g v = true →
        ∀ (hPos : 0 < shapeProd qv.shape),
          match qv.data ⟨0, hPos⟩ with
          | .deqInt _ _ _ _ _ _ => False
          | _ => True := by
  intro idx
  induction idx with
  | zero =>
    intro _ envIdx hev v qv _ hEnv _ hPos
    simp only [List.take_zero, evalNodes, Option.some.injEq] at hev; subst hev
    unfold liftFp16Env at hEnv
    cases h0 : env v with
    | none => simp [h0] at hEnv
    | some tF => simp only [h0, Option.map_some, Option.some.injEq] at hEnv; subst hEnv; trivial
  | succ k ih =>
    intro hkLe envNext hev v qv hvDef hEnv hPal hPos
    have hkLt : k < g.nodes.size := Nat.lt_of_succ_le hkLe
    obtain ⟨envPre, ins, outs, hevPre, _, hop, hSm, rfl⟩ := evalNodes_take_succ_elim coreFp16QuantSem hkLt hev
    let nd := g.nodes[k]
    rcases bindOutputs_mem_or_prev (shapesMatch_len hSm) hEnv with ⟨hNotOut, hPre⟩ | ⟨hIsOut, hMemOut⟩
    · exact ih (Nat.le_of_lt hkLt) envPre hevPre v qv
        (mem_allDefinedIdsBefore_prev hkLt hvDef hNotOut) hPre hPal hPos
    · unfold isDirectPalWeightCore at hPal; rw [findProducerNode?_at_k hwf hkLt hIsOut] at hPal
      cases hOp : (g.nodes[k]'hkLt).op with
      | const payload =>
        cases payload with
        | quant q => rw [hOp] at hop; exact coreFp16QuantEvalCompute_constQuant_notDeqInt q _ _ _ hop qv hMemOut hPos
        | f32 _ | fp16 _ => simp [hOp] at hPal
      | dequantize fmt =>
        simp only [hOp] at hPal; rw [hOp] at hop
        exact coreFp16QuantEvalCompute_deqPal_notDeqInt fmt _ _ _ hPal hop qv hMemOut hPos
      | _ => simp [hOp] at hPal

private theorem evalCoreConvQuantVal_bitExact_act
    (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat)
    (neAct : NeActSpec) (convAct : ConvActivation)
    (xF16 : TensorVal UInt16) (w : TensorVal CoreQuantScalar)
    (b? : Option (TensorVal UInt16)) (c y : TensorVal CoreQuantScalar)
    (convOutTy actOutTy : TensorType)
    (hAct : neActToConvAct neAct = some convAct)
    (hBit : isBitExactConvAct neAct = true)
    (hTyEq : convOutTy = actOutTy)
    (hConv : evalCoreConvQuantVal kh kw sh sw pads groups .none xF16 w b? convOutTy = some [c])
    (hLut : coreFp16QuantSem.evalOp (.lut neAct) [c] [actOutTy] = some [y])
    (hSup : ∀ actDesc, extractConvAct? convAct = some actDesc →
      ∀ (hPos : 0 < shapeProd w.shape),
        match w.data ⟨0, hPos⟩ with
        | .deqPal _ _ _ => actDesc.quantSupported true = true
        | .deqInt _ _ _ _ _ _ => actDesc.quantSupported false = true
        | _ => True) :
    evalCoreConvQuantVal kh kw sh sw pads groups convAct xF16 w b? actOutTy = some [y] := by
  subst hTyEq
  unfold evalCoreConvQuantVal at hConv ⊢
  obtain ⟨hPreF, hConv⟩ := ite_false_eq_some hConv
  simp only [hPreF, Bool.false_eq_true, ↓reduceIte]
  split at hConv
  · rename_i inD outD act0 hIn hOut hAct0
    simp only [extractConvAct?, Option.some.injEq] at hAct0; subst hAct0
    cases hGeom : checkCoreConvGeom? inD outD kh kw 1 1 pads 1 with
    | none => rw [hGeom] at hConv; cases hConv
    | some g3 =>
      rcases g3 with ⟨pt, pl, isDw⟩
      cases isDw with
      | true => rw [hGeom] at hConv; cases hConv
      | false =>
        rw [hGeom] at hConv; dsimp only at hConv
        obtain ⟨hShOk, hConv⟩ := ite_eq_some hConv
        obtain ⟨outT, hOutT, hCEq⟩ := Option.map_eq_some_iff.mp hConv
        have hC : c = liftFp16Tensor (tensorToTensorValLogical convOutTy.shape.toList outD hOut outT) :=
          (List.cons.inj hCEq).1.symm
        subst hC
        have hDtFp16 : convOutTy.dtype = .fp16 := by
          simp only [Bool.or_eq_false_iff] at hPreF
          exact dtype_eq_of_beq_f (by simpa [bne] using hPreF.1.1.1.1.1)
        unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hLut; dsimp only at hLut
        let cF := tensorToTensorValLogical convOutTy.shape.toList outD hOut outT
        rw [show unliftFp16Tensors? [liftFp16Tensor cF] = some [cF] by simp [unliftFp16Tensors?, unliftFp16Tensor_lift]] at hLut
        obtain ⟨ysF, hActF, hYEq⟩ := Option.map_eq_some_iff.mp hLut
        dsimp only [coreFp16EvalCompute] at hActF
        rw [hDtFp16, show (DType.fp16 != DType.fp16) = false from rfl] at hActF
        simp only [Bool.false_eq_true, ↓reduceIte] at hActF
        cases hActOp : extractNeActOp? neAct with
        | none => rw [hActOp] at hActF; cases hActF
        | some actOp =>
          rw [hActOp] at hActF
          split at hActF
          · rename_i actOp' outD1 hActEq hOut1
            cases hActEq
            rcases Option.some.inj (hOut.symm.trans hOut1) with rfl
            have hShSelf : cF.shape = convOutTy.shape.toList := rfl
            simp only [hShSelf, ↓reduceDIte] at hActF
            cases hActF
            simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hYEq; subst hYEq
            obtain ⟨actDesc, hExtC, _, hEvalEq⟩ := bitExact_convAct_desc_valid hAct hBit hActOp
            split
            · rename_i inD2 outD2 actD2 hIn2 hOut2 hAct2
              rcases Option.some.inj (hIn.symm.trans hIn2) with rfl
              rcases Option.some.inj (hOut.symm.trans hOut2) with rfl
              rcases Option.some.inj (hExtC.symm.trans hAct2) with rfl
              simp only [hGeom, hShOk, ↓reduceIte]
              rw [evalCoreConvQuantOutTensor_act hOutT (hSup actDesc hExtC)]
              simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true]
              congr 2; funext ch r col
              rw [tensorValToTensorLogical_tensorToTensorValLogical]
              exact hEvalEq (outT ch r col) (evalCoreConvQuantOutTensor_valid hOutT ch r col)
            · rename_i hN; exact False.elim (hN inD outD actDesc hIn hOut hExtC)
          · cases hActF
  · cases hConv

private theorem rewriteNodeInPlace_preservesSem_at {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    (newOp : Op) (newInputs : Array ValueId) (newName? : Option String := none)
    (env : Env α)
    (hstep : ∀ (envIdx envAfter : Env α),
      inputShapesMatch env g.inputs.toList = true →
      evalNodes sem env (g.nodes.toList.take idx) = some envIdx →
      evalNode sem envIdx g.nodes[idx] = some envAfter →
      evalNode sem envIdx { g.nodes[idx] with
        name := newName?.getD g.nodes[idx].name, op := newOp, inputs := newInputs } = some envAfter)
    (outs : List (TensorVal α))
    (hout : evalGraphOutputs sem g env = some outs) :
    evalGraphOutputs sem (rewriteNodeInPlace g idx newOp newInputs newName?) env = some outs := by
  let newNd : IRNode Op := { g.nodes[idx] with name := newName?.getD g.nodes[idx].name, op := newOp, inputs := newInputs }
  have hEq : rewriteNodeInPlace g idx newOp newInputs newName? =
      { g with nodes := (g.nodes.toList.take idx ++ [] ++ [newNd] ++ g.nodes.toList.drop (idx + 1)).toArray } := by
    have hmin : min idx g.nodes.size = idx := Nat.min_eq_left (Nat.le_of_lt hidx)
    unfold rewriteNodeInPlace; congr 1
    apply Array.toList_inj.mp; change _ = g.nodes.toList.take idx ++ [] ++ [newNd] ++ g.nodes.toList.drop (idx + 1)
    apply List.ext_getElem
    · simp [hmin]; omega
    · intro k hk1 _
      simp only [Array.getElem_toList, Array.getElem_modify, List.append_nil]
      by_cases hlt : k < idx
      · simp only [show idx ≠ k by omega, ↓reduceIte]
        rw [List.getElem_append_left (by simp [hmin]; omega), List.getElem_append_left (by simp; omega), List.getElem_take]; rfl
      · by_cases heq : idx = k
        · subst heq; simp only [↓reduceIte]
          rw [List.getElem_append_left (by simp [hmin]), List.getElem_append_right (by simp; omega)]; simp [hmin, newNd]
        · simp only [heq, ↓reduceIte]
          rw [List.getElem_append_right (by simp [hmin]; omega)]
          simp [hmin, Nat.add_sub_cancel' (by omega : idx + 1 ≤ k)]
  rw [hEq]
  exact insertBeforeAndRewrite_preservesSem_at sem hwf hidx [] newNd env
    (fun envIdx envAfter hIn hevPre hevI => ⟨envIdx, envAfter, rfl, hstep envIdx envAfter hIn hevPre hevI, fun _ _ => rfl⟩)
    outs hout

private theorem lookupAll_get1 {α : Type} {env : Env α} {ids : List ValueId} {x w : TensorVal α} {rest : List (TensorVal α)}
    (h : lookupAll env ids = some (x :: w :: rest)) :
    ∃ wId, ids[1]? = some wId ∧ env wId = some w := by
  rcases ids with _ | ⟨_, _ | ⟨wId, _⟩⟩
  · cases h
  · obtain ⟨_, _, hEq⟩ := lookupAll_one_elim h; cases hEq
  · obtain ⟨_, _, _, h1, hEq1⟩ := lookupAll_cons_elim h
    obtain ⟨_, _, hw, _, hEq2⟩ := lookupAll_cons_elim h1
    subst hEq2; injection hEq1 with _ htl; injection htl with hwEq; subst hwEq
    exact ⟨wId, rfl, hw⟩

private theorem ruleFuseConvAct_bitExact_quant_sem {g g' : SSAGraph CoreOp}
    (hwf : WellFormed g) (hBit : GraphBitExactConvActs g)
    (happ : ruleFuseConvAct.apply g = some g') :
    ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
      evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) = some qOuts →
      evalGraphOutputs coreFp16QuantSem g' (liftFp16Env env) = some qOuts := by
  obtain ⟨idx, hidx, j, hjLt, hjSz, neAct, convAct, inId, actOutId, actOutTy,
    kh, kw, sh, sw, pads, groups, hasBias, hIOp, hIIn, hIOut, hna, _, hfp, hJOp, hJOut, hLegal, rfl⟩ :=
    ruleFuseConvAct_elim happ
  have hBitAct : isBitExactConvAct neAct = true :=
    hBit idx hidx neAct inId (g.nodes[j]'hjSz) kh kw sh sw pads groups hasBias
      hIOp hIIn (by rw [hna]; simp) hfp hJOp
  intro env qOuts hqOuts
  apply rewriteNodeInPlace_preservesSem_at coreFp16QuantSem hwf hidx
    (.conv kh kw sh sw pads groups hasBias convAct) (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name)
    (liftFp16Env env) _ qOuts hqOuts
  intro envIdx envAfter _ hevPre hevI
  obtain ⟨convIns, c, hluJ, hEnvIn, hopJ⟩ :=
    evalNodes_take_node_at_j coreFp16QuantSem hwf hjLt hidx hJOut hevPre
  rw [hJOp] at hopJ
  obtain ⟨lutIns, y, hluI, hopI, hsmI, rfl⟩ := evalNode_singleOut_elim hIOut hevI
  rw [hIIn] at hluI; rw [hIOp] at hopI
  simp only [lookupAll, hEnvIn, Option.some.injEq] at hluI; subst hluI
  have hActFromFp16 : ∀ (cF : TensorVal UInt16), c = liftFp16Tensor cF →
      ∃ yF, y = liftFp16Tensor yF ∧ coreFp16Sem.evalOp (.lut neAct) [cF] [actOutTy] = some [yF] := by
    intro cF hCEq; rw [hCEq] at hopI
    unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hopI; dsimp only at hopI
    rw [show unliftFp16Tensors? [liftFp16Tensor cF] = some [cF] by simp [unliftFp16Tensors?, unliftFp16Tensor_lift]] at hopI
    obtain ⟨ysF, hysF, hmap⟩ := Option.map_eq_some_iff.mp hopI
    rcases ysF with _ | ⟨yF, _ | _⟩
    · cases hmap
    · exact ⟨yF, (List.cons.inj hmap).1.symm, hysF⟩
    · cases hmap
  have hWQuantSup : ∀ (w : TensorVal CoreQuantScalar) (wId : ValueId),
      (g.nodes[j]'hjSz).inputs[1]? = some wId → envIdx wId = some w → unliftFp16Tensor? w = none →
      ∀ actDesc, extractConvAct? convAct = some actDesc →
        ∀ (hPos : 0 < shapeProd w.shape),
          match w.data ⟨0, hPos⟩ with
          | .deqPal _ _ _ => actDesc.quantSupported true = true
          | .deqInt _ _ _ _ _ _ => actDesc.quantSupported false = true
          | _ => True := by
    intro w wId hwId hEnvW hwNone actDesc hExtA hPos
    have hwDefIdx : wId ∈ g.allDefinedIdsBefore idx := by
      simp only [Array.getElem?_eq_some_iff] at hwId
      exact defBeforeUse_of_lt hwf hjLt hjSz (hwId.2 ▸ List.getElem_mem (l := (g.nodes[j]'hjSz).inputs.toList) (by simpa using hwId.1))
    unfold isConvActQuantLegalCore at hLegal
    cases hIsQ : isConvQuantWeightCore g (g.nodes[j]'hjSz) with
    | false =>
      unfold isConvQuantWeightCore at hIsQ; rw [hwId] at hIsQ
      have ⟨wF, hwLift⟩ := evalNodes_nonQuantCarrier_fp16 hwf env idx (Nat.le_of_lt hidx) envIdx hevPre wId w
        (g.nodes.size + 1) (by omega) hwDefIdx hEnvW hIsQ
      rw [hwLift, unliftFp16Tensor_lift] at hwNone; cases hwNone
    | true =>
      simp only [hIsQ, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hLegal
      cases convAct with
      | none | relu => cases hExtA; cases w.data ⟨0, hPos⟩ <;> trivial
      | lut lspec =>
        simp only [hwId] at hLegal
        cases hPal : isDirectPalWeightCore g wId with
        | true =>
          simp only [hPal, ↓reduceIte] at hLegal
          have hNotInt := evalNodes_directPalWeight_notDeqInt hwf env idx (Nat.le_of_lt hidx) envIdx hevPre wId w hwDefIdx hEnvW hPal hPos
          cases hw0 : w.data ⟨0, hPos⟩ with
          | deqPal _ _ _ => exact quantSupported_of_quantFormatSupportsLut (isPal := true) hExtA hLegal
          | deqInt _ _ _ _ _ _ => rw [hw0] at hNotInt; exact False.elim hNotInt
          | _ => trivial
        | false =>
          simp only [hPal, Bool.false_eq_true, ↓reduceIte] at hLegal
          have hSupF := quantSupported_of_quantFormatSupportsLut (isPal := false) hExtA hLegal
          have hSupT : actDesc.quantSupported true = true := by
            cases actDesc with | none | relu => rfl | lut op => simp [ConvActDesc.quantSupported] at hSupF ⊢; exact hSupF.1
          cases w.data ⟨0, hPos⟩ <;> first | exact hSupT | exact hSupF | trivial
  have hDisp : ∀ (xF : TensorVal UInt16) (w : TensorVal CoreQuantScalar) (bF? : Option (TensorVal UInt16))
      (hW : ∃ wId, (g.nodes[j]'hjSz).inputs[1]? = some wId ∧ envIdx wId = some w),
      (match unliftFp16Tensor? w with
       | some wF => (evalCoreConvVal kh kw sh sw pads groups .none xF wF bF? actOutTy).map (·.map liftFp16Tensor)
       | none => evalCoreConvQuantVal kh kw sh sw pads groups .none xF w bF? actOutTy) = some [c] →
      (match unliftFp16Tensor? w with
       | some wF => (evalCoreConvVal kh kw sh sw pads groups convAct xF wF bF? actOutTy).map (·.map liftFp16Tensor)
       | none => evalCoreConvQuantVal kh kw sh sw pads groups convAct xF w bF? actOutTy) = some [y] := by
    intro xF w bF? ⟨wId, hwId, hEnvW⟩ hD
    cases hw : unliftFp16Tensor? w with
    | some wF =>
      simp only [hw] at hD ⊢
      obtain ⟨csF, hcsF, hmap⟩ := Option.map_eq_some_iff.mp hD
      rcases csF with _ | ⟨cF, _ | _⟩
      · cases hmap
      · obtain ⟨yF, rfl, hActF⟩ := hActFromFp16 cF (List.cons.inj hmap).1.symm
        exact congrArg (Option.map (List.map liftFp16Tensor))
          (evalCoreConvVal_bitExact_act kh kw sh sw pads groups neAct convAct xF wF bF? cF yF actOutTy hna hBitAct hcsF hActF)
      · cases hmap
    | none =>
      simp only [hw] at hD ⊢
      exact evalCoreConvQuantVal_bitExact_act kh kw sh sw pads groups neAct convAct
        xF w bF? c y actOutTy actOutTy hna hBitAct rfl hD hopI (hWQuantSup w wId hwId hEnvW hw)
  have hFused : coreFp16QuantSem.evalOp (.conv kh kw sh sw pads groups hasBias convAct) convIns [actOutTy] = some [y] := by
    unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hopJ ⊢; dsimp only at hopJ ⊢
    rcases convIns with _ | ⟨x, _ | ⟨w, _ | ⟨b, _ | _⟩⟩⟩ <;> try cases hopJ
    · dsimp only at hopJ ⊢; cases hasBias with
      | true => simp at hopJ
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hopJ ⊢
        cases hx : unliftFp16Tensor? x with
        | none => simp [hx] at hopJ
        | some xF =>
          simp only [hx] at hopJ ⊢
          obtain ⟨wId, hwId, hEnvW⟩ := lookupAll_get1 hluJ
          exact hDisp xF w none ⟨wId, by rw [← Array.getElem?_toList]; exact hwId, hEnvW⟩ hopJ
    · dsimp only at hopJ ⊢; cases hasBias with
      | false => simp at hopJ
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hopJ ⊢
        cases hx : unliftFp16Tensor? x with
        | none => simp [hx] at hopJ
        | some xF =>
          cases hb : unliftFp16Tensor? b with
          | none => simp [hx, hb] at hopJ
          | some bF =>
            simp only [hx, hb] at hopJ ⊢
            obtain ⟨wId, hwId, hEnvW⟩ := lookupAll_get1 hluJ
            exact hDisp xF w (some bF) ⟨wId, by rw [← Array.getElem?_toList]; exact hwId, hEnvW⟩ hopJ
  exact evalNode_singleOut_intro (by simpa using hIOut) hluJ hFused hsmI

private theorem fuseConvActCore_bitExact_coreFp16QuantSem (g : SSAGraph CoreOp)
    (hwf : WellFormed g) (hBit : GraphBitExactConvActs g) :
    ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
      evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) = some qOuts →
      evalGraphOutputs coreFp16QuantSem (fuseConvActCore g).1 (liftFp16Env env) = some qOuts := by
  rw [show (fuseConvActCore g).1 = dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvAct] g) by
    unfold fuseConvActCore; dsimp only; rw [applyRewritesCounted_fst]]
  have ⟨⟨hwf1, _⟩, hsem1⟩ := applyRewrites_single_ind ruleFuseConvAct
    (fun g => WellFormed g ∧ GraphBitExactConvActs g)
    (fun g1 g2 => ∀ (env : Env UInt16) (qOuts : List (TensorVal CoreQuantScalar)),
      evalGraphOutputs coreFp16QuantSem g1 (liftFp16Env env) = some qOuts →
      evalGraphOutputs coreFp16QuantSem g2 (liftFp16Env env) = some qOuts)
    (fun _ _ _ h => h) (fun _ _ _ h1 h2 env outs hout => h2 env outs (h1 env outs hout))
    (fun g0 g1 hP happ => ⟨ruleFuseConvAct_preservesWF g0 g1 hP.1 happ, ruleFuseConvAct_preserves_bitExact hP.1 hP.2 happ⟩)
    (fun _ _ hP happ => ruleFuseConvAct_bitExact_quant_sem hP.1 hP.2 happ)
    (g.nodes.size + 1) g ⟨hwf, hBit⟩
  exact fun env outs hout => evalGraph_dce coreFp16QuantSem _ hwf1 (liftFp16Env env) outs (hsem1 env outs hout)

private theorem unflatten3D_flatIdx4D {h r c : Nat} (hr : 0 < r) (hc : 0 < c) {i : Nat}
    (hi : i < h * (r * c)) :
    ∃ (bi : Fin h) (ri : Fin r) (ci : Fin c), flatIdx4D { c := h, h := r, w := c } bi.val ri.val ci.val = i := by
  have hrcPos : 0 < r * c := Nat.mul_pos hr hc
  refine ⟨⟨i / (r * c), (Nat.div_lt_iff_lt_mul hrcPos).mpr hi⟩,
    ⟨(i % (r * c)) / c, (Nat.div_lt_iff_lt_mul hc).mpr (Nat.mod_lt _ hrcPos)⟩,
    ⟨(i % (r * c)) % c, Nat.mod_lt _ hc⟩, ?_⟩
  dsimp only [flatIdx4D]
  have h1 : (i % (r * c)) / c * c + (i % (r * c)) % c = i % (r * c) := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have h2 : i / (r * c) * (r * c) + i % (r * c) = i := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  omega

private theorem evalTranspose_0132_unlift {h r c : Nat} (hh : 0 < h) (hr : 0 < r) (hc : 0 < c)
    {orig tT : TensorVal CoreQuantScalar} {tTF : TensorVal UInt16}
    (hSh : orig.shape = [1, h, r, c])
    (hTr : evalTranspose #[0, 1, 3, 2] orig = some tT)
    (hUnl : unliftFp16Tensor? tT = some tTF) :
    ∃ origF : TensorVal UInt16,
      orig = liftFp16Tensor origF ∧ evalTranspose #[0, 1, 3, 2] origF = some tTF := by
  have hTlift : tT = liftFp16Tensor tTF := liftFp16Tensor_of_unlift hUnl; subst hTlift
  obtain ⟨hTSh, hData⟩ := evalTranspose_0132_data_poly hh hr hc hSh hTr
  have hOrigFp16 : ∀ i : Fin (shapeProd orig.shape), isFp16Scalar (orig.data i) = true := by
    intro i
    obtain ⟨bi, ri, ci, hIdxEq⟩ := unflatten3D_flatIdx4D (h := h) hr hc
      (Nat.lt_of_lt_of_eq i.isLt (by rw [hSh]; simp [shapeProd, Nat.one_mul, Nat.mul_one]))
    have hEq := hData bi ci ri
    rw [show (⟨flatIdx4D { c := h, h := r, w := c } bi.val ri.val ci.val, _⟩ : Fin (shapeProd orig.shape)) = i from Fin.ext hIdxEq] at hEq
    rw [← hEq]; rfl
  obtain ⟨origF, rfl⟩ := eq_liftFp16Tensor_of_all_fp16 hOrigFp16
  refine ⟨origF, rfl, ?_⟩
  have hShF : origF.shape = [1, h, r, c] := hSh
  obtain ⟨tTF', hTrF⟩ := evalTranspose_0132_exists_4D hh hr hc origF hShF
  obtain ⟨hTSh', hData'⟩ := evalTranspose_0132_data_poly hh hr hc hShF hTrF
  rw [hTrF]; congr 1
  refine tensorVal_eq_of_data (hTSh'.trans hTSh.symm) fun i => ?_
  obtain ⟨bi, ci, ri, hIdxEq⟩ := unflatten3D_flatIdx4D (h := h) hc hr
    (Nat.lt_of_lt_of_eq i.isLt (by rw [hTSh']; simp [shapeProd, Nat.one_mul, Nat.mul_one]))
  exact (congrArg tTF'.data (Fin.ext hIdxEq.symm)).trans <|
    (hData' bi ci ri).trans <| (CoreQuantScalar.fp16.inj (hData bi ci ri)).symm.trans (congrArg tTF.data (Fin.ext hIdxEq))

private theorem fuseMatmulTransposeLoop_bitExact_coreFp16QuantSem (fuel : Nat) (g g' : SSAGraph CoreOp)
    (acc cnt : Nat) (hwf : WellFormed g) (hBit : GraphBitExactMatmul4D g)
    (h : fuseMatmulTransposeLoop fuel g acc = .ok (g', cnt)) :
    SemRefines coreFp16QuantSem g g' := by
  have hTrRawElim : ∀ {orig tT : TensorVal CoreQuantScalar} {ty : TensorType},
      coreFp16QuantSem.evalOp (.transpose #[0, 1, 3, 2]) [orig] [ty] = some [tT] →
      evalTranspose #[0, 1, 3, 2] orig = some tT := by
    intro orig tT ty hOp
    unfold coreFp16QuantSem mkCoreSemantics at hOp; dsimp only at hOp
    obtain ⟨t1, h1, hEq⟩ := Option.map_eq_some_iff.mp hOp; cases (List.cons.inj hEq).1; exact h1
  refine fuseMatmulTransposeLoop_bitExact_of_laws coreFp16QuantSem (fun _ _ hwf0 hBit0 hs =>
    fuseMatmulTransposeStep_bitExact_of_laws coreFp16QuantSem ?_ ?_ hwf0 hBit0 hs) fuel g g' acc cnt hwf hBit h
  · intro trB scaleBits hH m k n origA aT bVal y _ outTy hmGt1 hkLe128 hOrigShVal hbShVal houtSh hopJ hMm
    have hTrRaw := hTrRawElim hopJ
    obtain ⟨hhP, hkP, hmP⟩ := evalTranspose_0132_pos_4D hOrigShVal hTrRaw
    unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hMm ⊢; dsimp only at hMm ⊢
    cases huA : unliftFp16Tensor? aT with
    | none => simp [unliftFp16Tensors?, huA] at hMm
    | some aTF =>
      cases huB : unliftFp16Tensor? bVal with
      | none => simp [unliftFp16Tensors?, huA, huB] at hMm
      | some bF =>
        simp only [unliftFp16Tensors?, huA, huB] at hMm
        obtain ⟨origAF, hOrigLift, hTrF⟩ := evalTranspose_0132_unlift hhP hkP hmP hOrigShVal hTrRaw huA
        have hEqMm := matmulTranspose4D_bitExact_coreFp16Sem.2 trB scaleBits hH m k n origAF aTF bF outTy hmGt1 hkLe128
          (by rwa [hOrigLift] at hOrigShVal) (by rwa [liftFp16Tensor_of_unlift huB] at hbShVal) houtSh
          (by unfold coreFp16Sem mkCoreSemantics; dsimp only; rw [hTrF]; rfl)
        rw [hOrigLift, liftFp16Tensor_of_unlift huB]; simp only [unliftFp16Tensors?, unliftFp16Tensor_lift]
        exact (congrArg (Option.map (List.map liftFp16Tensor)) hEqMm).symm.trans hMm
  · intro trA scaleBits hH m k n aVal origB bT y _ outTy hkGt1 hnLe128 haShVal hOrigShVal houtSh hopJ hMm
    have hTrRaw := hTrRawElim hopJ
    obtain ⟨hhP, hnP, hkP⟩ := evalTranspose_0132_pos_4D hOrigShVal hTrRaw
    unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hMm ⊢; dsimp only at hMm ⊢
    cases huA : unliftFp16Tensor? aVal with
    | none => simp [unliftFp16Tensors?, huA] at hMm
    | some aF =>
      cases huB : unliftFp16Tensor? bT with
      | none => simp [unliftFp16Tensors?, huA, huB] at hMm
      | some bTF =>
        simp only [unliftFp16Tensors?, huA, huB] at hMm
        obtain ⟨origBF, hOrigLift, hTrF⟩ := evalTranspose_0132_unlift hhP hnP hkP hOrigShVal hTrRaw huB
        have hEqMm := matmulTranspose4D_bitExact_coreFp16Sem.1 trA scaleBits hH m k n aF origBF bTF outTy hkGt1 hnLe128
          (by rwa [liftFp16Tensor_of_unlift huA] at haShVal) (by rwa [hOrigLift] at hOrigShVal) houtSh
          (by unfold coreFp16Sem mkCoreSemantics; dsimp only; rw [hTrF]; rfl)
        rw [liftFp16Tensor_of_unlift huA, hOrigLift]; simp only [unliftFp16Tensors?, unliftFp16Tensor_lift]
        exact (congrArg (Option.map (List.map liftFp16Tensor)) hEqMm).symm.trans hMm

theorem e2e_strict_verified_fused_concurrent_sound : S_e2e_strict_verified_fused_concurrent := by
  intro g0 g1 mmTrCnt fuel opts stripMode allowW aneProg aneOut cm
    hwf0 hBitConv0 hBitMm0 gConv hMmTr g2 hLower hComp
  have hwfConv : WellFormed gConv := wellFormed_fuseConvActCore g0 hwf0
  have hsemConv := fuseConvActCore_bitExact_coreFp16QuantSem g0 hwf0 hBitConv0
  have hBitMmConv : GraphBitExactMatmul4D gConv :=
    fuseConvActCore_preserves_bitExactMatmul4D g0 hwf0 hBitMm0
  have hwf1 : WellFormed g1 := fuseMatmulTransposeLoop_wf _ gConv g1 0 mmTrCnt hwfConv hMmTr
  have hsem1 : SemRefines coreFp16QuantSem gConv g1 :=
    fuseMatmulTransposeLoop_bitExact_coreFp16QuantSem _ gConv g1 0 mmTrCnt hwfConv hBitMmConv hMmTr
  obtain ⟨hCore, summary, fps, hFp, hSz, hFresh, hDon, hEval1⟩ :=
    e2e_strict_verified_concurrent_sound g1 fuel opts stripMode allowW
      aneProg aneOut cm hwf1 hLower hComp
  refine ⟨hCore, summary, fps, hFp, hSz, hFresh, hDon, ?_⟩
  intro env ysCore hNonNaN hNeNorm hEval0
  have hEval1' : evalCoreFp16Outputs g1 env = some ysCore := by
    unfold evalCoreFp16Outputs at hEval0 ⊢
    cases hev0 : evalGraphOutputs coreFp16QuantSem g0 (liftFp16Env env) with
    | none => simp [hev0] at hEval0
    | some qOuts =>
      simp only [hev0, Option.bind_some] at hEval0
      rw [hsem1 (liftFp16Env env) qOuts (hsemConv env qOuts hev0)]
      exact hEval0
  exact hEval1 env ysCore hNonNaN hNeNorm hEval1'

-- ============================================================================
-- 8. Concrete Kernel-Checked Firing Witnesses (`S_fusion_concrete_firing_witnesses`)
-- ============================================================================

private theorem float_eq_of_toBits {a b : Float} (h : a.toBits = b.toBits) : a = b := by
  cases a with | ofModel ma =>
  cases b with | ofModel mb =>
  cases ma with | mk ba va =>
  cases mb with | mk bb vb =>
  dsimp only [Float.toBits] at h
  subst h; rfl

private theorem float_sqrt_4 : Float.sqrt 4.0 = 2.0 := by
  apply float_eq_of_toBits
  dsimp only [Float.sqrt, Float.Model.sqrt, Float.Model.UnpackedFloat.sqrt,
    Float.Model.UnpackedFloat.sqrtCore]
  have h4 : (4.0 : Float).toModel.unpack =
      Float.Model.UnpackedFloat.finite .positive 4503599627370496 (-50) (by decide) := rfl
  rw [h4]; dsimp only
  have hte : min ((-50 : Int).ediv 2)
      (Float.Model.Format.binary64.targetExponent
        ((Float.Model.totalExponent 4503599627370496 (-50) + 1).ediv 2)) = -51 := by decide
  rw [hte]
  have hsh : (4503599627370496 <<< (-50 - 2 * (-51 : Int)).toNat) =
      4503599627370496 * 4503599627370496 := by decide
  rw [hsh, nat_sqrt_mul_self]
  decide

private theorem forIn_range_one {m : Type → Type} [Monad m] [LawfulMonad m] {β : Type}
    (init : β) (f : Nat → β → m (ForInStep β)) :
    forIn [:1] init f = (f 0 init >>= fun s => match s with | .done b => pure b | .yield b => pure b) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  simp; rfl

private theorem computeFoldedScale_div2_concrete (nm : String) :
    computeFoldedScale nm 0x3c00 (f16ToFloat 0x4000) true = .ok (some 0x3800) := by
  unfold computeFoldedScale
  have h2 : f16ToFloat 0x4000 = 2.0 := float_eq_of_toBits (by decide)
  have h1 : f16ToFloat 0x3c00 = 1.0 := float_eq_of_toBits (by decide)
  have hne0 : ((2.0 : Float) == 0.0) = false := by decide
  have hdiv : (1.0 : Float) / 2.0 = 0.5 := float_eq_of_toBits (by decide)
  have hf16 : floatToF16CanonicalZero 0.5 = 0x3800 := by decide
  simp only [h2, h1, Bool.true_and, hne0, Bool.false_eq_true, ↓reduceIte, hdiv, hf16, pure, Except.pure]
  split
  · rfl
  · rename_i hneg
    exact absurd (by decide) hneg

private theorem computeBNAffineF64_concrete (ctx : String) :
    computeBNAffineF64 #[2.0] #[3.0] #[1.0] #[4.0] 0.0 1 ctx = .ok (#[1.0], #[2.0]) := by
  unfold computeBNAffineF64
  have h1 : ((0.0 : Float).isNaN || (0.0 : Float).isInf || decide ((0.0 : Float) < 0.0)) = false := by decide
  have h2 : ¬((4.0 : Float) < 0.0) := by decide
  have h3 : (4.0 : Float) + 0.0 = 4.0 := float_eq_of_toBits (by decide)
  have h4 : (decide ((4.0 : Float) <= 0.0) || (4.0 : Float).isNaN || (4.0 : Float).isInf) = false := by decide
  have h5 : (2.0 : Float) / 2.0 = 1.0 := float_eq_of_toBits (by decide)
  have h6 : ((1.0 : Float).isNaN || (1.0 : Float).isInf) = false := by decide
  have h7 : (3.0 : Float) - (1.0 : Float) * 1.0 = 2.0 := float_eq_of_toBits (by decide)
  have hg4 : (#[4.0] : Array Float)[0]! = 4.0 := rfl
  have hg2 : (#[2.0] : Array Float)[0]! = 2.0 := rfl
  have hg3 : (#[3.0] : Array Float)[0]! = 3.0 := rfl
  have hg1 : (#[1.0] : Array Float)[0]! = 1.0 := rfl
  simp only [List.size_toArray, List.length_cons, List.length_nil, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, h1, forIn_range_one, hg4, hg2, hg3, hg1,
    h2, h3, h4, float_sqrt_4, h5, h6, h7, bind, Except.bind, pure, Except.pure]
  rfl

private theorem foldBNAffineWeights_concrete :
    foldBNAffineWeights #[1.0] #[1.0] #[1.0] #[2.0] 1 = (#[1.0], #[3.0]) := by
  unfold foldBNAffineWeights
  have h1 : (1.0 : Float) * 1.0 = 1.0 := float_eq_of_toBits (by decide)
  have h2 : (1.0 : Float) + 2.0 = 3.0 := float_eq_of_toBits (by decide)
  have hg1 : (#[1.0] : Array Float)[0]! = 1.0 := rfl
  have hg2 : (#[2.0] : Array Float)[0]! = 2.0 := rfl
  simp only [Id.run, forIn_range_one, List.size_toArray, List.length_cons, List.length_nil,
    Nat.div_one, Nat.zero_mul, Nat.zero_add, hg1, hg2, h1, h2, bind, pure]
  rfl

private theorem wellFormed_of_checks {Op : Type} (g : SSAGraph Op)
    (h1 : (g.inputs.toList.zipIdx.all fun p => p.1.1 == p.2) = true)
    (h2 : (g.inputs.toList.all fun e => e.2.2.shape.toList.all (· > 0)) = true)
    (h3 : g.allDefinedIds.Nodup)
    (h4 : (g.nodes.toList.zipIdx.all fun p =>
      let avail := g.allDefinedIdsBefore p.2
      p.1.inputs.toList.all (avail.elem ·)) = true)
    (h5 : (g.nodes.toList.all fun nd => nd.outputs.toList.all fun o => o.2.shape.toList.all (· > 0)) = true)
    (h6 : (g.outputs.toList.all (g.allDefinedIds.elem ·)) = true) :
    WellFormed g := by
  have hZipMem : ∀ {α : Type} {xs : Array α} {i : Nat} (hi : i < xs.size), (xs[i]'hi, i) ∈ xs.toList.zipIdx := by
    intro α xs i hi
    have hi' : i < xs.toList.zipIdx.length := by simp [hi]
    rw [← show xs.toList.zipIdx[i]'hi' = (xs[i]'hi, i) by simp]; exact List.getElem_mem hi'
  refine ⟨fun i hi => beq_iff_eq.mp (List.all_eq_true.mp h1 _ (hZipMem hi)),
    fun i hi d hd => decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h2 _ (List.getElem_mem (by simpa using hi))) d hd),
    h3,
    fun i hi v hv => List.mem_of_elem_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h4 _ (hZipMem hi)) v hv),
    fun i hi o ho d hd => decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h5 _ (List.getElem_mem (by simpa using hi))) o ho) d hd),
    fun v hv => List.mem_of_elem_eq_true (List.all_eq_true.mp h6 v hv)⟩

private def witnessTy2 : TensorType := { shape := #[1, 1, 2, 2], dtype := .fp16 }
private def witnessTy1 : TensorType := { shape := #[1, 1, 1, 1], dtype := .fp16 }
private def witnessWTy4 : TensorType := { shape := #[1, 1, 1, 1], dtype := .f32 }
private def witnessTy1f32 : TensorType := { shape := #[1], dtype := .f32 }

private def witnessMmDivGraph : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "a", witnessTy2), (1, "b", witnessTy2)]
  nodes := #[
    { name := "mm", op := .matmul false false 0x3c00, inputs := #[0, 1], outputs := #[(2, witnessTy2)] },
    { name := "div", op := .elemUnary (.scalarDiv 0x4000), inputs := #[2], outputs := #[(3, witnessTy2)] }
  ]
  outputs := #[3]
}

private def witnessMmDivFused : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "a", witnessTy2), (1, "b", witnessTy2)]
  nodes := #[
    { name := "mm", op := .matmul false false 0x3800, inputs := #[0, 1], outputs := #[(3, witnessTy2)] }
  ]
  outputs := #[3]
}

private theorem witness_matmulDiv_firing :
    WellFormed witnessMmDivGraph ∧
    GraphExactMatmulScales witnessMmDivGraph ∧
    (∃ nd ∈ witnessMmDivGraph.nodes.toList, nd.op = .matmul false false 0x3c00) ∧
    (∃ nd ∈ witnessMmDivGraph.nodes.toList, nd.op = .elemUnary (.scalarDiv 0x4000)) ∧
    fuseMatmulCore witnessMmDivGraph = .ok (witnessMmDivFused, 1) ∧
    (1 : Nat) ≥ 1 ∧
    (∃ nd ∈ witnessMmDivFused.nodes.toList, nd.op = .matmul false false 0x3800) := by
  have hTrLoop : fuseMatmulTransposeLoop (witnessMmDivGraph.nodes.size + 1) witnessMmDivGraph 0 =
      .ok (witnessMmDivGraph, 0) := rfl
  have hScaleStep1 : fuseMatmulScaleStep witnessMmDivGraph = .ok (some witnessMmDivFused) := by
    change (match computeFoldedScale "div" 0x3c00 (f16ToFloat 0x4000) true with
      | Except.error e => Except.error e
      | Except.ok (some newBits) =>
        Except.ok (some (dce (rewriteNodeInPlace witnessMmDivGraph 1
          (.matmul false false newBits) #[0, 1] (some "mm"))))
      | Except.ok none => Except.ok none) = Except.ok (some witnessMmDivFused)
    rw [computeFoldedScale_div2_concrete]; rfl
  have hScaleStep2 : fuseMatmulScaleStep witnessMmDivFused = .ok none := rfl
  have hFuseMm : fuseMatmulCore witnessMmDivGraph = .ok (witnessMmDivFused, 1) := by
    unfold fuseMatmulCore; rw [hTrLoop]; dsimp only [bind, Except.bind]
    unfold fuseMatmulScaleLoop; rw [hScaleStep1]; dsimp only [bind, Except.bind]
    unfold fuseMatmulScaleLoop; rw [hScaleStep2]; rfl
  refine ⟨wellFormed_of_checks _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    ?_, ⟨witnessMmDivGraph.nodes[0]'(by decide), by simp [witnessMmDivGraph], rfl⟩,
    ⟨witnessMmDivGraph.nodes[1]'(by decide), by simp [witnessMmDivGraph], rfl⟩, hFuseMm, by omega,
    ⟨witnessMmDivFused.nodes[0]'(by decide), by simp [witnessMmDivFused], rfl⟩⟩
  intro g1 cnt1 hTr1; rw [hTrLoop] at hTr1; cases hTr1
  refine ⟨fun idx hidx => ⟨?_, ?_, ?_, ?_⟩, fun g1' hstep1 => ?_⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ hop; change idx < 2 at hidx; rcases idx with _ | _ | _ <;> first | cases hop | omega
  · intro scBits mmId outId scOutTy mmNd trA trB oldBits newBits aId bId mmOutId mmOutTy
      hop hin hout hprod hmmOp hmmIn hmmOut hcfs
    have hIdx1 : idx = 1 := by change idx < 2 at hidx; rcases idx with _ | _ | _ <;> first | rfl | cases hop | omega
    subst hIdx1; cases hop; change [2] = [mmId] at hin; cases hin
    change some witnessMmDivGraph.nodes[0] = some mmNd at hprod; cases hprod; cases hmmOp
    change computeFoldedScale "div" 0x3c00 (f16ToFloat 0x4000) true = .ok (some newBits) at hcfs
    rw [computeFoldedScale_div2_concrete] at hcfs; cases hcfs
    exact ⟨2, rfl, 1, mkRat 1 2, rfl, rfl, by decide, by rw [Rat.div_def, Rat.one_mul, Rat.inv_def]; rfl⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hop; change idx < 2 at hidx; rcases idx with _ | _ | _ <;> first | cases hop | omega
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hop; change idx < 2 at hidx; rcases idx with _ | _ | _ <;> first | cases hop | omega
  · rw [hScaleStep1] at hstep1; cases hstep1
    refine ⟨fun idx hidx => ?_, fun _ hstep2 => by rw [hScaleStep2] at hstep2; cases hstep2⟩
    have h0 : idx = 0 := by change idx < 1 at hidx; omega
    subst h0
    exact ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ _ _ _ _ _ _ h => (by cases h),
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => (by cases h)⟩

private def witnessConvBnGraph : SSAGraph HighOp := {
  target := .h16
  inputs := #[(0, "x", witnessTy1)]
  nodes := #[
    { name := "w", op := .core (.const (.f32 #[1.0])), inputs := #[], outputs := #[(1, witnessWTy4)] },
    { name := "b", op := .core (.const (.f32 #[1.0])), inputs := #[], outputs := #[(2, witnessTy1f32)] },
    { name := "scale", op := .core (.const (.f32 #[2.0])), inputs := #[], outputs := #[(3, witnessTy1f32)] },
    { name := "bn_b", op := .core (.const (.f32 #[3.0])), inputs := #[], outputs := #[(4, witnessTy1f32)] },
    { name := "mean", op := .core (.const (.f32 #[1.0])), inputs := #[], outputs := #[(5, witnessTy1f32)] },
    { name := "var", op := .core (.const (.f32 #[4.0])), inputs := #[], outputs := #[(6, witnessTy1f32)] },
    { name := "conv", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none),
      inputs := #[0, 1, 2], outputs := #[(7, witnessTy1)] },
    { name := "bn", op := .batchNorm 0.0, inputs := #[7, 3, 4, 5, 6], outputs := #[(8, witnessTy1)] }
  ]
  outputs := #[8]
}

private def witnessConvBnFused : SSAGraph HighOp := {
  target := .h16
  inputs := #[(0, "x", witnessTy1)]
  nodes := #[
    { name := "conv_bn_w", op := .core (.const (.f32 #[1.0])), inputs := #[], outputs := #[(9, witnessWTy4)] },
    { name := "conv_bn_b", op := .core (.const (.f32 #[3.0])), inputs := #[], outputs := #[(10, witnessTy1f32)] },
    { name := "conv", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none),
      inputs := #[0, 9, 10], outputs := #[(8, witnessTy1)] }
  ]
  outputs := #[8]
}

private theorem findFirstNodeMatchExceptHigh_at_last {β : Type}
    (f : Nat → IRNode HighOp → Except String (Option β))
    (pre : List (IRNode HighOp)) (last : IRNode HighOp) (start : Nat)
    (hpre : ∀ k (hk : k < pre.length), f (start + k) pre[k] = .ok none) :
    findFirstNodeMatchExceptHigh f start (pre ++ [last]) = f (start + pre.length) last := by
  induction pre generalizing start with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.add_zero, findFirstNodeMatchExceptHigh,
      bind, Except.bind, pure, Except.pure]
    cases f start last with
    | error e => rfl
    | ok opt => cases opt <;> rfl
  | cons nd rest ih =>
    simp only [List.cons_append, List.length_cons, findFirstNodeMatchExceptHigh, bind, Except.bind]
    have h0 : f start nd = .ok none := hpre 0 (by simp)
    rw [h0]; dsimp only
    have hrest : ∀ k (hk : k < rest.length), f (start + 1 + k) rest[k] = .ok none := by
      intro k hk
      have := hpre (k + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
    rw [ih (start + 1) hrest, Nat.add_assoc, Nat.add_comm 1 rest.length]

private theorem witness_convBn_step1 :
    fuseConvBatchNormStep witnessConvBnGraph = .ok (some witnessConvBnFused) := by
  have hnodes : witnessConvBnGraph.nodes.toList =
      witnessConvBnGraph.nodes.toList.take 7 ++ [witnessConvBnGraph.nodes[7]] := rfl
  unfold fuseConvBatchNormStep; rw [hnodes, findFirstNodeMatchExceptHigh_at_last]
  · rw [show (witnessConvBnGraph.nodes.toList.take 7).length = 7 from rfl, Nat.zero_add]; dsimp only
    rw [← hnodes, show witnessConvBnGraph.nodes[7] = { name := "bn", op := .batchNorm 0.0, inputs := #[7, 3, 4, 5, 6], outputs := #[(8, witnessTy1)] } from rfl]
    dsimp only; rw [show (witnessConvBnGraph.consumerCount 7 == 1) = true from rfl]; simp only [↓reduceIte]
    rw [show findSoleProducerBefore witnessConvBnGraph.nodes.toList 7 7 = some witnessConvBnGraph.nodes[6] from rfl,
        show witnessConvBnGraph.nodes[6] = { name := "conv", op := .core (.conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none), inputs := #[0, 1, 2], outputs := #[(7, witnessTy1)] } from rfl]
    dsimp only; rw [show (witnessTy1 == witnessTy1) = true from rfl]; simp only [↓reduceIte]
    rw [show findSoleProducerBefore witnessConvBnGraph.nodes.toList 7 1 = some witnessConvBnGraph.nodes[0] from rfl,
        show witnessConvBnGraph.nodes[0] = { name := "w", op := .core (.const (.f32 #[1.0])), inputs := #[], outputs := #[(1, witnessWTy4)] } from rfl]
    dsimp only [ConstPayload.toFloat64?]
    rw [show (witnessWTy4.shape.size != 4) = false from rfl,
        show (witnessWTy4.shape[0]! == 0 || (#[1.0] : Array Float).isEmpty || (#[1.0] : Array Float).size % witnessWTy4.shape[0]! != 0) = false from rfl]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show witnessWTy4.shape[0]! = 1 from rfl,
        show (toString "node '" ++ toString "bn" ++ toString "' (Conv+BatchNormalization)") = "node 'bn' (Conv+BatchNormalization)" from rfl,
        show readConvBiasBefore witnessConvBnGraph 7 (some 2) 1 "node 'bn' (Conv+BatchNormalization)" = .ok #[1.0] from rfl,
        show readBnConstBefore witnessConvBnGraph 7 3 "node 'bn' (Conv+BatchNormalization)" "scale" = .ok (.f32 #[2.0], #[2.0]) from rfl,
        show readBnConstBefore witnessConvBnGraph 7 4 "node 'bn' (Conv+BatchNormalization)" "B" = .ok (.f32 #[3.0], #[3.0]) from rfl,
        show readBnConstBefore witnessConvBnGraph 7 5 "node 'bn' (Conv+BatchNormalization)" "mean" = .ok (.f32 #[1.0], #[1.0]) from rfl,
        show readBnConstBefore witnessConvBnGraph 7 6 "node 'bn' (Conv+BatchNormalization)" "var" = .ok (.f32 #[4.0], #[4.0]) from rfl]
    simp only [bind, Except.bind]; rw [computeBNAffineF64_concrete]; dsimp only; rw [foldBNAffineWeights_concrete]; rfl
  · intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by simp [witnessConvBnGraph] at hk; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem witness_convBn_firing :
    WellFormed witnessConvBnGraph ∧
    GraphExactBnFolds witnessConvBnGraph ∧
    (∃ nd ∈ witnessConvBnGraph.nodes.toList, nd.op = .batchNorm 0.0) ∧
    highFuse witnessConvBnGraph = .ok (witnessConvBnFused, 1, 0) ∧
    (1 : Nat) ≥ 1 ∧
    (∃ nd ∈ witnessConvBnFused.nodes.toList, nd.op = .core (.const (.f32 #[1.0]))) ∧
    (∃ nd ∈ witnessConvBnFused.nodes.toList, nd.op = .core (.const (.f32 #[3.0]))) := by
  have hBnStep2 : fuseConvBatchNormStep witnessConvBnFused = .ok none := rfl
  have hHighFuse : highFuse witnessConvBnGraph = .ok (witnessConvBnFused, 1, 0) := by
    unfold highFuse fuseConvBatchNormPass; unfold fuseConvBatchNormLoop
    rw [witness_convBn_step1]; dsimp only [bind, Except.bind]
    unfold fuseConvBatchNormLoop; rw [hBnStep2]; rfl
  have hIdx7OfBn : ∀ {idx} (hidx : idx < witnessConvBnGraph.nodes.size) {eps},
      (witnessConvBnGraph.nodes[idx]'hidx).op = .batchNorm eps → idx = 7 := by
    intro idx hidx eps hop; have hlt : idx < 8 := hidx
    rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | cases hop | omega
  have hConstEq : ∀ {v : ValueId} {j : Nat} (hj : j < witnessConvBnGraph.nodes.size) {p : ConstPayload} {arr vs : Array Float},
      findSoleProducerBefore witnessConvBnGraph.nodes.toList 7 v = some (witnessConvBnGraph.nodes[j]'hj) →
      (witnessConvBnGraph.nodes[j]'hj).op = .core (.const (.f32 arr)) →
      (∃ (nd : IRNode HighOp) (oId : ValueId) (oTy : TensorType),
        findSoleProducerBefore witnessConvBnGraph.nodes.toList 7 v = some nd ∧
        nd.op = .core (.const p) ∧ nd.inputs.toList = [] ∧ nd.outputs.toList = [(oId, oTy)] ∧ p.toFloat64? = some vs) →
      vs = arr := by
    intro v j hj p arr vs hP0 hO0 ⟨nd, _, _, hP, hO, _, _, hF⟩
    rw [hP0] at hP; cases hP; rw [hO0] at hO; cases hO; exact (Option.some.inj hF).symm
  refine ⟨wellFormed_of_checks _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    ?_, ⟨witnessConvBnGraph.nodes[7]'(by decide), by simp [witnessConvBnGraph], rfl⟩, hHighFuse, by omega,
    ⟨witnessConvBnFused.nodes[0]'(by decide), by simp [witnessConvBnFused], rfl⟩,
    ⟨witnessConvBnFused.nodes[1]'(by decide), by simp [witnessConvBnFused], rfl⟩⟩
  refine ⟨?_, fun g1' hstep1 => by
    rw [witness_convBn_step1] at hstep1; cases hstep1
    refine ⟨fun idx hidx _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hBnOp => ?_,
      fun _ hstep2 => by rw [hBnStep2] at hstep2; cases hstep2⟩
    change idx < 3 at hidx; rcases idx with _ | _ | _ | _ <;> first | cases hBnOp | omega⟩
  intro idx hidx eps xId scaleId bId meanId varId bnOutId bnOutTy convNd wNd
    kh kw sh sw pads groups hasBias convOutId convOutTy inXId wId biasId?
    wPay wOutId wTy wF64Orig convBiasOrig scaleF64 bVecF64 meanF64 varF64 factorF64 bnShiftF64
    scalePay bnBPay meanPay varPay
    hBnOp hBnIn hBnOut _ hConvProd hConvOp _ _ hConvIn hWProd hWOp _ hWOut _ _cout _ hWF64 _ _
    hBiasCase hScCase hBCase hMCase hVCase hCompBn
  have hIdx7 : idx = 7 := hIdx7OfBn hidx hBnOp; subst hIdx7; cases hBnOp
  change [7, 3, 4, 5, 6] = [xId, scaleId, bId, meanId, varId] at hBnIn
  simp only [List.cons.injEq, and_true] at hBnIn; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hBnIn
  change some witnessConvBnGraph.nodes[6] = some convNd at hConvProd; cases hConvProd; cases hConvOp
  change (0, 1, some 2) = (inXId, wId, biasId?) at hConvIn
  simp only [Prod.mk.injEq] at hConvIn; obtain ⟨rfl, rfl, rfl⟩ := hConvIn
  change some witnessConvBnGraph.nodes[0] = some wNd at hWProd; cases hWProd; cases hWOp
  change [(1, witnessWTy4)] = [(wOutId, wTy)] at hWOut
  simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hWOut; obtain ⟨rfl, rfl⟩ := hWOut
  have hWOrigEq : wF64Orig = #[1.0] := (Option.some.inj hWF64).symm
  have hBiasEq : convBiasOrig = #[1.0] := by
    rcases hBiasCase with ⟨hN, _⟩ | ⟨_, biasNd, _, _, _, hSome, hBProd, hBOp, _, _, hBF64, _⟩
    · cases hN
    · cases hSome; change some witnessConvBnGraph.nodes[1] = some biasNd at hBProd
      cases hBProd; cases hBOp; exact (Option.some.inj hBF64).symm
  have hScEq : scaleF64 = #[2.0] := hConstEq (j := 2) (by decide) rfl rfl hScCase
  have hBEq : bVecF64 = #[3.0] := hConstEq (j := 3) (by decide) rfl rfl hBCase
  have hMEq : meanF64 = #[1.0] := hConstEq (j := 4) (by decide) rfl rfl hMCase
  have hVEq : varF64 = #[4.0] := hConstEq (j := 5) (by decide) rfl rfl hVCase
  subst hWOrigEq hBiasEq hScEq hBEq hMEq hVEq
  change computeBNAffineF64 #[2.0] #[3.0] #[1.0] #[4.0] 0.0 1
    "node 'bn' (Conv+BatchNormalization)" = .ok (factorF64, bnShiftF64) at hCompBn
  rw [computeBNAffineF64_concrete] at hCompBn; cases hCompBn
  dsimp only [_cout]
  rw [show witnessWTy4.shape[0]! = 1 from rfl, show (#[1.0] : Array Float).size / 1 = 1 from by decide,
      foldBNAffineWeights_concrete]
  exact ⟨0, #[1], #[1], #[2], #[3], #[1], #[4], #[mkRat 1 2], #[1], #[2], #[1], #[3],
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    bnAffineRat_unit 1 3 (by simp [Rat.mul_one, Rat.add_def, Rat.normalize])⟩

private def witnessConvReluGraph : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "x", witnessTy1)]
  nodes := #[
    { name := "w", op := .const (.f32 #[1.0]), inputs := #[], outputs := #[(1, witnessWTy4)] },
    { name := "conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
      inputs := #[0, 1], outputs := #[(2, witnessTy1)] },
    { name := "relu", op := .lut .relu, inputs := #[2], outputs := #[(3, witnessTy1)] }
  ]
  outputs := #[3]
}

private def witnessConvReluStep1 : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "x", witnessTy1)]
  nodes := #[
    { name := "w", op := .const (.f32 #[1.0]), inputs := #[], outputs := #[(1, witnessWTy4)] },
    { name := "conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none,
      inputs := #[0, 1], outputs := #[(2, witnessTy1)] },
    { name := "conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .relu,
      inputs := #[0, 1], outputs := #[(3, witnessTy1)] }
  ]
  outputs := #[3]
}

private theorem witnessConvRelu_notQuant :
    isConvQuantWeightCore witnessConvReluGraph witnessConvReluGraph.nodes[1] = false := by
  simp [isConvQuantWeightCore, isQuantWeightCarrierCore, findProducerNode?, witnessConvReluGraph]

private theorem witnessConvRelu_rule1 :
    ruleFuseConvAct.apply witnessConvReluGraph = some witnessConvReluStep1 := by
  have hstep : ∀ (f : Nat → IRNode CoreOp → Option (SSAGraph CoreOp)),
      f 0 witnessConvReluGraph.nodes[0] = none → f 1 witnessConvReluGraph.nodes[1] = none →
      findFirstNodeMatch f 0 witnessConvReluGraph.nodes.toList = f 2 witnessConvReluGraph.nodes[2] := by
    intro f h0 h1
    change findFirstNodeMatch f 0 [witnessConvReluGraph.nodes[0], witnessConvReluGraph.nodes[1], witnessConvReluGraph.nodes[2]] = _
    simp only [findFirstNodeMatch, h0, h1]; cases f 2 witnessConvReluGraph.nodes[2] <;> rfl
  unfold ruleFuseConvAct; dsimp only; rw [hstep _ rfl rfl]
  rw [show witnessConvReluGraph.nodes[2] = { name := "relu", op := .lut .relu, inputs := #[2], outputs := #[(3, witnessTy1)] } from rfl]
  dsimp only [neActToConvAct]
  rw [show (witnessConvReluGraph.consumerCount 2 == 1) = true from rfl]; simp only [↓reduceIte]
  rw [show findSoleProducerBefore witnessConvReluGraph.nodes.toList 2 2 = some witnessConvReluGraph.nodes[1] from rfl]
  dsimp only; unfold isConvActQuantLegalCore; rw [witnessConvRelu_notQuant]
  rw [show witnessConvReluGraph.nodes[1] = { name := "conv", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none, inputs := #[0, 1], outputs := #[(2, witnessTy1)] } from rfl]
  simp only [show (witnessTy1 == witnessTy1) = true from rfl, Bool.not_false, Bool.and_self, ↓reduceIte]; rfl

private theorem witness_convRelu_firing :
    WellFormed witnessConvReluGraph ∧
    GraphBitExactConvActs witnessConvReluGraph ∧
    (fuseConvActCore witnessConvReluGraph).2 ≥ 1 := by
  have hcnt : (fuseConvActCore witnessConvReluGraph).2 = 1 := by
    have h2 : ruleFuseConvAct.apply witnessConvReluStep1 = none := rfl
    unfold fuseConvActCore
    rw [show witnessConvReluGraph.nodes.size + 1 = 4 from rfl]
    unfold applyRewritesCounted
    simp only [applyFirstRule, witnessConvRelu_rule1]
    unfold applyRewritesCounted
    simp only [applyFirstRule, h2]
  refine ⟨wellFormed_of_checks _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ?_, by omega⟩
  · intro idx hidx neAct _ _ _ _ _ _ _ _ _ hop _ _ _ _
    change idx < 3 at hidx
    rcases idx with _ | _ | _ | _ <;> first | omega | (cases hop; rfl) | cases hop

private def witnessMmTr4DGraph : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "a", witnessTy2), (1, "b", witnessTy2)]
  nodes := #[
    { name := "tr", op := .transpose #[0, 1, 3, 2], inputs := #[1], outputs := #[(2, witnessTy2)] },
    { name := "mm", op := .matmul false false 0x3c00, inputs := #[0, 2], outputs := #[(3, witnessTy2)] }
  ]
  outputs := #[3]
}

private def witnessMmTr4DFused : SSAGraph CoreOp := {
  target := .h16
  inputs := #[(0, "a", witnessTy2), (1, "b", witnessTy2)]
  nodes := #[
    { name := "mm", op := .matmul false true 0x3c00, inputs := #[0, 1], outputs := #[(3, witnessTy2)] }
  ]
  outputs := #[3]
}

private theorem witness_matmulTr4D_firing :
    WellFormed witnessMmTr4DGraph ∧
    GraphBitExactMatmul4D witnessMmTr4DGraph ∧
    fuseMatmulTransposeLoop (witnessMmTr4DGraph.nodes.size + 1) witnessMmTr4DGraph 0 = .ok (witnessMmTr4DFused, 1) ∧
    (1 : Nat) ≥ 1 := by
  refine ⟨wellFormed_of_checks _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ?_, rfl, by omega⟩
  · intro idx hidx trA trB scaleBits aId bId outId outTy aTy bTy hop hin hout haTy hbTy
    have hIdx1 : idx = 1 := by
      have hlt : idx < 2 := hidx
      rcases idx with _ | _ | _ <;> first | rfl | cases hop | omega
    subst hIdx1; cases hop
    change [0, 2] = [aId, bId] at hin
    change [(3, witnessTy2)] = [(outId, outTy)] at hout
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hin hout
    obtain ⟨rfl, rfl⟩ := hin; obtain ⟨rfl, rfl⟩ := hout
    change some witnessTy2 = some aTy at haTy; change some witnessTy2 = some bTy at hbTy
    cases haTy; cases hbTy
    constructor
    · intro trNd perm origAId origATy _ hprod
      change (none : Option (IRNode CoreOp)) = some trNd at hprod; cases hprod
    · intro trNd perm origBId origBTy _ hprod htrOp htrIn horigTy
      change some witnessMmTr4DGraph.nodes[0] = some trNd at hprod; cases hprod; cases htrOp
      change [1] = [origBId] at htrIn; cases htrIn
      change some witnessTy2 = some origBTy at horigTy; cases horigTy
      exact ⟨rfl, 1, 2, 2, 2, by omega, by omega, rfl, rfl, rfl, rfl⟩

theorem fusion_concrete_firing_witnesses : S_fusion_concrete_firing_witnesses :=
  ⟨⟨witnessMmDivGraph, witnessMmDivFused, 1, witness_matmulDiv_firing⟩,
   ⟨witnessConvBnGraph, witnessConvBnFused, 1, 0, witness_convBn_firing⟩,
   ⟨witnessConvReluGraph, witness_convRelu_firing⟩,
   ⟨witnessMmTr4DGraph, witnessMmTr4DFused, 1, witness_matmulTr4D_firing⟩⟩

end Vane.Proofs
