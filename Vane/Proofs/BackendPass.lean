module

public import Vane.IR.Validate
public import Vane.IR.Semantics
public import Vane.IR.Passes.Decompose
public import Vane.Backend.ChannelSplit
public import Vane.Backend.Cascade
import all Vane.View
import all Vane.Backend.ChannelSplit
import all Vane.Backend.Cascade

public section

namespace Vane.Proofs.BackendPass

open Vane.Binary
open Vane.TaskStream
open Vane.Tiling
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Backend.ChannelSplit
open Vane.Backend.Cascade

-- ============================================================================
-- Pillar 1: L1/L2 Semantic & Structural Preservation
-- ============================================================================

-- ============================================================================
-- 1A. HighOp → CoreOp Decompose Well-Formedness & SSA Monotonicity
-- ============================================================================

private theorem foldl_ge_init {α : Type} (step : Nat → α → Nat)
    (hStep : ∀ acc x, acc ≤ step acc x) (xs : List α) (init : Nat) :
    init ≤ xs.foldl step init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons x rest ih => exact Nat.le_trans (hStep init x) (ih _)

private theorem foldl_ge_of_mem {α : Type} (step : Nat → α → Nat)
    (hMono : ∀ acc x, acc ≤ step acc x) {xs : List α} {y : α} {b : Nat}
    (hy : y ∈ xs) (hb : ∀ acc, b ≤ step acc y) (init : Nat) :
    b ≤ xs.foldl step init := by
  induction xs generalizing init with
  | nil => cases hy
  | cons x rest ih =>
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact Nat.le_trans (hb init) (foldl_ge_init step hMono rest _)
    · exact ih hmem _

private theorem foldl_max_ge_mem {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    ∀ x ∈ xs, f x ≤ xs.foldl (fun acc y => max acc (f y)) init :=
  fun _ hx => foldl_ge_of_mem (fun acc y => max acc (f y))
    (fun _ _ => Nat.le_max_left _ _) hx (fun _ => Nat.le_max_right _ _) init

/-- Every `ValueId` defined in an `SSAGraph` is strictly smaller than `g.nextValueId`. -/
theorem nextValueId_gt_allDefinedIds {Op : Type} (g : SSAGraph Op) :
    ∀ v ∈ g.allDefinedIds, v < g.nextValueId := by
  intro v hv
  unfold SSAGraph.allDefinedIds SSAGraph.inputIds at hv
  unfold SSAGraph.nextValueId
  dsimp only
  rw [← Array.foldl_toList, ← Array.foldl_toList]
  have hNodeMono : ∀ acc (nd : IRNode Op),
      acc ≤ nd.outputs.foldl (fun a o => max a (o.1 + 1)) acc := fun acc nd => by
    rw [← Array.foldl_toList]
    exact foldl_ge_init _ (fun _ _ => Nat.le_max_left _ _) nd.outputs.toList acc
  rcases List.mem_append.mp hv with hIn | hNd
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hIn
    exact Nat.lt_of_succ_le <| Nat.le_trans
      (foldl_max_ge_mem (fun x => x.1 + 1) g.inputs.toList 0 e he)
      (foldl_ge_init _ hNodeMono g.nodes.toList _)
  · obtain ⟨nd, hnd, ho⟩ := List.mem_flatMap.mp hNd
    unfold IRNode.outputIds at ho
    obtain ⟨o, hoMem, rfl⟩ := List.mem_map.mp ho
    exact Nat.lt_of_succ_le <| foldl_ge_of_mem _ hNodeMono hnd (fun acc => by
      rw [← Array.foldl_toList]
      exact foldl_max_ge_mem (fun x => x.1 + 1) nd.outputs.toList acc o hoMem) _

/-- Any `ValueId ≥ g.nextValueId` is guaranteed fresh (absent from `g.allDefinedIds`). -/
theorem fresh_id_not_mem_allDefinedIds {Op : Type} (g : SSAGraph Op) (vid : ValueId)
    (hge : g.nextValueId ≤ vid) : vid ∉ g.allDefinedIds :=
  fun hmem => Nat.not_lt_of_ge hge (nextValueId_gt_allDefinedIds g vid hmem)

/-- Appending a node with fresh, pairwise-distinct output IDs, defined inputs, and positive
    output shapes preserves SSA `WellFormed`ness and monotonically extends `allDefinedIds`. -/
theorem pushNode_preservesWF {Op : Type} (g : SSAGraph Op) (nd : IRNode Op)
    (hwf : WellFormed g)
    (hOutNodup : nd.outputIds.Nodup)
    (hOutFresh : ∀ v ∈ nd.outputIds, v ∉ g.allDefinedIds)
    (hInDef : ∀ v ∈ nd.inputs.toList, v ∈ g.allDefinedIds)
    (hOutPos : ∀ o ∈ nd.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0) :
    WellFormed { g with nodes := g.nodes.push nd } := by
  let g' : SSAGraph Op := { g with nodes := g.nodes.push nd }
  have hNodesList : g'.nodes.toList = g.nodes.toList ++ [nd] := by simp [g', Array.toList_push]
  have hDefEq : g'.allDefinedIds = g.allDefinedIds ++ nd.outputIds := by
    unfold SSAGraph.allDefinedIds SSAGraph.inputIds
    rw [hNodesList, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.append_assoc]
  refine ⟨hwf.inputsDense, hwf.inputsPositive, ?_, ?_, ?_, fun v hv => hDefEq ▸ List.mem_append_left _ (hwf.outputsValid v hv)⟩
  · rw [hDefEq, List.nodup_append]
    exact ⟨hwf.uniqueIds, hOutNodup, fun a ha b hb hab => hOutFresh b hb (hab ▸ ha)⟩
  · intro i hi v hv
    by_cases hlt : i < g.nodes.size
    · rw [show g'.nodes[i] = g.nodes[i] from Array.getElem_push_lt hlt] at hv
      unfold SSAGraph.allDefinedIdsBefore
      rw [hNodesList, List.take_append_of_le_length (by simpa using Nat.le_of_lt hlt)]
      exact hwf.defBeforeUse i hlt v hv
    · have hiEq : i = g.nodes.size := by have : i < g.nodes.size + 1 := (by simpa [g'] using hi); omega
      subst hiEq
      rw [show g'.nodes[g.nodes.size] = nd from Array.getElem_push_eq] at hv
      unfold SSAGraph.allDefinedIdsBefore
      rw [hNodesList, List.take_left' (by simp)]
      exact hInDef v hv
  · intro i hi o ho d hd
    by_cases hlt : i < g.nodes.size
    · rw [show g'.nodes[i] = g.nodes[i] from Array.getElem_push_lt hlt] at ho
      exact hwf.nodeOutputsPositive i hlt o ho d hd
    · have hiEq : i = g.nodes.size := by have : i < g.nodes.size + 1 := (by simpa [g'] using hi); omega
      subst hiEq
      rw [show g'.nodes[g.nodes.size] = nd from Array.getElem_push_eq] at ho
      exact hOutPos o ho d hd

/-- Appending a single-output node with fresh ID `vid ≥ g.nextValueId` preserves `WellFormed`. -/
theorem pushSingleFreshNode_preservesWF {Op : Type} (g : SSAGraph Op)
    (name : String) (op : Op) (inputs : Array ValueId) (vid : ValueId) (ty : TensorType)
    (hwf : WellFormed g)
    (hFresh : g.nextValueId ≤ vid)
    (hInDef : ∀ v ∈ inputs.toList, v ∈ g.allDefinedIds)
    (hPos : ∀ d ∈ ty.shape.toList, d > 0) :
    WellFormed { g with nodes := g.nodes.push { name := name, op := op, inputs := inputs, outputs := #[(vid, ty)] } } :=
  pushNode_preservesWF g _ hwf (by simp [IRNode.outputIds])
    (fun v hv => by simp [IRNode.outputIds] at hv; exact hv ▸ fresh_id_not_mem_allDefinedIds g vid hFresh)
    hInDef (fun o ho d hd => by simp at ho; subst ho; exact hPos d hd)

/-- Exact `nextValueId` recurrence when appending a single-output node:
    `(g.pushSingleNode vid).nextValueId = max g.nextValueId (vid + 1)`. -/
theorem pushSingleNode_nextValueId {Op : Type} (g : SSAGraph Op)
    (name : String) (op : Op) (inputs : Array ValueId) (vid : ValueId) (ty : TensorType) :
    ({ g with nodes := g.nodes.push { name := name, op := op, inputs := inputs, outputs := #[(vid, ty)] } } : SSAGraph Op).nextValueId =
    max g.nextValueId (vid + 1) := by
  unfold SSAGraph.nextValueId
  dsimp only
  rw [← Array.foldl_toList, Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil,
      Array.foldl_toList]
  rfl

/-- Appending a single-output node makes its output ID available in `allDefinedIds` and
    preserves all previously defined IDs. -/
theorem pushSingleNode_mem_defined {Op : Type} (g : SSAGraph Op)
    (name : String) (op : Op) (inputs : Array ValueId) (vid : ValueId) (ty : TensorType) :
    vid ∈ ({ g with nodes := g.nodes.push { name := name, op := op, inputs := inputs, outputs := #[(vid, ty)] } } : SSAGraph Op).allDefinedIds ∧
    (∀ v ∈ g.allDefinedIds, v ∈ ({ g with nodes := g.nodes.push { name := name, op := op, inputs := inputs, outputs := #[(vid, ty)] } } : SSAGraph Op).allDefinedIds) := by
  have hDefEq : ({ g with nodes := g.nodes.push { name := name, op := op, inputs := inputs, outputs := #[(vid, ty)] } } : SSAGraph Op).allDefinedIds =
      g.allDefinedIds ++ [vid] := by
    unfold SSAGraph.allDefinedIds SSAGraph.inputIds
    simp [Array.toList_push, List.flatMap_append, IRNode.outputIds, List.append_assoc]
  rw [hDefEq]
  exact ⟨List.mem_append_right _ List.mem_cons_self, fun v hv => List.mem_append_left _ hv⟩

/-- Updating `g.outputs` to any list of already-defined `ValueId`s preserves `WellFormed`
    (models alias redirection at the end of `decomposeGraph`). -/
theorem redirectOutputs_preservesWF {Op : Type} (g : SSAGraph Op) (newOuts : Array ValueId)
    (hwf : WellFormed g) (hValid : ∀ v ∈ newOuts.toList, v ∈ g.allDefinedIds) :
    WellFormed { g with outputs := newOuts } :=
  ⟨hwf.inputsDense, hwf.inputsPositive, hwf.uniqueIds, hwf.defBeforeUse, hwf.nodeOutputsPositive, hValid⟩

private theorem array_find?_mem {α : Type} {xs : Array α} {p : α → Bool} {a : α}
    (h : xs.find? p = some a) : a ∈ xs.toList ∧ p a = true := by
  have hL : xs.toList.find? p = some a := by simpa [Array.find?_toList] using h
  exact ⟨List.mem_of_find?_eq_some hL, List.find?_some hL⟩

private theorem array_find?_eq_none_of_forall {α : Type} {xs : Array α} {p : α → Bool}
    (h : ∀ a ∈ xs.toList, p a = false) : xs.find? p = none := by
  have hL : xs.toList.find? p = none := List.find?_eq_none.mpr fun a ha => by simp [h a ha]
  simpa [Array.find?_toList] using hL

/-- If every alias pair `(oldId, newId)` maps into a closed set `S` of defined IDs, then
    `lookupAliasAux aliases fuel v` stays inside `S` for any `v ∈ S`. -/
theorem lookupAliasAux_closed (aliases : Array (ValueId × ValueId)) (S : ValueId → Prop)
    (hAlias : ∀ p ∈ aliases.toList, S p.2) :
    ∀ fuel v, S v → S (lookupAliasAux aliases fuel v) := by
  intro fuel
  induction fuel with
  | zero => exact fun _ hv => hv
  | succ _ ih =>
    intro v hv
    unfold lookupAliasAux
    cases hfind : aliases.find? (fun p => p.1 == v) with
    | none => exact hv
    | some p =>
      dsimp only
      split
      · exact hv
      · exact ih p.2 (hAlias p (array_find?_mem hfind).1)

/-- `lookupAlias` maps any defined `ValueId` into the closed set `S` whenever all recorded
    alias targets lie in `S` (preventing dangling SSA references after identity elision). -/
theorem lookupAlias_closed (aliases : Array (ValueId × ValueId)) (S : ValueId → Prop)
    (hAlias : ∀ p ∈ aliases.toList, S p.2) (v : ValueId) (hv : S v) :
    S (lookupAlias aliases v) :=
  lookupAliasAux_closed aliases S hAlias 256 v hv

/-- `decomposeGraph` always preserves `target`, `inputs`, and output arity (`outputs.size`). -/
theorem decomposeGraph_preserves_signature (g : SSAGraph HighOp) (allowViewOps : Bool)
    (g' : SSAGraph CoreOp) (elided : Nat)
    (hok : decomposeGraph g allowViewOps = .ok (g', elided)) :
    g'.target = g.target ∧ g'.inputs = g.inputs ∧ g'.outputs.size = g.outputs.size := by
  unfold decomposeGraph at hok
  dsimp only [bind, Except.bind, pure, Except.pure] at hok
  cases hfold : g.nodes.foldlM (decomposeNode g.inputs allowViewOps)
      { outNodes := Array.mkEmpty g.nodes.size, aliases := #[], nextId := g.nextValueId, elidedCount := 0 } with
  | error _ => rw [hfold] at hok; cases hok
  | ok _ =>
    rw [hfold] at hok
    simp only [Except.ok.injEq, Prod.mk.injEq] at hok
    rcases hok with ⟨rfl, _⟩
    exact ⟨rfl, rfl, Array.size_map⟩

-- ============================================================================
-- 1A-full. End-to-End `decomposeGraph` SSA `WellFormed` Preservation (All 8 HighOps)
-- ============================================================================

/-- Core graph view over the current emitted `outNodes` prefix during `decomposeGraph`. -/
private abbrev decompGraph (g : SSAGraph HighOp) (nodes : Array (IRNode CoreOp)) : SSAGraph CoreOp :=
  { target := g.target, inputs := g.inputs, nodes := nodes, outputs := #[] }

/-- Working state invariant maintained across pushes within a single `decomposeNode` call
    for node `nd = g.nodes[k]`, where `usedOrig` tracks original output IDs of `nd` already emitted. -/
private structure DecompStepInv
    (g : SSAGraph HighOp) (k : Nat) (usedOrig : List ValueId)
    (nodes : Array (IRNode CoreOp)) (aliases : Array (ValueId × ValueId)) (nextId : Nat) : Prop where
  nextGe : g.nextValueId ≤ nextId
  wf : WellFormed (decompGraph g nodes)
  defBound : ∀ v ∈ (decompGraph g nodes).allDefinedIds,
    v ∈ g.allDefinedIdsBefore k ∨ v ∈ usedOrig ∨ (g.nextValueId ≤ v ∧ v < nextId)
  aliasTargetDef : ∀ p ∈ aliases.toList, p.2 ∈ (decompGraph g nodes).allDefinedIds
  aliasKeyPrior : ∀ p ∈ aliases.toList, p.1 ∈ g.allDefinedIdsBefore k ∧ p.1 ∉ (decompGraph g nodes).allDefinedIds
  priorCovered : ∀ v ∈ g.allDefinedIdsBefore k, lookupAlias aliases v ∈ (decompGraph g nodes).allDefinedIds

private theorem forall_mem_arr0 {α : Type} {P : α → Prop} :
    ∀ x ∈ (#[] : Array α).toList, P x := fun _ h => nomatch h

private theorem forall_mem_arr1 {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ x ∈ (#[a]).toList, P x := fun _ hx => by simp at hx; exact hx ▸ ha

private theorem forall_mem_arr2 {α : Type} {P : α → Prop} {a b : α} (ha : P a) (hb : P b) :
    ∀ x ∈ (#[a, b]).toList, P x := fun _ hx => by simp at hx; rcases hx with rfl | rfl <;> assumption

private theorem forall_mem_arr3 {α : Type} {P : α → Prop} {a b c : α} (ha : P a) (hb : P b) (hc : P c) :
    ∀ x ∈ (#[a, b, c]).toList, P x := fun _ hx => by simp at hx; rcases hx with rfl | rfl | rfl <;> assumption

private theorem forall_mem_arr4 {α : Type} {P : α → Prop} {a b c d : α}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) :
    ∀ x ∈ (#[a, b, c, d]).toList, P x := fun _ hx => by
  simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption

private theorem array_toList_of_size_one {α : Type} {a : Array α} (h : a.size = 1) :
    a.toList = [a[0]'(by omega)] := by
  cases hl : a.toList with
  | nil => have : a.size = 0 := by rw [← Array.length_toList, hl]; rfl
           omega
  | cons x tl =>
    cases tl with
    | nil => simp [← Array.getElem_toList, hl]
    | cons _ _ => have : a.size ≥ 2 := by rw [← Array.length_toList, hl]; simp
                  omega

private theorem mem_allDefinedIds_of_before {Op : Type} {g : SSAGraph Op} {k : Nat} {v : ValueId}
    (h : v ∈ g.allDefinedIdsBefore k) : v ∈ g.allDefinedIds := by
  unfold SSAGraph.allDefinedIdsBefore at h
  unfold SSAGraph.allDefinedIds
  rcases List.mem_append.mp h with hIn | hNd
  · exact List.mem_append_left _ hIn
  · obtain ⟨x, hx, hv⟩ := List.mem_flatMap.mp hNd
    exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, List.mem_of_mem_take hx, hv⟩)

private theorem allDefinedIdsBefore_succ {Op : Type} {g : SSAGraph Op} {k : Nat}
    (hk : k < g.nodes.size) :
    g.allDefinedIdsBefore (k + 1) = g.allDefinedIdsBefore k ++ g.nodes[k].outputIds := by
  unfold SSAGraph.allDefinedIdsBefore
  have hTake : g.nodes.toList.take (k + 1) = g.nodes.toList.take k ++ [g.nodes[k]] := by
    rw [List.take_succ_eq_append_getElem (by simpa using hk)]; rfl
  rw [hTake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]

private theorem decompGraph_allDefinedIds_push (g : SSAGraph HighOp)
    (nodes : Array (IRNode CoreOp)) (nd : IRNode CoreOp) :
    (decompGraph g (nodes.push nd)).allDefinedIds =
    (decompGraph g nodes).allDefinedIds ++ nd.outputIds := by
  unfold SSAGraph.allDefinedIds SSAGraph.inputIds
  simp [Array.toList_push, List.flatMap_append, List.append_assoc]

private theorem lookupTypeInCore_pos (g : SSAGraph HighOp) (nodes : Array (IRNode CoreOp))
    (hwf : WellFormed (decompGraph g nodes)) (v : ValueId) (ty : TensorType)
    (hFind : lookupTypeInCore g.inputs nodes v = some ty) :
    ∀ d ∈ ty.shape.toList, d > 0 := by
  unfold lookupTypeInCore at hFind
  cases hIn : g.inputs.find? (fun e => e.1 == v) with
  | some e =>
    rw [hIn] at hFind; simp only [Option.some.injEq] at hFind; subst hFind
    obtain ⟨idx, hIdx, hEq⟩ := List.mem_iff_getElem.mp (array_find?_mem hIn).1
    have hPos := hwf.inputsPositive idx (by simpa using hIdx)
    simpa [decompGraph, ← Array.getElem_toList, hEq] using hPos
  | none =>
    rw [hIn] at hFind; dsimp only at hFind
    have hList : nodes.toList.findSome? (fun nd => (nd.outputs.find? fun o => o.1 == v).map Prod.snd) = some ty := by
      simpa [Array.findSome?_toList] using hFind
    obtain ⟨_, nd, _, hEqList, hNd, _⟩ := List.findSome?_eq_some_iff.mp hList
    obtain ⟨idx, hIdx, hNdEq⟩ := List.mem_iff_getElem.mp (show nd ∈ nodes.toList by rw [hEqList]; simp)
    cases hOut : nd.outputs.find? (fun o => o.1 == v) with
    | none => rw [hOut] at hNd; cases hNd
    | some o =>
      rw [hOut] at hNd; simp only [Option.map_some, Option.some.injEq] at hNd; subst hNd
      have hNdAt : (decompGraph g nodes).nodes[idx]'(by simpa using hIdx) = nd := by simpa using hNdEq
      exact hwf.nodeOutputsPositive idx (by simpa using hIdx) o (hNdAt ▸ (array_find?_mem hOut).1)

private theorem array_set!_pos (arr : Array Nat) (idx val : Nat)
    (hArr : ∀ d ∈ arr.toList, d > 0) (hVal : val > 0) :
    ∀ d ∈ (arr.set! idx val).toList, d > 0 := by
  intro d hd
  rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds] at hd
  split at hd
  · rw [Array.toList_set] at hd
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hd
    by_cases hji : j = idx
    · subst hji; simpa using hVal
    · rw [List.getElem_set_ne (Ne.symm hji)]; exact hArr _ (List.getElem_mem _)
  · exact hArr d hd

private theorem softmaxRedShape_pos (sh redAxes : Array Nat)
    (hPos : ∀ d ∈ sh.toList, d > 0) :
    ∀ d ∈ (softmaxRedShape sh redAxes).toList, d > 0 := by
  unfold softmaxRedShape
  rw [← Array.foldl_toList]
  suffices ∀ (axs : List Nat) (cur : Array Nat), (∀ d ∈ cur.toList, d > 0) →
      ∀ d ∈ (axs.foldl (fun s a => if a < s.size then s.set! a 1 else s) cur).toList, d > 0 from
    this redAxes.toList sh hPos
  intro axs
  induction axs with
  | nil => exact fun _ h => h
  | cons a rest ih =>
    intro cur hCur
    simp only [List.foldl_cons]
    apply ih
    split
    · exact array_set!_pos cur a 1 hCur Nat.zero_lt_one
    · exact hCur

private theorem array_getElem!_pos_of_all_pos (arr : Array Nat) (idx : Nat)
    (hArr : ∀ d ∈ arr.toList, d > 0) (hlt : idx < arr.size) : arr[idx]! > 0 := by
  rw [getElem!_pos arr idx hlt]
  exact hArr arr[idx] (Array.getElem_mem_toList hlt)

private theorem resolveLayerNormConfig_pos (shape : Array Nat) (axis : Int) (ctx : String)
    (hPos : ∀ d ∈ shape.toList, d > 0) {redAxes redShape : Array Nat} {normAxis normDim : Nat}
    (hCfg : resolveLayerNormConfig shape axis ctx = .ok (redAxes, redShape, normAxis, normDim)) :
    (∀ d ∈ redShape.toList, d > 0) ∧ normDim > 0 := by
  unfold resolveLayerNormConfig at hCfg
  dsimp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hCfg
  generalize (if axis < 0 then axis + ↑shape.size else axis) = ax at hCfg
  split at hCfg
  · rename_i h3; have hSz : shape.size = 3 := by simpa using h3
    split at hCfg
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hCfg; rcases hCfg with ⟨_, rfl, _, rfl⟩
      exact ⟨forall_mem_arr3 (array_getElem!_pos_of_all_pos shape 0 hPos (by omega))
        (array_getElem!_pos_of_all_pos shape 1 hPos (by omega)) Nat.zero_lt_one,
        array_getElem!_pos_of_all_pos shape 2 hPos (by omega)⟩
    · cases hCfg
  · split at hCfg
    · rename_i h2; have hSz : shape.size = 2 := by simpa using h2
      split at hCfg
      · simp only [Except.ok.injEq, Prod.mk.injEq] at hCfg; rcases hCfg with ⟨_, rfl, _, rfl⟩
        exact ⟨forall_mem_arr2 Nat.zero_lt_one Nat.zero_lt_one,
          array_getElem!_pos_of_all_pos shape 1 hPos (by omega)⟩
      · cases hCfg
    · split at hCfg
      · rename_i h4; have hSz : shape.size = 4 := by simpa using h4
        split at hCfg
        · split at hCfg
          · cases hCfg
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hCfg; rcases hCfg with ⟨_, rfl, _, rfl⟩
            exact ⟨forall_mem_arr4 Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one Nat.zero_lt_one,
              array_getElem!_pos_of_all_pos shape 1 hPos (by omega)⟩
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hCfg; rcases hCfg with ⟨_, rfl, _, rfl⟩
          exact ⟨forall_mem_arr4 Nat.zero_lt_one (array_getElem!_pos_of_all_pos shape 1 hPos (by omega))
            (array_getElem!_pos_of_all_pos shape 2 hPos (by omega)) Nat.zero_lt_one,
            array_getElem!_pos_of_all_pos shape 3 hPos (by omega)⟩
        · cases hCfg
      · cases hCfg

private theorem resolveRmsNormAxis_lt (rank : Nat) (axis : Int) (ctx : String) {axNat : Nat}
    (hAx : resolveRmsNormAxis rank axis ctx = .ok axNat) : axNat < rank := by
  unfold resolveRmsNormAxis at hAx
  dsimp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hAx
  generalize (if axis < 0 then axis + ↑rank else axis) = ax at hAx
  split at hAx
  · cases hAx
  · rename_i hOk
    simp only [Except.ok.injEq] at hAx
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hOk
    omega

/-- Common core for pushing any well-typed node onto `decompGraph g nodes` while preserving `DecompStepInv`. -/
private theorem stepInv_pushNode
    {g : SSAGraph HighOp} {k : Nat} {usedOrig usedOrig' : List ValueId}
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId nextId' : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hNextLe : nextId ≤ nextId')
    (hUsedSub : ∀ v ∈ usedOrig, v ∈ usedOrig')
    (nd' : IRNode CoreOp)
    (hOutNodup : nd'.outputIds.Nodup)
    (hOutFresh : ∀ v ∈ nd'.outputIds, v ∉ (decompGraph g nodes).allDefinedIds)
    (hInDef : ∀ v ∈ nd'.inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds)
    (hOutPos : ∀ o ∈ nd'.outputs.toList, ∀ d ∈ o.2.shape.toList, d > 0)
    (hNewBound : ∀ v ∈ nd'.outputIds, v ∈ g.allDefinedIdsBefore k ∨ v ∈ usedOrig' ∨ (g.nextValueId ≤ v ∧ v < nextId'))
    (hNewNotPrior : ∀ v ∈ nd'.outputIds, v ∉ g.allDefinedIdsBefore k) :
    DecompStepInv g k usedOrig' (nodes.push nd') aliases nextId' ∧
    (∀ o ∈ nd'.outputs.toList, o.1 ∈ (decompGraph g (nodes.push nd')).allDefinedIds) ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g (nodes.push nd')).allDefinedIds) := by
  have hWf' := pushNode_preservesWF (decompGraph g nodes) nd' hInv.wf hOutNodup hOutFresh hInDef hOutPos
  have hDefEq := decompGraph_allDefinedIds_push g nodes nd'
  have hMono : ∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g (nodes.push nd')).allDefinedIds :=
    fun v hv => hDefEq ▸ List.mem_append_left _ hv
  refine ⟨⟨Nat.le_trans hInv.nextGe hNextLe, hWf', ?_, fun p hp => hMono _ (hInv.aliasTargetDef p hp), ?_,
           fun v hv => hMono _ (hInv.priorCovered v hv)⟩,
          fun o ho => hDefEq ▸ List.mem_append_right _ (List.mem_map.mpr ⟨o, ho, rfl⟩), hMono⟩
  · intro v hv
    rw [hDefEq, List.mem_append] at hv
    rcases hv with hOld | hNew
    · rcases hInv.defBound v hOld with h1 | h2 | ⟨h3, h4⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl (hUsedSub v h2))
      · exact Or.inr (Or.inr ⟨h3, Nat.lt_of_lt_of_le h4 hNextLe⟩)
    · exact hNewBound v hNew
  · intro p hp
    obtain ⟨hPr, hNot⟩ := hInv.aliasKeyPrior p hp
    refine ⟨hPr, fun hMem => ?_⟩
    rw [hDefEq, List.mem_append] at hMem
    exact hMem.elim hNot (fun hNew => hNewNotPrior p.1 hNew hPr)

/-- Push a fresh helper node with ID `vid = nextId` (`≥ g.nextValueId`), advancing `nextId := nextId + 1`! -/
private theorem stepInv_pushFresh
    {g : SSAGraph HighOp} {k : Nat} {usedOrig : List ValueId}
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hUsedOrig : ∀ v ∈ usedOrig, v < g.nextValueId)
    (name : String) (op : CoreOp) (inputs : Array ValueId) (ty : TensorType)
    (hInDef : ∀ v ∈ inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds)
    (hPos : ∀ d ∈ ty.shape.toList, d > 0) :
    let nd' : IRNode CoreOp := { name := name, op := op, inputs := inputs, outputs := #[(nextId, ty)] }
    DecompStepInv g k usedOrig (nodes.push nd') aliases (nextId + 1) ∧
    nextId ∈ (decompGraph g (nodes.push nd')).allDefinedIds ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g (nodes.push nd')).allDefinedIds) := by
  intro nd'
  have hNotPrior : nextId ∉ g.allDefinedIdsBefore k := fun h =>
    Nat.not_lt_of_ge hInv.nextGe (nextValueId_gt_allDefinedIds g nextId (mem_allDefinedIds_of_before h))
  have hFresh : nextId ∉ (decompGraph g nodes).allDefinedIds := fun hmem => by
    rcases hInv.defBound nextId hmem with h1 | h2 | ⟨_, h3⟩
    · exact hNotPrior h1
    · exact Nat.not_lt_of_ge hInv.nextGe (hUsedOrig nextId h2)
    · exact Nat.lt_irrefl nextId h3
  have hP := stepInv_pushNode hInv (Nat.le_succ _) (fun _ h => h) nd' (by simp [nd', IRNode.outputIds])
    (fun v hv => by simp [nd', IRNode.outputIds] at hv; exact hv ▸ hFresh)
    hInDef (forall_mem_arr1 hPos)
    (fun v hv => by simp [nd', IRNode.outputIds] at hv; subst hv; exact Or.inr (Or.inr ⟨hInv.nextGe, Nat.lt_succ_self _⟩))
    (fun v hv => by simp [nd', IRNode.outputIds] at hv; exact hv ▸ hNotPrior)
  exact ⟨hP.1, hP.2.1 (nextId, ty) (by simp [nd']), hP.2.2⟩

/-- Push a node emitting original output pairs `outs` from `g.nodes[k]`, all strictly `< g.nextValueId`
    and disjoint from `g.allDefinedIdsBefore k` and `usedOrig`! -/
private theorem stepInv_pushOrig
    {g : SSAGraph HighOp} {k : Nat} {usedOrig : List ValueId}
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (name : String) (op : CoreOp) (inputs : Array ValueId) (outs : Array (ValueId × TensorType))
    (hInDef : ∀ v ∈ inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds)
    (hOutNodup : (outs.toList.map Prod.fst).Nodup)
    (hOutLt : ∀ o ∈ outs.toList, o.1 < g.nextValueId)
    (hOutNotPrior : ∀ o ∈ outs.toList, o.1 ∉ g.allDefinedIdsBefore k)
    (hOutNotUsed : ∀ o ∈ outs.toList, o.1 ∉ usedOrig)
    (hOutPos : ∀ o ∈ outs.toList, ∀ d ∈ o.2.shape.toList, d > 0) :
    let nd' : IRNode CoreOp := { name := name, op := op, inputs := inputs, outputs := outs }
    DecompStepInv g k (usedOrig ++ outs.toList.map Prod.fst) (nodes.push nd') aliases nextId ∧
    (∀ o ∈ outs.toList, o.1 ∈ (decompGraph g (nodes.push nd')).allDefinedIds) ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g (nodes.push nd')).allDefinedIds) := by
  intro nd'
  refine stepInv_pushNode hInv (Nat.le_refl _) (fun _ h => List.mem_append_left _ h) nd' hOutNodup
    (fun v hv hmem => by
      unfold IRNode.outputIds at hv; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hv
      rcases hInv.defBound o.1 hmem with h1 | h2 | ⟨h3, _⟩
      · exact hOutNotPrior o ho h1
      · exact hOutNotUsed o ho h2
      · exact Nat.not_lt_of_ge h3 (hOutLt o ho))
    hInDef hOutPos
    (fun _ hv => Or.inr (Or.inl (List.mem_append_right _ hv)))
    (fun v hv => by unfold IRNode.outputIds at hv; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hv; exact hOutNotPrior o ho)

/-- Push a single original output `#[yOut]` and lift definedness from an earlier prefix `nodes0`. -/
private theorem stepInv_pushSingleOrig
    {g : SSAGraph HighOp} {k : Nat} {usedOrig : List ValueId}
    {nodes0 nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hLift : ∀ v ∈ (decompGraph g nodes0).allDefinedIds, v ∈ (decompGraph g nodes).allDefinedIds)
    (name : String) (op : CoreOp) (inputs : Array ValueId) (yOut : ValueId × TensorType)
    (hInDef : ∀ v ∈ inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds)
    (hyLt : yOut.1 < g.nextValueId)
    (hyNotPrior : yOut.1 ∉ g.allDefinedIdsBefore k)
    (hyNotUsed : yOut.1 ∉ usedOrig)
    (hyPos : ∀ d ∈ yOut.2.shape.toList, d > 0) :
    let nd' : IRNode CoreOp := { name := name, op := op, inputs := inputs, outputs := #[yOut] }
    DecompStepInv g k (usedOrig ++ [yOut.1]) (nodes.push nd') aliases nextId ∧
    yOut.1 ∈ (decompGraph g (nodes.push nd')).allDefinedIds ∧
    (∀ v ∈ (decompGraph g nodes0).allDefinedIds, v ∈ (decompGraph g (nodes.push nd')).allDefinedIds) := by
  have hP := stepInv_pushOrig hInv name op inputs #[yOut] hInDef (by simp)
    (forall_mem_arr1 hyLt) (forall_mem_arr1 hyNotPrior) (forall_mem_arr1 hyNotUsed) (forall_mem_arr1 hyPos)
  exact ⟨hP.1, hP.2.1 yOut (by simp), fun v hv => hP.2.2 v (hLift v hv)⟩

/-- Helper: if `v` is NOT a key in `aliases`, then `lookupAlias aliases v = v`. -/
private theorem lookupAlias_of_not_key (aliases : Array (ValueId × ValueId)) (v : ValueId)
    (hNotKey : ∀ p ∈ aliases.toList, p.1 ≠ v) :
    lookupAlias aliases v = v := by
  unfold lookupAlias lookupAliasAux
  rw [array_find?_eq_none_of_forall fun p hp => by simp [hNotKey p hp]]

/-- Helper: appending a fresh alias `(outId, xId)` where `outId` is absent from `aliases`,
    `definedIds`, and `g.allDefinedIdsBefore k`, and `xId ∈ definedIds`, preserves `lookupAlias`
    for all prior values AND resolves `outId` to `xId` in 1 step! -/
private theorem lookupAlias_push_fresh
    (aliases : Array (ValueId × ValueId)) (outId xId : ValueId)
    (hOutNotKey : ∀ p ∈ aliases.toList, p.1 ≠ outId)
    (hXNotKey : ∀ p ∈ aliases.toList, p.1 ≠ xId)
    (hNe : outId ≠ xId) :
    lookupAlias (aliases.push (outId, xId)) outId = xId ∧
    ∀ v, v ≠ outId → (∀ p ∈ aliases.toList, p.2 ≠ outId) →
      lookupAlias (aliases.push (outId, xId)) v = lookupAlias aliases v := by
  have hFindOut : (aliases.push (outId, xId)).find? (fun p => p.1 == outId) = some (outId, xId) := by
    rw [← Array.find?_toList, Array.toList_push, List.find?_append,
        List.find?_eq_none.mpr fun p hp => by simp [hOutNotKey p hp]]
    simp
  have hFindX : (aliases.push (outId, xId)).find? (fun p => p.1 == xId) = none :=
    array_find?_eq_none_of_forall fun p hp => by
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
      rcases hp with hOld | rfl
      · simp [hXNotKey p hOld]
      · simp [hNe]
  constructor
  · unfold lookupAlias
    change lookupAliasAux (aliases.push (outId, xId)) 256 outId = xId
    unfold lookupAliasAux
    rw [hFindOut]
    simp only [beq_eq_false_iff_ne.mpr (Ne.symm hNe), Bool.false_eq_true, ↓reduceIte]
    unfold lookupAliasAux
    rw [hFindX]
  · intro v hVne hTgtNe
    unfold lookupAlias
    suffices ∀ fuel u, u ≠ outId →
        lookupAliasAux (aliases.push (outId, xId)) fuel u = lookupAliasAux aliases fuel u from
      this 256 v hVne
    intro fuel
    induction fuel with
    | zero => exact fun _ _ => rfl
    | succ _ ih =>
      intro u hUne
      unfold lookupAliasAux
      have hFindEq : (aliases.push (outId, xId)).find? (fun p => p.1 == u) =
          aliases.find? (fun p => p.1 == u) := by
        rw [← Array.find?_toList, ← Array.find?_toList, Array.toList_push, List.find?_append]
        cases aliases.toList.find? (fun p => p.1 == u) <;> simp [Ne.symm hUne]
      rw [hFindEq]
      cases hF : aliases.find? (fun p => p.1 == u) with
      | none => rfl
      | some p =>
        dsimp only
        split
        · rfl
        · exact ih p.2 (hTgtNe p (array_find?_mem hF).1)

/-- Promote `DecompStepInv g k usedOrig` to `DecompStepInv g (k + 1) []` once all outputs of
    `nd = g.nodes[k]` are covered (either emitted in `nodes` or aliased). -/
private theorem stepInv_finish
    {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size)
    {usedOrig : List ValueId} {nodes : Array (IRNode CoreOp)}
    {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hUsedSub : ∀ v ∈ usedOrig, v ∈ g.nodes[k].outputIds)
    (hNewCov : ∀ v ∈ g.nodes[k].outputIds, lookupAlias aliases v ∈ (decompGraph g nodes).allDefinedIds) :
    DecompStepInv g (k + 1) [] nodes aliases nextId := by
  have hBefSucc := allDefinedIdsBefore_succ hk
  refine ⟨hInv.nextGe, hInv.wf, ?_, hInv.aliasTargetDef, ?_, ?_⟩
  · intro v hv
    rcases hInv.defBound v hv with h1 | h2 | h3
    · exact Or.inl (hBefSucc ▸ List.mem_append_left _ h1)
    · exact Or.inl (hBefSucc ▸ List.mem_append_right _ (hUsedSub v h2))
    · exact Or.inr (Or.inr h3)
  · intro p hp
    exact ⟨hBefSucc ▸ List.mem_append_left _ (hInv.aliasKeyPrior p hp).1, (hInv.aliasKeyPrior p hp).2⟩
  · intro v hv
    rw [hBefSucc, List.mem_append] at hv
    exact hv.elim (hInv.priorCovered v) (hNewCov v)

/-- Every node output ID of `g.nodes[k]` in a `WellFormed` graph is `< g.nextValueId`,
    absent from `g.allDefinedIdsBefore k`, and pairwise distinct (`Nodup`). -/
private theorem wellFormed_node_outputs_fresh
    {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g) {k : Nat} (hk : k < g.nodes.size) :
    g.nodes[k].outputIds.Nodup ∧
    (∀ o ∈ g.nodes[k].outputs.toList, o.1 < g.nextValueId) ∧
    (∀ o ∈ g.nodes[k].outputs.toList, o.1 ∉ g.allDefinedIdsBefore k) := by
  have hSplit : g.nodes.toList = g.nodes.toList.take k ++ g.nodes[k] :: g.nodes.toList.drop (k + 1) := by
    have h2 : g.nodes.toList.drop k = g.nodes[k] :: g.nodes.toList.drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hk)]; rfl
    rw [← h2, List.take_append_drop]
  have hDefSplit : g.allDefinedIds =
      g.allDefinedIdsBefore k ++ (g.nodes[k].outputIds ++ (g.nodes.toList.drop (k + 1)).flatMap IRNode.outputIds) := by
    unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore
    conv => lhs; rw [hSplit]
    rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  have hNd := hwf.uniqueIds
  rw [hDefSplit, List.nodup_append] at hNd
  refine ⟨(List.nodup_append.mp hNd.2.1).1, ?_, ?_⟩
  · intro o ho
    exact nextValueId_gt_allDefinedIds g o.1 <|
      hDefSplit ▸ List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨o, ho, rfl⟩))
  · intro o ho hmem
    exact hNd.2.2 o.1 hmem o.1 (List.mem_append_left _ (List.mem_map.mpr ⟨o, ho, rfl⟩)) rfl

private theorem wellFormed_node_output_ne
    {Op : Type} {nd : IRNode Op} {i j : Nat}
    (hNd : nd.outputIds.Nodup) (hi : i < nd.outputs.size)
    (hj : j < nd.outputs.size) (hne : i ≠ j) :
    nd.outputs[i].1 ≠ nd.outputs[j].1 := by
  intro hEq
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact List.pairwise_iff_getElem.mp hNd i j (by simp [IRNode.outputIds]; omega)
      (by simp [IRNode.outputIds]; omega) hlt (by simpa [IRNode.outputIds] using hEq)
  · exact List.pairwise_iff_getElem.mp hNd j i (by simp [IRNode.outputIds]; omega)
      (by simp [IRNode.outputIds]; omega) hgt (by simpa [IRNode.outputIds] using hEq.symm)

/-- Push a node emitting all original outputs of `g.nodes[k]` and finish step `k → k + 1`. -/
private theorem stepInv_pushOrigAll_finish
    {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size) (hwf : WellFormed g)
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k [] nodes aliases nextId)
    (op : CoreOp) (inputs : Array ValueId)
    (hInDef : ∀ v ∈ inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds) :
    DecompStepInv g (k + 1) []
      (nodes.push { name := g.nodes[k].name, op := op, inputs := inputs, outputs := g.nodes[k].outputs })
      aliases nextId := by
  obtain ⟨hOutNd, hOutLt, hOutNotPrior⟩ := wellFormed_node_outputs_fresh hwf hk
  have hP := stepInv_pushOrig hInv g.nodes[k].name op inputs g.nodes[k].outputs
    hInDef hOutNd hOutLt hOutNotPrior (fun _ _ h => nomatch h) (hwf.nodeOutputsPositive k hk)
  refine stepInv_finish hk hP.1 (fun _ hv => by simpa [IRNode.outputIds] using hv) fun v hv => ?_
  unfold IRNode.outputIds at hv
  obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hv
  rw [lookupAlias_of_not_key aliases o.1 fun p hp hEq => hOutNotPrior o ho (hEq ▸ (hInv.aliasKeyPrior p hp).1)]
  exact hP.2.1 o ho

/-- Push the sole original output `g.nodes[k].outputs[0]!` (when `outputs.size = 1`) and finish `k → k + 1`. -/
private theorem stepInv_pushSingleOut_finish
    {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size) (hwf : WellFormed g)
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k [] nodes aliases nextId)
    (hOut1 : g.nodes[k].outputs.size = 1)
    (op : CoreOp) (inputs : Array ValueId)
    (hInDef : ∀ v ∈ inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds) :
    DecompStepInv g (k + 1) []
      (nodes.push { name := g.nodes[k].name, op := op, inputs := inputs, outputs := #[g.nodes[k].outputs[0]!] })
      aliases nextId := by
  have h0 : 0 < g.nodes[k].outputs.size := by omega
  have hEq : #[g.nodes[k].outputs[0]!] = g.nodes[k].outputs := by
    apply Array.ext'
    simp [getElem!_pos g.nodes[k].outputs 0 h0, array_toList_of_size_one hOut1]
  rw [hEq]
  exact stepInv_pushOrigAll_finish hk hwf hInv op inputs hInDef

/-- Elide a 1-output node `g.nodes[k]` by aliasing its sole output to an already-defined `xId`. -/
private theorem stepInv_finish_alias
    {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size) (hwf : WellFormed g)
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k [] nodes aliases nextId)
    (hOut1 : g.nodes[k].outputs.size = 1) {xId : ValueId}
    (hxDef : xId ∈ (decompGraph g nodes).allDefinedIds) :
    DecompStepInv g (k + 1) [] nodes (aliases.push (g.nodes[k].outputs[0]!.1, xId)) nextId := by
  obtain ⟨_, hOutLt, hOutNotPrior⟩ := wellFormed_node_outputs_fresh hwf hk
  have h0 : 0 < g.nodes[k].outputs.size := by omega
  rw [getElem!_pos g.nodes[k].outputs 0 h0]
  have hO0Mem : g.nodes[k].outputs[0] ∈ g.nodes[k].outputs.toList := Array.getElem_mem_toList h0
  let outId := g.nodes[k].outputs[0].1
  have hOutNotDef : outId ∉ (decompGraph g nodes).allDefinedIds := fun hmem => by
    rcases hInv.defBound outId hmem with h1 | h2 | ⟨h3, _⟩
    · exact hOutNotPrior _ hO0Mem h1
    · cases h2
    · exact Nat.not_lt_of_ge h3 (hOutLt _ hO0Mem)
  have hAliasRes := lookupAlias_push_fresh aliases outId xId
    (fun p hp hEq => hOutNotPrior _ hO0Mem (by simpa [outId, hEq] using (hInv.aliasKeyPrior p hp).1))
    (fun p hp hEq => (hInv.aliasKeyPrior p hp).2 (hEq ▸ hxDef))
    (fun hEq => hOutNotDef (hEq ▸ hxDef))
  have hBefSucc := allDefinedIdsBefore_succ hk
  have hOutList := array_toList_of_size_one hOut1
  refine ⟨hInv.nextGe, hInv.wf, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases hInv.defBound v hv with h1 | h2 | h3
    · exact Or.inl (hBefSucc ▸ List.mem_append_left _ h1)
    · cases h2
    · exact Or.inr (Or.inr h3)
  · intro p hp
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
    exact hp.elim (hInv.aliasTargetDef p) (fun h => h ▸ hxDef)
  · intro p hp
    rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
    rcases hp with hOld | rfl
    · exact ⟨hBefSucc ▸ List.mem_append_left _ (hInv.aliasKeyPrior p hOld).1, (hInv.aliasKeyPrior p hOld).2⟩
    · exact ⟨hBefSucc ▸ List.mem_append_right _ (by simp [IRNode.outputIds, hOutList]), hOutNotDef⟩
  · intro v hv
    rw [hBefSucc, List.mem_append] at hv
    rcases hv with hOld | hCur
    · rw [hAliasRes.2 v (fun hEq => hOutNotPrior _ hO0Mem (by simpa [outId, hEq] using hOld))
            (fun p hp hEq => hOutNotDef (hEq ▸ hInv.aliasTargetDef p hp))]
      exact hInv.priorCovered v hOld
    · simp only [IRNode.outputIds, hOutList, List.map_cons, List.map_nil, List.mem_singleton] at hCur
      rw [hCur, hAliasRes.1]
      exact hxDef

/-- Push an optional original output at slot `idx > 0` (used for LayerNorm `mean`/`invstd` and
    RMSNorm `invrms`): emits `g.nodes[k].outputs[idx]!.1` if `outputs.size ≥ idx + 1`, else fresh `nextId`. -/
private theorem stepInv_pushOptOrig
    {g : SSAGraph HighOp} {k : Nat} (hk : k < g.nodes.size) (hwf : WellFormed g)
    {usedOrig : List ValueId} {nodes : Array (IRNode CoreOp)}
    {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hUsedLt : ∀ v ∈ usedOrig, v < g.nextValueId)
    (hUsedSub : ∀ v ∈ usedOrig, v ∈ g.nodes[k].outputIds)
    (idx : Nat) (hIdxPos : idx > 0)
    (hNotUsed : ∀ (h : idx < g.nodes[k].outputs.size), g.nodes[k].outputs[idx].1 ∉ usedOrig)
    (h0NotUsed : ∀ (h0 : 0 < g.nodes[k].outputs.size), g.nodes[k].outputs[0].1 ∉ usedOrig)
    (name : String) (op : CoreOp) (inputs : Array ValueId) (ty : TensorType)
    (hInDef : ∀ v ∈ inputs.toList, v ∈ (decompGraph g nodes).allDefinedIds)
    (hPos : ∀ d ∈ ty.shape.toList, d > 0) :
    let nd := g.nodes[k]
    let outId := if nd.outputs.size ≥ idx + 1 then nd.outputs[idx]!.1 else nextId
    let next' := if nd.outputs.size < idx + 1 then nextId + 1 else nextId
    let used' := usedOrig ++ (if nd.outputs.size ≥ idx + 1 then [nd.outputs[idx]!.1] else [])
    let nd' : IRNode CoreOp := { name := name, op := op, inputs := inputs, outputs := #[(outId, ty)] }
    DecompStepInv g k used' (nodes.push nd') aliases next' ∧
    outId ∈ (decompGraph g (nodes.push nd')).allDefinedIds ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g (nodes.push nd')).allDefinedIds) ∧
    (∀ v ∈ used', v < g.nextValueId) ∧
    (∀ v ∈ used', v ∈ nd.outputIds) ∧
    (∀ (h0 : 0 < nd.outputs.size), nd.outputs[0].1 ∉ used') := by
  obtain ⟨hOutNd, hOutLt, hOutNotPrior⟩ := wellFormed_node_outputs_fresh hwf hk
  by_cases hge : g.nodes[k].outputs.size ≥ idx + 1
  · have hNotLt : ¬ g.nodes[k].outputs.size < idx + 1 := by omega
    have hiLt : idx < g.nodes[k].outputs.size := by omega
    have hGet : g.nodes[k].outputs[idx]! = g.nodes[k].outputs[idx] := getElem!_pos _ idx hiLt
    have hMem := Array.getElem_mem_toList hiLt
    dsimp only; simp only [hge, hNotLt, ↓reduceIte, hGet]
    have hP := stepInv_pushSingleOrig hInv (fun _ h => h) name op inputs (g.nodes[k].outputs[idx].1, ty)
      hInDef (hOutLt g.nodes[k].outputs[idx] hMem) (hOutNotPrior g.nodes[k].outputs[idx] hMem) (hNotUsed hiLt) hPos
    refine ⟨hP.1, hP.2.1, hP.2.2, ?_, ?_, ?_⟩
    · intro v hv; rw [List.mem_append, List.mem_singleton] at hv
      exact hv.elim (hUsedLt v) (fun h => h ▸ hOutLt _ hMem)
    · intro v hv; rw [List.mem_append, List.mem_singleton] at hv
      exact hv.elim (hUsedSub v) (fun h => h ▸ List.mem_map.mpr ⟨_, hMem, rfl⟩)
    · intro h0 hmem; rw [List.mem_append, List.mem_singleton] at hmem
      exact hmem.elim (h0NotUsed h0) (wellFormed_node_output_ne hOutNd h0 hiLt (by omega))
  · have hLt : g.nodes[k].outputs.size < idx + 1 := by omega
    dsimp only; simp only [hge, hLt, ↓reduceIte, List.append_nil]
    have hP := stepInv_pushFresh hInv hUsedLt name op inputs ty hInDef hPos
    exact ⟨hP.1, hP.2.1, hP.2.2, hUsedLt, hUsedSub, h0NotUsed⟩

private theorem decomposeSplitSlicesAux_preserves
    (g : SSAGraph HighOp) (k : Nat) (hk : k < g.nodes.size) (hwf : WellFormed g)
    (nodeName : String) (xId : ValueId) (xShape : Array Nat) (axis : Nat)
    (sizes : Array Nat) (hSzEq : sizes.size = g.nodes[k].outputs.size) :
    ∀ rem i curStart nodes aliases nextId,
      rem = sizes.size - i → i ≤ sizes.size →
      DecompStepInv g k ((g.nodes[k].outputs.toList.take i).map Prod.fst) nodes aliases nextId →
      xId ∈ (decompGraph g nodes).allDefinedIds →
      let outN := decomposeSplitSlicesAux nodeName xId xShape axis sizes g.nodes[k].outputs i curStart nodes
      DecompStepInv g k ((g.nodes[k].outputs.toList.take sizes.size).map Prod.fst) outN aliases nextId ∧
      (∀ o ∈ g.nodes[k].outputs.toList.drop i, o.1 ∈ (decompGraph g outN).allDefinedIds) ∧
      (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g outN).allDefinedIds) := by
  intro rem
  induction rem with
  | zero =>
    intro i curStart nodes aliases nextId hrem hi hInv _
    have hiEq : i = sizes.size := by omega
    subst hiEq
    unfold decomposeSplitSlicesAux
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact ⟨hInv, (fun o ho => by rw [List.drop_eq_nil_of_le (by simp [hSzEq])] at ho; cases ho), fun _ h => h⟩
  | succ _ ih =>
    intro i curStart nodes aliases nextId hrem hi hInv hxDef
    have hiLt : i < sizes.size := by omega
    have hiOut : i < g.nodes[k].outputs.size := by omega
    unfold decomposeSplitSlicesAux
    simp only [hiLt, ↓reduceDIte]
    rw [getElem!_pos g.nodes[k].outputs i hiOut]
    obtain ⟨hOutNd, hOutLt, hOutNotPrior⟩ := wellFormed_node_outputs_fresh hwf hk
    have hOMem : g.nodes[k].outputs[i] ∈ g.nodes[k].outputs.toList := Array.getElem_mem_toList hiOut
    have hNotUsed : g.nodes[k].outputs[i].1 ∉ (g.nodes[k].outputs.toList.take i).map Prod.fst := by
      intro hmem
      obtain ⟨o', ho', hEqId⟩ := List.mem_map.mp hmem
      obtain ⟨j, hj, hEqO⟩ := List.mem_iff_getElem.mp ho'
      have hjLtI : j < i := by simp only [List.length_take, Array.length_toList] at hj; omega
      have hGet : g.nodes[k].outputs[j]'(by omega) = o' := by
        simpa [List.getElem_take, Array.getElem_toList] using hEqO
      exact wellFormed_node_output_ne hOutNd (by omega) hiOut (by omega) (hGet ▸ hEqId)
    have hPush := stepInv_pushSingleOrig hInv (fun _ h => h) s!"{nodeName}_p{i}"
      (.slice ((Array.replicate xShape.size 0).set! axis curStart)
              (xShape.set! axis (curStart + sizes[i]))
              (Array.replicate xShape.size 1))
      #[xId] g.nodes[k].outputs[i] (forall_mem_arr1 hxDef)
      (hOutLt _ hOMem) (hOutNotPrior _ hOMem) hNotUsed (hwf.nodeOutputsPositive k hk _ hOMem)
    have hTakeSucc : (g.nodes[k].outputs.toList.take (i + 1)).map Prod.fst =
        (g.nodes[k].outputs.toList.take i).map Prod.fst ++ [g.nodes[k].outputs[i].1] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hiOut), List.map_append]; rfl
    have hRec := ih (i + 1) (curStart + sizes[i]) _ aliases nextId (by omega) (by omega)
      (hTakeSucc ▸ hPush.1) (hPush.2.2 _ hxDef)
    refine ⟨hRec.1, ?_, fun v hv => hRec.2.2 v (hPush.2.2 v hv)⟩
    intro o ho
    have hDropCons : g.nodes[k].outputs.toList.drop i = g.nodes[k].outputs[i] :: g.nodes[k].outputs.toList.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hiOut)]; rfl
    rw [hDropCons, List.mem_cons] at ho
    rcases ho with rfl | hRest
    · exact hRec.2.2 _ hPush.2.1
    · exact hRec.2.1 o hRest

/-- Standard ONNX output-arity precondition on `HighOp.batchNorm` (1 output) and
    `HighOp.layerNorm` (`≤ 3` outputs: `[Y, Mean?, InvStdDev?]`). -/
def ValidHighOpOutputArity (g : SSAGraph HighOp) : Prop :=
  ∀ nd ∈ g.nodes.toList, match nd.op with
    | .batchNorm _ => nd.outputs.size = 1
    | .layerNorm .. => nd.outputs.size ≤ 3
    | _ => True

private theorem decomposeLayerNormNonUniformConst_preserves_inv
    {g : SSAGraph HighOp} {k : Nat} {usedOrig : List ValueId}
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hUsedLt : ∀ v ∈ usedOrig, v < g.nextValueId)
    (allowViewOps : Bool) (ndName ctx : String) (xTy : TensorType)
    (hxPos : ∀ d ∈ xTy.shape.toList, d > 0)
    (normAxis normDim : Nat) (hNormPos : normDim > 0)
    (yOut : ValueId × TensorType)
    (hyLt : yOut.1 < g.nextValueId)
    (hyNotPrior : yOut.1 ∉ g.allDefinedIdsBefore k)
    (hyNotUsed : yOut.1 ∉ usedOrig)
    (hyPos : ∀ d ∈ yOut.2.shape.toList, d > 0)
    (diffId invStdId : ValueId)
    (hDiffDef : diffId ∈ (decompGraph g nodes).allDefinedIds)
    (hInvDef : invStdId ∈ (decompGraph g nodes).allDefinedIds)
    (scVals : Array Float) (biasVals? : Option (Array Float))
    (outNodes' : Array (IRNode CoreOp)) (nextId' : ValueId)
    (hOk : decomposeLayerNormNonUniformConst allowViewOps ndName ctx xTy normAxis normDim
      yOut diffId invStdId scVals biasVals? nodes nextId = .ok (outNodes', nextId')) :
    DecompStepInv g k (usedOrig ++ [yOut.1]) outNodes' aliases nextId' ∧
    yOut.1 ∈ (decompGraph g outNodes').allDefinedIds ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g outNodes').allDefinedIds) := by
  unfold decomposeLayerNormNonUniformConst at hOk
  dsimp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hOk
  let fullSc := if scVals.size == 1 then Array.replicate normDim scVals[0]! else scVals
  have hPNorm := stepInv_pushFresh hInv hUsedLt s!"{ndName}_norm" (.elemBinary .mul) #[diffId, invStdId] xTy
    (forall_mem_arr2 hDiffDef hInvDef) hxPos
  have hPW := stepInv_pushFresh hPNorm.1 hUsedLt s!"{ndName}_w"
    (.const (.f32 (buildDiagWeights normDim fullSc))) #[] { shape := #[normDim, normDim, 1, 1], dtype := .f32 }
    forall_mem_arr0 (forall_mem_arr4 hNormPos hNormPos Nat.zero_lt_one Nat.zero_lt_one)
  -- Discharge both `normAxis == 1` and transpose-wrap `normAxis ≠ 1` uniformly for any `(ns, nid, convInps, hasB)`
  have hFinish : ∀ {ns : Array (IRNode CoreOp)} {nid : Nat} {convInps : Array ValueId} {hasB : Bool} {e1 e2 : String},
      DecompStepInv g k usedOrig ns aliases nid →
      (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g ns).allDefinedIds) →
      nextId ∈ (decompGraph g ns).allDefinedIds →
      (∀ v ∈ convInps.toList, v ∈ (decompGraph g ns).allDefinedIds) →
      (if (normAxis == 1) = true then
        Except.ok (ns.push { name := ndName, op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 hasB .none, inputs := convInps, outputs := #[yOut] }, nid)
       else if (!allowViewOps) = true then Except.error e1
       else if (xTy.shape.size != 4 || xTy.shape[2]! != 1 || xTy.shape[1]! != xTy.shape[3]! || decide (normDim > 128)) = true then Except.error e2
       else Except.ok (((ns.push { name := s!"{ndName}_tr1", op := .transpose #[0, 3, 2, 1], inputs := #[nextId], outputs := #[(nid, xTy)] }).push
         { name := s!"{ndName}_aff", op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 hasB .none, inputs := convInps.set! 0 nid, outputs := #[(nid + 1, xTy)] }).push
         { name := ndName, op := .transpose #[0, 3, 2, 1], inputs := #[nid + 1], outputs := #[yOut] }, nid + 2)) = .ok (outNodes', nextId') →
      DecompStepInv g k (usedOrig ++ [yOut.1]) outNodes' aliases nextId' ∧
      yOut.1 ∈ (decompGraph g outNodes').allDefinedIds ∧
      (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g outNodes').allDefinedIds) := by
    intro ns nid convInps hasB e1 e2 hI hL hNormIn hConvIn hBr
    split at hBr
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hBr; rcases hBr with ⟨rfl, rfl⟩
      exact stepInv_pushSingleOrig hI hL ndName _ convInps yOut hConvIn hyLt hyNotPrior hyNotUsed hyPos
    · split at hBr; · cases hBr
      split at hBr; · cases hBr
      simp only [Except.ok.injEq, Prod.mk.injEq] at hBr; rcases hBr with ⟨rfl, rfl⟩
      have hPTr1 := stepInv_pushFresh hI hUsedLt s!"{ndName}_tr1" (.transpose #[0, 3, 2, 1]) #[nextId] xTy
        (forall_mem_arr1 hNormIn) hxPos
      have hAffIn : ∀ v ∈ (convInps.set! 0 nid).toList,
          v ∈ (decompGraph g (ns.push { name := s!"{ndName}_tr1", op := .transpose #[0, 3, 2, 1], inputs := #[nextId], outputs := #[(nid, xTy)] })).allDefinedIds := by
        intro v hv
        rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds] at hv
        split at hv
        · rw [Array.toList_set] at hv
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
          by_cases h0 : j = 0
          · subst h0; simpa using hPTr1.2.1
          · rw [List.getElem_set_ne (Ne.symm h0)]; exact hPTr1.2.2 _ (hConvIn _ (List.getElem_mem _))
        · exact hPTr1.2.2 _ (hConvIn v hv)
      have hPAff := stepInv_pushFresh hPTr1.1 hUsedLt s!"{ndName}_aff"
        (.conv 1 1 1 1 #[0, 0, 0, 0] 1 hasB .none) (convInps.set! 0 nid) xTy hAffIn hxPos
      exact stepInv_pushSingleOrig hPAff.1 (fun v hv => hPAff.2.2 _ (hPTr1.2.2 _ (hL v hv)))
        ndName (.transpose #[0, 3, 2, 1]) #[nid + 1] yOut (forall_mem_arr1 hPAff.2.1)
        hyLt hyNotPrior hyNotUsed hyPos
  cases hFB : biasVals?.map (fun bv => if bv.size == 1 then Array.replicate normDim bv[0]! else bv) with
  | some fb =>
    rw [hFB] at hOk; dsimp only at hOk
    have hPB := stepInv_pushFresh hPW.1 hUsedLt s!"{ndName}_b" (.const (.f32 fb)) #[]
      { shape := #[normDim], dtype := .f32 } forall_mem_arr0 (forall_mem_arr1 hNormPos)
    exact hFinish hPB.1 (fun v hv => hPB.2.2 _ (hPW.2.2 _ (hPNorm.2.2 _ hv)))
      (hPB.2.2 _ (hPW.2.2 _ hPNorm.2.1))
      (forall_mem_arr3 (hPB.2.2 _ (hPW.2.2 _ hPNorm.2.1)) (hPB.2.2 _ hPW.2.1) hPB.2.1) hOk
  | none =>
    rw [hFB] at hOk; dsimp only at hOk
    exact hFinish hPW.1 (fun v hv => hPW.2.2 _ (hPNorm.2.2 _ hv))
      (hPW.2.2 _ hPNorm.2.1) (forall_mem_arr2 (hPW.2.2 _ hPNorm.2.1) hPW.2.1) hOk

private theorem decomposeRmsNormNonUniformConst_preserves_inv
    {g : SSAGraph HighOp} {k : Nat} {usedOrig : List ValueId}
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hUsedLt : ∀ v ∈ usedOrig, v < g.nextValueId)
    (allowViewOps : Bool) (ndName : String) (xTy : TensorType)
    (hxPos : ∀ d ∈ xTy.shape.toList, d > 0)
    (axNat normDim : Nat) (hNormPos : normDim > 0)
    (yOut : ValueId × TensorType)
    (hyLt : yOut.1 < g.nextValueId)
    (hyNotPrior : yOut.1 ∉ g.allDefinedIdsBefore k)
    (hyNotUsed : yOut.1 ∉ usedOrig)
    (hyPos : ∀ d ∈ yOut.2.shape.toList, d > 0)
    (xId invRmsId scaleId : ValueId)
    (hxDef : xId ∈ (decompGraph g nodes).allDefinedIds)
    (hInvDef : invRmsId ∈ (decompGraph g nodes).allDefinedIds)
    (hScDef : scaleId ∈ (decompGraph g nodes).allDefinedIds)
    (scVals : Array Float)
    (outNodes' : Array (IRNode CoreOp)) (nextId' : ValueId)
    (hOk : decomposeRmsNormNonUniformConst allowViewOps ndName xTy axNat normDim
      yOut xId invRmsId scaleId scVals nodes nextId = .ok (outNodes', nextId')) :
    DecompStepInv g k (usedOrig ++ [yOut.1]) outNodes' aliases nextId' ∧
    yOut.1 ∈ (decompGraph g outNodes').allDefinedIds ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g outNodes').allDefinedIds) := by
  unfold decomposeRmsNormNonUniformConst at hOk
  dsimp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hOk
  let fullSc := if scVals.size == 1 then Array.replicate normDim scVals[0]! else scVals
  have hPNorm := stepInv_pushFresh hInv hUsedLt s!"{ndName}_norm" (.elemBinary .mul) #[xId, invRmsId] xTy
    (forall_mem_arr2 hxDef hInvDef) hxPos
  have hPW := stepInv_pushFresh hPNorm.1 hUsedLt s!"{ndName}_w"
    (.const (.f32 (buildDiagWeights normDim fullSc))) #[] { shape := #[normDim, normDim, 1, 1], dtype := .f32 }
    forall_mem_arr0 (forall_mem_arr4 hNormPos hNormPos Nat.zero_lt_one Nat.zero_lt_one)
  split at hOk
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨rfl, rfl⟩
    exact stepInv_pushSingleOrig hPW.1 (fun v hv => hPW.2.2 _ (hPNorm.2.2 _ hv)) ndName
      (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none) #[nextId, nextId + 1] yOut
      (forall_mem_arr2 (hPW.2.2 _ hPNorm.2.1) hPW.2.1) hyLt hyNotPrior hyNotUsed hyPos
  · split at hOk
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨rfl, rfl⟩
      have hPTr1 := stepInv_pushFresh hPW.1 hUsedLt s!"{ndName}_tr1" (.transpose #[0, 3, 2, 1]) #[nextId] xTy
        (forall_mem_arr1 (hPW.2.2 _ hPNorm.2.1)) hxPos
      have hPAff := stepInv_pushFresh hPTr1.1 hUsedLt s!"{ndName}_aff"
        (.conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none) #[nextId + 2, nextId + 1] xTy
        (forall_mem_arr2 hPTr1.2.1 (hPTr1.2.2 _ hPW.2.1)) hxPos
      exact stepInv_pushSingleOrig hPAff.1
        (fun v hv => hPAff.2.2 _ (hPTr1.2.2 _ (hPW.2.2 _ (hPNorm.2.2 _ hv))))
        ndName (.transpose #[0, 3, 2, 1]) #[nextId + 3] yOut
        (forall_mem_arr1 hPAff.2.1) hyLt hyNotPrior hyNotUsed hyPos
    · simp only [Except.ok.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨rfl, rfl⟩
      exact stepInv_pushSingleOrig hPNorm.1 hPNorm.2.2 ndName (.elemBinary .mul) #[nextId, scaleId] yOut
        (forall_mem_arr2 hPNorm.2.1 (hPNorm.2.2 _ hScDef)) hyLt hyNotPrior hyNotUsed hyPos

private theorem decomposeLayerNormTail_preserves_inv
    {g : SSAGraph HighOp} {k : Nat} {usedOrig : List ValueId}
    {nodes : Array (IRNode CoreOp)} {aliases : Array (ValueId × ValueId)} {nextId : Nat}
    (hInv : DecompStepInv g k usedOrig nodes aliases nextId)
    (hUsedLt : ∀ v ∈ usedOrig, v < g.nextValueId)
    (allowViewOps : Bool) (ndName ctx : String) (xTy : TensorType)
    (hxPos : ∀ d ∈ xTy.shape.toList, d > 0)
    (ax : Int) (normAxis normDim : Nat) (hNormPos : normDim > 0)
    (hasScale hasBias : Bool) (inps : Array ValueId)
    (hInpAt : ∀ idx, idx < inps.size → inps[idx]! ∈ (decompGraph g nodes).allDefinedIds)
    (yOut : ValueId × TensorType)
    (hyLt : yOut.1 < g.nextValueId)
    (hyNotPrior : yOut.1 ∉ g.allDefinedIdsBefore k)
    (hyNotUsed : yOut.1 ∉ usedOrig)
    (hyPos : ∀ d ∈ yOut.2.shape.toList, d > 0)
    (diffId invStdId : ValueId)
    (hDiffDef : diffId ∈ (decompGraph g nodes).allDefinedIds)
    (hInvDef : invStdId ∈ (decompGraph g nodes).allDefinedIds)
    (outNodes' : Array (IRNode CoreOp)) (nextId' : ValueId)
    (hOk : decomposeLayerNormTail g.inputs allowViewOps ndName ctx xTy ax normAxis normDim
      hasScale hasBias inps yOut diffId invStdId nodes nextId = .ok (outNodes', nextId')) :
    DecompStepInv g k (usedOrig ++ [yOut.1]) outNodes' aliases nextId' ∧
    yOut.1 ∈ (decompGraph g outNodes').allDefinedIds ∧
    (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g outNodes').allDefinedIds) := by
  unfold decomposeLayerNormTail at hOk
  dsimp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hOk
  have hPNorm := stepInv_pushFresh hInv hUsedLt s!"{ndName}_norm" (.elemBinary .mul) #[diffId, invStdId] xTy
    (forall_mem_arr2 hDiffDef hInvDef) hxPos
  split at hOk
  · simp only [Except.ok.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨rfl, rfl⟩
    exact stepInv_pushSingleOrig hInv (fun _ h => h) ndName (.elemBinary .mul) #[diffId, invStdId] yOut
      (forall_mem_arr2 hDiffDef hInvDef) hyLt hyNotPrior hyNotUsed hyPos
  · split at hOk; · cases hOk
    rename_i _ hInGe2
    have hScaleDef : inps[1]! ∈ (decompGraph g nodes).allDefinedIds := hInpAt 1 (by omega)
    split at hOk
    · split at hOk; · cases hOk
      split at hOk; rotate_left; · cases hOk
      rename_i scVals _
      split at hOk; · cases hOk
      have hConstAffine : ∀ (biasVals? : Option (Array Float)) (bUnif? : Option Float),
          (match arrayUniformFloat scVals, bUnif? with
           | some sVal, some bVal =>
             if (sVal == 1.0 && bVal == 0.0) = true then
               Except.ok (nodes.push { name := ndName, op := .elemBinary .mul, inputs := #[diffId, invStdId], outputs := #[yOut] }, nextId)
             else
               Except.bind (validateFiniteFp16ScalarIR sVal ctx) fun sBits =>
               Except.bind (validateFiniteFp16ScalarIR bVal ctx) fun bBits =>
                 Except.ok ((nodes.push { name := s!"{ndName}_norm", op := .elemBinary .mul, inputs := #[diffId, invStdId], outputs := #[(nextId, xTy)] }).push
                   { name := ndName, op := .elemUnary (if (bVal == 0.0) = true then .scalarMul sBits else if (sVal == 1.0) = true then .scalarAdd bBits else .linearAct sBits bBits), inputs := #[nextId], outputs := #[yOut] }, nextId + 1)
           | _, _ =>
             decomposeLayerNormNonUniformConst allowViewOps ndName ctx xTy normAxis normDim
               yOut diffId invStdId scVals biasVals? nodes nextId) = .ok (outNodes', nextId') →
          DecompStepInv g k (usedOrig ++ [yOut.1]) outNodes' aliases nextId' ∧
          yOut.1 ∈ (decompGraph g outNodes').allDefinedIds ∧
          (∀ v ∈ (decompGraph g nodes).allDefinedIds, v ∈ (decompGraph g outNodes').allDefinedIds) := by
        intro biasVals? bUnif? hAff
        split at hAff
        · split at hAff
          · simp only [Except.ok.injEq, Prod.mk.injEq] at hAff; rcases hAff with ⟨rfl, rfl⟩
            exact stepInv_pushSingleOrig hInv (fun _ h => h) ndName (.elemBinary .mul) #[diffId, invStdId] yOut
              (forall_mem_arr2 hDiffDef hInvDef) hyLt hyNotPrior hyNotUsed hyPos
          · unfold Except.bind at hAff
            split at hAff; · cases hAff
            split at hAff; · cases hAff
            simp only [Except.ok.injEq, Prod.mk.injEq] at hAff; rcases hAff with ⟨rfl, rfl⟩
            exact stepInv_pushSingleOrig hPNorm.1 hPNorm.2.2 ndName _ #[nextId] yOut
              (forall_mem_arr1 hPNorm.2.1) hyLt hyNotPrior hyNotUsed hyPos
        · exact decomposeLayerNormNonUniformConst_preserves_inv hInv hUsedLt allowViewOps ndName ctx
            xTy hxPos normAxis normDim hNormPos yOut hyLt hyNotPrior hyNotUsed hyPos
            diffId invStdId hDiffDef hInvDef scVals biasVals? outNodes' nextId' hAff
      cases hBiasId : (if hasBias && decide (inps.size ≥ 3) then some inps[2]! else none) with
      | none =>
        rw [hBiasId] at hOk; dsimp only at hOk
        exact hConstAffine none (some 0.0) (by cases h1 : arrayUniformFloat scVals <;> simpa [h1, Except.bind] using hOk)
      | some bId =>
        rw [hBiasId] at hOk; dsimp only at hOk
        split at hOk; rotate_left; · cases hOk
        split at hOk; · cases hOk
        split at hOk; rotate_left; · cases hOk
        rename_i bv _
        split at hOk; · cases hOk
        exact hConstAffine (some bv) (arrayUniformFloat bv) (by
          cases h1 : arrayUniformFloat scVals <;> cases h2 : arrayUniformFloat bv <;>
            simpa [h1, h2, Except.bind] using hOk)
    · split at hOk; · cases hOk
      split at hOk; · cases hOk
      by_cases hBiasRun : hasBias = true ∧ inps.size ≥ 3
      · have hCond : (hasBias && decide (inps.size ≥ 3)) = true := by simp [hBiasRun.1, hBiasRun.2]
        simp only [hCond, ↓reduceIte] at hOk
        have hBDef : inps[2]! ∈ (decompGraph g nodes).allDefinedIds := hInpAt 2 (by omega)
        split at hOk; · cases hOk
        split at hOk; · cases hOk
        simp only [Except.ok.injEq, Prod.mk.injEq] at hOk; rcases hOk with ⟨rfl, rfl⟩
        have hPScaled := stepInv_pushFresh hPNorm.1 hUsedLt s!"{ndName}_scaled"
          (.elemBinary .mul) #[nextId, inps[1]!] xTy
          (forall_mem_arr2 hPNorm.2.1 (hPNorm.2.2 _ hScaleDef)) hxPos
        exact stepInv_pushSingleOrig hPScaled.1 (fun v hv => hPScaled.2.2 _ (hPNorm.2.2 _ hv))
          ndName (.elemBinary .add) #[nextId + 1, inps[2]!] yOut
          (forall_mem_arr2 hPScaled.2.1 (hPScaled.2.2 _ (hPNorm.2.2 _ hBDef)))
          hyLt hyNotPrior hyNotUsed hyPos
      · have hCond : (hasBias && decide (inps.size ≥ 3)) = false := by cases hasBias <;> simp_all
        simp only [hCond, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hOk
        rcases hOk with ⟨rfl, rfl⟩
        exact stepInv_pushSingleOrig hPNorm.1 hPNorm.2.2 ndName (.elemBinary .mul) #[nextId, inps[1]!] yOut
          (forall_mem_arr2 hPNorm.2.1 (hPNorm.2.2 _ hScaleDef)) hyLt hyNotPrior hyNotUsed hyPos

/-- Single-node invariant preservation for the REAL `Vane.IR.decomposeNode` across ALL 8 `HighOp`
    constructors (`.core`, `.gelu`, `.pow` incl. `.identity`, `.batchNorm`, `.softmax` incl.
    channel-only `W > 1`, `.layerNorm` across all 6 scale/bias branches & 1..3 outputs,
    `.rmsNorm` across all 4 scale branches, and `.split` 1-way & multi-way)! -/
private theorem decomposeNode_preserves_inv
    (g : SSAGraph HighOp) (allowViewOps : Bool)
    (hwf : WellFormed g) (hArity : ValidHighOpOutputArity g)
    (k : Nat) (hk : k < g.nodes.size) (st st' : DecomposeState)
    (hInv : DecompStepInv g k [] st.outNodes st.aliases st.nextId)
    (hStep : decomposeNode g.inputs allowViewOps st g.nodes[k] = .ok st') :
    DecompStepInv g (k + 1) [] st'.outNodes st'.aliases st'.nextId := by
  let nd := g.nodes[k]
  have hAr := hArity nd (Array.getElem_mem_toList hk)
  obtain ⟨_, hOutLt, hOutNotPrior⟩ := wellFormed_node_outputs_fresh hwf hk
  have hInpsDef : ∀ v ∈ (nd.inputs.map (lookupAlias st.aliases)).toList,
      v ∈ (decompGraph g st.outNodes).allDefinedIds := fun v hv => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hv)
    exact hInv.priorCovered u (hwf.defBeforeUse k hk u hu)
  have hInpAt : ∀ idx (hIdx : idx < (nd.inputs.map (lookupAlias st.aliases)).size),
      (nd.inputs.map (lookupAlias st.aliases))[idx]! ∈ (decompGraph g st.outNodes).allDefinedIds :=
    fun idx hIdx => getElem!_pos (nd.inputs.map (lookupAlias st.aliases)) idx hIdx ▸ hInpsDef _ (Array.getElem_mem_toList hIdx)
  have hNotKeyLookup : ∀ o ∈ nd.outputs.toList, lookupAlias st.aliases o.1 = o.1 := fun o ho =>
    lookupAlias_of_not_key st.aliases o.1 fun p hp hEq => hOutNotPrior o ho (hEq ▸ (hInv.aliasKeyPrior p hp).1)
  change decomposeNode g.inputs allowViewOps st nd = .ok st' at hStep
  unfold decomposeNode at hStep
  dsimp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hStep
  cases hOp : nd.op with
  | core c =>
    rw [hOp] at hStep; simp only [Except.ok.injEq] at hStep; subst hStep
    exact stepInv_pushOrigAll_finish hk hwf hInv c _ hInpsDef
  | gelu mode =>
    cases mode; rw [hOp] at hStep; dsimp only at hStep
    split at hStep; · cases hStep
    simp only [Except.ok.injEq] at hStep; subst hStep
    exact stepInv_pushOrigAll_finish hk hwf hInv (.lut (.lut .gelu)) _ hInpsDef
  | pow kind =>
    rw [hOp] at hStep; dsimp only at hStep
    split at hStep; · cases hStep
    rename_i hInOut
    have ⟨hIn1, hOut1⟩ : (nd.inputs.map (lookupAlias st.aliases)).size = 1 ∧ nd.outputs.size = 1 := by
      simpa [Bool.or_eq_true] using hInOut
    have hxDef := hInpAt 0 (by omega)
    cases kind with
    | identity =>
      simp only [Except.ok.injEq] at hStep; subst hStep; dsimp only
      exact stepInv_finish_alias hk hwf hInv hOut1 hxDef
    | square =>
      simp only [Except.ok.injEq] at hStep; subst hStep; dsimp only
      exact stepInv_pushOrigAll_finish hk hwf hInv (.elemBinary .mul) _ (forall_mem_arr2 hxDef hxDef)
    | sqrt =>
      simp only [Except.ok.injEq] at hStep; subst hStep; dsimp only
      exact stepInv_pushOrigAll_finish hk hwf hInv (.lut (.lut .sqrt)) _ (forall_mem_arr1 hxDef)
    | rsqrt =>
      simp only [Except.ok.injEq] at hStep; subst hStep; dsimp only
      exact stepInv_pushOrigAll_finish hk hwf hInv (.lut (.lut (.rsqrt 0.0))) _ (forall_mem_arr1 hxDef)
    | reciprocal =>
      simp only [Except.ok.injEq] at hStep; subst hStep; dsimp only
      exact stepInv_pushOrigAll_finish hk hwf hInv (.lut (.lut .inverse)) _ (forall_mem_arr1 hxDef)
  | batchNorm eps =>
    rw [hOp] at hStep hAr; dsimp only at hStep hAr
    split at hStep; · cases hStep
    rename_i hInOut
    have hIn5 : (nd.inputs.map (lookupAlias st.aliases)).size ≥ 5 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hInOut; omega
    cases hTy : lookupTypeInCore g.inputs st.outNodes (nd.inputs.map (lookupAlias st.aliases))[0]! with
    | none => rw [hTy] at hStep; cases hStep
    | some xTy =>
      rw [hTy] at hStep; dsimp only at hStep
      split at hStep; · cases hStep
      rename_i hRank
      have hRank24 : xTy.shape.size = 4 ∨ xTy.shape.size = 2 := by
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Classical.not_not] at hRank
        by_cases h4 : xTy.shape.size = 4
        · exact Or.inl h4
        · exact Or.inr (hRank h4)
      have hcPos : xTy.shape[1]! > 0 :=
        array_getElem!_pos_of_all_pos xTy.shape 1 (lookupTypeInCore_pos g st.outNodes hInv.wf _ xTy hTy) (by omega)
      -- Unpack 4 `readConstVec` calls (`scale`, `B`, `mean`, `var`) and `computeBNAffineF64`
      split at hStep; · cases hStep
      split at hStep; · cases hStep
      split at hStep; · cases hStep
      split at hStep; · cases hStep
      split at hStep; · cases hStep
      rename_i fb _
      simp only [Except.ok.injEq] at hStep; subst hStep; dsimp only
      have hP1 := stepInv_pushFresh hInv (fun _ h => nomatch h) s!"{nd.name}_w"
        (.const (.f32 (buildDiagWeights xTy.shape[1]! fb.1))) #[]
        { shape := #[xTy.shape[1]!, xTy.shape[1]!, 1, 1], dtype := .f32 }
        forall_mem_arr0 (forall_mem_arr4 hcPos hcPos Nat.zero_lt_one Nat.zero_lt_one)
      have hP2 := stepInv_pushFresh hP1.1 (fun _ h => nomatch h) s!"{nd.name}_b"
        (.const (.f32 fb.2)) #[] { shape := #[xTy.shape[1]!], dtype := .f32 }
        forall_mem_arr0 (forall_mem_arr1 hcPos)
      exact stepInv_pushSingleOut_finish hk hwf hP2.1 hAr (.conv 1 1 1 1 #[0, 0, 0, 0] 1 true .none) _
        (forall_mem_arr3 (hP2.2.2 _ (hP1.2.2 _ (hInpAt 0 (by omega)))) (hP2.2.2 _ hP1.2.1) hP2.2.1)
  | softmax axis legacyOpset =>
    rw [hOp] at hStep; dsimp only at hStep
    split at hStep; · cases hStep
    rename_i hInOut
    have ⟨hIn1, hOut1⟩ : (nd.inputs.map (lookupAlias st.aliases)).size = 1 ∧ nd.outputs.size = 1 := by
      simpa [Bool.or_eq_true] using hInOut
    cases hTy : lookupTypeInCore g.inputs st.outNodes (nd.inputs.map (lookupAlias st.aliases))[0]! with
    | none => rw [hTy] at hStep; cases hStep
    | some xTy =>
      rw [hTy] at hStep; dsimp only at hStep
      split at hStep; · cases hStep
      rename_i redAxes _
      have hxDef := hInpAt 0 (by omega)
      have hxPos := lookupTypeInCore_pos g st.outNodes hInv.wf _ xTy hTy
      have hRedPos := softmaxRedShape_pos xTy.shape redAxes hxPos
      have hP1 := stepInv_pushFresh hInv (fun _ h => nomatch h) s!"{nd.name}_max"
        (.reduce .max redAxes true 0) #[(nd.inputs.map (lookupAlias st.aliases))[0]!]
        { shape := softmaxRedShape xTy.shape redAxes, dtype := xTy.dtype } (forall_mem_arr1 hxDef) hRedPos
      have hP2 := stepInv_pushFresh hP1.1 (fun _ h => nomatch h) s!"{nd.name}_sub"
        (.elemBinary .sub) #[(nd.inputs.map (lookupAlias st.aliases))[0]!, st.nextId] xTy
        (forall_mem_arr2 (hP1.2.2 _ hxDef) hP1.2.1) hxPos
      have hP3 := stepInv_pushFresh hP2.1 (fun _ h => nomatch h) s!"{nd.name}_exp"
        (.lut (.lut .exp)) #[st.nextId + 1] xTy (forall_mem_arr1 hP2.2.1) hxPos
      split at hStep
      · simp only [Except.ok.injEq] at hStep; subst hStep
        have hP4 := stepInv_pushFresh hP3.1 (fun _ h => nomatch h) s!"{nd.name}_sum"
          (.reduce .sum redAxes true 0) #[st.nextId + 2]
          { shape := softmaxRedShape xTy.shape redAxes, dtype := xTy.dtype } (forall_mem_arr1 hP3.2.1) hRedPos
        have hP5 := stepInv_pushFresh hP4.1 (fun _ h => nomatch h) s!"{nd.name}_invsum"
          (.lut (.lut .inverse)) #[st.nextId + 3]
          { shape := softmaxRedShape xTy.shape redAxes, dtype := xTy.dtype } (forall_mem_arr1 hP4.2.1) hRedPos
        exact stepInv_pushSingleOut_finish hk hwf hP5.1 hOut1 (.elemBinary .mul) #[st.nextId + 2, st.nextId + 4]
          (forall_mem_arr2 (hP5.2.2 _ (hP4.2.2 _ hP3.2.1)) hP5.2.1)
      · simp only [Except.ok.injEq] at hStep; subst hStep
        have hP4 := stepInv_pushFresh hP3.1 (fun _ h => nomatch h) s!"{nd.name}_invsum"
          (.reduce .invSum redAxes true 0) #[st.nextId + 2]
          { shape := softmaxRedShape xTy.shape redAxes, dtype := xTy.dtype } (forall_mem_arr1 hP3.2.1) hRedPos
        exact stepInv_pushSingleOut_finish hk hwf hP4.1 hOut1 (.elemBinary .mul) #[st.nextId + 2, st.nextId + 3]
          (forall_mem_arr2 (hP4.2.2 _ hP3.2.1) hP4.2.1)
  | layerNorm axis eps hasScale hasBias =>
    rw [hOp] at hStep hAr; dsimp only at hStep hAr
    split at hStep; · cases hStep
    rename_i hInOut
    have ⟨hIn1, hOut1⟩ : (nd.inputs.map (lookupAlias st.aliases)).size ≥ 1 ∧ nd.outputs.size ≥ 1 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hInOut; omega
    have h0 : 0 < nd.outputs.size := by omega
    cases hTy : lookupTypeInCore g.inputs st.outNodes (nd.inputs.map (lookupAlias st.aliases))[0]! with
    | none => rw [hTy] at hStep; cases hStep
    | some xTy =>
      rw [hTy] at hStep; dsimp only at hStep
      cases hLnCfg : resolveLayerNormConfig xTy.shape axis _ with
      | error _ => rw [hLnCfg] at hStep; cases hStep
      | ok lnCfg =>
        rw [hLnCfg] at hStep; dsimp only at hStep
        rcases lnCfg with ⟨redAxes, redShape, normAxis, normDim⟩
        have hxDef := hInpAt 0 (by omega)
        have hxPos := lookupTypeInCore_pos g st.outNodes hInv.wf _ xTy hTy
        obtain ⟨hRedPos, hNormPos⟩ := resolveLayerNormConfig_pos xTy.shape axis _ hxPos hLnCfg
        split at hStep; · cases hStep
        cases hEps : validateFiniteFp16ScalarIR eps _ with
        | error _ => rw [hEps] at hStep; cases hStep
        | ok epsBits =>
          rw [hEps] at hStep; dsimp only at hStep
          let meanId := if nd.outputs.size ≥ 2 then nd.outputs[1]!.1 else st.nextId
          let nextAfterMean := if nd.outputs.size < 2 then st.nextId + 1 else st.nextId
          let invStdId := if nd.outputs.size ≥ 3 then nd.outputs[2]!.1 else nextAfterMean + 4
          let nextAfterInvStd := if nd.outputs.size < 3 then nextAfterMean + 4 + 1 else nextAfterMean + 4
          have hPMean := stepInv_pushOptOrig hk hwf hInv (fun _ h => nomatch h) (fun _ h => nomatch h) 1 (by omega)
            (fun _ h => nomatch h) (fun _ h => nomatch h) s!"{nd.name}_mean"
            (.reduce .mean redAxes true 0) #[(nd.inputs.map (lookupAlias st.aliases))[0]!]
            { shape := redShape, dtype := xTy.dtype } (forall_mem_arr1 hxDef) hRedPos
          have hMeanUsedLt := hPMean.2.2.2.1
          have hMeanUsedSub := hPMean.2.2.2.2.1
          have hPDiff := stepInv_pushFresh hPMean.1 hMeanUsedLt s!"{nd.name}_diff"
            (.elemBinary .sub) #[(nd.inputs.map (lookupAlias st.aliases))[0]!, meanId] xTy
            (forall_mem_arr2 (hPMean.2.2.1 _ hxDef) hPMean.2.1) hxPos
          have hPSq := stepInv_pushFresh hPDiff.1 hMeanUsedLt s!"{nd.name}_sq"
            (.elemBinary .mul) #[nextAfterMean, nextAfterMean] xTy (forall_mem_arr2 hPDiff.2.1 hPDiff.2.1) hxPos
          have hPVar := stepInv_pushFresh hPSq.1 hMeanUsedLt s!"{nd.name}_var"
            (.reduce .mean redAxes true 0) #[nextAfterMean + 1] { shape := redShape, dtype := xTy.dtype }
            (forall_mem_arr1 hPSq.2.1) hRedPos
          have hPVarEps := stepInv_pushFresh hPVar.1 hMeanUsedLt s!"{nd.name}_vareps"
            (.elemUnary (.scalarAdd epsBits)) #[nextAfterMean + 2] { shape := redShape, dtype := xTy.dtype }
            (forall_mem_arr1 hPVar.2.1) hRedPos
          have h2NotInMean : ∀ (h2 : 2 < nd.outputs.size),
              nd.outputs[2].1 ∉ ([] ++ if nd.outputs.size ≥ 2 then [nd.outputs[1]!.1] else []) := fun h2 hmem => by
            have h1 : 1 < nd.outputs.size := by omega
            have hge2 : nd.outputs.size ≥ 2 := by omega
            simp only [List.nil_append, hge2, ↓reduceIte, getElem!_pos nd.outputs 1 h1, List.mem_singleton] at hmem
            exact wellFormed_node_output_ne (wellFormed_node_outputs_fresh hwf hk).1 h2 h1 (by omega) hmem
          have hPInvStd := stepInv_pushOptOrig hk hwf hPVarEps.1 hMeanUsedLt hMeanUsedSub 2 (by omega)
            h2NotInMean hPMean.2.2.2.2.2 s!"{nd.name}_invstd" (.lut (.lut (.rsqrt 0.0)))
            #[nextAfterMean + 3] { shape := redShape, dtype := xTy.dtype } (forall_mem_arr1 hPVarEps.2.1) hRedPos
          have hDiffDef := hPInvStd.2.2.1 _ (hPVarEps.2.2 _ (hPVar.2.2 _ (hPSq.2.2 _ hPDiff.2.1)))
          have hOldLift := fun v hv => hPInvStd.2.2.1 v (hPVarEps.2.2 v (hPVar.2.2 v (hPSq.2.2 v (hPDiff.2.2 v (hPMean.2.2.1 v hv)))))
          cases hTail : decomposeLayerNormTail g.inputs allowViewOps nd.name _ xTy _ normAxis normDim
              hasScale hasBias (nd.inputs.map (lookupAlias st.aliases)) nd.outputs[0]! nextAfterMean invStdId
              _ nextAfterInvStd with
          | error _ => rw [hTail] at hStep; cases hStep
          | ok tailRes =>
            rcases tailRes with ⟨outNodes', nextId'⟩
            rw [hTail] at hStep; simp only [Except.ok.injEq] at hStep; subst hStep
            rw [getElem!_pos _ 0 h0] at hTail
            have hT := decomposeLayerNormTail_preserves_inv hPInvStd.1 hPInvStd.2.2.2.1 allowViewOps nd.name _
              xTy hxPos _ normAxis normDim hNormPos hasScale hasBias (nd.inputs.map (lookupAlias st.aliases))
              (fun idx hidx => hOldLift _ (hInpAt idx hidx)) nd.outputs[0]
              (hOutLt _ (Array.getElem_mem_toList h0)) (hOutNotPrior _ (Array.getElem_mem_toList h0))
              (hPInvStd.2.2.2.2.2 h0) (hwf.nodeOutputsPositive k hk _ (Array.getElem_mem_toList h0))
              nextAfterMean invStdId hDiffDef hPInvStd.2.1 outNodes' nextId' hTail
            refine stepInv_finish hk hT.1 (fun v hv => ?_) (fun v hv => ?_)
            · rw [List.mem_append, List.mem_singleton] at hv
              exact hv.elim (hPInvStd.2.2.2.2.1 v) (fun h => h ▸ List.mem_map.mpr ⟨nd.outputs[0], Array.getElem_mem_toList h0, rfl⟩)
            · unfold IRNode.outputIds at hv; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hv
              rw [hNotKeyLookup o ho]
              obtain ⟨idx, hIdx, hEqO⟩ := List.mem_iff_getElem.mp ho
              have hIdxSz : idx < nd.outputs.size := by simpa using hIdx
              have hOEq : nd.outputs[idx] = o := by simpa using hEqO
              subst hOEq
              rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 by omega) with rfl | rfl | rfl
              · exact hT.2.1
              · have hEqM : meanId = nd.outputs[1].1 := by dsimp only [meanId]; simp [show nd.outputs.size ≥ 2 by omega, getElem!_pos nd.outputs 1 hIdxSz]
                rw [← hEqM]
                exact hT.2.2 _ (hPInvStd.2.2.1 _ (hPVarEps.2.2 _ (hPVar.2.2 _ (hPSq.2.2 _ (hPDiff.2.2 _ hPMean.2.1)))))
              · have hEqI : invStdId = nd.outputs[2].1 := by dsimp only [invStdId]; simp [show nd.outputs.size ≥ 3 by omega, getElem!_pos nd.outputs 2 hIdxSz]
                rw [← hEqI]
                exact hT.2.2 _ hPInvStd.2.1
  | rmsNorm axis eps hasScale =>
    rw [hOp] at hStep; dsimp only at hStep
    split at hStep; · cases hStep
    rename_i hInOut
    have ⟨hIn1, hOut1, hOutLe2⟩ :
        (nd.inputs.map (lookupAlias st.aliases)).size ≥ 1 ∧ nd.outputs.size ≥ 1 ∧ nd.outputs.size ≤ 2 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hInOut; omega
    have h0 : 0 < nd.outputs.size := by omega
    cases hTy : lookupTypeInCore g.inputs st.outNodes (nd.inputs.map (lookupAlias st.aliases))[0]! with
    | none => rw [hTy] at hStep; cases hStep
    | some xTy =>
      rw [hTy] at hStep; dsimp only at hStep
      cases hAx : resolveRmsNormAxis xTy.shape.size axis _ with
      | error _ => rw [hAx] at hStep; cases hStep
      | ok axNat =>
        rw [hAx] at hStep; dsimp only at hStep
        have hAxLt := resolveRmsNormAxis_lt xTy.shape.size axis _ hAx
        split at hStep; · cases hStep
        cases hEps : validateFiniteFp16ScalarIR eps _ with
        | error _ => rw [hEps] at hStep; cases hStep
        | ok epsBits =>
          rw [hEps] at hStep; dsimp only at hStep
          have hxDef := hInpAt 0 (by omega)
          have hxPos := lookupTypeInCore_pos g st.outNodes hInv.wf _ xTy hTy
          have hRedPos := array_set!_pos xTy.shape axNat 1 hxPos Nat.zero_lt_one
          have hNormPos := array_getElem!_pos_of_all_pos xTy.shape axNat hxPos hAxLt
          let invRmsId := if nd.outputs.size ≥ 2 then nd.outputs[1]!.1 else st.nextId
          let nextAfterInv := if nd.outputs.size < 2 then st.nextId + 1 else st.nextId
          have hP1 := stepInv_pushOptOrig hk hwf hInv (fun _ h => nomatch h) (fun _ h => nomatch h) 1 (by omega)
            (fun _ h => nomatch h) (fun _ h => nomatch h) s!"{nd.name}_invrms"
            (.reduce .rsqrtMeanSquare #[axNat] true epsBits) #[(nd.inputs.map (lookupAlias st.aliases))[0]!]
            { shape := xTy.shape.set! axNat 1, dtype := xTy.dtype } (forall_mem_arr1 hxDef) hRedPos
          let nodes1 := st.outNodes.push {
            name := s!"{nd.name}_invrms", op := .reduce .rsqrtMeanSquare #[axNat] true epsBits,
            inputs := #[(nd.inputs.map (lookupAlias st.aliases))[0]!],
            outputs := #[(invRmsId, { shape := xTy.shape.set! axNat 1, dtype := xTy.dtype })]
          }
          have hFinishInv := fun {nodesF : Array (IRNode CoreOp)} {nextF : Nat}
              (hInvF : DecompStepInv g k (([] ++ if nd.outputs.size ≥ 2 then [nd.outputs[1]!.1] else []) ++ [nd.outputs[0].1]) nodesF st.aliases nextF)
              (hYDef : nd.outputs[0].1 ∈ (decompGraph g nodesF).allDefinedIds)
              (hLift1 : ∀ v ∈ (decompGraph g nodes1).allDefinedIds, v ∈ (decompGraph g nodesF).allDefinedIds) => by
            refine stepInv_finish hk hInvF (fun v hv => ?_) (fun v hv => ?_)
            · rw [List.mem_append, List.mem_singleton] at hv
              exact hv.elim (hP1.2.2.2.2.1 v) (fun h => h ▸ List.mem_map.mpr ⟨nd.outputs[0], Array.getElem_mem_toList h0, rfl⟩)
            · unfold IRNode.outputIds at hv; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hv
              rw [hNotKeyLookup o ho]
              obtain ⟨idx, hIdx, hEqO⟩ := List.mem_iff_getElem.mp ho
              have hIdxSz : idx < nd.outputs.size := by simpa using hIdx
              have hOEq : nd.outputs[idx] = o := by simpa using hEqO
              subst hOEq
              rcases (show idx = 0 ∨ idx = 1 by omega) with rfl | rfl
              · exact hYDef
              · have hEqI : invRmsId = nd.outputs[1].1 := by dsimp only [invRmsId]; simp [show nd.outputs.size ≥ 2 by omega, getElem!_pos nd.outputs 1 hIdxSz]
                rw [← hEqI]; exact hLift1 _ hP1.2.1
          have hFinishRMS := fun {nodesF : Array (IRNode CoreOp)} {nextF : Nat}
              (hInvF : DecompStepInv g k ([] ++ if nd.outputs.size ≥ 2 then [nd.outputs[1]!.1] else []) nodesF st.aliases nextF)
              (hLiftF : ∀ v ∈ (decompGraph g nodes1).allDefinedIds, v ∈ (decompGraph g nodesF).allDefinedIds)
              (opF : CoreOp) (inpsF : Array ValueId)
              (hInF : ∀ v ∈ inpsF.toList, v ∈ (decompGraph g nodesF).allDefinedIds) => by
            have hPF := stepInv_pushSingleOrig hInvF hLiftF nd.name opF inpsF nd.outputs[0] hInF
              (hOutLt _ (Array.getElem_mem_toList h0)) (hOutNotPrior _ (Array.getElem_mem_toList h0))
              (hP1.2.2.2.2.2 h0) (hwf.nodeOutputsPositive k hk _ (Array.getElem_mem_toList h0))
            exact hFinishInv hPF.1 hPF.2.1 hPF.2.2
          have hPNorm := stepInv_pushFresh hP1.1 hP1.2.2.2.1 s!"{nd.name}_norm" (.elemBinary .mul)
            #[(nd.inputs.map (lookupAlias st.aliases))[0]!, invRmsId] xTy
            (forall_mem_arr2 (hP1.2.2.1 _ hxDef) hP1.2.1) hxPos
          split at hStep
          · simp only [Except.ok.injEq] at hStep; subst hStep; rw [getElem!_pos nd.outputs 0 h0]
            exact hFinishRMS hP1.1 (fun _ hv => hv) (.elemBinary .mul) _
              (forall_mem_arr2 (hP1.2.2.1 _ hxDef) hP1.2.1)
          · rename_i hHasSc
            have hIn2Ge : (nd.inputs.map (lookupAlias st.aliases)).size ≥ 2 := by
              simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hHasSc; omega
            have hScDef : (nd.inputs.map (lookupAlias st.aliases))[1]! ∈ (decompGraph g nodes1).allDefinedIds :=
              hP1.2.2.1 _ (hInpAt 1 (by omega))
            split at hStep; · cases hStep
            split at hStep; · cases hStep
            split at hStep
            · split at hStep; rotate_left; · cases hStep
              rename_i scVals _
              split at hStep; · cases hStep
              split at hStep
              · split at hStep
                · simp only [Except.ok.injEq] at hStep; subst hStep; rw [getElem!_pos nd.outputs 0 h0]
                  exact hFinishRMS hP1.1 (fun _ hv => hv) (.elemBinary .mul) _
                    (forall_mem_arr2 (hP1.2.2.1 _ hxDef) hP1.2.1)
                · split at hStep; · cases hStep
                  rename_i sBits _
                  simp only [Except.ok.injEq] at hStep; subst hStep; rw [getElem!_pos nd.outputs 0 h0]
                  exact hFinishRMS hPNorm.1 hPNorm.2.2 (.elemUnary (.scalarMul sBits)) #[nextAfterInv]
                    (forall_mem_arr1 hPNorm.2.1)
              · split at hStep; · cases hStep
                rename_i nuRes hNU
                rcases nuRes with ⟨outNodes', nextId'⟩
                simp only [Except.ok.injEq] at hStep; subst hStep
                rw [getElem!_pos nd.outputs 0 h0] at hNU
                have hT := decomposeRmsNormNonUniformConst_preserves_inv hP1.1 hP1.2.2.2.1 allowViewOps nd.name
                  xTy hxPos axNat xTy.shape[axNat]! hNormPos nd.outputs[0]
                  (hOutLt _ (Array.getElem_mem_toList h0)) (hOutNotPrior _ (Array.getElem_mem_toList h0))
                  (hP1.2.2.2.2.2 h0) (hwf.nodeOutputsPositive k hk _ (Array.getElem_mem_toList h0))
                  _ invRmsId _ (hP1.2.2.1 _ hxDef) hP1.2.1 hScDef scVals outNodes' nextId' hNU
                exact hFinishInv hT.1 hT.2.1 hT.2.2
            · simp only [Except.ok.injEq] at hStep; subst hStep; rw [getElem!_pos nd.outputs 0 h0]
              exact hFinishRMS hPNorm.1 hPNorm.2.2 (.elemBinary .mul)
                #[nextAfterInv, (nd.inputs.map (lookupAlias st.aliases))[1]!]
                (forall_mem_arr2 hPNorm.2.1 (hPNorm.2.2 _ hScDef))
  | split axis sizes =>
    rw [hOp] at hStep; dsimp only at hStep
    split at hStep; · cases hStep
    rename_i hIn1Ne
    have hIn1 : (nd.inputs.map (lookupAlias st.aliases)).size = 1 := by simpa using hIn1Ne
    split at hStep; · cases hStep
    rename_i hSzNe
    have hSzEq : sizes.size = nd.outputs.size := by simpa using hSzNe
    split at hStep; · cases hStep
    rename_i xTy _
    split at hStep; · cases hStep
    split at hStep; · cases hStep
    have hxDef := hInpAt 0 (by omega)
    split at hStep
    · rename_i hSz1
      simp only [Except.ok.injEq] at hStep; subst hStep
      exact stepInv_finish_alias hk hwf hInv (by dsimp only [nd] at hSzEq; have : sizes.size = 1 := (by simpa using hSz1); omega) hxDef
    · split at hStep; · cases hStep
      simp only [Except.ok.injEq] at hStep; subst hStep
      have hSpl := decomposeSplitSlicesAux_preserves g k hk hwf nd.name
        (nd.inputs.map (lookupAlias st.aliases))[0]! xTy.shape axis sizes hSzEq
        sizes.size 0 0 st.outNodes st.aliases st.nextId (by omega) (Nat.zero_le _)
        (by simpa using hInv) hxDef
      refine stepInv_finish hk hSpl.1
        (fun _ hv => by rwa [List.take_of_length_le (by simp [nd, hSzEq])] at hv)
        (fun v hv => ?_)
      unfold IRNode.outputIds at hv; obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hv
      rw [hNotKeyLookup o ho]
      exact hSpl.2.1 o (by simpa using ho)

/-- End-to-end `HighOp → CoreOp` `decomposeGraph` SSA `WellFormed`ness preservation theorem!
    Directly proves that for ANY `WellFormed` `HighOp` graph `g` with standard BN/LN output arity,
    if `decomposeGraph g allowViewOps = .ok (g', elided)`, then `g'` is `WellFormed` —
    with ZERO `validateGraph` assumption! -/
theorem decomposeGraph_preserves_wellFormed
    (g : SSAGraph HighOp) (allowViewOps : Bool) (g' : SSAGraph CoreOp) (elided : Nat)
    (hwf : WellFormed g)
    (hArity : ValidHighOpOutputArity g)
    (hok : decomposeGraph g allowViewOps = .ok (g', elided)) :
    WellFormed g' := by
  unfold decomposeGraph at hok
  dsimp only [bind, Except.bind, pure, Except.pure] at hok
  let initSt : DecomposeState := {
    outNodes := Array.mkEmpty g.nodes.size, aliases := #[],
    nextId := g.nextValueId, elidedCount := 0
  }
  have hInitWf : WellFormed (decompGraph g initSt.outNodes) := by
    refine ⟨hwf.inputsDense, hwf.inputsPositive, ?_, fun _ hi => by simp [initSt] at hi,
            fun _ hi => by simp [initSt] at hi, fun _ hv => by simp at hv⟩
    have hNd := hwf.uniqueIds
    unfold SSAGraph.allDefinedIds at hNd ⊢
    change (g.inputIds ++ [].flatMap IRNode.outputIds).Nodup
    rw [List.flatMap_nil, List.append_nil]
    exact (List.nodup_append.mp hNd).1
  have hInitInv : DecompStepInv g 0 [] initSt.outNodes initSt.aliases initSt.nextId :=
    ⟨Nat.le_refl _, hInitWf,
      fun _ hv => Or.inl (by unfold SSAGraph.allDefinedIdsBefore; simpa [SSAGraph.allDefinedIds, SSAGraph.inputIds, decompGraph, initSt] using hv),
      fun _ h => by simp [initSt] at h,
      fun _ h => by simp [initSt] at h,
      fun v hv => by
        rw [lookupAlias_of_not_key initSt.aliases v (fun _ h => by simp [initSt] at h)]
        unfold SSAGraph.allDefinedIdsBefore at hv
        simpa [SSAGraph.allDefinedIds, SSAGraph.inputIds, decompGraph, initSt] using hv⟩
  have hFoldInv : ∀ rem k, k ≤ g.nodes.size → rem = g.nodes.size - k →
      ∀ st finalSt : DecomposeState,
        DecompStepInv g k [] st.outNodes st.aliases st.nextId →
        (g.nodes.toList.drop k).foldlM (decomposeNode g.inputs allowViewOps) st = .ok finalSt →
        DecompStepInv g g.nodes.size [] finalSt.outNodes finalSt.aliases finalSt.nextId := by
    intro rem
    induction rem with
    | zero =>
      intro k hk hrem st finalSt hI hF
      have hkEq : k = g.nodes.size := by omega
      subst hkEq
      rw [List.drop_eq_nil_of_le (by simp)] at hF
      simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at hF
      exact hF ▸ hI
    | succ _ ih =>
      intro k hk hrem st finalSt hI hF
      have hkLt : k < g.nodes.size := by omega
      have hDrop : g.nodes.toList.drop k = g.nodes[k] :: g.nodes.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simpa using hkLt)]; rfl
      rw [hDrop, List.foldlM_cons] at hF
      dsimp only [bind, Except.bind] at hF
      cases hStep : decomposeNode g.inputs allowViewOps st g.nodes[k] with
      | error _ => rw [hStep] at hF; cases hF
      | ok stMid =>
        rw [hStep] at hF
        exact ih (k + 1) (by omega) (by omega) stMid finalSt
          (decomposeNode_preserves_inv g allowViewOps hwf hArity k hkLt st stMid hI hStep) hF
  cases hF : g.nodes.foldlM (decomposeNode g.inputs allowViewOps) initSt with
  | error _ => rw [hF] at hok; cases hok
  | ok finalSt =>
    rw [hF] at hok; simp only [Except.ok.injEq, Prod.mk.injEq] at hok; rcases hok with ⟨rfl, _⟩
    have hEnd := hFoldInv g.nodes.size 0 (Nat.zero_le _) (by omega) initSt finalSt hInitInv
      (by simpa [← Array.foldlM_toList] using hF)
    refine redirectOutputs_preservesWF (decompGraph g finalSt.outNodes)
      (g.outputs.map (lookupAlias finalSt.aliases)) hEnd.wf fun v hv => ?_
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp (Array.toList_map ▸ hv)
    exact hEnd.priorCovered o (by
      unfold SSAGraph.allDefinedIdsBefore
      rw [List.take_of_length_le (by simp)]
      exact hwf.outputsValid o ho)

-- ============================================================================
-- 1B. Backend/ChannelSplit (SOK) Soundness & Semantic Equivalence
-- ============================================================================

private theorem ceilDiv_eq_of_pos (a b : Nat) (hb : b > 0) :
    ceilDiv a b = (a + b - 1) / b := by
  unfold ceilDiv; simp [Nat.ne_of_gt hb]

private theorem le_ceilDiv_mul (a b : Nat) (hb : b > 0) :
    a ≤ ceilDiv a b * b := by
  rw [ceilDiv_eq_of_pos a b hb]
  have h1 := Nat.div_add_mod' (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  omega

private theorem mul_lt_of_lt_ceilDiv (a b s : Nat) (hb : b > 0) (hs : s < ceilDiv a b) :
    s * b < a := by
  rw [ceilDiv_eq_of_pos a b hb] at hs
  have h1 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hs)
  have h2 := Nat.div_mul_le_self (a + b - 1) b
  rw [Nat.succ_mul] at h1
  omega

private theorem linear_lt_mul {a A b B : Nat} (ha : a < A) (hb : b < B) :
    a * B + b < A * B := by
  have h1 := Nat.mul_le_mul_right B (Nat.succ_le_of_lt ha)
  rw [Nat.succ_mul] at h1
  omega

private theorem sumSizes_append (xs ys : List Nat) :
    sumSizes (xs ++ ys) = sumSizes xs + sumSizes ys := by
  induction xs with
  | nil => simp [sumSizes]
  | cons _ _ ih => simp [sumSizes, ih]; omega

private theorem sumSizes_balanced_aux (base rem : Nat) :
    ∀ n, sumSizes ((List.range n).map fun i => base + if i < rem then 1 else 0) =
      n * base + min n rem := by
  intro n
  induction n with
  | zero => simp [sumSizes]
  | succ k ih =>
    rw [List.range_succ, List.map_append, sumSizes_append, ih]
    simp only [List.map_cons, List.map_nil, sumSizes, Nat.add_zero, Nat.add_mul, Nat.one_mul]
    split <;> omega

/-- `balancedSlices cout numSlices` has exact length `numSlices`. -/
theorem balancedSlices_length (cout numSlices : Nat) :
    (balancedSlices cout numSlices).length = numSlices := by
  simp [balancedSlices]

/-- Channel conservation: for any `numSlices > 0`, the widths produced by `balancedSlices`
    sum to `cout` identically. -/
theorem balancedSlices_sum (cout numSlices : Nat) (hPos : numSlices > 0) :
    sumSizes (balancedSlices cout numSlices) = cout := by
  unfold balancedSlices
  rw [sumSizes_balanced_aux, Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt cout hPos)),
      Nat.mul_comm, Nat.div_add_mod']

/-- Every slice width in `balancedSlices cout numSlices` is strictly positive whenever
    `0 < numSlices ≤ cout`. -/
theorem balancedSlices_pos (cout numSlices : Nat) (hPos : numSlices > 0) (hle : numSlices ≤ cout) :
    ∀ dc ∈ balancedSlices cout numSlices, dc > 0 := by
  intro dc hdc
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (by unfold balancedSlices at hdc; exact hdc)
  have := Nat.div_pos hle hPos
  omega

/-- Every slice width in `balancedSlices cout (ceilDiv cout bestDc)` is at most `bestDc`
    (guaranteeing every SOK channel slice satisfies the 64 KiB kernel chunk cap!). -/
theorem balancedSlices_le_cap (cout bestDc : Nat) (hCap : bestDc > 0) (hCout : cout > 0) :
    ∀ dc ∈ balancedSlices cout (ceilDiv cout bestDc), dc ≤ bestDc := by
  intro dc hdc
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp (by unfold balancedSlices at hdc; exact hdc)
  have hkPos : ceilDiv cout bestDc > 0 := by
    rw [ceilDiv_eq_of_pos cout bestDc hCap]; exact Nat.div_pos (by omega) hCap
  have hProd := le_ceilDiv_mul cout bestDc hCap
  generalize ceilDiv cout bestDc = k at hkPos hProd ⊢
  by_cases hlt : cout < k * bestDc
  · have := Nat.div_lt_of_lt_mul hlt; split <;> omega
  · have hEq : cout = k * bestDc := by omega
    rw [hEq, Nat.mul_div_cancel_left bestDc hkPos, Nat.mul_mod_right]; simp

/-- `prefixStartsAux` gives the exact start offset of every slice `i < sizes.length`
    as `acc + sumSizes (sizes.take i)`. -/
theorem prefixStartsAux_get (acc : Nat) (sizes : List Nat) :
    ∀ i (hi : i < sizes.length),
      (prefixStartsAux acc sizes)[i]'(by
        have hl : ∀ a l, (prefixStartsAux a l).length = l.length := by
          intro a l; induction l generalizing a with | nil => rfl | cons _ _ ih => simp [prefixStartsAux, ih]
        rw [hl]; exact hi) = acc + sumSizes (sizes.take i) := by
  induction sizes generalizing acc with
  | nil => intro _ hi; cases hi
  | cons sz _ ih =>
    intro i hi
    cases i with
    | zero => simp [prefixStartsAux, sumSizes]
    | succ j =>
      simp only [prefixStartsAux, List.getElem_cons_succ, List.take_succ_cons, sumSizes]
      rw [ih (acc + sz) j (by simpa using hi)]; omega

/-- Exact unique channel owner theorem for SOK channel partitioning:
    for ANY channel `c < sumSizes sizes`, there exists a UNIQUE slice index `si < sizes.length`
    such that `c0 ≤ c < c0 + sizes[si]` where `c0 = sumSizes (sizes.take si)`. -/
theorem sok_channel_unique_owner (sizes : List Nat) (c : Nat) (hc : c < sumSizes sizes) :
    ∃ si : Nat, ∃ hsi : si < sizes.length,
      let c0 := sumSizes (sizes.take si)
      c0 ≤ c ∧ c < c0 + sizes[si] ∧
      ∀ sj (hsj : sj < sizes.length),
        sumSizes (sizes.take sj) ≤ c → c < sumSizes (sizes.take sj) + sizes[sj] → sj = si := by
  have hTakeMono : ∀ (l : List Nat) (a b : Nat) (hab : a < b) (hb : b ≤ l.length),
      sumSizes (l.take a) + l[a]'(Nat.lt_of_lt_of_le hab hb) ≤ sumSizes (l.take b) := by
    intro l
    induction l with
    | nil => intro _ _ _ hb; simp at hb; omega
    | cons _ _ ihl =>
      intro a b hab hb
      cases b with
      | zero => omega
      | succ b' =>
        cases a with
        | zero => simp [sumSizes]
        | succ a' =>
          simp only [List.take_succ_cons, sumSizes, List.getElem_cons_succ]
          have := ihl a' b' (by omega) (by simpa using hb); omega
  suffices ∃ si : Nat, ∃ hsi : si < sizes.length,
      sumSizes (sizes.take si) ≤ c ∧ c < sumSizes (sizes.take si) + sizes[si] by
    obtain ⟨si, hsi, hlo, hhi⟩ := this
    refine ⟨si, hsi, hlo, hhi, fun sj hsj hloJ hhiJ => ?_⟩
    rcases Nat.lt_trichotomy sj si with hlt | rfl | hgt
    · have := hTakeMono sizes sj si hlt (Nat.le_of_lt hsi); omega
    · rfl
    · have := hTakeMono sizes si sj hgt (Nat.le_of_lt hsj); omega
  induction sizes generalizing c with
  | nil => simp [sumSizes] at hc
  | cons sz _ ih =>
    by_cases h0 : c < sz
    · exact ⟨0, Nat.zero_lt_succ _, by simp [sumSizes], by simpa [sumSizes] using h0⟩
    · obtain ⟨si', hsi', hlo', hhi'⟩ := ih (c - sz) (by simp [sumSizes] at hc; omega)
      exact ⟨si' + 1, Nat.succ_lt_succ hsi', by simp only [List.take_succ_cons, sumSizes]; omega,
        by simp only [List.take_succ_cons, sumSizes, List.getElem_cons_succ]; omega⟩

/-- SOK fp16 weight slice bounds: extracting `[2 * c0 * cin * k2, 2 * (c0 + dc) * cin * k2)`
    from a weight tensor of size `2 * cout * cin * k2` stays strictly in-bounds and has
    exact byte size `2 * dc * cin * k2` whenever `c0 + dc ≤ cout`. -/
theorem sok_weight_slice_bounds (c0 dc cout cin k2 : Nat) (hBound : c0 + dc ≤ cout) :
    2 * c0 * cin * k2 ≤ 2 * (c0 + dc) * cin * k2 ∧
    2 * (c0 + dc) * cin * k2 ≤ 2 * cout * cin * k2 ∧
    2 * (c0 + dc) * cin * k2 - 2 * c0 * cin * k2 = 2 * dc * cin * k2 := by
  have h1 : 2 * (c0 + dc) * cin * k2 = 2 * c0 * cin * k2 + 2 * dc * cin * k2 := by
    rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]
  have h2 := Nat.mul_le_mul_right k2 (Nat.mul_le_mul_right cin (Nat.mul_le_mul_left 2 hBound))
  omega

/-- SOK bias slice bounds: extracting `[2 * c0, 2 * (c0 + dc))` from a bias vector of
    size `2 * cout` stays strictly in-bounds and has exact byte size `2 * dc`. -/
theorem sok_bias_slice_bounds (c0 dc cout : Nat) (hBound : c0 + dc ≤ cout) :
    2 * c0 ≤ 2 * (c0 + dc) ∧ 2 * (c0 + dc) ≤ 2 * cout ∧ 2 * (c0 + dc) - 2 * c0 = 2 * dc := by
  omega

/-- Every existing node in `g` has `opWeightGroupId ≤ maxExistingWeightGroupId g`. -/
theorem opWeightGroupId_le_maxExisting (g : SSAGraph AneOp) :
    ∀ nd ∈ g.nodes.toList, opWeightGroupId nd.op ≤ maxExistingWeightGroupId g := by
  intro nd hnd
  unfold maxExistingWeightGroupId
  rw [← Array.foldl_toList]
  exact foldl_max_ge_mem (fun n => opWeightGroupId n.op) g.nodes.toList 0 nd hnd

/-- Fresh SOK `weightGroupId` allocation (`maxExistingWeightGroupId g + 1 + si`) is strictly
    greater than every pre-existing `weightGroupId` in `g`, strictly non-zero, and injective
    across all slices `si ≠ sj` (preventing `__KERN_0` cache collisions!). -/
theorem sok_fresh_weightGroupId_distinct (g : SSAGraph AneOp) (si sj : Nat) :
    let base := maxExistingWeightGroupId g + 1
    (base + si > 0) ∧
    (∀ nd ∈ g.nodes.toList, opWeightGroupId nd.op < base + si) ∧
    (base + si = base + sj → si = sj) :=
  ⟨by omega, fun nd hnd => Nat.lt_of_le_of_lt (opWeightGroupId_le_maxExisting g nd hnd) (by omega),
   fun h => by omega⟩

/-- `concatLookup` along axis 1 on channel-sliced 4D tensors `[1, dc_i, H, W]` recovers the
    exact slice tensor and local channel index `c - sum(dc_0 .. dc_{si-1})`! -/
theorem concatLookup_channel_slices {α : Type} (h w : Nat) :
    ∀ (ts : List (TensorVal α)) (c : Nat),
      (∀ t ∈ ts, ∃ dc, t.shape = [1, dc, h, w]) →
      c < ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 →
      ∃ si : Nat, ∃ hsi : si < ts.length,
        let c0 := (ts.take si).foldl (fun acc t => acc + t.shape.getD 1 0) 0
        c0 ≤ c ∧ c < c0 + ts[si].shape.getD 1 0 ∧
        concatLookup 1 ts c = some (ts[si], c - c0) := by
  have hFoldAdd : ∀ (l : List (TensorVal α)) (init : Nat),
      l.foldl (fun acc t => acc + t.shape.getD 1 0) init =
      init + l.foldl (fun acc t => acc + t.shape.getD 1 0) 0 := by
    intro l; induction l with
    | nil => intro _; simp
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + x.shape.getD 1 0), ih (x.shape.getD 1 0)]; omega
  intro ts
  induction ts with
  | nil => intro _ _ hc; simp at hc
  | cons t rest ih =>
    intro c hSh hc
    simp only [List.foldl_cons, Nat.zero_add] at hc
    rw [hFoldAdd rest (t.shape.getD 1 0)] at hc
    by_cases hlt : c < t.shape.getD 1 0
    · exact ⟨0, Nat.zero_lt_succ _, Nat.zero_le _, by simpa using hlt,
             by unfold concatLookup; simp only [hlt, ↓reduceIte]; rfl⟩
    · obtain ⟨si', hsi', hlo', hhi', hlook'⟩ :=
        ih (c - t.shape.getD 1 0) (fun x hx => hSh x (List.mem_cons_of_mem _ hx)) (by omega)
      have hTakeC0 : ((t :: rest).take (si' + 1)).foldl (fun acc x => acc + x.shape.getD 1 0) 0 =
          t.shape.getD 1 0 + (rest.take si').foldl (fun acc x => acc + x.shape.getD 1 0) 0 := by
        simp only [List.take_succ_cons, List.foldl_cons, Nat.zero_add]
        exact hFoldAdd (rest.take si') (t.shape.getD 1 0)
      refine ⟨si' + 1, Nat.succ_lt_succ hsi', by rw [hTakeC0]; omega,
              by rw [hTakeC0, List.getElem_cons_succ]; omega, ?_⟩
      rw [hTakeC0, List.getElem_cons_succ]
      unfold concatLookup
      simp only [hlt, ↓reduceIte, hlook']
      exact congrArg some (Prod.ext rfl (by omega))

/-- Exact 4D row-major `unflatten` inverse on `[1, C, H, W]`:
    for any `c < C`, `y < H`, `x < W`, `unflatten [1, C, H, W] (c * (H * W) + y * W + x) = [0, c, y, x]`. -/
private theorem unflatten_4d_eq (C H W c y x : Nat) (hc : c < C) (hy : y < H) (hx : x < W) :
    unflatten [1, C, H, W] (c * (H * W) + y * W + x) = [0, c, y, x] := by
  have hW : W > 0 := by omega
  have hHW : H * W > 0 := Nat.mul_pos (by omega) hW
  have hYW : y * W + x < H * W := linear_lt_mul hy hx
  have hAll : c * (H * W) + (y * W + x) < C * (H * W) := linear_lt_mul hc hYW
  simp only [unflatten, shapeProd, Nat.mul_one, Nat.add_assoc,
    Nat.div_eq_of_lt hAll, Nat.mod_eq_of_lt hAll,
    show (c * (H * W) + (y * W + x)) / (H * W) = c by
      rw [Nat.mul_comm c (H * W), Nat.mul_add_div hHW, Nat.div_eq_of_lt hYW, Nat.add_zero],
    show (c * (H * W) + (y * W + x)) % (H * W) = y * W + x by
      rw [Nat.mul_comm c (H * W), Nat.mul_add_mod, Nat.mod_eq_of_lt hYW],
    show (y * W + x) / W = y by
      rw [Nat.mul_comm y W, Nat.mul_add_div hW, Nat.div_eq_of_lt hx, Nat.add_zero],
    show (y * W + x) % W = x by
      rw [Nat.mul_comm y W, Nat.mul_add_mod, Nat.mod_eq_of_lt hx],
    Nat.div_one]

/-- End-to-end SOK semantic equivalence on polymorphic `TensorVal α`:
    concatenating channel slices `ts` of shapes `[1, dc_i, H, W]` with `dc_i > 0` and
    `sum(dc_i) = cout` via `evalConcat 1 ts` succeeds, yields exact output shape `[1, cout, H, W]`,
    AND for EVERY valid coordinate `(c, y, x)` (`c < cout, y < h, x < w`),
    `out.data` at `[0, c, y, x]` equals `ts[si].data` at `[0, c - c0, y, x]` for the unique
    channel-slice owner `si`! -/
theorem sok_evalConcat_shape_and_elements {α : Type} (h w cout : Nat)
    (hh : h > 0) (hw : w > 0)
    (ts : List (TensorVal α)) (hne : ts ≠ [])
    (hShapes : ∀ t ∈ ts, ∃ dc > 0, t.shape = [1, dc, h, w])
    (hSum : ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = cout) :
    ∃ out, evalConcat 1 ts = some out ∧ out.shape = [1, cout, h, w] ∧
      ∀ (c y x : Nat) (hc : c < cout) (hy : y < h) (hx : x < w)
        (hOutLt : c * (h * w) + y * w + x < shapeProd out.shape),
        ∃ si : Nat, ∃ hsi : si < ts.length,
          let c0 := (ts.take si).foldl (fun acc t => acc + t.shape.getD 1 0) 0
          c0 ≤ c ∧ c < c0 + ts[si].shape.getD 1 0 ∧
          ∃ hInLt : (c - c0) * (h * w) + y * w + x < shapeProd ts[si].shape,
            out.data ⟨c * (h * w) + y * w + x, hOutLt⟩ =
            ts[si].data ⟨(c - c0) * (h * w) + y * w + x, hInLt⟩ := by
  cases ts with
  | nil => exact absurd rfl hne
  | cons t0 rest =>
    obtain ⟨dc0, hdc0, ht0⟩ := hShapes t0 List.mem_cons_self
    have hr : t0.shape.length = 4 := by rw [ht0]; rfl
    have hRange4 : List.range 4 = [0, 1, 2, 3] := rfl
    have ht0Pos : t0.shape.all (· > 0) = true := by rw [ht0]; simp [hh, hw, hdc0]
    have hCompat : (t0 :: rest).all (fun t =>
        t.shape.length == t0.shape.length && t.shape.all (· > 0) &&
        (List.range t0.shape.length).all (fun i => i == 1 || t.shape.getD i 0 == t0.shape.getD i 0)) = true :=
      List.all_eq_true.mpr fun t ht => by
        obtain ⟨dc, hdc, hts⟩ := hShapes t ht; rw [hr, hRange4, hts, ht0]; simp [hh, hw, hdc]
    have hN0 : 0 < shapeProd t0.shape := by
      rw [ht0]; simp only [shapeProd, Nat.mul_one, Nat.one_mul]; exact Nat.mul_pos hdc0 (Nat.mul_pos hh hw)
    have hOutShape : (List.range t0.shape.length).map (fun i =>
        if i == 1 then (t0 :: rest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
        else t0.shape.getD i 0) = [1, cout, h, w] := by rw [hSum, hr, hRange4, ht0]; simp
    unfold evalConcat; dsimp only
    rw [show (decide (1 ≥ t0.shape.length)) = false by rw [hr]; rfl, ht0Pos]
    simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hCompat, hN0, ↓reduceDIte]
    refine ⟨_, rfl, hOutShape, fun c y x hc hy hx hOutLt => ?_⟩
    obtain ⟨si, hsi, hlo, hhi, hLook⟩ :=
      concatLookup_channel_slices h w (t0 :: rest) c (fun t ht => let ⟨dc, _, hs⟩ := hShapes t ht; ⟨dc, hs⟩) (hSum.symm ▸ hc)
    obtain ⟨dcsi, _, hTsi⟩ := hShapes (t0 :: rest)[si] (List.getElem_mem hsi)
    let c0 := ((t0 :: rest).take si).foldl (fun acc t => acc + t.shape.getD 1 0) 0
    have hLoc : c - c0 < dcsi := by
      have hDcsiEq : (t0 :: rest)[si].shape.getD 1 0 = dcsi := by rw [hTsi]; rfl
      rw [hDcsiEq] at hhi; omega
    have hInLt : (c - c0) * (h * w) + y * w + x < shapeProd (t0 :: rest)[si].shape := by
      rw [hTsi]; simp only [shapeProd, Nat.mul_one, Nat.one_mul, Nat.add_assoc]
      exact linear_lt_mul hLoc (linear_lt_mul hy hx)
    refine ⟨si, hsi, hlo, hhi, hInLt, ?_⟩
    dsimp only
    rw [show unflatten _ (c * (h * w) + y * w + x) = [0, c, y, x] by rw [hOutShape]; exact unflatten_4d_eq cout h w c y x hc hy hx]
    rw [show [0, c, y, x].getD 1 0 = c from rfl, hLook]
    dsimp only
    rw [show (List.range t0.shape.length).map (fun i => if i == 1 then c - c0 else [0, c, y, x].getD i 0) = [0, c - c0, y, x] by rw [hr, hRange4]; rfl]
    have hFlat : flatIndex (t0 :: rest)[si].shape [0, c - c0, y, x] = (c - c0) * (h * w) + y * w + x := by
      rw [hTsi]; simp [flatIndex, shapeProd, Nat.add_assoc]
    simp only [hFlat, hInLt, ↓reduceDIte]; rfl

-- ============================================================================
-- 1C. Backend/Cascade Rolling Strip-Unrolling Index Soundness
-- ============================================================================

/-- Every H-strip (or W-strip) window `stripOutBand full step s` for `s < ceilDiv full step`
    is non-empty and strictly within `[0, full]`. -/
theorem stripOutBand_valid (full step s : Nat) (hFull : full > 0) (hStep : step > 0)
    (hs : s < ceilDiv full step) :
    let (lo, hi) := stripOutBand full step s
    lo < hi ∧ hi ≤ full ∧ hi - lo ≤ step := by
  have _ := hFull
  have := mul_lt_of_lt_ceilDiv full step s hStep hs
  simp only [stripOutBand]; omega

/-- Adjacent strips are strictly contiguous: strip `s` ends at the exact row where strip `s + 1` begins. -/
theorem stripOutBand_contiguous (full step s : Nat) (hStep : step > 0)
    (hs : s + 1 < ceilDiv full step) :
    (stripOutBand full step s).2 = (stripOutBand full step (s + 1)).1 := by
  have hNextLt := mul_lt_of_lt_ceilDiv full step (s + 1) hStep hs
  simp only [stripOutBand]; rw [Nat.add_mul, Nat.one_mul] at hNextLt ⊢; omega

/-- Distinct strips `s1 < s2` are strictly pairwise disjoint (`hi(s1) ≤ lo(s2)`). -/
theorem stripOutBand_pairwise_disjoint (full step s1 s2 : Nat) (hlt : s1 < s2) :
    (stripOutBand full step s1).2 ≤ (stripOutBand full step s2).1 := by
  simp only [stripOutBand]
  have h1 := Nat.mul_le_mul_right step (Nat.succ_le_of_lt hlt)
  rw [Nat.succ_mul] at h1
  omega

/-- Exact unique row/column coverage: every output index `r ∈ [0, full)` belongs to
    a UNIQUE strip `s = r / step < ceilDiv full step` with `lo(s) ≤ r < hi(s)`. -/
theorem stripOutBand_unique_coverage (full step r : Nat) (hStep : step > 0) (hr : r < full) :
    let s := r / step
    s < ceilDiv full step ∧
    (stripOutBand full step s).1 ≤ r ∧ r < (stripOutBand full step s).2 ∧
    ∀ s', (stripOutBand full step s').1 ≤ r → r < (stripOutBand full step s').2 → s' = s := by
  intro s
  have hDivMod : s * step + r % step = r := Nat.div_add_mod' r step
  have hModLt : r % step < step := Nat.mod_lt r hStep
  have hsLt : s < ceilDiv full step := by
    rw [ceilDiv_eq_of_pos full step hStep]
    have hLe : (s + 1) * step ≤ full + step - 1 := by rw [Nat.add_mul, Nat.one_mul]; omega
    have := (Nat.le_div_iff_mul_le hStep).mpr hLe
    omega
  refine ⟨hsLt, by simp only [stripOutBand]; omega, by simp only [stripOutBand]; omega, fun s' hlo hhi => ?_⟩
  rcases Nat.lt_trichotomy s' s with hlt | rfl | hgt
  · have := stripOutBand_pairwise_disjoint full step s' s hlt; simp only [stripOutBand] at this hlo hhi; omega
  · rfl
  · have := stripOutBand_pairwise_disjoint full step s s' hgt; simp only [stripOutBand] at this hlo hhi; omega

/-- The sum of strip heights `(hi - lo)` across all `s ∈ [0, ceilDiv full step)` equals `full`. -/
theorem stripOutBand_total_sum (full step : Nat) (hStep : step > 0) :
    ((List.range (ceilDiv full step)).map fun s =>
      (stripOutBand full step s).2 - (stripOutBand full step s).1).sum = full := by
  have hPrefix : ∀ k, ((List.range k).map fun s =>
      (stripOutBand full step s).2 - (stripOutBand full step s).1).sum = min full (k * step) := by
    intro k
    induction k with
    | zero => simp
    | succ _ ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, stripOutBand,
                 Nat.add_mul, Nat.one_mul]
      omega
  rw [hPrefix]
  exact Nat.min_eq_left (le_ceilDiv_mul full step hStep)

/-- Every halo input interval `haloInBand hFull rad lo hi` is non-empty, stays strictly within
    `[0, hFull]`, and encloses `[lo, hi)`. -/
theorem haloInBand_in_bounds (hFull rad lo hi : Nat) (hNonEmpty : lo < hi) (hHi : hi ≤ hFull) :
    let (inLo, inHi) := haloInBand hFull rad lo hi
    inLo ≤ lo ∧ hi ≤ inHi ∧ inLo < inHi ∧ inHi ≤ hFull := by
  simp only [haloInBand]
  split <;> omega

/-- Exact 3x3 strip output-height preservation: for `rad = 1`, `lo < hi ≤ hFull`,
    `inH = inHi - inLo` with top padding `pt = stripPadTop lo` and bottom padding
    `pb = stripPadBot hi hFull` satisfies `inH + pt + pb = (hi - lo) + 2` identically! -/
theorem conv3x3_strip_pad_exact_height (hFull lo hi : Nat) (hNonEmpty : lo < hi) (hHi : hi ≤ hFull) :
    let (inLo, inHi) := haloInBand hFull 1 lo hi
    let pt := stripPadTop lo
    let pb := stripPadBot hi hFull
    (inHi - inLo) + pt + pb = (hi - lo) + 2 := by
  unfold haloInBand stripPadTop stripPadBot
  dsimp only
  by_cases h1 : lo = 0 <;> by_cases h2 : hi = hFull <;> simp [h1, h2] <;> (try split) <;> omega

/-- Exact 3x3 strip boundary tap soundness: for every output row `r ∈ [lo, hi)` and vertical
    kernel tap `dr ∈ {0, 1, 2}`:
    - top-boundary zero padding occurs iff `r = 0 ∧ dr = 0` (matching `stripPadTop lo = 1`),
    - bottom-boundary zero padding occurs iff `r = hFull - 1 ∧ dr = 2` (matching `stripPadBot hi hFull = 1`),
    - every non-padded tap row `r + dr - 1` lies strictly inside `[inLo, inHi) ⊆ [0, hFull)`! -/
theorem conv3x3_strip_tap_in_bounds (hFull lo hi r dr : Nat)
    (hHi : hi ≤ hFull) (hLoR : lo ≤ r) (hRHi : r < hi) (hDr : dr ≤ 2) :
    let (inLo, inHi) := haloInBand hFull 1 lo hi
    (r = 0 ∧ dr = 0 ∧ stripPadTop lo = 1) ∨
    (r + 1 = hFull ∧ dr = 2 ∧ stripPadBot hi hFull = 1) ∨
    (1 ≤ r + dr ∧ inLo ≤ r + dr - 1 ∧ r + dr - 1 < inHi ∧ r + dr - 1 < hFull) := by
  unfold haloInBand stripPadTop stripPadBot
  dsimp only
  by_cases hTop : r = 0 ∧ dr = 0
  · exact Or.inl ⟨hTop.1, hTop.2, by simp [show lo = 0 by omega]⟩
  · by_cases hBot : r + 1 = hFull ∧ dr = 2
    · exact Or.inr (Or.inl ⟨hBot.1, hBot.2, by simp [show hi = hFull by omega]⟩)
    · exact Or.inr (Or.inr (by split <;> omega))

/-- Rolling halo-stitch height exactness: in `unrollRollingHaloCascade` (`hOut ≥ 2`, `sCount > 1`),
    for every strip `s < sCount`, the stitched tensor height
    `(if s > 0 then 1 else 0) + (y1 - y0) + (if s + 1 < sCount then 1 else 0)` equals the exact
    3x3 halo input height `inHi - inLo` of `haloInBand hFull 1 y0 y1`, and both neighbor halo
    slices (bottom row of strip `s - 1`, top row of strip `s + 1`) are strictly in-bounds! -/
theorem rollingHalo_stitch_bounds (hFull hOut s : Nat) (hFullPos : hFull > 0)
    (hOutGe2 : hOut ≥ 2) (hs : s < ceilDiv hFull hOut) :
    let sCount := ceilDiv hFull hOut
    let (y0, y1) := stripOutBand hFull hOut s
    let (inLo, inHi) := haloInBand hFull 1 y0 y1
    let stitchH := (if s > 0 then 1 else 0) + (y1 - y0) + (if s + 1 < sCount then 1 else 0)
    stitchH = inHi - inLo ∧
    (s > 0 → (stripOutBand hFull hOut (s - 1)).2 - (stripOutBand hFull hOut (s - 1)).1 ≥ 1) ∧
    (s + 1 < sCount → (stripOutBand hFull hOut (s + 1)).2 - (stripOutBand hFull hOut (s + 1)).1 ≥ 1) := by
  have hStepPos : hOut > 0 := by omega
  have hCur := stripOutBand_valid hFull hOut s hFullPos hStepPos hs
  refine ⟨?_, fun hp => by have := stripOutBand_valid hFull hOut (s - 1) hFullPos hStepPos (by omega); omega,
              fun hn => by have := stripOutBand_valid hFull hOut (s + 1) hFullPos hStepPos hn; omega⟩
  have hTopIff : (s > 0) ↔ (stripOutBand hFull hOut s).1 ≥ 1 := by
    simp only [stripOutBand]
    exact ⟨fun hgt => by have := Nat.mul_le_mul_right hOut hgt; omega,
           fun hge => by cases s <;> simp_all⟩
  have hBotIff : (s + 1 < ceilDiv hFull hOut) ↔ (stripOutBand hFull hOut s).2 < hFull := by
    constructor
    · intro hnext
      have := stripOutBand_contiguous hFull hOut s hStepPos hnext
      have := stripOutBand_valid hFull hOut (s + 1) hFullPos hStepPos hnext
      omega
    · intro hlt
      simp only [stripOutBand] at hlt
      rw [ceilDiv_eq_of_pos hFull hOut hStepPos]
      have h2 : (s + 2) * hOut ≤ hFull + hOut - 1 := by
        rw [show s + 2 = (s + 1) + 1 by omega, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
      have := (Nat.le_div_iff_mul_le hStepPos).mpr h2; omega
  simp only [stripOutBand] at hTopIff hBotIff hCur
  by_cases hp : s > 0 <;> by_cases hn : s + 1 < ceilDiv hFull hOut
  · have ht := hTopIff.mp hp; have hb := hBotIff.mp hn; simp only [hp, hn, ht, ↓reduceIte]; omega
  · have ht := hTopIff.mp hp; have hb : ¬ min hFull (s * hOut + hOut) < hFull := fun h => hn (hBotIff.mpr h)
    simp only [hp, hn, ht, ↓reduceIte]; omega
  · have ht : ¬ s * hOut ≥ 1 := fun h => hp (hTopIff.mpr h); have hb := hBotIff.mp hn
    simp only [hp, hn, ht, ↓reduceIte]; omega
  · have ht : ¬ s * hOut ≥ 1 := fun h => hp (hTopIff.mpr h)
    have hb : ¬ min hFull (s * hOut + hOut) < hFull := fun h => hn (hBotIff.mpr h)
    simp only [hp, hn, ht, ↓reduceIte]; omega

private theorem rollingHaloLayerLagsAux_spec (radii : Array Nat) :
    ∀ rem l accLag (acc : Array Nat),
      rem = radii.size - l → l ≤ radii.size → acc.size = l →
      (l > 0 → acc[l - 1]! = accLag) →
      (∀ j, j < acc.size → j > 0 →
        acc[j]! = acc[j - 1]! + (if radii[j]! > 0 then 1 else 0)) →
      let res := rollingHaloLayerLagsAux radii l accLag acc
      res.size = radii.size ∧
      ∀ j, j < res.size → j > 0 →
        res[j]! = res[j - 1]! + (if radii[j]! > 0 then 1 else 0) := by
  intro rem
  induction rem with
  | zero =>
    intro l accLag acc hrem hl hsz _ hRec
    have hlEq : l = radii.size := by omega
    subst hlEq
    unfold rollingHaloLayerLagsAux
    simp only [Nat.lt_irrefl, ↓reduceDIte]
    exact ⟨hsz, hRec⟩
  | succ _ ih =>
    intro l accLag acc hrem hl hsz hLast hRec
    have hlLt : l < radii.size := by omega
    unfold rollingHaloLayerLagsAux
    simp only [hlLt, ↓reduceDIte]
    let nextLag := if l > 0 && radii[l] > 0 then accLag + 1 else accLag
    apply ih (l + 1) nextLag (acc.push nextLag) (by omega) (by omega) (by simp [hsz])
    · intro _
      simp only [Nat.add_sub_cancel]
      rw [getElem!_pos _ l (by simp [hsz])]
      simpa [hsz] using (Array.getElem_push_eq (xs := acc) (x := nextLag))
    · intro j hj hjPos
      simp only [Array.size_push] at hj
      by_cases hjl : j < acc.size
      · have hjPrev : j - 1 < acc.size := by omega
        rw [getElem!_pos _ j (by simp; omega), getElem!_pos _ (j - 1) (by simp; omega),
            Array.getElem_push_lt hjl, Array.getElem_push_lt hjPrev]
        simpa [getElem!_pos acc j hjl, getElem!_pos acc (j - 1) hjPrev] using hRec j hjl hjPos
      · have hjEq : j = acc.size := by omega
        subst hjEq
        have hlPos : l > 0 := by omega
        have hPrev : acc.size - 1 < acc.size := by omega
        rw [getElem!_pos _ acc.size (by simp), getElem!_pos _ (acc.size - 1) (by simp; omega),
            Array.getElem_push_eq, Array.getElem_push_lt hPrev,
            show acc[acc.size - 1] = accLag by rw [← getElem!_pos acc (acc.size - 1) hPrev, hsz]; exact hLast hlPos,
            hsz, getElem!_pos radii l hlLt]
        by_cases hRad : radii[l] > 0 <;> simp [nextLag, hlPos, hRad]

/-- Exact size and recurrence of `Vane.Backend.Cascade.rollingHaloLayerLags` (called directly by
    `unrollRollingHaloCascade`). -/
theorem rollingHaloLayerLags_spec (radii : Array Nat) :
    (rollingHaloLayerLags radii).size = radii.size ∧
    ∀ l, l < radii.size → l > 0 →
      (rollingHaloLayerLags radii)[l]! =
        (rollingHaloLayerLags radii)[l - 1]! + (if radii[l]! > 0 then 1 else 0) := by
  unfold rollingHaloLayerLags
  have h := rollingHaloLayerLagsAux_spec radii radii.size 0 0 (Array.mkEmpty radii.size)
    (by omega) (Nat.zero_le _) (by simp) (fun _ => by omega) (fun _ h => by simp at h)
  exact ⟨h.1, fun l hl hlPos => h.2 l (h.1 ▸ hl) hlPos⟩

/-- Wavefront def-before-use soundness directly on `rollingHaloLayerLags` & `rollingHaloWave`
    (called by `unrollRollingHaloCascade`):
    for any layer `l > 0` (`l < radii.size`) executing strip `s` at `(wave = rollingHaloWave lags l s, layer = l)`:
    - when `radii[l] = 0`, strip `s` of layer `l - 1` ran at the same wave with strictly earlier layer `l - 1 < l`;
    - when `radii[l] > 0`, strips `s - 1` (if `s > 0`), `s`, and `s + 1` of layer `l - 1` ALL ran
      strictly earlier in lexicographic `(wave, layer)` order! -/
theorem rollingHalo_wavefront_def_before_use (radii : Array Nat) (l s : Nat)
    (hlPos : l > 0) (hlLt : l < radii.size) :
    let lags := rollingHaloLayerLags radii
    let curWave := rollingHaloWave lags l s
    (radii[l]! = 0 → rollingHaloWave lags (l - 1) s = curWave ∧ l - 1 < l) ∧
    (radii[l]! > 0 →
      (s > 0 → rollingHaloWave lags (l - 1) (s - 1) < curWave) ∧
      (rollingHaloWave lags (l - 1) s < curWave) ∧
      (rollingHaloWave lags (l - 1) (s + 1) = curWave ∧ l - 1 < l)) := by
  have hRec := (rollingHaloLayerLags_spec radii).2 l hlLt hlPos
  dsimp only [rollingHaloWave]
  exact ⟨fun h0 => by rw [hRec]; simp only [h0, Nat.lt_irrefl, ↓reduceIte, Nat.add_zero]; exact ⟨trivial, by omega⟩,
         fun hpos => by rw [hRec]; simp only [hpos, ↓reduceIte]; exact ⟨fun _ => by omega, by omega, by omega, by omega⟩⟩

/-- W/sequence strip 64B DMA alignment soundness: whenever `stripW % 32 = 0`, every W-strip
    destination byte offset `2 * (stripOutBand wFull stripW s).1` is 64-byte aligned. -/
theorem wStrip_byteOffset_aligned_64 (wFull stripW s : Nat) (hAlign : stripW % 32 = 0) :
    (2 * (stripOutBand wFull stripW s).1) % 64 = 0 := by
  simp only [stripOutBand]
  rw [Nat.mul_left_comm, Nat.mul_mod, show (2 * stripW) % 64 = 0 by omega, Nat.mul_zero, Nat.zero_mod]

end Vane.Proofs.BackendPass
