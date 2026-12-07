module

public import Vane.IR.Passes.ViewSimplify
import Vane.Proofs.CoreIR

public section

namespace Vane.Proofs

open Vane.IR

-- 23.6 Functional Equivalence of `ViewSimplify` Rules & Full `viewSimplify` Pass

theorem evalNodes_append {Op α : Type} (sem : OpSemantics Op α)
    (env : Env α) (l1 l2 : List (IRNode Op)) :
    evalNodes sem env (l1 ++ l2) =
    match evalNodes sem env l1 with
    | none => none
    | some env1 => evalNodes sem env1 l2 := by
  induction l1 generalizing env with
  | nil => rfl
  | cons nd rest ih =>
    simp only [List.cons_append, evalNodes]
    cases evalNode sem env nd with
    | none => rfl
    | some env' => exact ih env'

private theorem evalNode_some {Op α : Type} {sem : OpSemantics Op α} {env env' : Env α}
    {nd : IRNode Op} (h : evalNode sem env nd = some env') :
    ∃ inVals outVals,
      lookupAll env nd.inputs.toList = some inVals ∧
      sem.evalOp nd.op inVals (nd.outputs.toList.map Prod.snd) = some outVals ∧
      shapesMatch nd.outputs.toList outVals = true ∧
      env' = bindOutputs env nd.outputs.toList outVals := by
  unfold evalNode at h
  cases hlu : lookupAll env nd.inputs.toList <;> simp only [hlu] at h
  · cases h
  · rename_i inVals
    cases hop : sem.evalOp nd.op inVals (nd.outputs.toList.map Prod.snd) <;> simp only [hop] at h
    · cases h
    · rename_i outVals
      split at h
      · rename_i hsm
        exact ⟨inVals, outVals, rfl, hop, hsm, (Option.some.inj h).symm⟩
      · cases h

private theorem evalNode_unary_some {Op α : Type} {sem : OpSemantics Op α} {env env' : Env α}
    {nd : IRNode Op} {inId outId : ValueId} {outTy : TensorType}
    (hIn : nd.inputs.toList = [inId]) (hOut : nd.outputs.toList = [(outId, outTy)])
    (h : evalNode sem env nd = some env') :
    ∃ t res,
      env inId = some t ∧
      sem.evalOp nd.op [t] [outTy] = some [res] ∧
      shapesMatch [(outId, outTy)] [res] = true ∧
      env' = bindOutputs env [(outId, outTy)] [res] := by
  obtain ⟨inVals, outVals, hlu, hop, hsm, rfl⟩ := evalNode_some h
  rw [hIn] at hlu
  rw [hOut] at hop hsm ⊢
  cases hx : env inId <;> simp [lookupAll, hx] at hlu
  subst hlu
  match outVals, hsm, hop with
  | [res], hsm, hop => exact ⟨_, res, rfl, hop, hsm, rfl⟩
  | [], hsm, _ | _ :: _ :: _, hsm, _ => simp [shapesMatch] at hsm

theorem evalNodes_not_mem_preserved {Op α : Type} (sem : OpSemantics Op α)
    (nodes : List (IRNode Op)) (env final : Env α) (v : ValueId)
    (hnot : v ∉ nodes.flatMap IRNode.outputIds)
    (hev : evalNodes sem env nodes = some final) :
    final v = env v := by
  induction nodes generalizing env with
  | nil => cases hev; rfl
  | cons nd rest ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at hnot
    simp only [evalNodes] at hev
    cases hnd : evalNode sem env nd <;> simp only [hnd] at hev
    · cases hev
    · rename_i env'
      rw [ih env' hnot.2 hev]
      obtain ⟨_, _, _, _, _, rfl⟩ := evalNode_some hnd
      exact bindOutputs_not_mem env nd.outputs.toList _ v fun o ho heq =>
        hnot.1 (List.mem_map.mpr ⟨o, ho, heq⟩)

theorem findFirstNodeMatch_some {Op β : Type} {f : Nat → IRNode Op → Option β}
    {base : Nat} {xs : List (IRNode Op)} {y : β}
    (h : findFirstNodeMatch f base xs = some y) :
    ∃ k, ∃ (hk : k < xs.length), f (base + k) xs[k] = some y := by
  induction xs generalizing base with
  | nil => cases h
  | cons nd rest ih =>
    unfold findFirstNodeMatch at h
    cases hf : f base nd <;> simp only [hf] at h
    · obtain ⟨k, hk, hfk⟩ := ih h
      exact ⟨k + 1, by simp; omega, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hfk⟩
    · cases h; exact ⟨0, by simp, by simpa using hf⟩

theorem findSoleProducerBefore_some {Op : Type} {nodes : List (IRNode Op)}
    {limit : Nat} {targetId : ValueId} {pnd : IRNode Op}
    (h : findSoleProducerBefore nodes limit targetId = some pnd) :
    ∃ j, ∃ (_ : j < limit), ∃ (hjLen : j < nodes.length), ∃ ty : TensorType,
      nodes[j] = pnd ∧ pnd.outputs.toList = [(targetId, ty)] := by
  unfold findSoleProducerBefore at h
  obtain ⟨j, hjTake, hget⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some h)
  have hpred := List.find?_some h
  have hjLim : j < limit := by simp at hjTake; omega
  have hjLen : j < nodes.length := by simp at hjTake; omega
  match hout : pnd.outputs.toList with
  | [(vid, ty)] =>
    simp only [hout, beq_iff_eq] at hpred
    subst hpred
    exact ⟨j, hjLim, hjLen, ty, by simpa [List.getElem_take] using hget, rfl⟩
  | [] | _ :: _ :: _ => simp [hout] at hpred

-- Shared list, environment & SSA well-formedness helpers

private theorem list_split_at {α : Type} {l : List α} {j : Nat} (hj : j < l.length) :
    l = l.take j ++ [l[j]] ++ l.drop (j + 1) := by
  rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hj, List.take_append_drop]

private theorem array_toList_modify_split {α : Type} {a : Array α} {idx : Nat}
    (hidx : idx < a.size) (f : α → α) :
    (a.modify idx f).toList = a.toList.take idx ++ [f a[idx]] ++ a.toList.drop (idx + 1) := by
  have hlen : idx < (a.modify idx f).toList.length := by simp [hidx]
  rw [list_split_at hlen]
  congr 1
  · congr 1
    · apply List.ext_getElem (by simp)
      intro k _ hk2
      have hne : idx ≠ k := by simp at hk2; omega
      simp [List.getElem_take, hne]
    · simp
  · apply List.ext_getElem (by simp)
    intro k _ _
    have hne : idx ≠ idx + 1 + k := by omega
    simp [List.getElem_drop, hne]

private theorem semRefines_of_same_inputs {Op α : Type} {sem : OpSemantics Op α}
    {g g' : SSAGraph Op} (hInEq : g'.inputs = g.inputs)
    (h : ∀ env final1, inputShapesMatch env g.inputs.toList = true →
      evalNodes sem env g.nodes.toList = some final1 →
      ∃ final2, evalNodes sem env g'.nodes.toList = some final2 ∧
        lookupAll final2 g'.outputs.toList = lookupAll final1 g.outputs.toList) :
    SemRefines sem g g' := by
  intro env outs hout
  unfold evalGraphOutputs evalGraph at hout ⊢
  rw [hInEq]
  cases hInMatch : inputShapesMatch env g.inputs.toList with
  | false => simp [hInMatch] at hout
  | true =>
    simp only [hInMatch, ↓reduceIte] at hout ⊢
    cases hev : evalNodes sem env g.nodes.toList with
    | none => simp [hev] at hout
    | some final1 =>
      obtain ⟨final2, hev2, hlu⟩ := h env final1 hInMatch hev
      simp only [hev] at hout
      simp only [hev2, hlu, hout]

private theorem evalNodes_split_at {Op α : Type} {sem : OpSemantics Op α} {env final : Env α}
    {l : List (IRNode Op)} {j : Nat} (hj : j < l.length)
    (h : evalNodes sem env l = some final) :
    ∃ envJ envAfter,
      evalNodes sem env (l.take j) = some envJ ∧
      evalNode sem envJ l[j] = some envAfter ∧
      evalNodes sem envAfter (l.drop (j + 1)) = some final := by
  rw [list_split_at hj, evalNodes_append, evalNodes_append] at h
  cases h1 : evalNodes sem env (l.take j) <;> simp only [h1] at h
  · cases h
  · rename_i envJ
    cases h2 : evalNode sem envJ l[j] <;> simp only [evalNodes, h2] at h
    · cases h
    · exact ⟨envJ, _, rfl, h2, h⟩

private theorem lookupAll_map {α : Type} {env1 env2 : Env α} {f : ValueId → ValueId}
    (hrel : ∀ v, env2 (f v) = env1 v) (ids : List ValueId) :
    lookupAll env2 (ids.map f) = lookupAll env1 ids := by
  induction ids with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, lookupAll, hrel, ih]

private theorem allDefinedIds_eq_before_size {Op : Type} (g : SSAGraph Op) :
    g.allDefinedIds = g.allDefinedIdsBefore g.nodes.size := by
  unfold SSAGraph.allDefinedIds SSAGraph.allDefinedIdsBefore
  rw [List.take_of_length_le (by simp)]

private theorem allDefinedIdsBefore_mono {Op : Type} {g : SSAGraph Op} {k m : Nat}
    (hkm : k ≤ m) {v : ValueId} (hv : v ∈ g.allDefinedIdsBefore k) :
    v ∈ g.allDefinedIdsBefore m := by
  unfold SSAGraph.allDefinedIdsBefore at hv ⊢
  rcases List.mem_append.mp hv with h1 | h2
  · exact List.mem_append_left _ h1
  · refine List.mem_append_right _ ?_
    have hsub : (g.nodes.toList.take k).Sublist (g.nodes.toList.take m) := by
      rw [← Nat.min_eq_left hkm, ← List.take_take]
      exact List.take_sublist _ _
    exact (sublist_flatMap IRNode.outputIds hsub).subset h2

private theorem mem_drop_outputIds {Op : Type} {g : SSAGraph Op} {k j : Nat}
    (hkj : k ≤ j) (hj : j < g.nodes.size) {v : ValueId} (hv : v ∈ g.nodes[j].outputIds) :
    v ∈ (g.nodes.toList.drop k).flatMap IRNode.outputIds :=
  List.mem_flatMap.mpr ⟨g.nodes[j], by
    have : (g.nodes.toList.drop k)[j - k]'(by simp; omega) = g.nodes[j] := by
      simp [List.getElem_drop, Nat.add_sub_cancel' hkj]
    rw [← this]
    exact List.getElem_mem _, hv⟩

private theorem mem_allDefinedIdsBefore_of_output {Op : Type} {g : SSAGraph Op} {j m : Nat}
    (hjm : j < m) (hj : j < g.nodes.size) {v : ValueId} (hv : v ∈ g.nodes[j].outputIds) :
    v ∈ g.allDefinedIdsBefore m :=
  List.mem_append_right _ <| List.mem_flatMap.mpr ⟨g.nodes[j], by
    have : (g.nodes.toList.take m)[j]'(by simp; omega) = g.nodes[j] := by simp [List.getElem_take]
    rw [← this]
    exact List.getElem_mem _, hv⟩

private theorem wellFormed_not_in_drop {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {k : Nat} {v : ValueId} (hv : v ∈ g.allDefinedIdsBefore k) :
    v ∉ (g.nodes.toList.drop k).flatMap IRNode.outputIds :=
  nodup_append_disjoint (allDefinedIds_split g k ▸ hwf.uniqueIds) v hv

private theorem wellFormed_before_ne_output {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {k j : Nat} (hkj : k ≤ j) (hj : j < g.nodes.size) {v w : ValueId}
    (hv : v ∈ g.allDefinedIdsBefore k) (hw : w ∈ g.nodes[j].outputIds) : v ≠ w :=
  fun heq => wellFormed_not_in_drop hwf (allDefinedIdsBefore_mono hkj hv)
    (heq ▸ mem_drop_outputIds (Nat.le_refl j) hj hw)

private theorem wellFormed_output_node_unique {Op : Type} {g : SSAGraph Op} (hwf : WellFormed g)
    {j j' : Nat} (hj : j < g.nodes.size) (hj' : j' < g.nodes.size) {v : ValueId}
    (hv : v ∈ g.nodes[j].outputIds) (hv' : v ∈ g.nodes[j'].outputIds) : j = j' := by
  rcases Nat.lt_trichotomy j j' with hlt | heq | hgt
  · exact absurd (mem_drop_outputIds (Nat.le_refl j') hj' hv')
      (wellFormed_not_in_drop hwf (mem_allDefinedIdsBefore_of_output hlt hj hv))
  · exact heq
  · exact absurd (mem_drop_outputIds (Nat.le_refl j) hj hv)
      (wellFormed_not_in_drop hwf (mem_allDefinedIdsBefore_of_output hgt hj' hv'))

private theorem inputShapesMatch_get {α : Type} {env : Env α}
    {inps : List (ValueId × String × TensorType)}
    (hm : inputShapesMatch env inps = true) :
    ∀ e ∈ inps, ∃ t, env e.1 = some t ∧ t.shape = e.2.2.shape.toList := by
  induction inps with
  | nil => intro e he; cases he
  | cons hd tl ih =>
    unfold inputShapesMatch at hm
    cases henv : env hd.1 <;> simp only [henv, Bool.and_eq_true, beq_iff_eq] at hm
    · cases hm
    · rename_i t
      intro e he
      rcases List.mem_cons.mp he with rfl | htl
      · exact ⟨t, henv, hm.1⟩
      · exact ih hm.2 e htl

private theorem shapesMatch_bind_spec {α : Type} (env : Env α)
    (os : List (ValueId × TensorType)) (ts : List (TensorVal α))
    (hsm : shapesMatch os ts = true) (hnd : (os.map Prod.fst).Nodup) :
    ∀ o ∈ os, ∃ t, bindOutputs env os ts o.1 = some t ∧ t.shape = o.2.shape.toList := by
  induction os generalizing env ts with
  | nil => intro o ho; cases ho
  | cons hd tl ih =>
    cases ts with
    | nil => simp [shapesMatch] at hsm
    | cons t rest =>
      simp only [shapesMatch, Bool.and_eq_true, beq_iff_eq] at hsm
      simp only [List.map_cons, List.nodup_cons] at hnd
      intro o ho
      rcases List.mem_cons.mp ho with rfl | htl
      · refine ⟨t, ?_, hsm.1⟩
        simp only [bindOutputs]
        rw [bindOutputs_not_mem (Env.set env o.1 t) tl rest o.1
          (fun x hx heq => hnd.1 (List.mem_map.mpr ⟨x, hx, heq⟩))]
        simp [Env.set]
      · exact ih (Env.set env hd.1 t) rest hsm.2 hnd.2 o htl

private theorem valueType_unique_inputs {Op : Type} {g : SSAGraph Op}
    {v : ValueId} {ty : TensorType}
    (h : g.valueType? v = some ty) :
    (∃ e ∈ g.inputs.toList, e.1 = v ∧ e.2.2 = ty) ∨
    (∃ nd ∈ g.nodes.toList, ∃ o ∈ nd.outputs.toList, o.1 = v ∧ o.2 = ty) := by
  unfold SSAGraph.valueType? at h
  cases hfind : g.inputs.find? (fun e => e.1 == v) with
  | some e =>
    simp only [hfind, Option.some.injEq] at h
    exact Or.inl ⟨e, Array.mem_def.mp (Array.mem_of_find?_eq_some hfind),
      beq_iff_eq.mp (Array.find?_some (p := fun e : ValueId × String × TensorType => e.1 == v) hfind), h⟩
  | none =>
    simp only [hfind] at h
    rw [← Array.findSome?_toList] at h
    obtain ⟨nd, hnd, hmap⟩ := List.exists_of_findSome?_eq_some h
    obtain ⟨o, hofind, rfl⟩ := Option.map_eq_some_iff.mp hmap
    exact Or.inr ⟨nd, hnd, o, Array.mem_def.mp (Array.mem_of_find?_eq_some hofind),
      beq_iff_eq.mp (Array.find?_some (p := fun x : ValueId × TensorType => x.1 == v) hofind), rfl⟩

private theorem evalNodes_value_shape {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {env envK : Env α} {k : Nat} (hk : k ≤ g.nodes.size)
    (hInMatch : inputShapesMatch env g.inputs.toList = true)
    (hev : evalNodes sem env (g.nodes.toList.take k) = some envK)
    {v : ValueId} {ty : TensorType} {t : TensorVal α}
    (hvDef : v ∈ g.allDefinedIdsBefore k)
    (hvTy : g.valueType? v = some ty)
    (hvVal : envK v = some t) :
    t.shape = ty.shape.toList ∧ ∀ d ∈ t.shape, d > 0 := by
  have hnodupBefore : (g.allDefinedIdsBefore k).Nodup :=
    (List.nodup_append.mp (allDefinedIds_split g k ▸ hwf.uniqueIds)).1
  unfold SSAGraph.allDefinedIdsBefore at hvDef hnodupBefore
  rcases List.mem_append.mp hvDef with hvIn | hvNode
  · obtain ⟨e, heMem, rfl⟩ := List.mem_map.mp hvIn
    have hnotNodes : e.1 ∉ (g.nodes.toList.take k).flatMap IRNode.outputIds :=
      nodup_append_disjoint hnodupBefore e.1 hvIn
    rw [evalNodes_not_mem_preserved sem _ env envK e.1 hnotNodes hev] at hvVal
    obtain ⟨t0, ht0, ht0Sh⟩ := inputShapesMatch_get hInMatch e heMem
    rw [ht0, Option.some.injEq] at hvVal
    subst hvVal
    obtain ⟨i1, hi1, hi1Eq⟩ := List.mem_iff_getElem.mp heMem
    have h1 : i1 < g.inputs.size := by simpa using hi1
    have htyEq : ty = e.2.2 := by
      rcases valueType_unique_inputs hvTy with ⟨e', he'Mem, he'Id, rfl⟩ | ⟨nd, hndMem, o, hoMem, hoId, _⟩
      · obtain ⟨i2, hi2, hi2Eq⟩ := List.mem_iff_getElem.mp he'Mem
        have h2 : i2 < g.inputs.size := by simpa using hi2
        have hEqIdx : i1 = i2 := by
          have he1 : g.inputs[i1].1 = e.1 := by simpa using congrArg Prod.fst hi1Eq
          have he2 : g.inputs[i2].1 = e'.1 := by simpa using congrArg Prod.fst hi2Eq
          exact ((hwf.inputsDense i1 h1).symm.trans he1).trans
            (((hwf.inputsDense i2 h2).symm.trans he2).trans he'Id).symm
        subst hEqIdx
        exact congrArg (fun x => x.2.2) (hi2Eq.symm.trans hi1Eq)
      · exact absurd (List.mem_flatMap.mpr ⟨nd, hndMem, List.mem_map.mpr ⟨o, hoMem, hoId⟩⟩)
          (nodup_append_disjoint hwf.uniqueIds e.1 hvIn)
    subst htyEq
    refine ⟨ht0Sh, ?_⟩
    rw [ht0Sh]
    have heqI : g.inputs[i1] = e := by simpa using hi1Eq
    exact heqI ▸ hwf.inputsPositive i1 h1
  · obtain ⟨nd, hndMem, hvOut⟩ := List.mem_flatMap.mp hvNode
    obtain ⟨j, hjTake, hjEq⟩ := List.mem_iff_getElem.mp hndMem
    have hjK : j < k := by simp at hjTake; omega
    have hjSz : j < g.nodes.size := by omega
    have hjNode : g.nodes[j] = nd := by simpa [List.getElem_take] using hjEq
    obtain ⟨o, hoMem, hoId⟩ := List.mem_map.mp hvOut
    obtain ⟨envJ, envAfterJ, _, hevNd, hevPost⟩ := evalNodes_split_at hjTake hev
    rw [hjEq] at hevNd
    have hndFlat : ((g.nodes.toList.take k).flatMap IRNode.outputIds).Nodup :=
      (List.nodup_append.mp hnodupBefore).2.1
    rw [list_split_at hjTake, hjEq, List.flatMap_append, List.flatMap_append] at hndFlat
    have hnotPost : v ∉ ((g.nodes.toList.take k).drop (j + 1)).flatMap IRNode.outputIds :=
      nodup_append_disjoint hndFlat v (List.mem_append_right _ (by simpa using hvOut))
    have hndOut : (nd.outputs.toList.map Prod.fst).Nodup := by
      simpa [IRNode.outputIds] using (List.nodup_append.mp (List.nodup_append.mp hndFlat).1).2.1
    rw [evalNodes_not_mem_preserved sem _ envAfterJ envK v hnotPost hevPost] at hvVal
    obtain ⟨_, outVals, _, _, hsm, rfl⟩ := evalNode_some hevNd
    obtain ⟨t0, ht0, ht0Sh⟩ := shapesMatch_bind_spec envJ nd.outputs.toList outVals hsm hndOut o hoMem
    rw [hoId] at ht0
    rw [ht0, Option.some.injEq] at hvVal
    subst hvVal
    have htyEq : ty = o.2 := by
      rcases valueType_unique_inputs hvTy with ⟨e', he'Mem, he'Id, _⟩ | ⟨nd', hnd'Mem, o', ho'Mem, ho'Id, rfl⟩
      · exact absurd hvNode (nodup_append_disjoint hnodupBefore v (List.mem_map.mpr ⟨e', he'Mem, he'Id⟩))
      · obtain ⟨j', hj', hj'Eq⟩ := List.mem_iff_getElem.mp hnd'Mem
        have hj'Sz : j' < g.nodes.size := by simpa using hj'
        have hj'Node : g.nodes[j'] = nd' := by simpa using hj'Eq
        have hjEqJ' : j = j' := wellFormed_output_node_unique hwf hjSz hj'Sz
          (hjNode.symm ▸ hvOut) (hj'Node.symm ▸ List.mem_map.mpr ⟨o', ho'Mem, ho'Id⟩)
        subst hjEqJ'
        have hndEq : nd' = nd := hj'Node.symm.trans hjNode
        subst hndEq
        obtain ⟨m1, hm1, hm1Eq⟩ := List.mem_iff_getElem.mp hoMem
        obtain ⟨m2, hm2, hm2Eq⟩ := List.mem_iff_getElem.mp ho'Mem
        have hmEq : m1 = m2 := list_nodup_getElem_inj hndOut (by simpa using hm1) (by simpa using hm2)
          (by simp only [List.getElem_map]; rw [hm1Eq, hm2Eq, hoId, ho'Id])
        subst hmEq
        exact congrArg Prod.snd (hm2Eq.symm.trans hm1Eq)
    subst htyEq
    refine ⟨ht0Sh, ?_⟩
    rw [ht0Sh]
    exact hwf.nodeOutputsPositive j hjSz o (hjNode.symm ▸ hoMem)

-- General well-formedness & semantic preservation for `eliminateUnaryIdentityNode`

private theorem eliminateUnaryIdentityNode_preservesWF {Op : Type}
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    {inId outId : ValueId} {outTy : TensorType}
    (hIn : g.nodes[idx].inputs.toList = [inId])
    (hOut : g.nodes[idx].outputs.toList = [(outId, outTy)]) :
    WellFormed (eliminateUnaryIdentityNode g idx inId outId) := by
  let g' := eliminateUnaryIdentityNode g idx inId outId
  let subst : ValueId → ValueId := fun v => if v == outId then inId else v
  have hinDef : inId ∈ g.allDefinedIdsBefore idx :=
    hwf.defBeforeUse idx hidx inId (by rw [hIn]; exact List.mem_cons_self ..)
  have houtDefIdx : g.nodes[idx].outputIds = [outId] := by unfold IRNode.outputIds; rw [hOut]; rfl
  have hsubErase : (g.nodes.toList.eraseIdx idx).Sublist g.nodes.toList :=
    List.eraseIdx_sublist g.nodes.toList idx
  have houtIdsMap : ∀ (f : ValueId → ValueId) (l : List (IRNode Op)),
      (l.map fun nd => { nd with inputs := nd.inputs.map f }).flatMap IRNode.outputIds =
      l.flatMap IRNode.outputIds := fun _ _ => List.flatMap_map ..
  have htakeErase : ∀ k : Nat, k ≤ idx →
      (g.nodes.toList.eraseIdx idx).take k = g.nodes.toList.take k := fun k hk => by
    rw [List.eraseIdx_eq_take_drop_succ, List.take_append_of_le_length (by simp; omega),
        List.take_take, Nat.min_eq_left hk]
  have htakeEraseGe : ∀ k : Nat, idx ≤ k →
      ((g.nodes.toList.eraseIdx idx).take k).flatMap IRNode.outputIds =
      (g.nodes.toList.take idx).flatMap IRNode.outputIds ++
      ((g.nodes.toList.drop (idx + 1)).take (k - idx)).flatMap IRNode.outputIds := fun k hk => by
    rw [List.eraseIdx_eq_take_drop_succ, List.take_append, List.length_take,
        Nat.min_eq_left (by simp; omega), List.take_take, Nat.min_eq_right hk, List.flatMap_append]
  have hbeforeG' : ∀ k, g'.allDefinedIdsBefore k =
      g.inputIds ++ ((g.nodes.toList.eraseIdx idx).take k).flatMap IRNode.outputIds := fun k => by
    unfold SSAGraph.allDefinedIdsBefore SSAGraph.inputIds
    dsimp only [g', eliminateUnaryIdentityNode]
    rw [List.toList_toArray, ← List.map_take, houtIdsMap]
  have hinDefGe : ∀ k, idx ≤ k → inId ∈ g'.allDefinedIdsBefore k := fun k hk => by
    rw [hbeforeG', htakeEraseGe k hk]
    rcases List.mem_append.mp hinDef with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (List.mem_append_left _ h2)
  have hAllIdsBeforeGe : ∀ k : Nat, idx ≤ k → ∀ v,
      v ∈ g.allDefinedIdsBefore (k + 1) → v ≠ outId → v ∈ g'.allDefinedIdsBefore k := by
    intro k hk v hv hne
    rw [hbeforeG', htakeEraseGe k hk]
    have hsplitK : g.nodes.toList.take (k + 1) =
        g.nodes.toList.take idx ++ [g.nodes[idx]] ++ (g.nodes.toList.drop (idx + 1)).take (k - idx) := by
      have hlt : idx < (g.nodes.toList.take (k + 1)).length := by simp; omega
      simpa [List.take_take, Nat.min_eq_left (by omega : idx ≤ k + 1), List.getElem_take,
             List.drop_take, show k + 1 - (idx + 1) = k - idx by omega] using list_split_at hlt
    unfold SSAGraph.allDefinedIdsBefore at hv
    rw [hsplitK, List.flatMap_append, List.flatMap_append] at hv
    simp only [List.mem_append, List.flatMap_singleton, houtDefIdx, List.mem_singleton] at hv ⊢
    rcases hv with hvIn | ((hvPre | hvMid) | hvPost)
    · exact Or.inl hvIn
    · exact Or.inr (Or.inl hvPre)
    · exact absurd hvMid hne
    · exact Or.inr (Or.inr hvPost)
  have hlenE : (g.nodes.toList.eraseIdx idx).length = g.nodes.size - 1 := by
    rw [List.length_eraseIdx_of_lt (by simpa using hidx)]; simp
  have hndAt : ∀ k (hk : k < g'.nodes.size),
      g'.nodes[k] = { (g.nodes.toList.eraseIdx idx)[k]'(by simpa [g', eliminateUnaryIdentityNode] using hk) with
        inputs := ((g.nodes.toList.eraseIdx idx)[k]'(by simpa [g', eliminateUnaryIdentityNode] using hk)).inputs.map subst } := by
    intro k hk; simp [g', eliminateUnaryIdentityNode, subst]
  refine ⟨hwf.inputsDense, hwf.inputsPositive, ?_, ?_, ?_, ?_⟩
  · -- uniqueIds
    unfold SSAGraph.allDefinedIds SSAGraph.inputIds
    dsimp only [g', eliminateUnaryIdentityNode]
    rw [List.toList_toArray, houtIdsMap]
    exact List.Nodup.sublist
      (List.Sublist.append (List.Sublist.refl _) (sublist_flatMap IRNode.outputIds hsubErase))
      hwf.uniqueIds
  · -- defBeforeUse
    intro k hk v hv
    rw [hndAt k hk] at hv
    simp only [Array.toList_map, List.mem_map] at hv
    obtain ⟨w, hwIn, rfl⟩ := hv
    by_cases hlt : k < idx
    · rw [List.getElem_eraseIdx_of_lt _ hlt] at hwIn
      have hwBefore : w ∈ g.allDefinedIdsBefore k := hwf.defBeforeUse k (by omega) w hwIn
      have hwNe : w ≠ outId := wellFormed_before_ne_output hwf (by omega) hidx hwBefore
        (by rw [houtDefIdx]; exact List.mem_cons_self ..)
      simp only [subst, beq_iff_eq, hwNe, ↓reduceIte]
      change w ∈ g'.allDefinedIdsBefore k
      rw [hbeforeG', htakeErase k (by omega)]
      exact hwBefore
    · have hge : idx ≤ k := by omega
      have hk1 : k + 1 < g.nodes.size := by
        have : k < (g.nodes.toList.eraseIdx idx).length := by simpa [g', eliminateUnaryIdentityNode] using hk
        omega
      rw [List.getElem_eraseIdx_of_ge _ hge] at hwIn
      have hwBefore : w ∈ g.allDefinedIdsBefore (k + 1) := hwf.defBeforeUse (k + 1) hk1 w hwIn
      by_cases hwEq : w = outId
      · simp only [subst, hwEq, beq_self_eq_true, ↓reduceIte]
        exact hinDefGe k hge
      · simp only [subst, beq_iff_eq, hwEq, ↓reduceIte]
        exact hAllIdsBeforeGe k hge w hwBefore hwEq
  · -- nodeOutputsPositive
    intro k hk o ho d hd
    have hkLen : k < (g.nodes.toList.eraseIdx idx).length := by
      simpa [g', eliminateUnaryIdentityNode] using hk
    rw [hndAt k hk] at ho
    obtain ⟨j, hj, hjEq⟩ := List.mem_iff_getElem.mp (hsubErase.subset (List.getElem_mem hkLen))
    have hj' : j < g.nodes.size := by simpa using hj
    have ho' : o ∈ g.nodes[j].outputs.toList := by
      have : g.nodes[j] = (g.nodes.toList.eraseIdx idx)[k] := by simpa using hjEq
      rw [this]; exact ho
    exact hwf.nodeOutputsPositive j hj' o ho' d hd
  · -- outputsValid
    intro v hv
    dsimp only [g', eliminateUnaryIdentityNode] at hv
    simp only [Array.toList_map, List.mem_map] at hv
    obtain ⟨w, hwOut, rfl⟩ := hv
    have hszG' : g'.nodes.size = g.nodes.size - 1 := by
      dsimp only [g', eliminateUnaryIdentityNode]; simp [hlenE]
    change (if (w == outId) = true then inId else w) ∈ g'.allDefinedIds
    rw [allDefinedIds_eq_before_size g']
    by_cases hwEq : w = outId
    · simp only [hwEq, beq_self_eq_true, ↓reduceIte, hszG']
      exact hinDefGe (g.nodes.size - 1) (by omega)
    · simp only [beq_iff_eq, hwEq, ↓reduceIte]
      have hwB : w ∈ g.allDefinedIdsBefore (g'.nodes.size + 1) := by
        rw [show g'.nodes.size + 1 = g.nodes.size by omega, ← allDefinedIds_eq_before_size]
        exact hwf.outputsValid w hwOut
      exact hAllIdsBeforeGe g'.nodes.size (by omega) w hwB hwEq

private theorem evalNodes_subst_equiv {Op α : Type} (sem : OpSemantics Op α)
    (nodes : List (IRNode Op)) (inId outId : ValueId)
    (env1 env2 final1 : Env α)
    (hnotIn : inId ∉ nodes.flatMap IRNode.outputIds)
    (hnotOut : outId ∉ nodes.flatMap IRNode.outputIds)
    (hrel : ∀ v, env2 (if v == outId then inId else v) = env1 v)
    (hev : evalNodes sem env1 nodes = some final1) :
    ∃ final2,
      evalNodes sem env2 (nodes.map fun nd =>
        { nd with inputs := nd.inputs.map (fun v => if v == outId then inId else v) }) = some final2 ∧
      ∀ v, final2 (if v == outId then inId else v) = final1 v := by
  induction nodes generalizing env1 env2 with
  | nil => cases hev; exact ⟨env2, rfl, hrel⟩
  | cons nd rest ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at hnotIn hnotOut
    simp only [evalNodes, List.map_cons] at hev ⊢
    cases hnd : evalNode sem env1 nd <;> simp only [hnd] at hev
    · cases hev
    · obtain ⟨inVals, outVals, hlu, hop, hsm, rfl⟩ := evalNode_some hnd
      have hnd2 : evalNode sem env2
          { nd with inputs := nd.inputs.map (fun v => if v == outId then inId else v) } =
          some (bindOutputs env2 nd.outputs.toList outVals) := by
        unfold evalNode
        dsimp only
        rw [Array.toList_map, lookupAll_map hrel, hlu]
        simp [hop, hsm]
      rw [hnd2]
      dsimp only
      refine ih _ _ hnotIn.2 hnotOut.2 (fun v => ?_) hev
      by_cases hvOut : v = outId
      · simp only [hvOut, beq_self_eq_true, ↓reduceIte]
        rw [bindOutputs_not_mem env2 nd.outputs.toList outVals inId
              (fun o ho heq => hnotIn.1 (List.mem_map.mpr ⟨o, ho, heq⟩)),
            bindOutputs_not_mem env1 nd.outputs.toList outVals outId
              (fun o ho heq => hnotOut.1 (List.mem_map.mpr ⟨o, ho, heq⟩))]
        simpa using hrel outId
      · simp only [beq_iff_eq, hvOut, ↓reduceIte]
        exact bindOutputs_agree env1 env2 nd.outputs.toList outVals v (by simpa [hvOut] using hrel v)

private theorem eliminateUnaryIdentityNode_preservesSem {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    {inId outId : ValueId} {outTy : TensorType}
    (hIn : g.nodes[idx].inputs.toList = [inId])
    (hOut : g.nodes[idx].outputs.toList = [(outId, outTy)])
    (hid : ∀ (envIdx : Env α) (t res : TensorVal α),
      (∀ (ty : TensorType), g.valueType? inId = some ty → t.shape = ty.shape.toList ∧ ∀ d ∈ t.shape, d > 0) →
      envIdx inId = some t →
      sem.evalOp g.nodes[idx].op [t] [outTy] = some [res] →
      res = t) :
    SemRefines sem g (eliminateUnaryIdentityNode g idx inId outId) := by
  refine semRefines_of_same_inputs rfl fun env final1 hInMatch hev => ?_
  obtain ⟨envIdx, envAfter, hevPre, hevNd, hevPost⟩ := evalNodes_split_at (by simpa using hidx) hev
  obtain ⟨t, res, hlu, hop, _, rfl⟩ := evalNode_unary_some hIn hOut hevNd
  have hinDef : inId ∈ g.allDefinedIdsBefore idx :=
    hwf.defBeforeUse idx hidx inId (by rw [hIn]; exact List.mem_cons_self ..)
  have houtDef : outId ∈ g.nodes[idx].outputIds := by
    unfold IRNode.outputIds; rw [hOut]; exact List.mem_cons_self ..
  have hresEq : res = t := hid envIdx t res
    (fun ty hty => evalNodes_value_shape sem hwf (by omega) hInMatch hevPre hinDef hty hlu)
    hlu hop
  subst hresEq
  have hrel : ∀ v, envIdx (if v == outId then inId else v) =
      bindOutputs envIdx [(outId, outTy)] [res] v := fun v => by
    simp only [bindOutputs, Env.set]
    split
    · exact hlu
    · rfl
  have hpreEq : (g.nodes.toList.take idx).map (fun nd =>
      { nd with inputs := nd.inputs.map (fun v => if v == outId then inId else v) }) =
      g.nodes.toList.take idx := by
    apply List.ext_getElem (by simp)
    intro k _ hk2
    have hkIdx : k < idx := by simp at hk2; omega
    have hkSz : k < g.nodes.size := by omega
    simp only [List.getElem_map, List.getElem_take]
    have hgetN : g.nodes.toList[k]'(by simpa using hkSz) = g.nodes[k] := rfl
    rw [hgetN]
    cases hndK : g.nodes[k] with
    | mk nm op inps outs =>
      simp only [IRNode.mk.injEq, true_and, and_true]
      apply Array.ext (by simp)
      intro m _ hm2
      simp only [Array.getElem_map]
      have hbef := hwf.defBeforeUse k hkSz inps[m] (by rw [hndK]; exact Array.getElem_mem_toList hm2)
      have hneOut := wellFormed_before_ne_output hwf (Nat.le_of_lt hkIdx) hidx hbef houtDef
      simp [hneOut]
  have hnotInPost : inId ∉ (g.nodes.toList.drop (idx + 1)).flatMap IRNode.outputIds :=
    wellFormed_not_in_drop hwf (allDefinedIdsBefore_mono (by omega) hinDef)
  have hnotOutPost : outId ∉ (g.nodes.toList.drop (idx + 1)).flatMap IRNode.outputIds :=
    wellFormed_not_in_drop hwf (mem_allDefinedIdsBefore_of_output (by omega) hidx houtDef)
  obtain ⟨final2, hevPost2, hfinalRel⟩ :=
    evalNodes_subst_equiv sem (g.nodes.toList.drop (idx + 1)) inId outId
      (bindOutputs envIdx [(outId, outTy)] [res]) envIdx final1 hnotInPost hnotOutPost hrel hevPost
  refine ⟨final2, ?_, ?_⟩
  · dsimp only [eliminateUnaryIdentityNode]
    rw [List.toList_toArray, List.eraseIdx_eq_take_drop_succ,
        List.map_append, hpreEq, evalNodes_append, hevPre]
    exact hevPost2
  · dsimp only [eliminateUnaryIdentityNode]
    rw [Array.toList_map, lookupAll_map hfinalRel]

-- General well-formedness & semantic preservation for `rewriteUnaryNodeInPlace`

private theorem rewriteUnaryNodeInPlace_preservesWF {Op : Type}
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (_hidx : idx < g.nodes.size)
    (newOp : Op) (newInId : ValueId)
    (hnewDef : newInId ∈ g.allDefinedIdsBefore idx) :
    WellFormed (rewriteUnaryNodeInPlace g idx newOp newInId) := by
  let g' := rewriteUnaryNodeInPlace g idx newOp newInId
  have hsz : g'.nodes.size = g.nodes.size := by simp [g', rewriteUnaryNodeInPlace]
  have houtSame : ∀ k (hk : k < g.nodes.size), (g'.nodes[k]'(by omega)).outputs = g.nodes[k].outputs := by
    intro k hk
    change ((g.nodes.modify idx fun nd => { nd with op := newOp, inputs := #[newInId] })[k]'(by simp [hk])).outputs = _
    rw [Array.getElem_modify]
    split <;> rfl
  have houtIdsEq : g'.nodes.toList.map IRNode.outputIds = g.nodes.toList.map IRNode.outputIds := by
    apply List.ext_getElem (by simp [hsz])
    intro i _ h2
    have hiSz : i < g.nodes.size := by simpa using h2
    simp only [List.getElem_map, Array.getElem_toList, IRNode.outputIds, houtSame i hiSz]
  have hflatMapOfMap : ∀ (l1 l2 : List (IRNode Op)),
      l1.map IRNode.outputIds = l2.map IRNode.outputIds →
      l1.flatMap IRNode.outputIds = l2.flatMap IRNode.outputIds := by
    intro l1 l2 h
    induction l1 generalizing l2 with
    | nil => cases l2 <;> simp_all
    | cons a1 r1 ih =>
      cases l2 with
      | nil => simp at h
      | cons a2 r2 =>
        simp only [List.map_cons, List.cons.injEq] at h
        simp [h.1, ih r2 h.2]
  have hallBeforeEq : ∀ k, g'.allDefinedIdsBefore k = g.allDefinedIdsBefore k := fun k => by
    unfold SSAGraph.allDefinedIdsBefore SSAGraph.inputIds
    congr 1
    apply hflatMapOfMap
    rw [List.map_take, List.map_take, houtIdsEq]
  have hallEq : g'.allDefinedIds = g.allDefinedIds := by
    rw [allDefinedIds_eq_before_size, allDefinedIds_eq_before_size, hsz, hallBeforeEq]
  refine ⟨hwf.inputsDense, hwf.inputsPositive, hallEq ▸ hwf.uniqueIds, ?_, ?_, ?_⟩
  · intro k hk v hv
    have hkSz : k < g.nodes.size := by simpa [rewriteUnaryNodeInPlace] using hk
    change v ∈ g'.allDefinedIdsBefore k
    rw [hallBeforeEq]
    have hget : (rewriteUnaryNodeInPlace g idx newOp newInId).nodes[k]'hk =
        if idx = k then { g.nodes[k]'hkSz with op := newOp, inputs := #[newInId] } else g.nodes[k]'hkSz := by
      change (g.nodes.modify idx fun nd => { nd with op := newOp, inputs := #[newInId] })[k]'(by simp [hkSz]) = _
      rw [Array.getElem_modify]
    rw [hget] at hv
    by_cases hke : idx = k
    · subst hke
      simp only [↓reduceIte] at hv
      have hvEq : v = newInId := by simpa using hv
      exact hvEq ▸ hnewDef
    · simp only [hke, ↓reduceIte] at hv
      exact hwf.defBeforeUse k hkSz v hv
  · intro k hk o ho d hd
    have hkSz : k < g.nodes.size := by simpa [rewriteUnaryNodeInPlace] using hk
    exact hwf.nodeOutputsPositive k hkSz o (houtSame k hkSz ▸ ho) d hd
  · intro v hv
    change v ∈ g'.allDefinedIds
    rw [hallEq]
    exact hwf.outputsValid v hv

private theorem rewriteUnaryNodeInPlace_preservesSem {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g)
    {j idx : Nat} (hj : j < idx) (hidx : idx < g.nodes.size)
    {xId midId outId : ValueId} {midTy outTy : TensorType}
    (hJIn : g.nodes[j].inputs.toList = [xId])
    (hJOut : g.nodes[j].outputs.toList = [(midId, midTy)])
    (hIIn : g.nodes[idx].inputs.toList = [midId])
    (hIOut : g.nodes[idx].outputs.toList = [(outId, outTy)])
    (newOp : Op)
    (hcomp : ∀ (tx tmid tout : TensorVal α),
      sem.evalOp g.nodes[j].op [tx] [midTy] = some [tmid] →
      sem.evalOp g.nodes[idx].op [tmid] [outTy] = some [tout] →
      sem.evalOp newOp [tx] [outTy] = some [tout]) :
    SemRefines sem g (rewriteUnaryNodeInPlace g idx newOp xId) := by
  refine semRefines_of_same_inputs rfl fun env final1 _ hev => ?_
  obtain ⟨envIdx, envAfter, hevPre, hevI, hevPost⟩ := evalNodes_split_at (by simpa using hidx) hev
  obtain ⟨envJ, envAfterJ, _, hevJNd, hevMid⟩ :=
    evalNodes_split_at (j := j) (by simp; omega) hevPre
  have hgetJ : (g.nodes.toList.take idx)[j]'(by simp; omega) = g.nodes[j] := by
    simp [List.getElem_take]
  rw [hgetJ] at hevJNd
  obtain ⟨tx, tmid, hluX, hopJ, _, rfl⟩ := evalNode_unary_some hJIn hJOut hevJNd
  have hsubMid : ((g.nodes.toList.take idx).drop (j + 1)).Sublist (g.nodes.toList.drop (j + 1)) := by
    rw [List.drop_take]; exact List.take_sublist _ _
  have hxBeforeJ : xId ∈ g.allDefinedIdsBefore j :=
    hwf.defBeforeUse j (by omega) xId (by rw [hJIn]; exact List.mem_cons_self ..)
  have hmidDefJ : midId ∈ g.nodes[j].outputIds := by
    unfold IRNode.outputIds; rw [hJOut]; exact List.mem_cons_self ..
  have hnotXMid : xId ∉ ((g.nodes.toList.take idx).drop (j + 1)).flatMap IRNode.outputIds :=
    fun hmem => wellFormed_not_in_drop hwf (allDefinedIdsBefore_mono (by omega) hxBeforeJ)
      ((sublist_flatMap IRNode.outputIds hsubMid).subset hmem)
  have hnotMidMid : midId ∉ ((g.nodes.toList.take idx).drop (j + 1)).flatMap IRNode.outputIds :=
    fun hmem => wellFormed_not_in_drop hwf (mem_allDefinedIdsBefore_of_output (by omega) (by omega) hmidDefJ)
      ((sublist_flatMap IRNode.outputIds hsubMid).subset hmem)
  have hxNeMid : xId ≠ midId :=
    wellFormed_before_ne_output hwf (Nat.le_refl j) (by omega) hxBeforeJ hmidDefJ
  have hEnvX : envIdx xId = some tx := by
    rw [evalNodes_not_mem_preserved sem _ _ _ xId hnotXMid hevMid]
    simp [bindOutputs, Env.set, hxNeMid, hluX]
  have hEnvMid : envIdx midId = some tmid := by
    rw [evalNodes_not_mem_preserved sem _ _ _ midId hnotMidMid hevMid]
    simp [bindOutputs, Env.set]
  obtain ⟨tmid', tout, hluMid, hopI, hsmI, rfl⟩ := evalNode_unary_some hIIn hIOut hevI
  rw [hEnvMid, Option.some.injEq] at hluMid
  subst hluMid
  have hopNew := hcomp tx tmid tout hopJ hopI
  have hevNew : evalNode sem envIdx { g.nodes[idx] with op := newOp, inputs := #[xId] } =
      some (bindOutputs envIdx [(outId, outTy)] [tout]) := by
    unfold evalNode
    rw [hIOut]
    simp only [lookupAll, hEnvX, List.map_cons, List.map_nil, hopNew, hsmI, ↓reduceIte]
  refine ⟨final1, ?_, rfl⟩
  dsimp only [rewriteUnaryNodeInPlace]
  rw [array_toList_modify_split hidx, evalNodes_append, evalNodes_append, hevPre]
  simp only [evalNodes, hevNew, hevPost]

-- Combined soundness combinators for individual `ViewSimplify` rules

private theorem rule_sound_of_both {Op α : Type} {sem : OpSemantics Op α} {r : RewriteRule Op}
    (h : ∀ g g', WellFormed g → r.apply g = some g' → WellFormed g' ∧ SemRefines sem g g') :
    r.PreservesWF ∧ r.PreservesSem sem :=
  ⟨fun g g' hwf ha => (h g g' hwf ha).1, fun g g' hwf ha => (h g g' hwf ha).2⟩

private theorem eliminateUnaryIdentityNode_sound {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    {inId outId : ValueId} {outTy : TensorType}
    (hIn : g.nodes[idx].inputs.toList = [inId])
    (hOut : g.nodes[idx].outputs.toList = [(outId, outTy)])
    (hid : ∀ (envIdx : Env α) (t res : TensorVal α),
      (∀ (ty : TensorType), g.valueType? inId = some ty → t.shape = ty.shape.toList ∧ ∀ d ∈ t.shape, d > 0) →
      envIdx inId = some t →
      sem.evalOp g.nodes[idx].op [t] [outTy] = some [res] →
      res = t) :
    WellFormed (eliminateUnaryIdentityNode g idx inId outId) ∧
    SemRefines sem g (eliminateUnaryIdentityNode g idx inId outId) :=
  ⟨eliminateUnaryIdentityNode_preservesWF hwf hidx hIn hOut,
   eliminateUnaryIdentityNode_preservesSem sem hwf hidx hIn hOut hid⟩

private theorem rewriteUnaryChain_sound {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (hidx : idx < g.nodes.size)
    {pnd : IRNode Op} {xId midId outId : ValueId} {outTy : TensorType}
    (hfp : findSoleProducerBefore g.nodes.toList idx midId = some pnd)
    (hJIn : pnd.inputs.toList = [xId])
    (hIIn : g.nodes[idx].inputs.toList = [midId])
    (hIOut : g.nodes[idx].outputs.toList = [(outId, outTy)])
    (newOp : Op)
    (hcomp : ∀ (midTy : TensorType) (tx tmid tout : TensorVal α),
      sem.evalOp pnd.op [tx] [midTy] = some [tmid] →
      sem.evalOp g.nodes[idx].op [tmid] [outTy] = some [tout] →
      sem.evalOp newOp [tx] [outTy] = some [tout]) :
    WellFormed (rewriteUnaryNodeInPlace g idx newOp xId) ∧
    SemRefines sem g (rewriteUnaryNodeInPlace g idx newOp xId) := by
  obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut⟩ := findSoleProducerBefore_some hfp
  have hgetJ' : g.nodes[j]'(by simpa using hjLen) = pnd := hgetJ
  have hJIn' : (g.nodes[j]'(by simpa using hjLen)).inputs.toList = [xId] := hgetJ'.symm ▸ hJIn
  have hxDef : xId ∈ g.allDefinedIdsBefore idx :=
    allDefinedIdsBefore_mono (Nat.le_of_lt hjLt)
      (hwf.defBeforeUse j (by simpa using hjLen) xId (by rw [hJIn']; exact List.mem_cons_self ..))
  exact ⟨rewriteUnaryNodeInPlace_preservesWF hwf hidx newOp xId hxDef,
    rewriteUnaryNodeInPlace_preservesSem sem hwf hjLt hidx hJIn' (hgetJ'.symm ▸ hJOut) hIIn hIOut newOp
      (fun tx tmid tout hopJ hopI => hcomp midTy tx tmid tout (hgetJ' ▸ hopJ) hopI)⟩

/-- Forward semantic refinement (`SemRefines`) & well-formedness of `ruleTransposeId`
    (`Transpose(x, idPerm)` with rank matching `inTy` → `x`). -/
theorem evalGraph_viewSimplify_transpose_id {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (hlaw : CoreViewLawful sem) :
    (ruleTransposeId (Op := Op)).PreservesWF ∧ (ruleTransposeId (Op := Op)).PreservesSem sem := by
  apply rule_sound_of_both
  intro g g' hwf happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add, Array.getElem_toList] at hmatch
  split at hmatch
  · rename_i perm inId outId outTy hCore hIn hOut
    cases hty : g.valueType? inId <;> simp only [hty] at hmatch
    · cases hmatch
    · rename_i inTy
      split at hmatch
      · rename_i hCond
        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        cases hmatch
        apply eliminateUnaryIdentityNode_sound sem hwf hidx' hIn hOut
        intro _ t res _ _ hop
        rw [hlaw.transpose_law g.nodes[idx].op perm t outTy hCore] at hop
        simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hop
        obtain ⟨r, hr, rfl⟩ := hop
        have hlen : perm.size = t.shape.length ∧ ∀ d ∈ t.shape, d > 0 := by
          unfold evalTranspose at hr
          split at hr
          · rename_i hc
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            exact ⟨hc.1.2, (list_all_pos_iff t.shape).mp hc.2⟩
          · cases hr
        have hpEq : perm = idPerm t.shape.length := hlen.1 ▸ (isIdentityPerm_iff perm).mp hCond.1
        rw [hpEq, evalTranspose_id t hlen.2, Option.some.injEq] at hr
        exact hr.symm
      · cases hmatch
  · cases hmatch

/-- Forward semantic refinement (`SemRefines`) & well-formedness of `ruleTransposeCompose`
    (`Transpose(Transpose(x, p1), p2) → Transpose(x, composePerm p1 p2)`). -/
theorem evalGraph_viewSimplify_transpose_compose {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (hlaw : CoreViewLawful sem) :
    (ruleTransposeCompose (Op := Op)).PreservesWF ∧ (ruleTransposeCompose (Op := Op)).PreservesSem sem := by
  apply rule_sound_of_both
  intro g g' hwf happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add, Array.getElem_toList] at hmatch
  split at hmatch
  · rename_i p2 midId outId outTy hCore2 hIIn hIOut
    cases hfp : findSoleProducerBefore g.nodes.toList idx midId <;> simp only [hfp] at hmatch
    · cases hmatch
    · rename_i pnd
      split at hmatch
      · rename_i p1 xId hCore1 hJIn
        split at hmatch
        · rename_i hcond
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          obtain ⟨⟨hv1, hv2⟩, hsz⟩ := hcond
          cases hmatch
          apply rewriteUnaryChain_sound sem hwf hidx' hfp hJIn hIIn hIOut
          intro midTy tx tmid tout hopJ hopI
          rw [hlaw.transpose_law pnd.op p1 tx midTy hCore1] at hopJ
          rw [hlaw.transpose_law g.nodes[idx].op p2 tmid outTy hCore2] at hopI
          rw [hlaw.transpose_law _ (composePerm p1 p2) tx outTy (HasCoreOps.asCore_ofCore _)]
          simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hopJ hopI ⊢
          obtain ⟨r1, hr1, rfl⟩ := hopJ
          obtain ⟨r2, hr2, rfl⟩ := hopI
          exact ⟨r2, (evalTranspose_compose p1 p2 tx r1
            ((isValidPerm_iff p1).mp hv1) ((isValidPerm_iff p2).mp hv2) hsz hr1).symm ▸ hr2, rfl⟩
        · cases hmatch
      · cases hmatch
  · cases hmatch

/-- Forward semantic refinement (`SemRefines`) & well-formedness of `ruleReshapeId` (`Reshape(x, inShape) → x`). -/
theorem evalGraph_viewSimplify_reshape_id {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (hlaw : CoreViewLawful sem) :
    (ruleReshapeId (Op := Op)).PreservesWF ∧ (ruleReshapeId (Op := Op)).PreservesSem sem := by
  apply rule_sound_of_both
  intro g g' hwf happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add, Array.getElem_toList] at hmatch
  split at hmatch
  · rename_i targetShape inId outId outTy hCore hIn hOut
    cases hty : g.valueType? inId <;> simp only [hty] at hmatch
    · cases hmatch
    · rename_i inTy
      split at hmatch
      · rename_i hshEq
        have htsEq : targetShape = inTy.shape := beq_iff_eq.mp hshEq
        cases hmatch
        apply eliminateUnaryIdentityNode_sound sem hwf hidx' hIn hOut
        intro _ t res hshape _ hop
        obtain ⟨htSh, htPos⟩ := hshape inTy hty
        rw [hlaw.reshape_law g.nodes[idx].op targetShape t outTy hCore] at hop
        simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hop
        obtain ⟨r, hr, rfl⟩ := hop
        have htarArr : targetShape = t.shape.toArray := by rw [htsEq, htSh, Array.toArray_toList]
        rw [htarArr, evalReshape_id t htPos, Option.some.injEq] at hr
        exact hr.symm
      · cases hmatch
  · cases hmatch

/-- Forward semantic refinement (`SemRefines`) & well-formedness of `ruleReshapeCompose`
    (`Reshape(Reshape(x, s1), s2) → Reshape(x, s2)`). -/
theorem evalGraph_viewSimplify_reshape_compose {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (hlaw : CoreViewLawful sem) :
    (ruleReshapeCompose (Op := Op)).PreservesWF ∧ (ruleReshapeCompose (Op := Op)).PreservesSem sem := by
  apply rule_sound_of_both
  intro g g' hwf happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add, Array.getElem_toList] at hmatch
  split at hmatch
  · rename_i s2 midId outId outTy hCore2 hIIn hIOut
    cases hfp : findSoleProducerBefore g.nodes.toList idx midId <;> simp only [hfp] at hmatch
    · cases hmatch
    · rename_i pnd
      split at hmatch
      · rename_i s1 xId hCore1 hJIn
        cases hmatch
        apply rewriteUnaryChain_sound sem hwf hidx' hfp hJIn hIIn hIOut
        intro midTy tx tmid tout hopJ hopI
        rw [hlaw.reshape_law pnd.op s1 tx midTy hCore1] at hopJ
        rw [hlaw.reshape_law g.nodes[idx].op s2 tmid outTy hCore2] at hopI
        rw [hlaw.reshape_law _ s2 tx outTy (HasCoreOps.asCore_ofCore _)]
        simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hopJ hopI ⊢
        obtain ⟨r1, hr1, rfl⟩ := hopJ
        obtain ⟨r2, hr2, rfl⟩ := hopI
        exact ⟨r2, (evalReshape_compose s1 s2 tx r1 hr1).symm ▸ hr2, rfl⟩
      · cases hmatch
  · cases hmatch

/-- Forward semantic refinement (`SemRefines`) & well-formedness of `ruleSliceId`
    (`Slice(x, [0..0], inShape, [1..1]) → x`). -/
theorem evalGraph_viewSimplify_slice_id {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (hlaw : CoreViewLawful sem) :
    (ruleSliceId (Op := Op)).PreservesWF ∧ (ruleSliceId (Op := Op)).PreservesSem sem := by
  apply rule_sound_of_both
  intro g g' hwf happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := by simpa using hidx
  simp only [Nat.zero_add, Array.getElem_toList] at hmatch
  split at hmatch
  · rename_i beg en st inId outId outTy hCore hIn hOut
    cases hty : g.valueType? inId <;> simp only [hty] at hmatch
    · cases hmatch
    · rename_i inTy
      split at hmatch
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨⟨hbeg, hen⟩, hst⟩ := hcond
        cases hmatch
        apply eliminateUnaryIdentityNode_sound sem hwf hidx' hIn hOut
        intro _ t res hshape _ hop
        obtain ⟨htSh, htPos⟩ := hshape inTy hty
        rw [hlaw.slice_law g.nodes[idx].op beg en st t outTy hCore] at hop
        simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hop
        obtain ⟨r, hr, rfl⟩ := hop
        have hrLen : inTy.shape.size = t.shape.length := by rw [htSh, Array.length_toList]
        have henArr : en = t.shape.toArray := by rw [hen, htSh, Array.toArray_toList]
        rw [hbeg, hst, hrLen, henArr, evalSlice_id t htPos, Option.some.injEq] at hr
        exact hr.symm
      · cases hmatch
  · cases hmatch

/-- Full end-to-end soundness & functional equivalence of the polymorphic `viewSimplify` pass
    (composing `evalGraph_applyRewrites` over all 5 `viewSimplifyRules` + `wellFormed_dce` + `evalGraph_dce`). -/
theorem evalGraph_viewSimplify {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (hlaw : CoreViewLawful sem) (fuel : Nat) :
    PreservesWF (fun g => viewSimplify (Op := Op) g fuel) ∧
    PreservesSem sem (fun g => viewSimplify (Op := Op) g fuel) := by
  have hrules : ∀ r ∈ viewSimplifyRules (Op := Op), r.PreservesWF ∧ r.PreservesSem sem := by
    intro r hr
    simp only [viewSimplifyRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact evalGraph_viewSimplify_transpose_id sem hlaw
    · exact evalGraph_viewSimplify_transpose_compose sem hlaw
    · exact evalGraph_viewSimplify_reshape_id sem hlaw
    · exact evalGraph_viewSimplify_reshape_compose sem hlaw
    · exact evalGraph_viewSimplify_slice_id sem hlaw
  refine ⟨fun g hwf => wellFormed_dce _ ((evalGraph_applyRewrites sem _ viewSimplifyRules hrules).1 g hwf),
    fun g hwf env outs hout => ?_⟩
  have hrew := evalGraph_applyRewrites sem (if fuel == 0 then 4 * g.nodes.size + 16 else fuel)
    viewSimplifyRules hrules
  exact evalGraph_dce sem _ (hrew.1 g hwf) env outs (hrew.2 g hwf env outs hout)

/-- `mkCoreSemantics` satisfies `CoreViewLawful` for any compute oracle. -/
theorem mkCoreSemantics_lawful {α : Type}
    (evalCompute : CoreOp → List (TensorVal α) → List TensorType → Option (List (TensorVal α)))
    (hComputeLen : ∀ op ins outTys outs, evalCompute op ins outTys = some outs → outs.length = outTys.length) :
    CoreViewLawful (mkCoreSemantics evalCompute hComputeLen) :=
  ⟨fun _ _ _ _ h => by cases Option.some.inj h; rfl,
   fun _ _ _ _ h => by cases Option.some.inj h; rfl,
   fun _ _ _ _ _ _ h => by cases Option.some.inj h; rfl,
   fun _ _ _ _ h => by cases Option.some.inj h; rfl⟩

end Vane.Proofs
