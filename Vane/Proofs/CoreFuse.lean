module

public import Vane.Spec.FrozenCoreFuse
import all Vane.IR.Passes.CoreFuse
import Vane.Proofs.CoreIR
import Vane.Proofs.ProofHelpers
import Vane.Proofs.ViewSimplify

public section

namespace Vane.Proofs

open Vane.IR
open Vane.Conv
open Vane.Lut
open Vane.Spec
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 1. Shared In-Place Multi-Input Node Rewrite & Producer Evaluation Lemmas
-- ============================================================================

theorem rewriteNodeInPlace_preservesWF {Op : Type}
    {g : SSAGraph Op} (hwf : WellFormed g) {idx : Nat} (_hidx : idx < g.nodes.size)
    (newOp : Op) (newInputs : Array ValueId) (newName? : Option String := none)
    (hnewDef : ∀ v ∈ newInputs.toList, v ∈ g.allDefinedIdsBefore idx) :
    WellFormed (rewriteNodeInPlace g idx newOp newInputs newName?) :=
  modifyNode_preservesWF hwf
    (fun nd => { nd with name := newName?.getD nd.name, op := newOp, inputs := newInputs })
    (fun _ => rfl) (fun _ => hnewDef)

theorem rewriteNodeInPlace_preservesSem {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} {idx : Nat} (hidx : idx < g.nodes.size)
    (newOp : Op) (newInputs : Array ValueId) (newName? : Option String := none)
    (hstep : ∀ (env envIdx envAfter : Env α),
      inputShapesMatch env g.inputs.toList = true →
      evalNodes sem env (g.nodes.toList.take idx) = some envIdx →
      evalNode sem envIdx g.nodes[idx] = some envAfter →
      evalNode sem envIdx { g.nodes[idx] with
        name := newName?.getD g.nodes[idx].name
        op := newOp
        inputs := newInputs } = some envAfter) :
    SemRefines sem g (rewriteNodeInPlace g idx newOp newInputs newName?) :=
  semRefines_of_same_inputs rfl fun env final1 hInMatch hev => by
    obtain ⟨envIdx, envAfter, hevPre, hevI, hevPost⟩ := evalNodes_split_at (Array.length_toList.symm ▸ hidx) hev
    have hevNew := hstep env envIdx envAfter hInMatch hevPre hevI
    refine ⟨final1, ?_, rfl⟩
    dsimp only [rewriteNodeInPlace]
    rw [array_toList_modify_split hidx, evalNodes_append, evalNodes_append, hevPre]
    simp only [evalNodes, hevNew, hevPost]

theorem evalNodes_take_node_at_j {Op α : Type} (sem : OpSemantics Op α)
    {g : SSAGraph Op} (hwf : WellFormed g) {env envIdx : Env α}
    {j idx : Nat} (hj : j < idx) (hidx : idx < g.nodes.size)
    {midId : ValueId} {midTy : TensorType}
    (hJOut : (g.nodes[j]'(by omega)).outputs.toList = [(midId, midTy)])
    (hevPre : evalNodes sem env (g.nodes.toList.take idx) = some envIdx) :
    ∃ inVals tmid,
      lookupAll envIdx (g.nodes[j]'(by omega)).inputs.toList = some inVals ∧
      envIdx midId = some tmid ∧
      sem.evalOp (g.nodes[j]'(by omega)).op inVals [midTy] = some [tmid] :=
  evalNodes_producer_at_j sem hwf hj hidx hJOut hevPre

-- ============================================================================
-- 2. Non-Vacuity Witness (`CoreFuseLawsInhabited`) over `Rat`
-- ============================================================================

private def ratMapTensor (f : Rat → Rat) (t : TensorVal Rat) : TensorVal Rat where
  shape := t.shape
  data := fun i => f (t.data i)

private def ratSig (q : Rat) : Rat := 1 / (1 + q * q)

private def ratActFn : ConvActivation → Rat → Rat
  | .none => id
  | .relu => fun q => if q < 0 then 0 else q
  | .lut .sigmoid => ratSig
  | .lut .silu => fun q => q * ratSig q
  | .lut _ => id

private def ratNeActFn : NeActSpec → Rat → Rat
  | .relu => ratActFn .relu
  | .copy => id
  | .lut s => ratActFn (.lut s)

private def ratConstTensor (sh : List Nat) (q : Rat) : TensorVal Rat where
  shape := sh
  data := fun _ => q

private def ratCoreEvalOp : CoreOp → List (TensorVal Rat) → List TensorType → Option (List (TensorVal Rat))
  | .lut neAct, [t], [outTy] =>
    if t.shape == outTy.shape.toList then some [ratMapTensor (ratNeActFn neAct) t] else none
  | .elemBinary .mul, [a, b], [outTy] =>
    if h : a.shape = b.shape then
      if a.shape == outTy.shape.toList then
        some [{ shape := a.shape, data := fun i => a.data i * b.data ⟨i.val, h ▸ i.isLt⟩ }]
      else none
    else none
  | .conv _ _ _ _ _ _ _ act, x :: _, [outTy] =>
    if x.shape == outTy.shape.toList then some [ratMapTensor (ratActFn act) x] else none
  | _, _, _ => none

private def ratCoreSemantics : OpSemantics CoreOp Rat where
  evalOp := ratCoreEvalOp
  evalOp_len op ins outTys outs h := by
    unfold ratCoreEvalOp at h
    split at h
    · obtain ⟨_, heq⟩ := option_ite_some_none h; cases heq; rfl
    · obtain ⟨_, h'⟩ := option_dite_some h
      obtain ⟨_, heq⟩ := option_ite_some_none h'; cases heq; rfl
    · obtain ⟨_, heq⟩ := option_ite_some_none h; cases heq; rfl
    · cases h

theorem coreFuseLawsInhabited : CoreFuseLawsInhabited := by
  let ty1 : TensorType := { shape := #[1, 1, 1, 1], dtype := .fp16 }
  let x1 := ratConstTensor [1, 1, 1, 1] 1
  refine ⟨ratCoreSemantics, ?_, ?_, ?_, ?_, ?_⟩
  · -- SiluFusionLaw
    intro x s y sigTy outTy _ hsig hmul
    obtain ⟨_, hsig⟩ := option_ite_some_none hsig
    simp only [Option.some.injEq, List.cons.injEq, and_true] at hsig; subst hsig
    have hsh : (ratMapTensor (ratNeActFn (.lut .sigmoid)) x).shape = x.shape := rfl
    rcases hmul with hmul | hmul <;>
      (dsimp only [ratCoreSemantics, ratCoreEvalOp] at hmul; simp only [hsh, ↓reduceDIte] at hmul)
    · obtain ⟨hEqTy, hmul⟩ := option_ite_some_none hmul
      simp only [Option.some.injEq, List.cons.injEq, and_true] at hmul; subst hmul
      simp only [ratCoreSemantics, ratCoreEvalOp, hEqTy, ↓reduceIte]; rfl
    · obtain ⟨hEqTy, hmul⟩ := option_ite_some_none hmul
      simp only [Option.some.injEq, List.cons.injEq, and_true] at hmul; subst hmul
      simp only [ratCoreSemantics, ratCoreEvalOp, hEqTy, ↓reduceIte,
        Option.some.injEq, List.cons.injEq, and_true, ratMapTensor, ratNeActFn, ratActFn]
      congr 1; funext i; exact Rat.mul_comm (x.data i) (ratSig (x.data i))
  · -- ConvActFusionLaw
    intro kh kw sh sw pads groups hasBias neAct convAct convIns c y convTy outTy hAct hTyEq hConv hLut
    subst hTyEq
    cases convIns with
    | nil => cases hConv
    | cons x rest =>
      obtain ⟨hShapeEq, hConv⟩ := option_ite_some_none hConv
      simp only [Option.some.injEq, List.cons.injEq, and_true] at hConv; subst hConv
      dsimp only [ratCoreSemantics, ratCoreEvalOp] at hLut
      have hsh : (ratMapTensor (ratActFn .none) x).shape == convTy.shape.toList := hShapeEq
      simp only [hsh, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true] at hLut; subst hLut
      have hfn : ratNeActFn neAct = ratActFn convAct := by
        cases neAct <;> simp only [neActToConvAct, Option.some.injEq] at hAct <;> (try cases hAct) <;> rfl
      simp only [ratCoreSemantics, ratCoreEvalOp, hShapeEq, ↓reduceIte, hfn]; rfl
  · -- Non-vacuity 1: SiluFusionLaw hypotheses fire on concrete tensors
    let s := ratMapTensor (ratNeActFn (.lut .sigmoid)) x1
    exact ⟨x1, s, { shape := [1, 1, 1, 1], data := fun i => x1.data i * s.data i }, ty1, rfl, rfl⟩
  · -- Non-vacuity 2: ConvActFusionLaw hypotheses fire on concrete tensors
    let c := ratMapTensor (ratActFn .none) x1
    exact ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, false, [x1, x1], c, ratMapTensor (ratNeActFn .relu) c, ty1, rfl, rfl⟩
  · -- Non-vacuity 3: conv genuinely depends on its input (two distinct outputs)
    let x2 := ratConstTensor [1, 1, 1, 1] 2
    let c1 := ratMapTensor (ratActFn .none) x1
    let c2 := ratMapTensor (ratActFn .none) x2
    refine ⟨1, 1, 1, 1, #[0, 0, 0, 0], 1, false, [x1, x1], [x2, x1], c1, c2, ty1, rfl, rfl, ?_⟩
    intro heq
    have h0 := congrArg (fun t : TensorVal Rat => if h : 0 < shapeProd t.shape then t.data ⟨0, h⟩ else 0) heq
    have h12 : (1 : Rat) = 2 := by
      simpa only [c1, c2, x1, x2, ratMapTensor, ratActFn, ratConstTensor, shapeProd, id,
        Nat.mul_one, Nat.zero_lt_one, ↓reduceDIte] using h0
    cases congrArg Rat.num h12

-- ============================================================================
-- 3. `ruleFuseSilu` & `fuseSiluCore` Soundness + WF Preservation
-- ============================================================================

private theorem siluCheckSide_some {g : SSAGraph CoreOp} {idx : Nat}
    {sigId xId : ValueId} {outTy : TensorType} {g' : SSAGraph CoreOp}
    (h : siluCheckSide g idx outTy sigId xId = some g') :
    ∃ j, ∃ (_ : j < idx), ∃ (hjSz : j < g.nodes.size), ∃ sigTy,
      (g.nodes[j]'hjSz).op = .lut (.lut .sigmoid) ∧
      (g.nodes[j]'hjSz).inputs.toList = [xId] ∧
      (g.nodes[j]'hjSz).outputs.toList = [(sigId, sigTy)] ∧
      sigTy = outTy ∧
      g' = rewriteNodeInPlace g idx (.lut (.lut .silu)) #[xId] := by
  unfold siluCheckSide at h
  obtain ⟨_, h⟩ := option_ite_some_none h
  cases hfp : findSoleProducerBefore g.nodes.toList idx sigId <;> simp only [hfp] at h
  · cases h
  · rename_i pnd
    obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
    have hjSz : j < g.nodes.size := Array.length_toList ▸ hjLen
    have hgetJ' : g.nodes[j]'hjSz = pnd := hgetJ
    split at h
    · rename_i inId outIdJ sigTy hJOp hJIn hJOut1
      obtain ⟨hcond, heq⟩ := option_ite_some_none h
      simp only [Bool.and_eq_true] at hcond
      obtain rfl : inId = xId := beq_iff_eq.mp hcond.1
      have hMidEq : midTy = sigTy := by
        rw [hJOut0] at hJOut1; exact congrArg Prod.snd (List.cons.inj hJOut1).1
      exact ⟨j, hjLt, hjSz, midTy, hgetJ'.symm ▸ hJOp, hgetJ'.symm ▸ hJIn,
        hgetJ'.symm ▸ hJOut0, hMidEq.trans (tensorType_eq_of_beq hcond.2), (Option.some.inj heq).symm⟩
    · cases h

private theorem ruleFuseSilu_apply_some {g g' : SSAGraph CoreOp}
    (happ : ruleFuseSilu.apply g = some g') :
    ∃ idx, ∃ (hidx : idx < g.nodes.size), ∃ a b outId outTy,
      (g.nodes[idx]'hidx).op = .elemBinary .mul ∧
      (g.nodes[idx]'hidx).inputs.toList = [a, b] ∧
      (g.nodes[idx]'hidx).outputs.toList = [(outId, outTy)] ∧
      (siluCheckSide g idx outTy b a = some g' ∨ siluCheckSide g idx outTy a b = some g') := by
  unfold ruleFuseSilu at happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := Array.length_toList ▸ hidx
  simp only [Nat.zero_add, Array.getElem_toList] at hmatch
  split at hmatch
  · rename_i a b outId outTy hOp hIn hOut
    cases h1 : siluCheckSide g idx outTy b a with
    | some g1 =>
      rw [h1] at hmatch; cases hmatch
      exact ⟨idx, hidx', a, b, outId, outTy, hOp, hIn, hOut, Or.inl h1⟩
    | none =>
      rw [h1] at hmatch
      exact ⟨idx, hidx', a, b, outId, outTy, hOp, hIn, hOut, Or.inr hmatch⟩
  · cases hmatch

private theorem siluCheckSide_wf {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {sigId xId : ValueId} {outTy : TensorType} {g' : SSAGraph CoreOp}
    (h : siluCheckSide g idx outTy sigId xId = some g') :
    WellFormed g' := by
  obtain ⟨j, hjLt, hjSz, _, _, hJIn, _, _, rfl⟩ := siluCheckSide_some h
  refine rewriteNodeInPlace_preservesWF hwf hidx (.lut (.lut .silu)) #[xId] none fun v hv => ?_
  rw [List.mem_singleton.mp hv]
  exact allDefinedIdsBefore_mono (Nat.le_of_lt hjLt)
    (hwf.defBeforeUse j hjSz xId (by rw [hJIn]; exact List.mem_cons_self ..))

private theorem siluCheckSide_sem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : SiluFusionLaw sem)
    {g : SSAGraph CoreOp} (hwf : WellFormed g)
    {idx : Nat} (hidx : idx < g.nodes.size)
    {sigId xId outId : ValueId} {outTy : TensorType} {g' : SSAGraph CoreOp}
    (hOp : g.nodes[idx].op = .elemBinary .mul)
    (hIn : g.nodes[idx].inputs.toList = [xId, sigId] ∨ g.nodes[idx].inputs.toList = [sigId, xId])
    (hOut : g.nodes[idx].outputs.toList = [(outId, outTy)])
    (h : siluCheckSide g idx outTy sigId xId = some g') :
    SemRefines sem g g' := by
  obtain ⟨j, hjLt, hjSz, midTy, hJOp, hJIn, hJOut, hMidOutEq, rfl⟩ := siluCheckSide_some h
  refine rewriteNodeInPlace_preservesSem sem hidx (.lut (.lut .silu)) #[xId] none fun env envIdx envAfter _ hevPre hevI => ?_
  obtain ⟨inVals, ts, hluJ, hEnvSig, hopJ⟩ := evalNodes_producer_at_j sem hwf hjLt hidx hJOut hevPre
  rw [hJIn] at hluJ; rw [hJOp] at hopJ
  cases hEnvX : envIdx xId <;> simp only [lookupAll, hEnvX, Option.some.injEq] at hluJ
  · cases hluJ
  · rename_i tx; subst hluJ
    obtain ⟨mulIns, ty, hluI, hopI, hsmI, rfl⟩ := evalNode_single_some hOut hevI
    rw [hOp] at hopI
    have hmulOp : sem.evalOp (.elemBinary .mul) [tx, ts] [outTy] = some [ty] ∨
        sem.evalOp (.elemBinary .mul) [ts, tx] [outTy] = some [ty] := by
      rcases hIn with hIn1 | hIn2
      · rw [hIn1] at hluI
        have hEq : mulIns = [tx, ts] := by
          simp only [lookupAll, hEnvX, hEnvSig, Option.some.injEq] at hluI; exact hluI.symm
        exact Or.inl (hEq ▸ hopI)
      · rw [hIn2] at hluI
        have hEq : mulIns = [ts, tx] := by
          simp only [lookupAll, hEnvX, hEnvSig, Option.some.injEq] at hluI; exact hluI.symm
        exact Or.inr (hEq ▸ hopI)
    have hsilu := hlaw tx ts ty midTy outTy hMidOutEq hopJ hmulOp
    unfold evalNode
    rw [hOut]
    simp only [lookupAll, hEnvX, List.map_cons, List.map_nil, hsilu, hsmI, ↓reduceIte]

theorem ruleFuseSilu_preservesWF : ruleFuseSilu.PreservesWF := fun _ _ hwf happ => by
  obtain ⟨_, hidx, _, _, _, _, _, _, _, hside | hside⟩ := ruleFuseSilu_apply_some happ <;>
    exact siluCheckSide_wf hwf hidx hside

theorem ruleFuseSilu_preservesSem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : SiluFusionLaw sem) : ruleFuseSilu.PreservesSem sem := fun _ _ hwf happ => by
  obtain ⟨_, hidx, _, _, _, _, hOp, hIn, hOut, hside | hside⟩ := ruleFuseSilu_apply_some happ
  · exact siluCheckSide_sem sem hlaw hwf hidx hOp (Or.inl hIn) hOut hside
  · exact siluCheckSide_sem sem hlaw hwf hidx hOp (Or.inr hIn) hOut hside

-- ============================================================================
-- 4. `ruleFuseConvAct` & `fuseConvActCore` Soundness + WF Preservation
-- ============================================================================

private theorem ruleFuseConvAct_apply_some {g g' : SSAGraph CoreOp}
    (happ : ruleFuseConvAct.apply g = some g') :
    ∃ idx, ∃ (hidx : idx < g.nodes.size),
    ∃ j, ∃ (_ : j < idx), ∃ (hjSz : j < g.nodes.size),
    ∃ neAct convAct inId actOutId actOutTy kh kw sh sw pads groups hasBias convOutTy,
      (g.nodes[idx]'hidx).op = .lut neAct ∧
      (g.nodes[idx]'hidx).inputs.toList = [inId] ∧
      (g.nodes[idx]'hidx).outputs.toList = [(actOutId, actOutTy)] ∧
      neActToConvAct neAct = some convAct ∧
      (g.nodes[j]'hjSz).op = .conv kh kw sh sw pads groups hasBias .none ∧
      (g.nodes[j]'hjSz).outputs.toList = [(inId, convOutTy)] ∧
      convOutTy = actOutTy ∧
      g' = rewriteNodeInPlace g idx
        (.conv kh kw sh sw pads groups hasBias convAct) (g.nodes[j]'hjSz).inputs (some (g.nodes[j]'hjSz).name) := by
  unfold ruleFuseConvAct at happ
  obtain ⟨idx, hidx, hmatch⟩ := findFirstNodeMatch_some happ
  have hidx' : idx < g.nodes.size := Array.length_toList ▸ hidx
  simp only [Nat.zero_add, Array.getElem_toList] at hmatch
  split at hmatch
  · rename_i neAct inId actOutId actOutTy hIOp hIIn hIOut
    cases hna : neActToConvAct neAct <;> simp only [hna] at hmatch
    · cases hmatch
    · rename_i convAct
      obtain ⟨_, hmatch⟩ := option_ite_some_none hmatch
      cases hfp : findSoleProducerBefore g.nodes.toList idx inId <;> simp only [hfp] at hmatch
      · cases hmatch
      · rename_i convNd
        obtain ⟨j, hjLt, hjLen, midTy, hgetJ, hJOut0⟩ := findSoleProducerBefore_some hfp
        have hjSz : j < g.nodes.size := Array.length_toList ▸ hjLen
        have hgetJ' : g.nodes[j]'hjSz = convNd := hgetJ
        split at hmatch
        · rename_i kh kw sh sw pads groups hasBias convOutId convOutTy hJOp hJOut1
          obtain ⟨hcond, heq⟩ := option_ite_some_none hmatch
          simp only [Bool.and_eq_true] at hcond
          have hMidEq : midTy = convOutTy := by
            rw [hJOut0] at hJOut1; exact congrArg Prod.snd (List.cons.inj hJOut1).1
          exact ⟨idx, hidx', j, hjLt, hjSz, neAct, convAct, inId, actOutId, actOutTy,
            kh, kw, sh, sw, pads, groups, hasBias, midTy, hIOp, hIIn, hIOut, hna,
            hgetJ'.symm ▸ hJOp, hgetJ'.symm ▸ hJOut0, hMidEq.trans (tensorType_eq_of_beq hcond.1),
            hgetJ'.symm ▸ (Option.some.inj heq).symm⟩
        · cases hmatch
  · cases hmatch

theorem ruleFuseConvAct_preservesWF : ruleFuseConvAct.PreservesWF := by
  intro g g' hwf happ
  obtain ⟨idx, hidx, j, hjLt, hjSz, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, rfl⟩ := ruleFuseConvAct_apply_some happ
  exact rewriteNodeInPlace_preservesWF hwf hidx _ _ _ fun v hv =>
    allDefinedIdsBefore_mono (Nat.le_of_lt hjLt) (hwf.defBeforeUse j hjSz v hv)

theorem ruleFuseConvAct_preservesSem {α : Type} (sem : OpSemantics CoreOp α)
    (hlaw : ConvActFusionLaw sem) : ruleFuseConvAct.PreservesSem sem := by
  intro g g' hwf happ
  obtain ⟨idx, hidx, j, hjLt, hjSz, neAct, convAct, inId, actOutId, actOutTy,
    kh, kw, sh, sw, pads, groups, hasBias, convOutTy,
    hIOp, hIIn, hIOut, hna, hJOp, hJOut, hTyEq, rfl⟩ := ruleFuseConvAct_apply_some happ
  refine rewriteNodeInPlace_preservesSem sem hidx _ _ _ fun env envIdx envAfter _ hevPre hevI => ?_
  obtain ⟨convIns, c, hluJ, hEnvIn, hopJ⟩ := evalNodes_producer_at_j sem hwf hjLt hidx hJOut hevPre
  rw [hJOp] at hopJ
  obtain ⟨inVals, y, hluI, hopI, hsmI, rfl⟩ := evalNode_single_some hIOut hevI
  rw [hIOp] at hopI
  rw [hIIn] at hluI
  simp only [lookupAll, hEnvIn, Option.some.injEq] at hluI
  subst hluI
  have hfused := hlaw kh kw sh sw pads groups hasBias neAct convAct
    convIns c y convOutTy actOutTy hna hTyEq hopJ hopI
  unfold evalNode
  rw [hIOut]
  simp only [hluJ, List.map_cons, List.map_nil, hfused, hsmI, ↓reduceIte]

-- ============================================================================
-- 5. Whole-Graph Soundness, WF Preservation & Spike Export Bundle
-- ============================================================================

theorem wellFormed_fuseSiluCore :
    ∀ (g : SSAGraph CoreOp), WellFormed g → WellFormed (fuseSiluCore g) := fun g hwf =>
  wellFormed_dce _ (applyRewrites_preservesWF (g.nodes.size + 1) [ruleFuseSilu]
    (fun _ hr => List.mem_singleton.mp hr ▸ ruleFuseSilu_preservesWF) g hwf)

theorem wellFormed_fuseConvActCore :
    ∀ (g : SSAGraph CoreOp), WellFormed g → WellFormed (fuseConvActCore g).1 := fun g hwf => by
  rw [show (fuseConvActCore g).1 = dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvAct] g) by
    unfold fuseConvActCore; dsimp only; rw [applyRewritesCounted_fst]]
  exact wellFormed_dce _ (applyRewrites_preservesWF (g.nodes.size + 1) [ruleFuseConvAct]
    (fun _ hr => List.mem_singleton.mp hr ▸ ruleFuseConvAct_preservesWF) g hwf)

theorem s_fuseSiluCore_unfolded :
    ∀ {α : Type} (sem : OpSemantics CoreOp α),
      SiluFusionLaw sem →
      ∀ (g : SSAGraph CoreOp), WellFormed g → SemRefines sem g (fuseSiluCore g) := by
  intro α sem hlaw g hwf; unfold fuseSiluCore
  have hrew := evalGraph_applyRewrites sem (g.nodes.size + 1) [ruleFuseSilu]
    (fun _ hr => List.mem_singleton.mp hr ▸ ⟨ruleFuseSilu_preservesWF, ruleFuseSilu_preservesSem sem hlaw⟩)
  intro env outs hout; exact evalGraph_dce sem _ (hrew.1 g hwf) env outs (hrew.2 g hwf env outs hout)

theorem s_fuseConvActCore_unfolded :
    ∀ {α : Type} (sem : OpSemantics CoreOp α),
      ConvActFusionLaw sem →
      ∀ (g : SSAGraph CoreOp), WellFormed g → SemRefines sem g (fuseConvActCore g).1 := by
  intro α sem hlaw g hwf
  rw [show (fuseConvActCore g).1 = dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvAct] g) by
    unfold fuseConvActCore; dsimp only; rw [applyRewritesCounted_fst]]
  have hrew := evalGraph_applyRewrites sem (g.nodes.size + 1) [ruleFuseConvAct]
    (fun _ hr => List.mem_singleton.mp hr ▸ ⟨ruleFuseConvAct_preservesWF, ruleFuseConvAct_preservesSem sem hlaw⟩)
  intro env outs hout; exact evalGraph_dce sem _ (hrew.1 g hwf) env outs (hrew.2 g hwf env outs hout)

theorem coreFuse_spike :
    CoreFuseLawsInhabited ∧ S_fuseSiluCore ∧ S_fuseConvActCore ∧ WF_fuseSiluCore ∧ WF_fuseConvActCore :=
  ⟨coreFuseLawsInhabited, s_fuseSiluCore_unfolded, s_fuseConvActCore_unfolded,
   wellFormed_fuseSiluCore, wellFormed_fuseConvActCore⟩

end Vane.Proofs
