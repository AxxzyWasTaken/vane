module

public import Vane.Proofs.V2.CoreToHwx.ConstBinary
import all Vane.Pool
import Vane.Proofs.V2.BackendDag.Conv

public section

/-!
# CoreIR Extraction Soundness (`extractCoreDagNode_step`, `evalCoreNodes_satisfies`)

Proves that extracting `DagAneNode`s from a CoreIR `SSAGraph` preserves exact fp16 semantics
under `coreFp16Sem`.
-/

namespace Vane.Proofs.V2

open Vane.Float16
open Vane.Register
open Vane.Pe
open Vane.Lut
open Vane.Tiling
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs

private theorem outDims?_to_logicalToDims {allowLogical : Bool} {sh : Array Nat} {outDims : TensorDims}
    (h : (if allowLogical then logicalToDims? sh.toList else parseDims4D? sh) = some outDims) :
    logicalToDims? sh.toList = some outDims := by
  cases allowLogical with
  | true => exact h
  | false =>
    have ⟨hSh, hPos⟩ := parseDims4D_props h
    rw [hSh]; exact logicalToDims_of_4D hPos

private theorem logicalToDims_2d_inv {c : Nat} {d : TensorDims}
    (h : logicalToDims? [1, c] = some d) :
    d = { c := c, h := 1, w := 1 } ∧ 0 < c := by
  simp only [logicalToDims?] at h
  split at h
  · rename_i hp
    exact ⟨(Option.some.inj h).symm, hp⟩
  · cases h

private theorem logicalToDims_3d_inv {h0 m0 k0 : Nat} {d : TensorDims}
    (h : logicalToDims? [h0, m0, k0] = some d) :
    d = { c := h0 * m0, h := 1, w := k0 } ∧ 0 < h0 ∧ 0 < m0 ∧ 0 < k0 := by
  simp only [logicalToDims?] at h
  split at h
  · rename_i hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨(Option.some.inj h).symm, hp.1.1, hp.1.2, hp.2⟩
  · cases h

private theorem logicalToDims_4d_inv {c0 h0 w0 : Nat} {d : TensorDims}
    (h : logicalToDims? [1, c0, h0, w0] = some d) :
    d = { c := c0, h := h0, w := w0 } ∧ 0 < c0 ∧ 0 < h0 ∧ 0 < w0 := by
  simp only [logicalToDims?] at h
  split at h
  · rename_i hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    exact ⟨(Option.some.inj h).symm, hp.1.1, hp.1.2, hp.2⟩
  · cases h

private theorem extractCoreElemUnary_step
    {allowLogical : Bool}
    {synthBase nextSynthId nextSynthId' : ValueId}
    {sEnv sEnv' : CoreShapeEnv} {constEnv constEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState}
    {nd : IRNode CoreOp} {uop : ElemUnaryOp} {cNodes1 : List DagAneNode}
    {cEnv cEnv' cEnvExt : Env UInt16}
    (hOp : nd.op = .elemUnary uop)
    (hBaseLe : synthBase ≤ nextSynthId)
    (hNdLt : maxGraphNodeValueId nd < synthBase)
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    (hall : ∀ p ∈ sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w)
    (htyped : CoreEnvTyped sEnv cEnv)
    (hctyped : CoreConstEnvTyped constEnv cEnv)
    (hAliasValid : CoreAliasEnvValid sEnv aEnv cEnv)
    (hMatValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat)
    (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId nd = some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId'))
    (hev : evalNode coreFp16Sem cEnv nd = some cEnv') :
    ∃ cEnvExt' : Env UInt16,
      nextSynthId ≤ nextSynthId' ∧
      (∀ p ∈ sEnv', p.1 < synthBase) ∧
      (∀ p ∈ sEnv', 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
      CoreEnvTyped sEnv' cEnv' ∧
      CoreConstEnvTyped constEnv' cEnv' ∧
      CoreAliasEnvValid sEnv' aEnv' cEnv' ∧
      CoreMatStateValid synthBase nextSynthId' sEnv' constEnv' cEnvExt' mat' ∧
      (∀ v < synthBase, cEnvExt' v = cEnv' v) ∧
      (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → cEnv' v = cEnv v) ∧
      (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
      (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → lookupLogicalShape sEnv' v = some (logSh, d)) ∧
      (∀ cn ∈ cNodes1,
        CoreNodeSatisfied cEnvExt' cn ∧
        cn.outId < nextSynthId' ∧
        (cn.outId < synthBase → (lookupLogicalShape sEnv' cn.outId).isSome = true) ∧
        (∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupLogicalShape sEnv' v).isSome = true))) := by
  unfold extractCoreDagNode at hext
  cases houtList : nd.outputs.toList with
  | nil => simp [houtList] at hext
  | cons o0 orest =>
    cases orest with
    | cons _ _ => simp [houtList] at hext
    | nil =>
      rcases o0 with ⟨outId, outTy⟩
      simp only [houtList, hOp] at hext
      have hOutLt : outId < synthBase :=
        Nat.lt_of_le_of_lt (maxGraphNodeValueId_ge_out (by rw [houtList]; exact List.mem_cons_self ..)) hNdLt
      by_cases hfresh : ((lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome ||
          (lookupCoreQuant mat.qEnv outId).isSome) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hfresh)] at hext; cases hext
      · rw [ite_eq_right_of_eq_false (h := eq_false hfresh)] at hext
        simp only [Bool.or_eq_true, not_or] at hfresh
        have hfreshS : lookupLogicalShape sEnv outId = none := by
          cases hl : lookupLogicalShape sEnv outId with | none => rfl | some _ => simp [hl] at hfresh
        have hfreshC : lookupCoreConst constEnv outId = none := by
          cases hl : lookupCoreConst constEnv outId with | none => rfl | some _ => simp [hl] at hfresh
        unfold evalNode at hev
        cases hlu : lookupAll cEnv nd.inputs.toList with
        | none => simp [hlu] at hev
        | some inVals =>
          simp only [hlu, houtList, List.map_cons, List.map_nil, hOp] at hev
          cases hopEval : coreFp16Sem.evalOp (.elemUnary uop) inVals [outTy] with
          | none => simp [hopEval] at hev
          | some outVals =>
            simp only [hopEval] at hev
            split at hev
            · rename_i hsm
              cases hev
              have houtValsLen := coreFp16Sem.evalOp_len (.elemUnary uop) inVals [outTy] outVals hopEval
              cases outVals with
              | nil => simp at houtValsLen
              | cons tyVal restOut =>
                cases restOut with
                | cons _ _ => simp at houtValsLen
                | nil =>
                  simp only [shapesMatch, Bool.and_true] at hsm
                  have htyShRaw : tyVal.shape = outTy.shape.toList := list_eq_of_beq hsm
                  let outLog := outTy.shape.toList
                  have hPresS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                      Env.set cEnv outId tyVal v = cEnv v := by
                    intro v logSh d hlv; unfold Env.set
                    have hne : (v == outId) = false := by
                      cases hbv : (v == outId) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hbv; subst heq; rw [hfreshS] at hlv; cases hlv
                    simp [hne]
                  have hPresC : ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
                      Env.set cEnv outId tyVal v = cEnv v := by
                    intro v sh ws hlv; unfold Env.set
                    have hne : (v == outId) = false := by
                      cases hbv : (v == outId) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hbv; subst heq; rw [hfreshC] at hlv; cases hlv
                    simp [hne]
                  have hLookupLt : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → v < synthBase := by
                    intro v logSh d hlv
                    obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hlv
                    rw [← hpid]; exact hShapeLt p hp
                  have hPresShape : ∀ (outDims : TensorDims) v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                      lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d) := by
                    intro outDims v logSh d hlv
                    have hne : (outId == v) = false := by
                      cases hb : (outId == v) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hb; subst heq; rw [hfreshS] at hlv; cases hlv
                    unfold lookupLogicalShape; simp [hne, hlv]
                  have hExtAgree1 : ∀ v < synthBase,
                      Env.set cEnvExt outId tyVal v = Env.set cEnv outId tyVal v := by
                    intro v hv; unfold Env.set
                    by_cases heq : v == outId
                    · simp [heq]
                    · simp [heq, hExtAgree v hv]
                  have hPresSynth1 : ∀ v, synthBase ≤ v → v < nextSynthId →
                      Env.set cEnvExt outId tyVal v = cEnvExt v := by
                    intro v hlo _; unfold Env.set
                    have hne : (v == outId) = false :=
                      beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo))
                    simp [hne]
                  split at hext
                  · cases hext
                  · rename_i hdtype
                    have hfp16 : outTy.dtype = .fp16 := by
                      cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                    have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                    cases hdims : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
                    | none => simp [hdims] at hext
                    | some outDims =>
                      simp only [hdims] at hext
                      have hOutLog : logicalToDims? outTy.shape.toList = some outDims :=
                        outDims?_to_logicalToDims hdims
                      have houtPos := logicalToDims_pos hOutLog
                      have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
                      have hShapeLt' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase := fun p hm => by
                        rcases List.mem_cons.mp hm with rfl | hm'
                        · exact hOutLt
                        · exact hShapeLt p hm'
                      have hTyped' : CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                        intro v lsh d hlv; unfold lookupLogicalShape at hlv
                        by_cases heq : outId == v
                        · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                          rcases hlv with ⟨rfl, rfl⟩
                          have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                          exact ⟨tyVal, by simp [Env.set], htyShRaw, htyLog⟩
                        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                          rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv
                      have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                        rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                      have hall' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w := by
                        intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                        · exact houtPos
                        · exact hall p hm'
                      cases hInList : nd.inputs.toList with
                      | nil => simp [hInList] at hext
                      | cons inId inRest =>
                        cases inRest with
                        | cons _ _ => simp [hInList] at hext
                        | nil =>
                          simp only [hInList] at hext hlu
                          cases hinSh : lookupLogicalShape sEnv inId with
                          | none => simp [hinSh] at hext
                          | some inEntry =>
                            rcases inEntry with ⟨inLog, inDims⟩
                            simp only [hinSh] at hext
                            split at hext
                            · cases hext
                            · rename_i hdeq
                              simp only [Bool.or_eq_true, not_or] at hdeq
                              have hLogEq : inLog = outLog :=
                                Classical.byContradiction fun hne => hdeq.1 (bne_iff_ne.mpr hne)
                              have hdeq' : inDims = outDims := tensorDims_eq_of_not_bne_c2a hdeq.2
                              subst hdeq'
                              obtain ⟨txVal, htxEnv, htxSh, htxLog⟩ := htyped inId inLog inDims hinSh
                              obtain ⟨rLogSh, hRInSh, hRInFn⟩ := hAliasValid.2 inId inLog inDims hinSh
                              obtain ⟨rxVal, hrxLog, hrxEnv, hRPix⟩ := hRInFn txVal htxLog htxEnv
                              have hRInLt : resolveAlias aEnv inId < synthBase := hLookupLt _ rLogSh inDims hRInSh
                              simp only [lookupAll, htxEnv] at hlu
                              cases hlu
                              have hTxShOut : txVal.shape = outTy.shape.toList := htxSh.trans hLogEq
                              change evalCoreUnaryVal uop txVal outTy = some [tyVal] at hopEval
                              unfold evalCoreUnaryVal at hopEval
                              simp only [hBneFp16, Bool.false_eq_true, ↓reduceIte] at hopEval
                              split at hopEval
                              · cases hopEval
                              · rename_i outD' hOut'
                                have hOEq : outD' = inDims := Option.some.inj (hOut'.symm.trans hOutLog)
                                cases hOEq
                                rw [dite_eq_left_of_eq_true (eq_true hTxShOut)] at hopEval
                                have hNeLt : ∀ {a b : ValueId}, a < b → (a == b) = false :=
                                  fun h => beq_false_of_ne (Nat.ne_of_lt h)
                                let envBase := Env.set cEnvExt outId tyVal
                                have hRxExt1 : envBase (resolveAlias aEnv inId) = some rxVal := by
                                  dsimp only [envBase]
                                  rw [hExtAgree1 _ hRInLt, hPresS _ rLogSh inDims hRInSh]; exact hrxEnv
                                have hInLt0 : resolveAlias aEnv inId < nextSynthId := Nat.lt_of_lt_of_le hRInLt hBaseLe
                                have hOutLt0 : outId < nextSynthId := Nat.lt_of_lt_of_le hOutLt hBaseLe
                                cases hdu : coreUnaryToDagOp? uop with
                                | some dagOp =>
                                  simp only [hdu, Option.some.injEq, Prod.mk.injEq] at hext
                                  rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                  simp only [hdu, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                  refine ⟨envBase, Nat.le_refl _, hShapeLt', hall', hTyped', hCTyped',
                                    coreAliasEnvValid_step hAliasValid hfreshS hPresS (hPresShape inDims),
                                    coreMatStateValid_mono (Nat.le_refl _) (hPresShape inDims) (fun _ _ _ h => h) hPresSynth1 hMatValid,
                                    hExtAgree1, hPresS, hPresSynth1, hPresShape inDims, fun cn0 hm => ?_⟩
                                  simp only [List.mem_singleton] at hm; subst hm
                                  refine ⟨⟨rxVal, tyVal, hrxLog, htyLog, hRxExt1, by simp [envBase, Env.set], fun ch r col => by
                                      subst hopEval
                                      rw [tensorValToTensorLogical_tensorToTensorValLogical, hRPix ch r col]⟩,
                                    hOutLt0, fun _ => by simp [DagAneNode.outId, lookupLogicalShape], fun v hv => by
                                      simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                      exact ⟨hInLt0, fun _ => by rw [hPresShape inDims _ rLogSh inDims hRInSh]; rfl⟩⟩
                                | none =>
                                  simp only [hdu] at hext hopEval
                                  have hLt01 : nextSynthId < nextSynthId + 1 := Nat.lt_succ_self _
                                  have hLt12 : nextSynthId + 1 < nextSynthId + 2 := Nat.lt_succ_self _
                                  have hLt23 : nextSynthId + 2 < nextSynthId + 3 := Nat.lt_succ_self _
                                  have hLt02 : nextSynthId < nextSynthId + 2 := Nat.lt_trans hLt01 hLt12
                                  have hLt03 : nextSynthId < nextSynthId + 3 := Nat.lt_trans hLt02 hLt23
                                  have hLt13 : nextSynthId + 1 < nextSynthId + 3 := Nat.lt_trans hLt12 hLt23
                                  have hGe0 : synthBase ≤ nextSynthId := hBaseLe
                                  have hGe1 : synthBase ≤ nextSynthId + 1 := Nat.le_trans hBaseLe (Nat.le_succ _)
                                  have hGe2 : synthBase ≤ nextSynthId + 2 := Nat.le_trans hGe1 (Nat.le_succ _)
                                  cases uop with
                                  | log =>
                                    cases hLog2 : extractNeActOp? (.lut .log2) with
                                    | none => simp [hLog2] at hext
                                    | some log2Act =>
                                      simp only [hLog2, Option.some.injEq, Prod.mk.injEq] at hext
                                      rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                      simp only [hLog2, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                      let tv0 := tensorToTensorVal inDims fun ch r col =>
                                        evalDagUnaryOp (.neAct log2Act) (tensorValToTensorLogical inDims txVal htxLog ch r col)
                                      have hTv0Log : logicalToDims? tv0.shape = some inDims :=
                                        logicalToDims_of_4D houtPos
                                      let cEnvExt' := Env.set envBase nextSynthId tv0
                                      have hPresSyn' : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := fun v hlo hhi => by
                                        simp only [cEnvExt', Env.set, hNeLt hhi, Bool.false_eq_true, ↓reduceIte]
                                        exact hPresSynth1 v hlo hhi
                                      refine ⟨cEnvExt', Nat.le_succ _, hShapeLt', hall', hTyped', hCTyped',
                                        coreAliasEnvValid_step hAliasValid hfreshS hPresS (hPresShape inDims),
                                        coreMatStateValid_mono (Nat.le_succ _) (hPresShape inDims) (fun _ _ _ h => h) hPresSyn' hMatValid,
                                        (fun v hv => by
                                          simp only [cEnvExt', Env.set, hNeLt (Nat.lt_of_lt_of_le hv hGe0), Bool.false_eq_true, ↓reduceIte]
                                          exact hExtAgree1 v hv),
                                        hPresS, hPresSyn', hPresShape inDims, fun cn0 hm => ?_⟩
                                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                      rcases hm with rfl | rfl
                                      · refine ⟨⟨rxVal, tv0, hrxLog, hTv0Log, ?_, ?_, fun ch r col => by
                                            rw [tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos), hRPix ch r col]⟩,
                                          hLt01, fun hc => absurd hc (Nat.not_lt_of_ge hGe0), fun v hv => by
                                            simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                            exact ⟨Nat.lt_trans hInLt0 hLt01, fun _ => by rw [hPresShape inDims _ rLogSh inDims hRInSh]; rfl⟩⟩
                                        · simp only [cEnvExt', Env.set, hNeLt hInLt0, Bool.false_eq_true, ↓reduceIte]; exact hRxExt1
                                        · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                      · refine ⟨⟨tv0, tyVal, hTv0Log, htyLog, ?_, ?_, fun ch r col => by
                                            subst hopEval
                                            rw [tensorValToTensorLogical_tensorToTensorValLogical,
                                                tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos)]⟩,
                                          Nat.lt_trans hOutLt0 hLt01, fun _ => by simp [DagAneNode.outId, lookupLogicalShape], fun v hv => by
                                            simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                            exact ⟨hLt01, fun hc => absurd hc (Nat.not_lt_of_ge hGe0)⟩⟩
                                        · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                        · simp only [cEnvExt', envBase, Env.set, hNeLt hOutLt0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                  | softplus =>
                                    cases hExp : extractNeActOp? (.lut .exp) with
                                    | none => simp [hExp] at hext
                                    | some expAct =>
                                      cases hLog2 : extractNeActOp? (.lut .log2) with
                                      | none => simp [hExp, hLog2] at hext
                                      | some log2Act =>
                                        simp only [hExp, hLog2, Option.some.injEq, Prod.mk.injEq] at hext
                                        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                        simp only [hExp, hLog2, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                        let t0 : Tensor UInt16 inDims := fun ch r col =>
                                          evalDagUnaryOp (.neAct expAct) (tensorValToTensorLogical inDims txVal htxLog ch r col)
                                        let t1 : Tensor UInt16 inDims := fun ch r col =>
                                          evalDagUnaryOp (.peChain none (some f16PosOne) none) (t0 ch r col)
                                        let t2 : Tensor UInt16 inDims := fun ch r col =>
                                          evalDagUnaryOp (.neAct log2Act) (t1 ch r col)
                                        let tv0 := tensorToTensorVal inDims t0
                                        let tv1 := tensorToTensorVal inDims t1
                                        let tv2 := tensorToTensorVal inDims t2
                                        have hTv0Log : logicalToDims? tv0.shape = some inDims := logicalToDims_of_4D houtPos
                                        have hTv1Log : logicalToDims? tv1.shape = some inDims := logicalToDims_of_4D houtPos
                                        have hTv2Log : logicalToDims? tv2.shape = some inDims := logicalToDims_of_4D houtPos
                                        let cEnvExt' := Env.set (Env.set (Env.set envBase nextSynthId tv0) (nextSynthId + 1) tv1) (nextSynthId + 2) tv2
                                        have hInLt1 : resolveAlias aEnv inId < nextSynthId + 1 := Nat.lt_trans hInLt0 hLt01
                                        have hInLt2 : resolveAlias aEnv inId < nextSynthId + 2 := Nat.lt_trans hInLt1 hLt12
                                        have hInLt3 : resolveAlias aEnv inId < nextSynthId + 3 := Nat.lt_trans hInLt2 hLt23
                                        have hOutLt1 : outId < nextSynthId + 1 := Nat.lt_trans hOutLt0 hLt01
                                        have hOutLt2 : outId < nextSynthId + 2 := Nat.lt_trans hOutLt1 hLt12
                                        have hOutLt3 : outId < nextSynthId + 3 := Nat.lt_trans hOutLt2 hLt23
                                        have hPresSyn' : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := fun v hlo hhi => by
                                          simp only [cEnvExt', Env.set,
                                            hNeLt (Nat.lt_trans hhi hLt02),
                                            hNeLt (Nat.lt_trans hhi hLt01), hNeLt hhi, Bool.false_eq_true, ↓reduceIte]
                                          exact hPresSynth1 v hlo hhi
                                        refine ⟨cEnvExt', Nat.le_add_right _ _, hShapeLt', hall', hTyped', hCTyped',
                                          coreAliasEnvValid_step hAliasValid hfreshS hPresS (hPresShape inDims),
                                          coreMatStateValid_mono (Nat.le_add_right _ _) (hPresShape inDims) (fun _ _ _ h => h) hPresSyn' hMatValid,
                                          (fun v hv => by
                                            simp only [cEnvExt', Env.set,
                                              hNeLt (Nat.lt_of_lt_of_le hv hGe2),
                                              hNeLt (Nat.lt_of_lt_of_le hv hGe1),
                                              hNeLt (Nat.lt_of_lt_of_le hv hGe0), Bool.false_eq_true, ↓reduceIte]
                                            exact hExtAgree1 v hv),
                                          hPresS, hPresSyn', hPresShape inDims, fun cn0 hm => ?_⟩
                                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                        rcases hm with rfl | rfl | rfl | rfl
                                        · refine ⟨⟨rxVal, tv0, hrxLog, hTv0Log, ?_, ?_, fun ch r col => by
                                              rw [tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos), hRPix ch r col]⟩,
                                            hLt03, fun hc => absurd hc (Nat.not_lt_of_ge hGe0), fun v hv => by
                                              simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                              exact ⟨hInLt3, fun _ => by rw [hPresShape inDims _ rLogSh inDims hRInSh]; rfl⟩⟩
                                          · simp only [cEnvExt', Env.set, hNeLt hInLt2, hNeLt hInLt1, hNeLt hInLt0, Bool.false_eq_true, ↓reduceIte]; exact hRxExt1
                                          · simp only [cEnvExt', Env.set, hNeLt hLt02, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                        · refine ⟨⟨tv0, tv1, hTv0Log, hTv1Log, ?_, ?_, fun ch r col => by
                                              rw [tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos), tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos)]⟩,
                                            hLt13, fun hc => absurd hc (Nat.not_lt_of_ge hGe1), fun v hv => by
                                              simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                              exact ⟨hLt03, fun hc => absurd hc (Nat.not_lt_of_ge hGe0)⟩⟩
                                          · simp only [cEnvExt', Env.set, hNeLt hLt02, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                          · simp only [cEnvExt', Env.set, hNeLt hLt12, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                        · refine ⟨⟨tv1, tv2, hTv1Log, hTv2Log, ?_, ?_, fun ch r col => by
                                              rw [tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos), tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos)]⟩,
                                            hLt23, fun hc => absurd hc (Nat.not_lt_of_ge hGe2), fun v hv => by
                                              simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                              exact ⟨hLt13, fun hc => absurd hc (Nat.not_lt_of_ge hGe1)⟩⟩
                                          · simp only [cEnvExt', Env.set, hNeLt hLt12, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                          · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                        · refine ⟨⟨tv2, tyVal, hTv2Log, htyLog, ?_, ?_, fun ch r col => by
                                              subst hopEval
                                              rw [tensorValToTensorLogical_tensorToTensorValLogical,
                                                  tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos)]⟩,
                                            hOutLt3, fun _ => by simp [DagAneNode.outId, lookupLogicalShape], fun v hv => by
                                              simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                              exact ⟨hLt23, fun hc => absurd hc (Nat.not_lt_of_ge hGe2)⟩⟩
                                          · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                          · simp only [cEnvExt', envBase, Env.set, hNeLt hOutLt2, hNeLt hOutLt1, hNeLt hOutLt0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                  | abs | neg | square | scalarAdd _ | scalarSub _ | scalarRSub _ | scalarMul _ | scalarDiv _ | linearAct _ _ =>
                                    simp at hext
            · cases hev

private theorem extractCoreRtm_step
    {allowLogical : Bool}
    {synthBase nextSynthId nextSynthId' : ValueId}
    {sEnv sEnv' : CoreShapeEnv} {constEnv constEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState}
    {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    {cEnv cEnv' cEnvExt : Env UInt16}
    (hRtm : (∃ sh, nd.op = .reshape sh) ∨ (∃ perm, nd.op = .transpose perm) ∨
      (∃ trA trB sb, nd.op = .matmul trA trB sb))
    (hBaseLe : synthBase ≤ nextSynthId)
    (hNdLt : maxGraphNodeValueId nd < synthBase)
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    (hall : ∀ p ∈ sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w)
    (htyped : CoreEnvTyped sEnv cEnv)
    (hctyped : CoreConstEnvTyped constEnv cEnv)
    (hAliasValid : CoreAliasEnvValid sEnv aEnv cEnv)
    (hMatValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat)
    (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId nd = some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId'))
    (hev : evalNode coreFp16Sem cEnv nd = some cEnv') :
    ∃ cEnvExt' : Env UInt16,
      nextSynthId ≤ nextSynthId' ∧
      (∀ p ∈ sEnv', p.1 < synthBase) ∧
      (∀ p ∈ sEnv', 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
      CoreEnvTyped sEnv' cEnv' ∧
      CoreConstEnvTyped constEnv' cEnv' ∧
      CoreAliasEnvValid sEnv' aEnv' cEnv' ∧
      CoreMatStateValid synthBase nextSynthId' sEnv' constEnv' cEnvExt' mat' ∧
      (∀ v < synthBase, cEnvExt' v = cEnv' v) ∧
      (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → cEnv' v = cEnv v) ∧
      (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
      (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → lookupLogicalShape sEnv' v = some (logSh, d)) ∧
      (∀ cn ∈ cNodes1,
        CoreNodeSatisfied cEnvExt' cn ∧
        cn.outId < nextSynthId' ∧
        (cn.outId < synthBase → (lookupLogicalShape sEnv' cn.outId).isSome = true) ∧
        (∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupLogicalShape sEnv' v).isSome = true))) := by
  unfold extractCoreDagNode at hext
  cases houtList : nd.outputs.toList with
  | nil => simp [houtList] at hext
  | cons o0 orest =>
    cases orest with
    | cons _ _ => simp [houtList] at hext
    | nil =>
      rcases o0 with ⟨outId, outTy⟩
      simp only [houtList] at hext
      have hOutLt : outId < synthBase :=
        Nat.lt_of_le_of_lt (maxGraphNodeValueId_ge_out (by rw [houtList]; exact List.mem_cons_self ..)) hNdLt
      by_cases hfresh : ((lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome ||
          (lookupCoreQuant mat.qEnv outId).isSome) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hfresh)] at hext; cases hext
      · rw [ite_eq_right_of_eq_false (h := eq_false hfresh)] at hext
        simp only [Bool.or_eq_true, not_or] at hfresh
        have hfreshS : lookupLogicalShape sEnv outId = none := by
          cases hl : lookupLogicalShape sEnv outId with | none => rfl | some _ => simp [hl] at hfresh
        have hfreshC : lookupCoreConst constEnv outId = none := by
          cases hl : lookupCoreConst constEnv outId with | none => rfl | some _ => simp [hl] at hfresh
        unfold evalNode at hev
        cases hlu : lookupAll cEnv nd.inputs.toList with
        | none => simp [hlu] at hev
        | some inVals =>
          simp only [hlu, houtList, List.map_cons, List.map_nil] at hev
          cases hopEval : coreFp16Sem.evalOp nd.op inVals [outTy] with
          | none => simp [hopEval] at hev
          | some outVals =>
            simp only [hopEval] at hev
            split at hev
            · rename_i hsm
              cases hev
              have houtValsLen := coreFp16Sem.evalOp_len nd.op inVals [outTy] outVals hopEval
              cases outVals with
              | nil => simp at houtValsLen
              | cons tyVal restOut =>
                cases restOut with
                | cons _ _ => simp at houtValsLen
                | nil =>
                  simp only [shapesMatch, Bool.and_true] at hsm
                  have htyShRaw : tyVal.shape = outTy.shape.toList := list_eq_of_beq hsm
                  let outLog := outTy.shape.toList
                  have hPresS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                      Env.set cEnv outId tyVal v = cEnv v := by
                    intro v logSh d hlv; unfold Env.set
                    have hne : (v == outId) = false := by
                      cases hbv : (v == outId) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hbv; subst heq; rw [hfreshS] at hlv; cases hlv
                    simp [hne]
                  have hPresC : ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
                      Env.set cEnv outId tyVal v = cEnv v := by
                    intro v sh ws hlv; unfold Env.set
                    have hne : (v == outId) = false := by
                      cases hbv : (v == outId) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hbv; subst heq; rw [hfreshC] at hlv; cases hlv
                    simp [hne]
                  have hLookupLt : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → v < synthBase := by
                    intro v logSh d hlv
                    obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hlv
                    rw [← hpid]; exact hShapeLt p hp
                  have hPresShape : ∀ (outDims : TensorDims) v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                      lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d) := by
                    intro outDims v logSh d hlv
                    have hne : (outId == v) = false := by
                      cases hb : (outId == v) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hb; subst heq; rw [hfreshS] at hlv; cases hlv
                    unfold lookupLogicalShape; simp [hne, hlv]
                  have hExtAgree1 : ∀ v < synthBase,
                      Env.set cEnvExt outId tyVal v = Env.set cEnv outId tyVal v := by
                    intro v hv; unfold Env.set
                    by_cases heq : v == outId
                    · simp [heq]
                    · simp [heq, hExtAgree v hv]
                  have hPresSynth1 : ∀ v, synthBase ≤ v → v < nextSynthId →
                      Env.set cEnvExt outId tyVal v = cEnvExt v := by
                    intro v hlo _; unfold Env.set
                    have hne : (v == outId) = false :=
                      beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo))
                    simp [hne]
                  have finishSingle :
                      ∀ (outDims : TensorDims) (cn : DagAneNode),
                        (0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) →
                        logicalToDims? tyVal.shape = some outDims →
                        cn.outId = outId →
                        CoreNodeSatisfied (Env.set cEnv outId tyVal) cn →
                        (∀ v ∈ cn.inIds, (lookupLogicalShape sEnv v).isSome = true) →
                        ∃ cEnvExt' : Env UInt16,
                          nextSynthId ≤ nextSynthId ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase) ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
                          CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) ∧
                          CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) ∧
                          CoreAliasEnvValid ((outId, outLog, outDims) :: sEnv) aEnv (Env.set cEnv outId tyVal) ∧
                          CoreMatStateValid synthBase nextSynthId ((outId, outLog, outDims) :: sEnv) constEnv cEnvExt' mat ∧
                          (∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v) ∧
                          (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                            lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d)) ∧
                          (∀ cn0 ∈ [cn],
                            CoreNodeSatisfied cEnvExt' cn0 ∧
                            cn0.outId < nextSynthId ∧
                            (cn0.outId < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) cn0.outId).isSome = true) ∧
                            (∀ v ∈ cn0.inIds, v < nextSynthId ∧
                              (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true))) := by
                    intro outDims cn houtPos htyLog hCnOut hSat hInSome
                    have hShapeLt' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact hOutLt
                      · exact hShapeLt p hm'
                    have hall' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact houtPos
                      · exact hall p hm'
                    have hTyped' : CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                      intro v lsh d hlv; unfold lookupLogicalShape at hlv
                      by_cases heq : outId == v
                      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                        rcases hlv with ⟨rfl, rfl⟩
                        have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                        exact ⟨tyVal, by simp [Env.set], htyShRaw, htyLog⟩
                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                        rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv
                    have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                      rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                    refine ⟨Env.set cEnvExt outId tyVal, Nat.le_refl _, hShapeLt', hall', hTyped', hCTyped',
                      coreAliasEnvValid_step hAliasValid hfreshS hPresS (hPresShape outDims),
                      coreMatStateValid_mono (Nat.le_refl _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynth1 hMatValid,
                      hExtAgree1, hPresS, hPresSynth1, hPresShape outDims, ?_⟩
                    intro cn0 hmem; simp only [List.mem_singleton] at hmem; subst hmem
                    refine ⟨coreNodeSatisfied_of_agree hSat (hExtAgree1 _ (hCnOut ▸ hOutLt)) (fun v hv => by
                        have hs := hInSome v hv
                        cases hlv : lookupLogicalShape sEnv v with
                        | none => simp [hlv] at hs
                        | some entry => exact hExtAgree1 v (hLookupLt v entry.1 entry.2 hlv)),
                      Nat.lt_of_lt_of_le (hCnOut ▸ hOutLt) hBaseLe,
                      fun _ => by rw [hCnOut]; simp [lookupLogicalShape], fun v hv => ?_⟩
                    have hs := hInSome v hv
                    cases hlv : lookupLogicalShape sEnv v with
                    | none => simp [hlv] at hs
                    | some entry =>
                      have hvLt := hLookupLt v entry.1 entry.2 hlv
                      exact ⟨Nat.lt_of_lt_of_le hvLt hBaseLe, fun _ => by rw [hPresShape outDims v entry.1 entry.2 hlv]; rfl⟩
                  have finishAlias :
                      ∀ (inId : ValueId) (inLog : List Nat) (outDims : TensorDims) (txVal : TensorVal UInt16),
                        (0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) →
                        lookupLogicalShape sEnv inId = some (inLog, outDims) →
                        cEnv inId = some txVal →
                        (hInLog : logicalToDims? txVal.shape = some outDims) →
                        (hOutLog : logicalToDims? tyVal.shape = some outDims) →
                        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
                          tensorValToTensorLogical outDims tyVal hOutLog ch r col =
                            tensorValToTensorLogical outDims txVal hInLog ch r col) →
                        ∃ cEnvExt' : Env UInt16,
                          nextSynthId ≤ nextSynthId ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase) ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
                          CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) ∧
                          CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) ∧
                          CoreAliasEnvValid ((outId, outLog, outDims) :: sEnv) ((outId, resolveAlias aEnv inId) :: aEnv) (Env.set cEnv outId tyVal) ∧
                          CoreMatStateValid synthBase nextSynthId ((outId, outLog, outDims) :: sEnv) constEnv cEnvExt' mat ∧
                          (∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v) ∧
                          (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                            lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d)) ∧
                          (∀ cn0 ∈ ([] : List DagAneNode),
                            CoreNodeSatisfied cEnvExt' cn0 ∧
                            cn0.outId < nextSynthId ∧
                            (cn0.outId < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) cn0.outId).isSome = true) ∧
                            (∀ v ∈ cn0.inIds, v < nextSynthId ∧
                              (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true))) := by
                    intro inId inLog outDims txVal houtPos hInSh hInEnv hInLog htyLog hPix
                    have hShapeLt' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact hOutLt
                      · exact hShapeLt p hm'
                    have hall' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact houtPos
                      · exact hall p hm'
                    have hTyped' : CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                      intro v lsh d hlv; unfold lookupLogicalShape at hlv
                      by_cases heq : outId == v
                      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                        rcases hlv with ⟨rfl, rfl⟩
                        have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                        exact ⟨tyVal, by simp [Env.set], htyShRaw, htyLog⟩
                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                        rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv
                    have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                      rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                    exact ⟨Env.set cEnvExt outId tyVal, Nat.le_refl _, hShapeLt', hall', hTyped', hCTyped',
                      coreAliasEnvValid_alias hAliasValid hInSh hInEnv hInLog htyLog hPix hPresS (hPresShape outDims),
                      coreMatStateValid_mono (Nat.le_refl _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynth1 hMatValid,
                      hExtAgree1, hPresS, hPresSynth1, hPresShape outDims, fun _ hm => by cases hm⟩
                  rcases hRtm with ⟨targetShape, hOp⟩ | ⟨perm, hOp⟩ | ⟨trA, trB, scaleBits, hOp⟩
                  · simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · cases hOutD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
                      | none => simp [hOutD] at hext
                      | some outDims =>
                        simp only [hOutD] at hext
                        have hOutLog : logicalToDims? outTy.shape.toList = some outDims :=
                          outDims?_to_logicalToDims hOutD
                        have houtPos := logicalToDims_pos hOutLog
                        have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
                        cases hInL : nd.inputs.toList with
                        | nil => simp [hInL] at hext
                        | cons inId rIn =>
                          cases rIn with
                          | cons _ _ => simp [hInL] at hext
                          | nil =>
                            simp only [hInL] at hext hlu
                            cases hlsIn : lookupLogicalShape sEnv inId with
                            | none => simp [hlsIn] at hext
                            | some inEntry =>
                              rcases inEntry with ⟨inLog, inDims⟩
                              simp only [hlsIn] at hext
                              split at hext
                              · rename_i hCond
                                simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                                have hCntEq : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w := hCond.2
                                obtain ⟨txVal, hTxEnv, hTxSh, hTxLog⟩ := htyped inId inLog inDims hlsIn
                                obtain ⟨rLogSh, hRInSh, hRInFn⟩ := hAliasValid.2 inId inLog inDims hlsIn
                                obtain ⟨rxVal, hrxLog, hRxEnv, hRPix⟩ := hRInFn txVal hTxLog hTxEnv
                                have hinPos := logicalToDims_pos hTxLog
                                simp only [lookupAll, hTxEnv] at hlu
                                cases hlu
                                have hEvalResh : evalReshape targetShape txVal = some tyVal := by
                                  simp only [coreFp16Sem, mkCoreSemantics] at hopEval
                                  cases hr : evalReshape targetShape txVal with
                                  | none => simp [hr] at hopEval
                                  | some t => simp [hr] at hopEval; exact congrArg some hopEval
                                have hPix := evalReshape_pixel_eq hinPos hCntEq hTxLog htyLog hEvalResh
                                by_cases hNoOp : (outDims == inDims) = true
                                · simp only [hNoOp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
                                  rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                  have hDimEq : outDims = inDims := tensorDims_eq_of_beq hNoOp
                                  subst hDimEq
                                  refine finishAlias inId inLog outDims txVal houtPos hlsIn hTxEnv hTxLog htyLog fun ch r col => ?_
                                  rw [hPix ch r col]
                                  have hhwPos : 0 < outDims.h * outDims.w := Nat.mul_pos houtPos.2.1 houtPos.2.2
                                  have hremLt : r.val * outDims.w + col.val < outDims.h * outDims.w := by
                                    have h2 : (r.val + 1) * outDims.w ≤ outDims.h * outDims.w := Nat.mul_le_mul_right _ r.isLt
                                    rw [Nat.add_mul, Nat.one_mul] at h2; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt _) h2
                                  have hflatEq : (ch.val * outDims.h + r.val) * outDims.w + col.val = (r.val * outDims.w + col.val) + ch.val * (outDims.h * outDims.w) := by
                                    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm]
                                  have hDiv1 : ((ch.val * outDims.h + r.val) * outDims.w + col.val) / (outDims.h * outDims.w) = ch.val := by
                                    rw [hflatEq, Nat.add_mul_div_right _ _ hhwPos, Nat.div_eq_of_lt hremLt, Nat.zero_add]
                                  have hMod1 : ((ch.val * outDims.h + r.val) * outDims.w + col.val) % (outDims.h * outDims.w) = r.val * outDims.w + col.val := by
                                    rw [hflatEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremLt]
                                  have hDiv2 : (r.val * outDims.w + col.val) / outDims.w = r.val := by
                                    rw [Nat.add_comm, Nat.add_mul_div_right _ _ houtPos.2.2, Nat.div_eq_of_lt col.isLt, Nat.zero_add]
                                  have hMod2 : (r.val * outDims.w + col.val) % outDims.w = col.val := by
                                    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt col.isLt]
                                  dsimp only [tensorValToTensorLogical]; congr 1; apply Fin.ext
                                  simp only [flatIdx4D, hDiv1, hMod1, hDiv2, hMod2]
                                · simp only [hNoOp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
                                  rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                  exact finishSingle outDims (.reshape (resolveAlias aEnv inId) outId inDims outDims false) houtPos htyLog rfl
                                    ⟨hinPos, hCntEq, rxVal, tyVal, hrxLog, htyLog,
                                      by rw [hPresS _ rLogSh inDims hRInSh]; exact hRxEnv,
                                      by simp [Env.set], fun ch r col => by
                                        simp only [Bool.false_eq_true, ↓reduceIte]
                                        rw [hPix ch r col, ← hRPix]⟩
                                    (fun v hv => by simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv; simp [hRInSh])
                              · cases hext
                  · simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · cases hOutD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
                      | none => simp [hOutD] at hext
                      | some outDims =>
                        simp only [hOutD] at hext
                        have hOutLog : logicalToDims? outTy.shape.toList = some outDims :=
                          outDims?_to_logicalToDims hOutD
                        have houtPos := logicalToDims_pos hOutLog
                        have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
                        cases hInL : nd.inputs.toList with
                        | nil => simp [hInL] at hext
                        | cons inId rIn =>
                          cases rIn with
                          | cons _ _ => simp [hInL] at hext
                          | nil =>
                            simp only [hInL] at hext hlu
                            cases hlsIn : lookupLogicalShape sEnv inId with
                            | none => simp [hlsIn] at hext
                            | some inEntry =>
                              rcases inEntry with ⟨inLog, inDims⟩
                              simp only [hlsIn] at hext
                              obtain ⟨txVal, hTxEnv, hTxSh, hTxLog⟩ := htyped inId inLog inDims hlsIn
                              obtain ⟨rLogSh, hRInSh, hRInFn⟩ := hAliasValid.2 inId inLog inDims hlsIn
                              obtain ⟨rxVal, hrxLog, hRxEnv, hRPix⟩ := hRInFn txVal hTxLog hTxEnv
                              simp only [lookupAll, hTxEnv] at hlu
                              cases hlu
                              have hEvalTr : evalTranspose perm txVal = some tyVal := by
                                simp only [coreFp16Sem, mkCoreSemantics] at hopEval
                                cases ht : evalTranspose perm txVal with
                                | none => simp [ht] at hopEval
                                | some t => simp [ht] at hopEval; exact congrArg some hopEval
                              -- Split on `(inLog, outTy.shape.toList)` matching `extractCoreDagNode`
                              split at hext
                              · -- 2D `[1, cIn] -> [1, cOut]` identity transpose `#[0, 1]`
                                rename_i cIn cOut hOutLogEq
                                split at hext
                                · rename_i hCond
                                  simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                  rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                                  rcases hCond with ⟨hPermEq, hLogEq⟩
                                  subst hPermEq
                                  have hDimEq : outDims = inDims := by
                                    have h1 : logicalToDims? [1, cOut] = some outDims := hOutLogEq ▸ hOutLog
                                    have h2 : logicalToDims? [1, cIn] = some inDims := hTxSh ▸ hTxLog
                                    rw [hLogEq, hOutLogEq] at h2
                                    exact Option.some.inj (h1.symm.trans h2)
                                  subst hDimEq
                                  have hCInEq : outDims = { c := cOut, h := 1, w := 1 } :=
                                    (logicalToDims_2d_inv (hOutLogEq ▸ hOutLog)).1
                                  have hx2 : txVal.shape = [1, cOut] := by rw [hTxSh, hLogEq, hOutLogEq]
                                  have hy2 : tyVal.shape = [1, cOut] := htyShRaw.trans hOutLogEq
                                  refine finishAlias inId [1, cIn] outDims txVal houtPos hlsIn hTxEnv hTxLog htyLog fun ch r col => ?_
                                  subst hCInEq
                                  exact evalTranspose_2d_id_pixel_eq hx2 hy2 hTxLog htyLog hEvalTr ch r col
                                · cases hext
                              · -- 3D `[h0, r0, c0] -> [hO, rO, cO]`
                                rename_i h0 r0 c0 hO rO cO hOutLogEq
                                by_cases hId3 : (perm == #[0, 1, 2] && [h0, r0, c0] == outTy.shape.toList) = true
                                · simp only [hId3, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
                                  rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hId3
                                  rcases hId3 with ⟨hPermEq, hLogEq⟩
                                  subst hPermEq
                                  have hDimEq : outDims = inDims := by
                                    have h1 : logicalToDims? [hO, rO, cO] = some outDims := hOutLogEq ▸ hOutLog
                                    have h2 : logicalToDims? [h0, r0, c0] = some inDims := hTxSh ▸ hTxLog
                                    rw [hLogEq, hOutLogEq] at h2
                                    exact Option.some.inj (h1.symm.trans h2)
                                  subst hDimEq
                                  have h3DEq : outDims = { c := hO * rO, h := 1, w := cO } :=
                                    (logicalToDims_3d_inv (hOutLogEq ▸ hOutLog)).1
                                  have hx3 : txVal.shape = [hO, rO, cO] := by rw [hTxSh, hLogEq, hOutLogEq]
                                  have hy3 : tyVal.shape = [hO, rO, cO] := htyShRaw.trans hOutLogEq
                                  refine finishAlias inId [h0, r0, c0] outDims txVal houtPos hlsIn hTxEnv hTxLog htyLog fun ch r col => ?_
                                  subst h3DEq
                                  exact evalTranspose_3d_id_pixel_eq hx3 hy3 hTxLog htyLog hEvalTr ch r col
                                · simp only [hId3, Bool.false_eq_true, ↓reduceIte] at hext
                                  by_cases hSwap : (perm == #[0, 2, 1] && hO == h0 && rO == c0 && cO == r0) = true
                                  · simp only [hSwap, ↓reduceIte] at hext
                                    simp only [Bool.and_eq_true, beq_iff_eq] at hSwap
                                    rcases hSwap with ⟨⟨⟨rfl, hHEq⟩, hREq⟩, hCEq⟩
                                    rw [hHEq, hREq, hCEq] at hOutLogEq
                                    obtain ⟨hInDimsEq, hH0Pos, hR0Pos, hC0Pos⟩ := logicalToDims_3d_inv (hTxSh ▸ hTxLog)
                                    have hOutDimsEq : outDims = { c := h0 * c0, h := 1, w := r0 } :=
                                      (logicalToDims_3d_inv (hOutLogEq ▸ hOutLog)).1
                                    have hx3 : txVal.shape = [h0, r0, c0] := hTxSh
                                    have hy3 : tyVal.shape = [h0, c0, r0] := htyShRaw.trans hOutLogEq
                                    by_cases hH1 : (h0 == 1) = true
                                    · simp only [hH1, ↓reduceIte] at hext
                                      have hH01 : h0 = 1 := beq_iff_eq.mp hH1
                                      subst hH01
                                      split at hext
                                      · simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                        have hInD1 : inDims = { c := r0, h := 1, w := c0 } := by simpa [Nat.one_mul] using hInDimsEq
                                        have hOutD1 : outDims = { c := c0, h := 1, w := r0 } := by simpa [Nat.one_mul] using hOutDimsEq
                                        refine finishSingle outDims (.transpose (resolveAlias aEnv inId) outId inDims outDims #[0, 3, 2, 1]) houtPos htyLog rfl ?_ ?_
                                        · refine ⟨rxVal, tyVal, hrxLog, htyLog,
                                            by rw [hPresS _ rLogSh inDims hRInSh]; exact hRxEnv,
                                            by simp [Env.set], fun ch r col => ?_⟩
                                          subst hInD1 hOutD1
                                          have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
                                          have h1 : transposeReadCoord #[0, 3, 2, 1] ch.val r.val col.val 1 = col.val := rfl
                                          have h2 : transposeReadCoord #[0, 3, 2, 1] ch.val r.val col.val 2 = r.val := rfl
                                          have h3 : transposeReadCoord #[0, 3, 2, 1] ch.val r.val col.val 3 = ch.val := rfl
                                          have hBnd : col.val < r0 ∧ r.val < 1 ∧ ch.val < c0 := ⟨col.isLt, r.isLt, ch.isLt⟩
                                          simp only [h1, h2, h3, hBnd, and_self, ↓reduceDIte]
                                          have hTr := evalTranspose_3d_021_pixel_eq hx3 hy3
                                            (by simpa [Nat.one_mul] using hTxLog)
                                            (by simpa [Nat.one_mul] using htyLog)
                                            hEvalTr ⟨0, Nat.zero_lt_one⟩ ch col
                                          simp only [Nat.zero_mul, Nat.zero_add] at hTr
                                          have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext hr0
                                          rw [hRPix]
                                          subst hrEq
                                          exact hTr
                                        · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                          subst hv; simp [hRInSh]
                                      · cases hext
                                    · simp only [hH1, Bool.false_eq_true, ↓reduceIte] at hext
                                      split at hext
                                      · simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                        let sh4In : TensorDims := { c := h0, h := r0, w := c0 }
                                        let sh4Out : TensorDims := { c := h0, h := c0, w := r0 }
                                        have hPosSh4In : 0 < sh4In.c ∧ 0 < sh4In.h ∧ 0 < sh4In.w := ⟨hH0Pos, hR0Pos, hC0Pos⟩
                                        have hPosSh4Out : 0 < sh4Out.c ∧ 0 < sh4Out.h ∧ 0 < sh4Out.w := ⟨hH0Pos, hC0Pos, hR0Pos⟩
                                        let tV1 : Tensor UInt16 sh4In := fun bi ri ci =>
                                          tensorValToTensorLogical inDims rxVal hrxLog
                                            ⟨bi.val * r0 + ri.val, by
                                              rw [hInDimsEq]; dsimp only
                                              have hri : ri.val < r0 := ri.isLt
                                              have h1 : (bi.val + 1) * r0 ≤ h0 * r0 := Nat.mul_le_mul_right r0 bi.isLt
                                              rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
                                            ⟨0, by rw [hInDimsEq]; exact Nat.zero_lt_one⟩
                                            ⟨ci.val, by rw [hInDimsEq]; exact ci.isLt⟩
                                        let tV2 : Tensor UInt16 sh4Out := fun bi ci ri => tV1 bi ri ci
                                        let tv1 : TensorVal UInt16 := tensorToTensorVal sh4In tV1
                                        let tv2 : TensorVal UInt16 := tensorToTensorVal sh4Out tV2
                                        have hTv1Log : logicalToDims? tv1.shape = some sh4In := logicalToDims_of_4D hPosSh4In
                                        have hTv2Log : logicalToDims? tv2.shape = some sh4Out := logicalToDims_of_4D hPosSh4Out
                                        let envBase := Env.set cEnvExt outId tyVal
                                        let cEnvExt' := Env.set (Env.set envBase nextSynthId tv1) (nextSynthId + 1) tv2
                                        have hNeLt : ∀ {a b : ValueId}, a < b → (a == b) = false :=
                                          fun h => beq_false_of_ne (Nat.ne_of_lt h)
                                        have hRInLt : resolveAlias aEnv inId < synthBase := hLookupLt _ rLogSh inDims hRInSh
                                        have hInLt0 : resolveAlias aEnv inId < nextSynthId := Nat.lt_of_lt_of_le hRInLt hBaseLe
                                        have hOutLt0 : outId < nextSynthId := Nat.lt_of_lt_of_le hOutLt hBaseLe
                                        have hLt01 : nextSynthId < nextSynthId + 1 := Nat.lt_succ_self _
                                        have hLt12 : nextSynthId + 1 < nextSynthId + 2 := Nat.lt_succ_self _
                                        have hLt02 : nextSynthId < nextSynthId + 2 := Nat.lt_trans hLt01 hLt12
                                        have hGe0 : synthBase ≤ nextSynthId := hBaseLe
                                        have hGe1 : synthBase ≤ nextSynthId + 1 := Nat.le_trans hBaseLe (Nat.le_succ _)
                                        have hRxExt1 : envBase (resolveAlias aEnv inId) = some rxVal := by
                                          dsimp only [envBase]
                                          rw [hExtAgree1 _ hRInLt, hPresS _ rLogSh inDims hRInSh]; exact hRxEnv
                                        have hShapeLt' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase := fun p hm => by
                                          rcases List.mem_cons.mp hm with rfl | hm'
                                          · exact hOutLt
                                          · exact hShapeLt p hm'
                                        have hall' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w := fun p hm => by
                                          rcases List.mem_cons.mp hm with rfl | hm'
                                          · exact houtPos
                                          · exact hall p hm'
                                        have hTyped' : CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                                          intro v lsh d hlv; unfold lookupLogicalShape at hlv
                                          by_cases heq : outId == v
                                          · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                                            rcases hlv with ⟨rfl, rfl⟩
                                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                                            exact ⟨tyVal, by simp [Env.set], htyShRaw, htyLog⟩
                                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                                            rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv
                                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                                        have hPresSyn' : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := fun v hlo hhi => by
                                          simp only [cEnvExt', Env.set, hNeLt (Nat.lt_trans hhi hLt01), hNeLt hhi, Bool.false_eq_true, ↓reduceIte]
                                          exact hPresSynth1 v hlo hhi
                                        refine ⟨cEnvExt', Nat.le_add_right _ _, hShapeLt', hall', hTyped', hCTyped',
                                          coreAliasEnvValid_step hAliasValid hfreshS hPresS (hPresShape outDims),
                                          coreMatStateValid_mono (Nat.le_add_right _ _) (hPresShape outDims) (fun _ _ _ h => h) hPresSyn' hMatValid,
                                          (fun v hv => by
                                            simp only [cEnvExt', Env.set,
                                              hNeLt (Nat.lt_of_lt_of_le hv hGe1),
                                              hNeLt (Nat.lt_of_lt_of_le hv hGe0), Bool.false_eq_true, ↓reduceIte]
                                            exact hExtAgree1 v hv),
                                          hPresS, hPresSyn', hPresShape outDims, fun cn0 hm => ?_⟩
                                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                        rcases hm with rfl | rfl | rfl
                                        · -- Node 1: reshape rIn -> v1 ({h0*r0, 1, c0} -> {h0, r0, c0})
                                          have hinPos := logicalToDims_pos hTxLog
                                          refine ⟨?_, hLt02, fun hc => absurd hc (Nat.not_lt_of_ge hGe0), fun v hv => by
                                            simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                            exact ⟨Nat.lt_trans hInLt0 hLt02, fun _ => by rw [hPresShape outDims _ rLogSh inDims hRInSh]; rfl⟩⟩
                                          refine ⟨hinPos, by rw [hInDimsEq]; dsimp only [sh4In]; simp [Nat.mul_one],
                                            rxVal, tv1, hrxLog, hTv1Log,
                                            by simp only [cEnvExt', Env.set, hNeLt (Nat.lt_trans hInLt0 hLt01), hNeLt hInLt0, Bool.false_eq_true, ↓reduceIte]; exact hRxExt1,
                                            by simp only [cEnvExt', Env.set, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte],
                                            fun bi ri ci => ?_⟩
                                          simp only [Bool.false_eq_true, ↓reduceIte]
                                          rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hPosSh4In)]
                                          dsimp only [tV1]
                                          have hDiv1 : ((bi.val * r0 + ri.val) * c0 + ci.val) / (inDims.h * inDims.w) = bi.val * r0 + ri.val := by
                                            rw [hInDimsEq]; dsimp only; rw [Nat.one_mul, Nat.add_comm, Nat.add_mul_div_right _ _ hC0Pos, Nat.div_eq_of_lt ci.isLt, Nat.zero_add]
                                          have hMod1 : ((bi.val * r0 + ri.val) * c0 + ci.val) % (inDims.h * inDims.w) = ci.val := by
                                            rw [hInDimsEq]; dsimp only; rw [Nat.one_mul, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ci.isLt]
                                          have hDiv2 : ci.val / inDims.w = 0 := by rw [hInDimsEq]; exact Nat.div_eq_of_lt ci.isLt
                                          have hMod2 : ci.val % inDims.w = ci.val := by rw [hInDimsEq]; exact Nat.mod_eq_of_lt ci.isLt
                                          dsimp only [tensorValToTensorLogical]; congr 1; apply Fin.ext
                                          simp only [flatIdx4D, sh4In, hDiv1, hMod1, hDiv2, hMod2]
                                        · -- Node 2: transpose v1 -> v2 ({h0, r0, c0} -> {h0, c0, r0}, #[0, 1, 3, 2])
                                          refine ⟨?_, hLt12, fun hc => absurd hc (Nat.not_lt_of_ge hGe1), fun v hv => by
                                            simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                            exact ⟨hLt02, fun hc => absurd hc (Nat.not_lt_of_ge hGe0)⟩⟩
                                          refine ⟨tv1, tv2, hTv1Log, hTv2Log,
                                            by simp only [cEnvExt', Env.set, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte],
                                            by simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte],
                                            fun bi ci ri => ?_⟩
                                          rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hPosSh4Out), tensorValToTensorLogical_tensorToTensorVal (hPos := hPosSh4In)]
                                          have h1 : transposeReadCoord #[0, 1, 3, 2] bi.val ci.val ri.val 1 = bi.val := rfl
                                          have h2 : transposeReadCoord #[0, 1, 3, 2] bi.val ci.val ri.val 2 = ri.val := rfl
                                          have h3 : transposeReadCoord #[0, 1, 3, 2] bi.val ci.val ri.val 3 = ci.val := rfl
                                          have hBnd : bi.val < h0 ∧ ri.val < r0 ∧ ci.val < c0 := ⟨bi.isLt, ri.isLt, ci.isLt⟩
                                          simp only [h1, h2, h3, hBnd, and_self, ↓reduceDIte, tV2]
                                        · -- Node 3: reshape v2 -> outId ({h0, c0, r0} -> {h0*c0, 1, r0})
                                          refine ⟨?_, Nat.lt_trans hOutLt0 hLt02, fun _ => by simp [DagAneNode.outId, lookupLogicalShape], fun v hv => by
                                            simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                            exact ⟨hLt12, fun hc => absurd hc (Nat.not_lt_of_ge hGe1)⟩⟩
                                          refine ⟨hPosSh4Out, by rw [hOutDimsEq]; dsimp only [sh4Out]; simp [Nat.mul_one],
                                            tv2, tyVal, hTv2Log, htyLog,
                                            by simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte],
                                            by simp only [cEnvExt', envBase, Env.set, hNeLt (Nat.lt_trans hOutLt0 hLt01), hNeLt hOutLt0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte],
                                            fun ch r col => ?_⟩
                                          simp only [Bool.false_eq_true, ↓reduceIte]
                                          rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hPosSh4Out)]
                                          have hOutC : outDims.c = h0 * c0 := congrArg TensorDims.c hOutDimsEq
                                          have hOutH : outDims.h = 1 := congrArg TensorDims.h hOutDimsEq
                                          have hOutW : outDims.w = r0 := congrArg TensorDims.w hOutDimsEq
                                          have hr0 : r.val = 0 := by have := r.isLt; omega
                                          have hChLt : ch.val < h0 * c0 := by have := ch.isLt; omega
                                          have hColLt : col.val < r0 := by have := col.isLt; omega
                                          have hbi : ch.val / c0 < h0 := Nat.div_lt_of_lt_mul (Nat.mul_comm h0 c0 ▸ hChLt)
                                          have hci : ch.val % c0 < c0 := Nat.mod_lt _ hC0Pos
                                          have hRec : ch.val / c0 * c0 + ch.val % c0 = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
                                          have hcrPos : 0 < c0 * r0 := Nat.mul_pos hC0Pos hR0Pos
                                          have hRemLt : ch.val % c0 * r0 + col.val < c0 * r0 := by
                                            have h1 : (ch.val % c0 + 1) * r0 ≤ c0 * r0 := Nat.mul_le_mul_right r0 hci
                                            rw [Nat.add_mul, Nat.one_mul] at h1; omega
                                          have hFlatEq : (ch.val * outDims.h + r.val) * outDims.w + col.val =
                                              (ch.val % c0 * r0 + col.val) + (ch.val / c0) * (c0 * r0) := by
                                            have h1 : ch.val * outDims.h = ch.val := by rw [hOutH, Nat.mul_one]
                                            have h2 : ch.val * outDims.w = ch.val * r0 := by rw [hOutW]
                                            conv => lhs; rw [h1, hr0, Nat.add_zero, h2, ← hRec, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm]
                                          have hDiv1 : ((ch.val * outDims.h + r.val) * outDims.w + col.val) / (c0 * r0) = ch.val / c0 := by
                                            rw [hFlatEq, Nat.add_mul_div_right _ _ hcrPos, Nat.div_eq_of_lt hRemLt, Nat.zero_add]
                                          have hMod1 : ((ch.val * outDims.h + r.val) * outDims.w + col.val) % (c0 * r0) = ch.val % c0 * r0 + col.val := by
                                            rw [hFlatEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hRemLt]
                                          have hDiv2 : (ch.val % c0 * r0 + col.val) / r0 = ch.val % c0 := by
                                            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR0Pos, Nat.div_eq_of_lt hColLt, Nat.zero_add]
                                          have hMod2 : (ch.val % c0 * r0 + col.val) % r0 = col.val := by
                                            rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hColLt]
                                          dsimp only [sh4Out, tV2, tV1]
                                          simp only [hDiv1, hMod1, hDiv2, hMod2]
                                          rw [hRPix]
                                          have hTr := evalTranspose_3d_021_pixel_eq hx3 hy3
                                            (hInDimsEq ▸ hTxLog) (hOutDimsEq ▸ htyLog)
                                            hEvalTr ⟨ch.val / c0, hbi⟩ ⟨ch.val % c0, hci⟩ ⟨col.val, hColLt⟩
                                          subst hInDimsEq hOutDimsEq
                                          have hChEq : (⟨ch.val / c0 * c0 + ch.val % c0, by omega⟩ : Fin (h0 * c0)) = ch := Fin.ext hRec
                                          have hREq : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = r := Fin.ext hr0.symm
                                          simpa [hChEq, hREq] using hTr
                                      · cases hext
                                  · simp [hSwap] at hext
                              · -- 4D `[1, _, _, _] -> [1, _, _, _]`
                                rename_i cIn hIn wIn cOut hOut wOut hOutLogEq
                                split at hext
                                · rename_i hCond
                                  simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                                  rcases hCond with ⟨⟨⟨⟨⟨hSz, h0⟩, hV⟩, hOc⟩, hOh⟩, hOw⟩
                                  have hTxSh4D : txVal.shape = [1, inDims.c, inDims.h, inDims.w] := by
                                    have hInD := (logicalToDims_4d_inv (hTxSh ▸ hTxLog)).1
                                    rw [hTxSh, hInD]
                                  have htySh4D : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := by
                                    have hOutD := (logicalToDims_4d_inv (hOutLogEq ▸ hOutLog)).1
                                    rw [htyShRaw, hOutLogEq, hOutD]
                                  have hPix := evalTranspose_pixel_eq hTxSh4D htySh4D hTxLog htyLog hSz h0 hV hOc hOh hOw hEvalTr
                                  by_cases hNoOp : (perm == #[0, 1, 2, 3]) = true
                                  · simp only [hNoOp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
                                    rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                    have hPermEq : perm = #[0, 1, 2, 3] := beq_iff_eq.mp hNoOp
                                    subst hPermEq
                                    have hDimEq : outDims = inDims := by
                                      cases outDims; cases inDims
                                      simp [dimAt] at hOc hOh hOw
                                      simp [hOc, hOh, hOw]
                                    subst hDimEq
                                    refine finishAlias inId [1, cIn, hIn, wIn] outDims txVal houtPos hlsIn hTxEnv hTxLog htyLog fun ch r col => ?_
                                    rw [hPix ch r col]
                                    have hBnd : ch.val < outDims.c ∧ r.val < outDims.h ∧ col.val < outDims.w := ⟨ch.isLt, r.isLt, col.isLt⟩
                                    have h1 : transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 1 = ch.val := rfl
                                    have h2 : transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 2 = r.val := rfl
                                    have h3 : transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 3 = col.val := rfl
                                    simp only [h1, h2, h3, hBnd, and_self, ↓reduceDIte]
                                  · simp only [hNoOp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
                                    rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                    exact finishSingle outDims (.transpose (resolveAlias aEnv inId) outId inDims outDims perm) houtPos htyLog rfl
                                      ⟨rxVal, tyVal, hrxLog, htyLog,
                                        by rw [hPresS _ rLogSh inDims hRInSh]; exact hRxEnv,
                                        by simp [Env.set], fun ch r col => by
                                          rw [hPix ch r col]; dsimp only; split <;> simp [hRPix]⟩
                                      (fun v hv => by simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv; simp [hRInSh])
                                · cases hext
                              · cases hext
                  · simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hNotFp16
                      have hFp16 : outTy.dtype = DType.fp16 := by
                        cases hd : outTy.dtype with
                        | fp16 => rfl
                        | _ => rw [hd] at hNotFp16; exact absurd rfl hNotFp16
                      cases hOutD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
                      | none => simp [hOutD] at hext
                      | some outDims =>
                        simp only [hOutD] at hext
                        have hOutLog : logicalToDims? outTy.shape.toList = some outDims :=
                          outDims?_to_logicalToDims hOutD
                        have houtPos := logicalToDims_pos hOutLog
                        have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
                        cases hInL : nd.inputs.toList with
                        | nil => simp [hInL] at hext
                        | cons aId r1 =>
                          cases r1 with
                          | nil => simp [hInL] at hext
                          | cons bId r2 =>
                            cases r2 with
                            | cons _ _ => simp [hInL] at hext
                            | nil =>
                              simp only [hInL] at hext hlu
                              cases hlsA : lookupLogicalShape sEnv aId with
                              | none => simp [hlsA] at hext
                              | some aEntry =>
                                rcases aEntry with ⟨aLog, aDims⟩
                                cases hlsB : lookupLogicalShape sEnv bId with
                                | none => simp [hlsA, hlsB] at hext
                                | some bEntry =>
                                  rcases bEntry with ⟨bLog, bDims⟩
                                  simp only [hlsA, hlsB] at hext
                                  cases hMode : parseCoreMatmulModeLogical? trA trB scaleBits aLog bLog outTy.shape.toList aDims bDims outDims with
                                  | none => simp [hMode] at hext
                                  | some tup =>
                                    rcases tup with ⟨is4D, heads, m, k, n⟩
                                    simp only [hMode, Option.some.injEq, Prod.mk.injEq] at hext
                                    rcases hext with ⟨hNodesEq, rfl, rfl, rfl, rfl, hNextEq⟩
                                    obtain ⟨taVal, hAEnv, hASh, hALog⟩ := htyped aId aLog aDims hlsA
                                    obtain ⟨tbVal, hBEnv, hBSh, hBLog⟩ := htyped bId bLog bDims hlsB
                                    obtain ⟨raLogSh, hRASh, hRAFn⟩ := hAliasValid.2 aId aLog aDims hlsA
                                    obtain ⟨rbLogSh, hRBSh, hRBFn⟩ := hAliasValid.2 bId bLog bDims hlsB
                                    obtain ⟨raVal, hRALog, hRAEnv, hRAPix⟩ := hRAFn taVal hALog hAEnv
                                    obtain ⟨rbVal, hRBLog, hRBEnv, hRBPix⟩ := hRBFn tbVal hBLog hBEnv
                                    have haPos := logicalToDims_pos hALog
                                    have hbPos := logicalToDims_pos hBLog
                                    have hALt : resolveAlias aEnv aId < synthBase := hLookupLt _ raLogSh aDims hRASh
                                    have hBLt : resolveAlias aEnv bId < synthBase := hLookupLt _ rbLogSh bDims hRBSh
                                    simp only [lookupAll, hAEnv, hBEnv] at hlu
                                    cases hlu
                                    have hEvalMm : evalCoreMatmulVal trA trB scaleBits taVal tbVal outTy = some [tyVal] := by
                                      simpa [coreFp16Sem, mkCoreSemantics, coreFp16EvalCompute] using hopEval
                                    let envBase := Env.set cEnvExt outId tyVal
                                    have hAEnvBase : envBase (resolveAlias aEnv aId) = some raVal := by
                                      dsimp only [envBase]; rw [hExtAgree1 _ hALt, hPresS _ raLogSh aDims hRASh]; exact hRAEnv
                                    have hBEnvBase : envBase (resolveAlias aEnv bId) = some rbVal := by
                                      dsimp only [envBase]; rw [hExtAgree1 _ hBLt, hPresS _ rbLogSh bDims hRBSh]; exact hRBEnv
                                    have hOutEnvBase : envBase outId = some tyVal := by simp [envBase, Env.set]
                                    have hModeOrig : parseCoreMatmulModeLogical? trA trB scaleBits taVal.shape tbVal.shape outTy.shape.toList aDims bDims outDims =
                                        some (is4D, heads, m, k, n) := by
                                      rw [hASh, hBSh]; exact hMode
                                    obtain ⟨cEnvExt', hNextLe, hPresBase, hMmSat⟩ :=
                                      buildCoreMatmulDagNodes_sound haPos hbPos hRALog hRBLog hALog hBLog hRAPix hRBPix
                                        htyLog ⟨hFp16, hOutLog, htyShRaw⟩ hModeOrig hEvalMm
                                        hBaseLe hALt hBLt hOutLt hAEnvBase hBEnvBase hOutEnvBase
                                    have hShapeLt' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase := fun p hm => by
                                      rcases List.mem_cons.mp hm with rfl | hm'
                                      · exact hOutLt
                                      · exact hShapeLt p hm'
                                    have hall' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w := fun p hm => by
                                      rcases List.mem_cons.mp hm with rfl | hm'
                                      · exact houtPos
                                      · exact hall p hm'
                                    have hTyped' : CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                                      intro v lsh d hlv; unfold lookupLogicalShape at hlv
                                      by_cases heq : outId == v
                                      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                                        rcases hlv with ⟨rfl, rfl⟩
                                        have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                                        exact ⟨tyVal, by simp [Env.set], htyShRaw, htyLog⟩
                                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                                        rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv
                                    have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                                      rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                                    have hAgree' : ∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v := fun v hv => by
                                      rw [hPresBase v (Nat.lt_of_lt_of_le hv hBaseLe)]; exact hExtAgree1 v hv
                                    have hPresSynth' : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := fun v hlo hhi => by
                                      rw [hPresBase v hhi]; exact hPresSynth1 v hlo hhi
                                    refine ⟨cEnvExt', hNextEq ▸ hNextLe, hShapeLt', hall', hTyped', hCTyped',
                                      coreAliasEnvValid_step hAliasValid hfreshS hPresS (hPresShape outDims),
                                      coreMatStateValid_mono (hNextEq ▸ hNextLe) (hPresShape outDims) (fun _ _ _ h => h) hPresSynth' hMatValid,
                                      hAgree', hPresS, hPresSynth', hPresShape outDims, fun cn hcn => ?_⟩
                                    have ⟨hSubSat, hOutLt', hOutBase, hInsProps⟩ := hMmSat cn (hNodesEq ▸ hcn)
                                    have hCoreSat : CoreNodeSatisfied cEnvExt' cn := by
                                      cases cn with
                                      | reshape _ _ _ _ _ => exact hSubSat
                                      | matmulTr _ _ _ _ _ => exact hSubSat
                                      | neMatmul _ _ _ _ _ _ _ _ _ _ => exact hSubSat
                                      | matmulJoin _ _ _ _ _ _ => exact hSubSat
                                      | _ => exact False.elim hSubSat
                                    refine ⟨hCoreSat, hNextEq ▸ hOutLt', fun hlt => by
                                        rw [hOutBase hlt]; simp [lookupLogicalShape],
                                      fun v hv => let ⟨hvLt, hvBase⟩ := hInsProps v hv
                                        ⟨hNextEq ▸ hvLt, fun hlt => by
                                          rcases hvBase hlt with hEqA | hEqB
                                          · rw [hEqA, hPresShape outDims _ raLogSh aDims hRASh]; rfl
                                          · rw [hEqB, hPresShape outDims _ rbLogSh bDims hRBSh]; rfl⟩⟩
            · cases hev

private theorem extractCoreSlice_step
    {allowLogical : Bool}
    {synthBase nextSynthId nextSynthId' : ValueId}
    {sEnv sEnv' : CoreShapeEnv} {constEnv constEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState}
    {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    {cEnv cEnv' cEnvExt : Env UInt16}
    {beg en st : Array Nat}
    (hOp : nd.op = .slice beg en st)
    (hBaseLe : synthBase ≤ nextSynthId)
    (hNdLt : maxGraphNodeValueId nd < synthBase)
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    (hall : ∀ p ∈ sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w)
    (htyped : CoreEnvTyped sEnv cEnv)
    (hctyped : CoreConstEnvTyped constEnv cEnv)
    (hAliasValid : CoreAliasEnvValid sEnv aEnv cEnv)
    (hMatValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat)
    (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId nd = some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId'))
    (hev : evalNode coreFp16Sem cEnv nd = some cEnv') :
    ∃ cEnvExt' : Env UInt16,
      nextSynthId ≤ nextSynthId' ∧
      (∀ p ∈ sEnv', p.1 < synthBase) ∧
      (∀ p ∈ sEnv', 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
      CoreEnvTyped sEnv' cEnv' ∧
      CoreConstEnvTyped constEnv' cEnv' ∧
      CoreAliasEnvValid sEnv' aEnv' cEnv' ∧
      CoreMatStateValid synthBase nextSynthId' sEnv' constEnv' cEnvExt' mat' ∧
      (∀ v < synthBase, cEnvExt' v = cEnv' v) ∧
      (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → cEnv' v = cEnv v) ∧
      (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
      (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → lookupLogicalShape sEnv' v = some (logSh, d)) ∧
      (∀ cn ∈ cNodes1,
        CoreNodeSatisfied cEnvExt' cn ∧
        cn.outId < nextSynthId' ∧
        (cn.outId < synthBase → (lookupLogicalShape sEnv' cn.outId).isSome = true) ∧
        (∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupLogicalShape sEnv' v).isSome = true))) := by
  unfold extractCoreDagNode at hext
  cases houtList : nd.outputs.toList with
  | nil => simp [houtList] at hext
  | cons o0 orest =>
    cases orest with
    | cons _ _ => simp [houtList] at hext
    | nil =>
      rcases o0 with ⟨outId, outTy⟩
      simp only [houtList] at hext
      have hOutLt : outId < synthBase :=
        Nat.lt_of_le_of_lt (maxGraphNodeValueId_ge_out (by rw [houtList]; exact List.mem_cons_self ..)) hNdLt
      by_cases hfresh : ((lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome ||
          (lookupCoreQuant mat.qEnv outId).isSome) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hfresh)] at hext; cases hext
      · rw [ite_eq_right_of_eq_false (h := eq_false hfresh)] at hext
        simp only [Bool.or_eq_true, not_or] at hfresh
        have hfreshS : lookupLogicalShape sEnv outId = none := by
          cases hl : lookupLogicalShape sEnv outId with | none => rfl | some _ => simp [hl] at hfresh
        have hfreshC : lookupCoreConst constEnv outId = none := by
          cases hl : lookupCoreConst constEnv outId with | none => rfl | some _ => simp [hl] at hfresh
        -- Common unpacking of `evalNode`
        unfold evalNode at hev
        cases hlu : lookupAll cEnv nd.inputs.toList with
        | none => simp [hlu] at hev
        | some inVals =>
          simp only [hlu, houtList, List.map_cons, List.map_nil] at hev
          cases hopEval : coreFp16Sem.evalOp nd.op inVals [outTy] with
          | none => simp [hopEval] at hev
          | some outVals =>
            simp only [hopEval] at hev
            split at hev
            · rename_i hsm
              cases hev
              have houtValsLen := coreFp16Sem.evalOp_len nd.op inVals [outTy] outVals hopEval
              cases outVals with
              | nil => simp at houtValsLen
              | cons tyVal restOut =>
                cases restOut with
                | cons _ _ => simp at houtValsLen
                | nil =>
                  simp only [shapesMatch, Bool.and_true] at hsm
                  have htyShRaw : tyVal.shape = outTy.shape.toList := list_eq_of_beq hsm
                  let outLog := outTy.shape.toList
                  have hcEnv'Eq : bindOutputs cEnv [(outId, outTy)] [tyVal] = Env.set cEnv outId tyVal := rfl
                  have hPresS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                      Env.set cEnv outId tyVal v = cEnv v := by
                    intro v logSh d hlv; unfold Env.set
                    have hne : (v == outId) = false := by
                      cases hbv : (v == outId) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hbv; subst heq; rw [hfreshS] at hlv; cases hlv
                    simp [hne]
                  have hPresC : ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
                      Env.set cEnv outId tyVal v = cEnv v := by
                    intro v sh ws hlv; unfold Env.set
                    have hne : (v == outId) = false := by
                      cases hbv : (v == outId) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hbv; subst heq; rw [hfreshC] at hlv; cases hlv
                    simp [hne]
                  have hLookupLt : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → v < synthBase := by
                    intro v logSh d hlv
                    obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hlv
                    rw [← hpid]; exact hShapeLt p hp
                  have hPresShape : ∀ (outDims : TensorDims) v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                      lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d) := by
                    intro outDims v logSh d hlv
                    have hne : (outId == v) = false := by
                      cases hb : (outId == v) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hb; subst heq; rw [hfreshS] at hlv; cases hlv
                    unfold lookupLogicalShape; simp [hne, hlv]
                  have hExtAgree1 : ∀ v < synthBase,
                      Env.set cEnvExt outId tyVal v = Env.set cEnv outId tyVal v := by
                    intro v hv; unfold Env.set
                    by_cases heq : v == outId
                    · simp [heq]
                    · simp [heq, hExtAgree v hv]
                  have hPresSynth1 : ∀ v, synthBase ≤ v → v < nextSynthId →
                      Env.set cEnvExt outId tyVal v = cEnvExt v := by
                    intro v hlo _; unfold Env.set
                    have hne : (v == outId) = false :=
                      beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo))
                    simp [hne]
                  have finishSingle :
                      ∀ (outDims : TensorDims) (cn : DagAneNode),
                        (0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) →
                        logicalToDims? tyVal.shape = some outDims →
                        cn.outId = outId →
                        CoreNodeSatisfied (Env.set cEnv outId tyVal) cn →
                        (∀ v ∈ cn.inIds, (lookupLogicalShape sEnv v).isSome = true) →
                        ∃ cEnvExt' : Env UInt16,
                          nextSynthId ≤ nextSynthId ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase) ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
                          CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) ∧
                          CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) ∧
                          CoreAliasEnvValid ((outId, outLog, outDims) :: sEnv) aEnv (Env.set cEnv outId tyVal) ∧
                          CoreMatStateValid synthBase nextSynthId ((outId, outLog, outDims) :: sEnv) constEnv cEnvExt' mat ∧
                          (∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v) ∧
                          (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                            lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d)) ∧
                          (∀ cn0 ∈ [cn],
                            CoreNodeSatisfied cEnvExt' cn0 ∧
                            cn0.outId < nextSynthId ∧
                            (cn0.outId < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) cn0.outId).isSome = true) ∧
                            (∀ v ∈ cn0.inIds, v < nextSynthId ∧
                              (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true))) := by
                    intro outDims cn houtPos htyLog hCnOut hSat hInSome
                    have hShapeLt' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact hOutLt
                      · exact hShapeLt p hm'
                    have hall' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact houtPos
                      · exact hall p hm'
                    have hTyped' : CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                      intro v lsh d hlv; unfold lookupLogicalShape at hlv
                      by_cases heq : outId == v
                      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                        rcases hlv with ⟨rfl, rfl⟩
                        have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                        exact ⟨tyVal, by simp [Env.set], htyShRaw, htyLog⟩
                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                        rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv
                    have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                      rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                    refine ⟨Env.set cEnvExt outId tyVal, Nat.le_refl _, hShapeLt', hall', hTyped', hCTyped',
                      coreAliasEnvValid_step hAliasValid hfreshS hPresS (hPresShape outDims),
                      coreMatStateValid_mono (Nat.le_refl _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynth1 hMatValid,
                      hExtAgree1, hPresS, hPresSynth1, hPresShape outDims, ?_⟩
                    intro cn0 hmem; simp only [List.mem_singleton] at hmem; subst hmem
                    refine ⟨coreNodeSatisfied_of_agree hSat (hExtAgree1 _ (hCnOut ▸ hOutLt)) (fun v hv => by
                        have hs := hInSome v hv
                        cases hlv : lookupLogicalShape sEnv v with
                        | none => simp [hlv] at hs
                        | some entry => exact hExtAgree1 v (hLookupLt v entry.1 entry.2 hlv)),
                      Nat.lt_of_lt_of_le (hCnOut ▸ hOutLt) hBaseLe,
                      fun _ => by rw [hCnOut]; simp [lookupLogicalShape], fun v hv => ?_⟩
                    have hs := hInSome v hv
                    cases hlv : lookupLogicalShape sEnv v with
                    | none => simp [hlv] at hs
                    | some entry =>
                      have hvLt := hLookupLt v entry.1 entry.2 hlv
                      exact ⟨Nat.lt_of_lt_of_le hvLt hBaseLe, fun _ => by rw [hPresShape outDims v entry.1 entry.2 hlv]; rfl⟩
                  have finishAlias :
                      ∀ (inId : ValueId) (inLog : List Nat) (outDims : TensorDims) (txVal : TensorVal UInt16),
                        (0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) →
                        lookupLogicalShape sEnv inId = some (inLog, outDims) →
                        cEnv inId = some txVal →
                        (hInLog : logicalToDims? txVal.shape = some outDims) →
                        (hOutLog : logicalToDims? tyVal.shape = some outDims) →
                        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
                          tensorValToTensorLogical outDims tyVal hOutLog ch r col =
                            tensorValToTensorLogical outDims txVal hInLog ch r col) →
                        ∃ cEnvExt' : Env UInt16,
                          nextSynthId ≤ nextSynthId ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase) ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
                          CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) ∧
                          CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) ∧
                          CoreAliasEnvValid ((outId, outLog, outDims) :: sEnv) ((outId, resolveAlias aEnv inId) :: aEnv) (Env.set cEnv outId tyVal) ∧
                          CoreMatStateValid synthBase nextSynthId ((outId, outLog, outDims) :: sEnv) constEnv cEnvExt' mat ∧
                          (∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v) ∧
                          (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                            lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d)) ∧
                          (∀ cn0 ∈ ([] : List DagAneNode),
                            CoreNodeSatisfied cEnvExt' cn0 ∧
                            cn0.outId < nextSynthId ∧
                            (cn0.outId < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) cn0.outId).isSome = true) ∧
                            (∀ v ∈ cn0.inIds, v < nextSynthId ∧
                              (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true))) := by
                    intro inId inLog outDims txVal houtPos hInSh hInEnv hInLog htyLog hPix
                    have hShapeLt' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact hOutLt
                      · exact hShapeLt p hm'
                    have hall' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact houtPos
                      · exact hall p hm'
                    have hTyped' : CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                      intro v lsh d hlv; unfold lookupLogicalShape at hlv
                      by_cases heq : outId == v
                      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                        rcases hlv with ⟨rfl, rfl⟩
                        have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                        exact ⟨tyVal, by simp [Env.set], htyShRaw, htyLog⟩
                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                        rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv
                    have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                      rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                    exact ⟨Env.set cEnvExt outId tyVal, Nat.le_refl _, hShapeLt', hall', hTyped', hCTyped',
                      coreAliasEnvValid_alias hAliasValid hInSh hInEnv hInLog htyLog hPix hPresS (hPresShape outDims),
                      coreMatStateValid_mono (Nat.le_refl _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynth1 hMatValid,
                      hExtAgree1, hPresS, hPresSynth1, hPresShape outDims, fun _ hm => by cases hm⟩
                  simp only [hOp] at hext hopEval
                  split at hext
                  · cases hext
                  · cases hdims : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
                    | none => simp [hdims] at hext
                    | some outDims =>
                      simp only [hdims] at hext
                      have houtLog : logicalToDims? outTy.shape.toList = some outDims := outDims?_to_logicalToDims hdims
                      have houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w := logicalToDims_pos houtLog
                      have htyLog : logicalToDims? tyVal.shape = some outDims := by rw [htyShRaw]; exact houtLog
                      cases hInList : nd.inputs.toList with
                      | nil => simp [hInList] at hext
                      | cons inId inRest =>
                        cases inRest with
                        | cons _ _ => simp [hInList] at hext
                        | nil =>
                          simp only [hInList] at hext hlu
                          cases hinSh : lookupLogicalShape sEnv inId with
                          | none => simp [hinSh] at hext
                          | some inPair =>
                            rcases inPair with ⟨inLog, inDims⟩
                            simp only [hinSh] at hext
                            obtain ⟨txVal, htxEnv, htxSh, htxLog⟩ := htyped inId inLog inDims hinSh
                            obtain ⟨rxLog, hRInSh, hRInFn⟩ := hAliasValid.2 inId inLog inDims hinSh
                            obtain ⟨rxVal, hrxLog, hrxEnv, hRPix⟩ := hRInFn txVal htxLog htxEnv
                            simp only [lookupAll, htxEnv] at hlu; cases hlu
                            have hSlLaw := coreFp16Sem_viewLaw.slice_law (.slice beg en st) beg en st txVal outTy rfl
                            rw [hSlLaw] at hopEval
                            cases hEvSl : evalSlice beg en st txVal with
                            | none => simp [hEvSl] at hopEval
                            | some slVal =>
                              simp only [hEvSl, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                              subst hopEval
                              have hCeilLt : ∀ {a b s : Nat}, 0 < s → a < b → (ceilDiv (b - a) s - 1) * s < b - a := by
                                intro a b s hs hab
                                unfold ceilDiv
                                have hne : (s == 0) = false := beq_false_of_ne (by omega)
                                simp only [hne, Bool.false_eq_true, ↓reduceIte]
                                have hPos : 1 ≤ (b - a + s - 1) / s := (Nat.le_div_iff_mul_le hs).mpr (by omega)
                                have hdm := Nat.div_add_mod (b - a + s - 1) s
                                rw [Nat.mul_comm s] at hdm
                                have hmul : ((b - a + s - 1) / s - 1) * s + s = (b - a + s - 1) / s * s := by
                                  rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left s hPos)]
                                omega
                              split at hext
                              · rename_i cI hI wI cO hO wO c0 h0 w0 c1 h1 w1 sC sH hOutEq hBeg hEn hSt
                                have hInD4 : inDims = { c := cI, h := hI, w := wI } :=
                                  (logicalToDims_4d_inv (htxSh ▸ htxLog)).1
                                have htxSh4 : txVal.shape = [1, inDims.c, inDims.h, inDims.w] := by
                                  rw [htxSh, hInD4]
                                have hOutD4 : outDims = { c := cO, h := hO, w := wO } :=
                                  (logicalToDims_4d_inv (hOutEq ▸ houtLog)).1
                                have htySh4 : slVal.shape = [1, outDims.c, outDims.h, outDims.w] := by
                                  rw [htyShRaw, hOutEq, hOutD4]
                                split at hext
                                · rename_i hSlCond
                                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSlCond
                                  rcases hSlCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsCGe, hsHGe⟩, hw0Mod⟩, hc01⟩, hc1Le⟩, hh01⟩, hh1Le⟩, hw01⟩, hw1Le⟩, hoc⟩, hoh⟩, how⟩
                                  have hBegArr : beg = #[0, c0, h0, w0] := Array.toList_inj.mp hBeg
                                  have hStArr : st = #[1, sC, sH, 1] := Array.toList_inj.mp hSt
                                  unfold evalSlice at hEvSl
                                  split at hEvSl
                                  · dsimp only at hEvSl
                                    split at hEvSl
                                    · simp only [Option.some.injEq] at hEvSl
                                      let cStep := if outDims.c == 1 then 1 else sC
                                      let hStep := if outDims.h == 1 then 1 else sH
                                      have hCB : c0 + (outDims.c - 1) * cStep < inDims.c := by
                                        by_cases hc1 : outDims.c = 1
                                        · simp [cStep, hc1]; omega
                                        · simp only [cStep, beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte]
                                          have := hCeilLt (a := c0) (b := c1) (s := sC) (by omega) hc01
                                          rw [hoc]; omega
                                      have hHB : h0 + (outDims.h - 1) * hStep < inDims.h := by
                                        by_cases hh1 : outDims.h = 1
                                        · simp [hStep, hh1]; omega
                                        · simp only [hStep, beq_false_of_ne hh1, Bool.false_eq_true, ↓reduceIte]
                                          have := hCeilLt (a := h0) (b := h1) (s := sH) (by omega) hh01
                                          rw [hoh]; omega
                                      have hPixEq : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
                                          have hch : c0 + ch.val * cStep < inDims.c := by
                                            have hle : ch.val * cStep ≤ (outDims.c - 1) * cStep := Nat.mul_le_mul_right cStep (by omega)
                                            omega
                                          have hr : h0 + r.val * hStep < inDims.h := by
                                            have hle : r.val * hStep ≤ (outDims.h - 1) * hStep := Nat.mul_le_mul_right hStep (by omega)
                                            omega
                                          tensorValToTensorLogical outDims slVal htyLog ch r col =
                                            tensorValToTensorLogical inDims txVal htxLog ⟨c0 + ch.val * cStep, hch⟩
                                              ⟨h0 + r.val * hStep, hr⟩ ⟨w0 + col.val, by omega⟩ := by
                                        intro ch r col
                                        have hch : c0 + ch.val * cStep < inDims.c := by
                                          have hle : ch.val * cStep ≤ (outDims.c - 1) * cStep := Nat.mul_le_mul_right cStep (by omega)
                                          omega
                                        have hr : h0 + r.val * hStep < inDims.h := by
                                          have hle : r.val * hStep ≤ (outDims.h - 1) * hStep := Nat.mul_le_mul_right hStep (by omega)
                                          omega
                                        have hCSMul : ch.val * sC = ch.val * cStep := by
                                          by_cases h1 : outDims.c = 1
                                          · have : ch.val = 0 := by omega
                                            simp [this]
                                          · simp [cStep, beq_false_of_ne h1]
                                        have hHSMul : r.val * sH = r.val * hStep := by
                                          by_cases h1 : outDims.h = 1
                                          · have : r.val = 0 := by omega
                                            simp [this]
                                          · simp [hStep, beq_false_of_ne h1]
                                        subst hEvSl
                                        have hOutShSl : sliceShape txVal.shape beg en st = [1, outDims.c, outDims.h, outDims.w] := htySh4
                                        dsimp only [tensorValToTensorLogical]
                                        have hUnf : unflatten (sliceShape txVal.shape beg en st)
                                            (flatIdx4D outDims ch.val r.val col.val) = [0, ch.val, r.val, col.val] := by
                                          rw [hOutShSl]; exact unflatten_flatIdx4D outDims ch r col
                                        have hInCoords : (List.range txVal.shape.length).map
                                            (fun i => beg.getD i 0 + (unflatten (sliceShape txVal.shape beg en st)
                                              (flatIdx4D outDims ch.val r.val col.val)).getD i 0 * st.getD i 0) =
                                            [0, c0 + ch.val * cStep, h0 + r.val * hStep, w0 + col.val] := by
                                          rw [hUnf, htxSh4, hBegArr, hStArr]
                                          simp [List.range, List.range.loop, hCSMul, hHSMul]
                                        have hFlat : flatIndex txVal.shape [0, c0 + ch.val * cStep, h0 + r.val * hStep, w0 + col.val] =
                                            flatIdx4D inDims (c0 + ch.val * cStep) (h0 + r.val * hStep) (w0 + col.val) := by
                                          rw [htxSh4]; exact flatIndex_4d inDims (c0 + ch.val * cStep) (h0 + r.val * hStep) (w0 + col.val)
                                        have hFlt : flatIndex txVal.shape [0, c0 + ch.val * cStep, h0 + r.val * hStep, w0 + col.val] < shapeProd txVal.shape := by
                                          rw [hFlat, htxSh4]
                                          exact flatIdx4D_lt inDims ⟨c0 + ch.val * cStep, hch⟩ ⟨h0 + r.val * hStep, hr⟩ ⟨w0 + col.val, by omega⟩
                                        simp only [hInCoords, hFlt, ↓reduceDIte]
                                        congr 1; apply Fin.ext; exact hFlat
                                      by_cases hNoOp : (c0 == 0 && h0 == 0 && w0 == 0 &&
                                          c1 == inDims.c && h1 == inDims.h && w1 == inDims.w &&
                                          sC == 1 && sH == 1) = true
                                      · rw [ite_eq_left hNoOp] at hext
                                        simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                        simp only [Bool.and_eq_true, beq_iff_eq] at hNoOp
                                        rcases hNoOp with ⟨⟨⟨⟨⟨⟨⟨hc00, hh00⟩, hw00⟩, hc1In⟩, hh1In⟩, hw1In⟩, hsC1⟩, hsH1⟩
                                        have hDimEq : outDims = inDims := by
                                          cases outDims; cases inDims
                                          simp only [hc00, hh00, hw00, hc1In, hh1In, hw1In, hsC1, hsH1, Nat.sub_zero] at hoc hoh how
                                          simp only [ceilDiv, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, Nat.div_one] at hoc hoh
                                          simp [hoc, hoh, how]
                                        subst hDimEq
                                        refine finishAlias inId [1, cI, hI, wI] outDims txVal houtPos hinSh htxEnv htxLog htyLog fun ch r col => ?_
                                        have hP := hPixEq ch r col
                                        have hcs1 : cStep = 1 := by simp [cStep, hsC1]
                                        have hhs1 : hStep = 1 := by simp [hStep, hsH1]
                                        simpa [hc00, hh00, hw00, hcs1, hhs1] using hP
                                      · rw [ite_eq_right hNoOp] at hext
                                        by_cases hIsCSlice : (h0 == 0 && w0 == 0 && outDims.h == inDims.h && outDims.w == inDims.w &&
                                            cStep == 1 && hStep == 1) = true
                                        · rw [show (if (outDims.c == 1) = true then 1 else sC) = cStep from rfl,
                                            show (if (outDims.h == 1) = true then 1 else sH) = hStep from rfl] at hext
                                          rw [ite_eq_left hIsCSlice] at hext
                                          simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                          rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                          simp only [Bool.and_eq_true, beq_iff_eq] at hIsCSlice
                                          rcases hIsCSlice with ⟨⟨⟨⟨⟨hh0Eq, hw0Eq⟩, hohIn⟩, howIn⟩, hcs1⟩, hhs1⟩
                                          refine finishSingle outDims (.cSlice (resolveAlias aEnv inId) outId inDims outDims c0) houtPos htyLog rfl ?_ ?_
                                          · refine ⟨hohIn, howIn, by rw [hcs1, Nat.mul_one] at hCB; omega,
                                              rxVal, slVal, hrxLog, htyLog, ?_, ?_, fun ch r col => ?_⟩
                                            · rw [hPresS _ rxLog inDims hRInSh]; exact hrxEnv
                                            · simp [Env.set]
                                            · have hP := hPixEq ch r col
                                              dsimp only at hP
                                              rw [← hRPix] at hP
                                              simpa [hh0Eq, hw0Eq, hcs1, hhs1] using hP
                                          · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                            subst hv; simp [hRInSh]
                                        · rw [show (if (outDims.c == 1) = true then 1 else sC) = cStep from rfl,
                                            show (if (outDims.h == 1) = true then 1 else sH) = hStep from rfl] at hext
                                          rw [ite_eq_right hIsCSlice] at hext
                                          simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                          rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                          refine finishSingle outDims (.slice4D (resolveAlias aEnv inId) outId inDims outDims c0 h0 w0 cStep hStep) houtPos htyLog rfl ?_ ?_
                                          · refine ⟨hCB, hHB, by omega, rxVal, slVal, hrxLog, htyLog, ?_, ?_, fun ch r col => ?_⟩
                                            · rw [hPresS _ rxLog inDims hRInSh]; exact hrxEnv
                                            · simp [Env.set]
                                            · have hP := hPixEq ch r col
                                              dsimp only at hP ⊢
                                              rw [hP, hRPix]
                                          · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                            subst hv; simp [hRInSh]
                                    · cases hEvSl
                                  · cases hEvSl
                                · cases hext
                              · rename_i hIn mIn kIn hOut mOut kOut b0 b1 b2 e0 e1 e2 hOutEq hBeg hEn hSt
                                obtain ⟨hInD3, hhInPos, hmInPos, hkInPos⟩ := logicalToDims_3d_inv (htxSh ▸ htxLog)
                                obtain ⟨hOutD3, hhOutPos, hmOutPos, hkOutPos⟩ := logicalToDims_3d_inv (hOutEq ▸ houtLog)
                                have hInC : inDims.c = hIn * mIn := congrArg TensorDims.c hInD3
                                have hInH : inDims.h = 1 := congrArg TensorDims.h hInD3
                                have hInW : inDims.w = kIn := congrArg TensorDims.w hInD3
                                have hOutC : outDims.c = hOut * mOut := congrArg TensorDims.c hOutD3
                                have hOutH : outDims.h = 1 := congrArg TensorDims.h hOutD3
                                have hOutW : outDims.w = kOut := congrArg TensorDims.w hOutD3
                                have htxSh3 : txVal.shape = [hIn, mIn, kIn] := htxSh
                                have htySh3 : slVal.shape = [hOut, mOut, kOut] := htyShRaw.trans hOutEq
                                split at hext
                                · rename_i hSlCond
                                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSlCond
                                  rcases hSlCond with ⟨⟨⟨⟨⟨⟨⟨⟨hb0e, he0L⟩, hb1e⟩, he1L⟩, hb2e⟩, he2L⟩, hhOEq⟩, hmOEq⟩, hkOEq⟩
                                  have hBegArr : beg = #[b0, b1, b2] := Array.toList_inj.mp hBeg
                                  have hStArr : st = #[1, 1, 1] := Array.toList_inj.mp hSt
                                  unfold evalSlice at hEvSl
                                  split at hEvSl
                                  · dsimp only at hEvSl
                                    split at hEvSl
                                    · simp only [Option.some.injEq] at hEvSl
                                      have hPix3 : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
                                          have hInCh : (b0 + ch.val / mOut) * mIn + (b1 + ch.val % mOut) < inDims.c := by
                                            have hq : ch.val / mOut < hOut := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hOutC ▸ ch.isLt)
                                            have hrm : ch.val % mOut < mOut := Nat.mod_lt _ hmOutPos
                                            rw [hInC]
                                            have h1 : (b0 + ch.val / mOut) * mIn + (b1 + ch.val % mOut) < (b0 + ch.val / mOut + 1) * mIn := by
                                              rw [Nat.add_mul (b0 + ch.val / mOut) 1 mIn, Nat.one_mul]; omega
                                            have h2 : (b0 + ch.val / mOut + 1) * mIn ≤ hIn * mIn :=
                                              Nat.mul_le_mul_right mIn (by omega)
                                            omega
                                          tensorValToTensorLogical outDims slVal htyLog ch r col =
                                            tensorValToTensorLogical inDims txVal htxLog
                                              ⟨(b0 + ch.val / mOut) * mIn + (b1 + ch.val % mOut), hInCh⟩
                                              ⟨0, by rw [hInH]; exact Nat.zero_lt_one⟩
                                              ⟨b2 + col.val, by have := col.isLt; omega⟩ := by
                                        intro ch r col
                                        have hq : ch.val / mOut < hOut := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hOutC ▸ ch.isLt)
                                        have hrm : ch.val % mOut < mOut := Nat.mod_lt _ hmOutPos
                                        have hInCh : (b0 + ch.val / mOut) * mIn + (b1 + ch.val % mOut) < inDims.c := by
                                          rw [hInC]
                                          have h1 : (b0 + ch.val / mOut) * mIn + (b1 + ch.val % mOut) < (b0 + ch.val / mOut + 1) * mIn := by
                                            rw [Nat.add_mul (b0 + ch.val / mOut) 1 mIn, Nat.one_mul]; omega
                                          have h2 : (b0 + ch.val / mOut + 1) * mIn ≤ hIn * mIn :=
                                            Nat.mul_le_mul_right mIn (by omega)
                                          omega
                                        have hr0 : r.val = 0 := by have := r.isLt; omega
                                        subst hEvSl
                                        have hOutShSl : sliceShape txVal.shape beg en st = [hOut, mOut, kOut] := htySh3
                                        dsimp only [tensorValToTensorLogical]
                                        have hUnf : unflatten (sliceShape txVal.shape beg en st)
                                            (flatIdx4D outDims ch.val r.val col.val) = [ch.val / mOut, ch.val % mOut, col.val] := by
                                          rw [hOutShSl, show flatIdx4D outDims ch.val r.val col.val =
                                              flatIdx4D { c := hOut * mOut, h := 1, w := kOut } ch.val 0 col.val by
                                            simp [flatIdx4D, hOutH, hOutW, hr0]]
                                          exact unflatten_flatIdx4D_3d hOut mOut kOut
                                            ⟨ch.val, hOutC ▸ ch.isLt⟩ ⟨col.val, hOutW ▸ col.isLt⟩
                                        have hInCoords : (List.range txVal.shape.length).map
                                            (fun i => beg.getD i 0 + (unflatten (sliceShape txVal.shape beg en st)
                                              (flatIdx4D outDims ch.val r.val col.val)).getD i 0 * st.getD i 0) =
                                            [b0 + ch.val / mOut, b1 + ch.val % mOut, b2 + col.val] := by
                                          rw [hUnf, htxSh3, hBegArr, hStArr]
                                          simp [List.range, List.range.loop]
                                        have hFlat : flatIndex txVal.shape [b0 + ch.val / mOut, b1 + ch.val % mOut, b2 + col.val] =
                                            flatIdx4D inDims ((b0 + ch.val / mOut) * mIn + (b1 + ch.val % mOut)) 0 (b2 + col.val) := by
                                          rw [htxSh3, flatIndex_3d, hInD3]
                                        have hFlt : flatIndex txVal.shape [b0 + ch.val / mOut, b1 + ch.val % mOut, b2 + col.val] < shapeProd txVal.shape := by
                                          rw [hFlat]
                                          exact flatIdx4D_lt_of_logicalToDims htxLog
                                            ⟨(b0 + ch.val / mOut) * mIn + (b1 + ch.val % mOut), hInCh⟩
                                            ⟨0, by rw [hInH]; exact Nat.zero_lt_one⟩
                                            ⟨b2 + col.val, by have := col.isLt; omega⟩
                                        simp only [hInCoords, hFlt, ↓reduceDIte]
                                        congr 1; apply Fin.ext; exact hFlat
                                      by_cases hNoOp : (b0 == 0 && b1 == 0 && b2 == 0 && e0 == hIn && e1 == mIn && e2 == kIn) = true
                                      · rw [ite_eq_left hNoOp] at hext
                                        simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                        simp only [Bool.and_eq_true, beq_iff_eq] at hNoOp
                                        rcases hNoOp with ⟨⟨⟨⟨⟨hb00, hb10⟩, hb20⟩, he0In⟩, he1In⟩, he2In⟩
                                        have hhEq : hOut = hIn := by omega
                                        have hmEq : mOut = mIn := by omega
                                        have hkEq : kOut = kIn := by omega
                                        have hDimEq : outDims = inDims := by rw [hOutD3, hInD3, hhEq, hmEq, hkEq]
                                        subst hDimEq
                                        refine finishAlias inId [hIn, mIn, kIn] outDims txVal houtPos hinSh htxEnv htxLog htyLog fun ch r col => ?_
                                        have hP := hPix3 ch r col
                                        dsimp only at hP
                                        have hr0 : r.val = 0 := by have := r.isLt; omega
                                        have hRec : ch.val / mOut * mIn + ch.val % mOut = ch.val := by
                                          rw [← hmEq, Nat.mul_comm, Nat.div_add_mod]
                                        rw [hP]; congr 1 <;> apply Fin.ext <;> simp [hb00, hb10, hb20, hr0, hRec]
                                      · rw [ite_eq_right hNoOp] at hext
                                        by_cases hWSl : (b0 == 0 && e0 == hIn && b1 == 0 && e1 == mIn && b2 % 32 == 0) = true
                                        · rw [ite_eq_left hWSl] at hext
                                          simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                          rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                          simp only [Bool.and_eq_true, beq_iff_eq] at hWSl
                                          rcases hWSl with ⟨⟨⟨⟨hb00, he0In⟩, hb10⟩, he1In⟩, hb2Mod⟩
                                          have hhEq : hOut = hIn := by omega
                                          have hmEq : mOut = mIn := by omega
                                          refine finishSingle outDims (.slice4D (resolveAlias aEnv inId) outId inDims outDims 0 0 b2 1 1) houtPos htyLog rfl ?_ ?_
                                          · refine ⟨by rw [hOutC, hInC, hhEq, hmEq]; have := Nat.mul_pos hhInPos hmInPos; omega,
                                              by rw [hOutH, hInH]; omega,
                                              by rw [hOutW, hInW]; omega,
                                              rxVal, slVal, hrxLog, htyLog, ?_, ?_, fun ch r col => ?_⟩
                                            · rw [hPresS _ rxLog inDims hRInSh]; exact hrxEnv
                                            · simp [Env.set]
                                            · have hP := hPix3 ch r col
                                              dsimp only at hP
                                              have hr0 : r.val = 0 := by have := r.isLt; omega
                                              have hRec : ch.val / mOut * mIn + ch.val % mOut = ch.val := by
                                                rw [← hmEq, Nat.mul_comm, Nat.div_add_mod]
                                              rw [hP, ← hRPix]
                                              congr 1 <;> apply Fin.ext <;> simp [hb00, hb10, hr0, hRec]
                                          · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                            subst hv; simp [hRInSh]
                                        · rw [ite_eq_right hWSl] at hext
                                          by_cases hHSl : (b1 == 0 && e1 == mIn && b2 == 0 && e2 == kIn) = true
                                          · rw [ite_eq_left hHSl] at hext
                                            simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                            rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                            simp only [Bool.and_eq_true, beq_iff_eq] at hHSl
                                            rcases hHSl with ⟨⟨⟨hb10, he1In⟩, hb20⟩, he2In⟩
                                            have hmEq : mOut = mIn := by omega
                                            have hkEq : kOut = kIn := by omega
                                            refine finishSingle outDims (.cSlice (resolveAlias aEnv inId) outId inDims outDims (b0 * mIn)) houtPos htyLog rfl ?_ ?_
                                            · refine ⟨by rw [hOutH, hInH], by rw [hOutW, hInW, hkEq],
                                                by rw [hOutC, hInC, hmEq, hhOEq, ← Nat.add_mul]
                                                   exact Nat.mul_le_mul_right mIn (by omega),
                                                rxVal, slVal, hrxLog, htyLog, ?_, ?_, fun ch r col => ?_⟩
                                              · rw [hPresS _ rxLog inDims hRInSh]; exact hrxEnv
                                              · simp [Env.set]
                                              · have hP := hPix3 ch r col
                                                dsimp only at hP
                                                have hr0 : r.val = 0 := by have := r.isLt; omega
                                                have hRec : (b0 + ch.val / mOut) * mIn + ch.val % mOut = b0 * mIn + ch.val := by
                                                  rw [Nat.add_mul, Nat.add_assoc, ← hmEq, Nat.mul_comm (ch.val / mOut) mOut, Nat.div_add_mod]
                                                rw [hP, ← hRPix]
                                                congr 1 <;> apply Fin.ext <;> simp [hb10, hb20, hr0, hRec]
                                            · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                              subst hv; simp [hRInSh]
                                          · rw [ite_eq_right hHSl] at hext; cases hext
                                    · cases hEvSl
                                  · cases hEvSl
                                · cases hext
                              · rename_i cIn cOut c0 c1 sC hOutEq hBeg hEn hSt
                                obtain ⟨hInD2, hcInPos⟩ := logicalToDims_2d_inv (htxSh ▸ htxLog)
                                obtain ⟨hOutD2, hcOutPos⟩ := logicalToDims_2d_inv (hOutEq ▸ houtLog)
                                have hInC : inDims.c = cIn := congrArg TensorDims.c hInD2
                                have hInH : inDims.h = 1 := congrArg TensorDims.h hInD2
                                have hInW : inDims.w = 1 := congrArg TensorDims.w hInD2
                                have hOutC : outDims.c = cOut := congrArg TensorDims.c hOutD2
                                have hOutH : outDims.h = 1 := congrArg TensorDims.h hOutD2
                                have hOutW : outDims.w = 1 := congrArg TensorDims.w hOutD2
                                have htxSh2 : txVal.shape = [1, cIn] := htxSh
                                have htySh2 : slVal.shape = [1, cOut] := htyShRaw.trans hOutEq
                                split at hext
                                · rename_i hSlCond
                                  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSlCond
                                  rcases hSlCond with ⟨⟨⟨hsCGe, hc01⟩, hc1Le⟩, hcOEq⟩
                                  have hBegArr : beg = #[0, c0] := Array.toList_inj.mp hBeg
                                  have hStArr : st = #[1, sC] := Array.toList_inj.mp hSt
                                  unfold evalSlice at hEvSl
                                  split at hEvSl
                                  · dsimp only at hEvSl
                                    split at hEvSl
                                    · simp only [Option.some.injEq] at hEvSl
                                      let cStep := if cOut == 1 then 1 else sC
                                      have hCB : c0 + (outDims.c - 1) * cStep < inDims.c := by
                                        rw [hOutC, hInC]
                                        by_cases hc1 : cOut = 1
                                        · simp [cStep, hc1]; omega
                                        · simp only [cStep, beq_false_of_ne hc1, Bool.false_eq_true, ↓reduceIte]
                                          have := hCeilLt (a := c0) (b := c1) (s := sC) (by omega) hc01
                                          rw [hcOEq]; omega
                                      have hPix2 : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
                                          have hch : c0 + ch.val * cStep < inDims.c := by
                                            have hle : ch.val * cStep ≤ (outDims.c - 1) * cStep := Nat.mul_le_mul_right cStep (by omega)
                                            omega
                                          tensorValToTensorLogical outDims slVal htyLog ch r col =
                                            tensorValToTensorLogical inDims txVal htxLog ⟨c0 + ch.val * cStep, hch⟩
                                              ⟨0, by rw [hInH]; exact Nat.zero_lt_one⟩
                                              ⟨0, by rw [hInW]; exact Nat.zero_lt_one⟩ := by
                                        intro ch r col
                                        have hch : c0 + ch.val * cStep < inDims.c := by
                                          have hle : ch.val * cStep ≤ (outDims.c - 1) * cStep := Nat.mul_le_mul_right cStep (by omega)
                                          omega
                                        have hCSMul : ch.val * sC = ch.val * cStep := by
                                          by_cases h1 : cOut = 1
                                          · have : ch.val = 0 := by have := ch.isLt; omega
                                            simp [this]
                                          · simp [cStep, beq_false_of_ne h1]
                                        have hr0 : r.val = 0 := by have := r.isLt; omega
                                        have hcol0 : col.val = 0 := by have := col.isLt; omega
                                        subst hEvSl
                                        have hOutShSl : sliceShape txVal.shape beg en st = [1, cOut] := htySh2
                                        dsimp only [tensorValToTensorLogical]
                                        have hUnf : unflatten (sliceShape txVal.shape beg en st)
                                            (flatIdx4D outDims ch.val r.val col.val) = [0, ch.val] := by
                                          rw [hOutShSl, show flatIdx4D outDims ch.val r.val col.val =
                                              flatIdx4D { c := cOut, h := 1, w := 1 } ch.val 0 0 by
                                            simp [flatIdx4D, hOutH, hOutW, hr0, hcol0]]
                                          exact unflatten_flatIdx4D_2d cOut ⟨ch.val, hOutC ▸ ch.isLt⟩
                                        have hInCoords : (List.range txVal.shape.length).map
                                            (fun i => beg.getD i 0 + (unflatten (sliceShape txVal.shape beg en st)
                                              (flatIdx4D outDims ch.val r.val col.val)).getD i 0 * st.getD i 0) =
                                            [0, c0 + ch.val * cStep] := by
                                          rw [hUnf, htxSh2, hBegArr, hStArr]
                                          simp [List.range, List.range.loop, hCSMul]
                                        have hFlat : flatIndex txVal.shape [0, c0 + ch.val * cStep] =
                                            flatIdx4D inDims (c0 + ch.val * cStep) 0 0 := by
                                          rw [htxSh2, flatIndex_2d, hInD2]
                                        have hFlt : flatIndex txVal.shape [0, c0 + ch.val * cStep] < shapeProd txVal.shape := by
                                          rw [hFlat]
                                          exact flatIdx4D_lt_of_logicalToDims htxLog ⟨c0 + ch.val * cStep, hch⟩
                                            ⟨0, by rw [hInH]; exact Nat.zero_lt_one⟩ ⟨0, by rw [hInW]; exact Nat.zero_lt_one⟩
                                        simp only [hInCoords, hFlt, ↓reduceDIte]
                                        congr 1; apply Fin.ext; exact hFlat
                                      by_cases hNoOp : (c0 == 0 && c1 == cIn && sC == 1) = true
                                      · rw [ite_eq_left hNoOp] at hext
                                        simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                        simp only [Bool.and_eq_true, beq_iff_eq] at hNoOp
                                        rcases hNoOp with ⟨⟨hc00, hc1In⟩, hsC1⟩
                                        have hcEq : cOut = cIn := by
                                          rw [hc00, hc1In, hsC1, Nat.sub_zero] at hcOEq
                                          simp only [ceilDiv, show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, Nat.div_one] at hcOEq
                                          exact hcOEq
                                        have hDimEq : outDims = inDims := by rw [hOutD2, hInD2, hcEq]
                                        subst hDimEq
                                        refine finishAlias inId [1, cIn] outDims txVal houtPos hinSh htxEnv htxLog htyLog fun ch r col => ?_
                                        have hP := hPix2 ch r col
                                        dsimp only at hP
                                        have hcs1 : cStep = 1 := by simp [cStep, hsC1]
                                        have hr0 : r.val = 0 := by have := r.isLt; omega
                                        have hcol0 : col.val = 0 := by have := col.isLt; omega
                                        rw [hP]; congr 1 <;> apply Fin.ext <;> simp [hc00, hcs1, hr0, hcol0]
                                      · rw [ite_eq_right hNoOp] at hext
                                        by_cases hStep1 : (cStep == 1) = true
                                        · rw [show (if (cOut == 1) = true then 1 else sC) = cStep from rfl] at hext
                                          rw [ite_eq_left hStep1] at hext
                                          simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                          rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                          have hcs1 : cStep = 1 := beq_iff_eq.mp hStep1
                                          refine finishSingle outDims (.cSlice (resolveAlias aEnv inId) outId inDims outDims c0) houtPos htyLog rfl ?_ ?_
                                          · refine ⟨by rw [hOutH, hInH], by rw [hOutW, hInW],
                                              by rw [hcs1, Nat.mul_one] at hCB; omega,
                                              rxVal, slVal, hrxLog, htyLog, ?_, ?_, fun ch r col => ?_⟩
                                            · rw [hPresS _ rxLog inDims hRInSh]; exact hrxEnv
                                            · simp [Env.set]
                                            · have hP := hPix2 ch r col
                                              dsimp only at hP
                                              have hr0 : r.val = 0 := by have := r.isLt; omega
                                              have hcol0 : col.val = 0 := by have := col.isLt; omega
                                              rw [hP, ← hRPix]; congr 1 <;> apply Fin.ext <;> simp [hcs1, hr0, hcol0]
                                          · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                            subst hv; simp [hRInSh]
                                        · rw [show (if (cOut == 1) = true then 1 else sC) = cStep from rfl] at hext
                                          rw [ite_eq_right hStep1] at hext
                                          simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                          rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                          refine finishSingle outDims (.slice4D (resolveAlias aEnv inId) outId inDims outDims c0 0 0 cStep 1) houtPos htyLog rfl ?_ ?_
                                          · refine ⟨hCB, by rw [hOutH, hInH]; omega, by rw [hOutW, hInW]; omega,
                                              rxVal, slVal, hrxLog, htyLog, ?_, ?_, fun ch r col => ?_⟩
                                            · rw [hPresS _ rxLog inDims hRInSh]; exact hrxEnv
                                            · simp [Env.set]
                                            · have hP := hPix2 ch r col
                                              dsimp only at hP
                                              have hr0 : r.val = 0 := by have := r.isLt; omega
                                              have hcol0 : col.val = 0 := by have := col.isLt; omega
                                              rw [hP, ← hRPix]; congr 1 <;> apply Fin.ext <;> simp [hr0, hcol0]
                                          · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                            subst hv; simp [hRInSh]
                                    · cases hEvSl
                                  · cases hEvSl
                                · cases hext
                              · cases hext
            · cases hev

private theorem extractCoreConcat_step
    {allowLogical : Bool}
    {synthBase nextSynthId nextSynthId' : ValueId}
    {sEnv sEnv' : CoreShapeEnv} {constEnv constEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState}
    {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    {cEnv cEnv' cEnvExt : Env UInt16}
    {axis : Nat}
    (hOp : nd.op = .concat axis)
    (hBaseLe : synthBase ≤ nextSynthId)
    (hNdLt : maxGraphNodeValueId nd < synthBase)
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    (hall : ∀ p ∈ sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w)
    (htyped : CoreEnvTyped sEnv cEnv)
    (hctyped : CoreConstEnvTyped constEnv cEnv)
    (hAliasValid : CoreAliasEnvValid sEnv aEnv cEnv)
    (hMatValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat)
    (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId nd = some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId'))
    (hev : evalNode coreFp16Sem cEnv nd = some cEnv') :
    ∃ cEnvExt' : Env UInt16,
      nextSynthId ≤ nextSynthId' ∧
      (∀ p ∈ sEnv', p.1 < synthBase) ∧
      (∀ p ∈ sEnv', 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
      CoreEnvTyped sEnv' cEnv' ∧
      CoreConstEnvTyped constEnv' cEnv' ∧
      CoreAliasEnvValid sEnv' aEnv' cEnv' ∧
      CoreMatStateValid synthBase nextSynthId' sEnv' constEnv' cEnvExt' mat' ∧
      (∀ v < synthBase, cEnvExt' v = cEnv' v) ∧
      (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → cEnv' v = cEnv v) ∧
      (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
      (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → lookupLogicalShape sEnv' v = some (logSh, d)) ∧
      (∀ cn ∈ cNodes1,
        CoreNodeSatisfied cEnvExt' cn ∧
        cn.outId < nextSynthId' ∧
        (cn.outId < synthBase → (lookupLogicalShape sEnv' cn.outId).isSome = true) ∧
        (∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupLogicalShape sEnv' v).isSome = true))) := by
  unfold extractCoreDagNode at hext
  cases houtList : nd.outputs.toList with
  | nil => simp [houtList] at hext
  | cons o0 orest =>
    cases orest with
    | cons _ _ => simp [houtList] at hext
    | nil =>
      rcases o0 with ⟨outId, outTy⟩
      simp only [houtList] at hext
      have hOutLt : outId < synthBase :=
        Nat.lt_of_le_of_lt (maxGraphNodeValueId_ge_out (by rw [houtList]; exact List.mem_cons_self ..)) hNdLt
      by_cases hfresh : ((lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome ||
          (lookupCoreQuant mat.qEnv outId).isSome) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hfresh)] at hext; cases hext
      · rw [ite_eq_right_of_eq_false (h := eq_false hfresh)] at hext
        simp only [Bool.or_eq_true, not_or] at hfresh
        have hfreshS : lookupLogicalShape sEnv outId = none := by
          cases hl : lookupLogicalShape sEnv outId with | none => rfl | some _ => simp [hl] at hfresh
        have hfreshC : lookupCoreConst constEnv outId = none := by
          cases hl : lookupCoreConst constEnv outId with | none => rfl | some _ => simp [hl] at hfresh
        -- Common unpacking of `evalNode`
        unfold evalNode at hev
        cases hlu : lookupAll cEnv nd.inputs.toList with
        | none => simp [hlu] at hev
        | some inVals =>
          simp only [hlu, houtList, List.map_cons, List.map_nil] at hev
          cases hopEval : coreFp16Sem.evalOp nd.op inVals [outTy] with
          | none => simp [hopEval] at hev
          | some outVals =>
            simp only [hopEval] at hev
            split at hev
            · rename_i hsm
              cases hev
              have houtValsLen := coreFp16Sem.evalOp_len nd.op inVals [outTy] outVals hopEval
              cases outVals with
              | nil => simp at houtValsLen
              | cons tyVal restOut =>
                cases restOut with
                | cons _ _ => simp at houtValsLen
                | nil =>
                  simp only [shapesMatch, Bool.and_true] at hsm
                  have htyShRaw : tyVal.shape = outTy.shape.toList := list_eq_of_beq hsm
                  let outLog := outTy.shape.toList
                  have hcEnv'Eq : bindOutputs cEnv [(outId, outTy)] [tyVal] = Env.set cEnv outId tyVal := rfl
                  have hPresS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                      Env.set cEnv outId tyVal v = cEnv v := by
                    intro v logSh d hlv; unfold Env.set
                    have hne : (v == outId) = false := by
                      cases hbv : (v == outId) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hbv; subst heq; rw [hfreshS] at hlv; cases hlv
                    simp [hne]
                  have hPresC : ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
                      Env.set cEnv outId tyVal v = cEnv v := by
                    intro v sh ws hlv; unfold Env.set
                    have hne : (v == outId) = false := by
                      cases hbv : (v == outId) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hbv; subst heq; rw [hfreshC] at hlv; cases hlv
                    simp [hne]
                  have hLookupLt : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → v < synthBase := by
                    intro v logSh d hlv
                    obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hlv
                    rw [← hpid]; exact hShapeLt p hp
                  have hPresShape : ∀ (outDims : TensorDims) v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                      lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d) := by
                    intro outDims v logSh d hlv
                    have hne : (outId == v) = false := by
                      cases hb : (outId == v) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hb; subst heq; rw [hfreshS] at hlv; cases hlv
                    unfold lookupLogicalShape; simp [hne, hlv]
                  have hExtAgree1 : ∀ v < synthBase,
                      Env.set cEnvExt outId tyVal v = Env.set cEnv outId tyVal v := by
                    intro v hv; unfold Env.set
                    by_cases heq : v == outId
                    · simp [heq]
                    · simp [heq, hExtAgree v hv]
                  have hPresSynth1 : ∀ v, synthBase ≤ v → v < nextSynthId →
                      Env.set cEnvExt outId tyVal v = cEnvExt v := by
                    intro v hlo _; unfold Env.set
                    have hne : (v == outId) = false :=
                      beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo))
                    simp [hne]
                  have finishSingle :
                      ∀ (outDims : TensorDims) (cn : DagAneNode),
                        (0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) →
                        logicalToDims? tyVal.shape = some outDims →
                        cn.outId = outId →
                        CoreNodeSatisfied (Env.set cEnv outId tyVal) cn →
                        (∀ v ∈ cn.inIds, (lookupLogicalShape sEnv v).isSome = true) →
                        ∃ cEnvExt' : Env UInt16,
                          nextSynthId ≤ nextSynthId ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase) ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
                          CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) ∧
                          CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) ∧
                          CoreAliasEnvValid ((outId, outLog, outDims) :: sEnv) aEnv (Env.set cEnv outId tyVal) ∧
                          CoreMatStateValid synthBase nextSynthId ((outId, outLog, outDims) :: sEnv) constEnv cEnvExt' mat ∧
                          (∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v) ∧
                          (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                            lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d)) ∧
                          (∀ cn0 ∈ [cn],
                            CoreNodeSatisfied cEnvExt' cn0 ∧
                            cn0.outId < nextSynthId ∧
                            (cn0.outId < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) cn0.outId).isSome = true) ∧
                            (∀ v ∈ cn0.inIds, v < nextSynthId ∧
                              (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true))) := by
                    intro outDims cn houtPos htyLog hCnOut hSat hInSome
                    have hShapeLt' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact hOutLt
                      · exact hShapeLt p hm'
                    have hall' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact houtPos
                      · exact hall p hm'
                    have hTyped' : CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                      intro v lsh d hlv; unfold lookupLogicalShape at hlv
                      by_cases heq : outId == v
                      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                        rcases hlv with ⟨rfl, rfl⟩
                        have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                        exact ⟨tyVal, by simp [Env.set], htyShRaw, htyLog⟩
                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                        rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv
                    have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                      rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                    refine ⟨Env.set cEnvExt outId tyVal, Nat.le_refl _, hShapeLt', hall', hTyped', hCTyped',
                      coreAliasEnvValid_step hAliasValid hfreshS hPresS (hPresShape outDims),
                      coreMatStateValid_mono (Nat.le_refl _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynth1 hMatValid,
                      hExtAgree1, hPresS, hPresSynth1, hPresShape outDims, ?_⟩
                    intro cn0 hmem; simp only [List.mem_singleton] at hmem; subst hmem
                    refine ⟨coreNodeSatisfied_of_agree hSat (hExtAgree1 _ (hCnOut ▸ hOutLt)) (fun v hv => by
                        have hs := hInSome v hv
                        cases hlv : lookupLogicalShape sEnv v with
                        | none => simp [hlv] at hs
                        | some entry => exact hExtAgree1 v (hLookupLt v entry.1 entry.2 hlv)),
                      Nat.lt_of_lt_of_le (hCnOut ▸ hOutLt) hBaseLe,
                      fun _ => by rw [hCnOut]; simp [lookupLogicalShape], fun v hv => ?_⟩
                    have hs := hInSome v hv
                    cases hlv : lookupLogicalShape sEnv v with
                    | none => simp [hlv] at hs
                    | some entry =>
                      have hvLt := hLookupLt v entry.1 entry.2 hlv
                      exact ⟨Nat.lt_of_lt_of_le hvLt hBaseLe, fun _ => by rw [hPresShape outDims v entry.1 entry.2 hlv]; rfl⟩
                  have finishAlias :
                      ∀ (inId : ValueId) (inLog : List Nat) (outDims : TensorDims) (txVal : TensorVal UInt16),
                        (0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) →
                        lookupLogicalShape sEnv inId = some (inLog, outDims) →
                        cEnv inId = some txVal →
                        (hInLog : logicalToDims? txVal.shape = some outDims) →
                        (hOutLog : logicalToDims? tyVal.shape = some outDims) →
                        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
                          tensorValToTensorLogical outDims tyVal hOutLog ch r col =
                            tensorValToTensorLogical outDims txVal hInLog ch r col) →
                        ∃ cEnvExt' : Env UInt16,
                          nextSynthId ≤ nextSynthId ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase) ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
                          CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) ∧
                          CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) ∧
                          CoreAliasEnvValid ((outId, outLog, outDims) :: sEnv) ((outId, resolveAlias aEnv inId) :: aEnv) (Env.set cEnv outId tyVal) ∧
                          CoreMatStateValid synthBase nextSynthId ((outId, outLog, outDims) :: sEnv) constEnv cEnvExt' mat ∧
                          (∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v) ∧
                          (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                            lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d)) ∧
                          (∀ cn0 ∈ ([] : List DagAneNode),
                            CoreNodeSatisfied cEnvExt' cn0 ∧
                            cn0.outId < nextSynthId ∧
                            (cn0.outId < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) cn0.outId).isSome = true) ∧
                            (∀ v ∈ cn0.inIds, v < nextSynthId ∧
                              (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true))) := by
                    intro inId inLog outDims txVal houtPos hInSh hInEnv hInLog htyLog hPix
                    have hShapeLt' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact hOutLt
                      · exact hShapeLt p hm'
                    have hall' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact houtPos
                      · exact hall p hm'
                    have hTyped' : CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                      intro v lsh d hlv; unfold lookupLogicalShape at hlv
                      by_cases heq : outId == v
                      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                        rcases hlv with ⟨rfl, rfl⟩
                        have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                        exact ⟨tyVal, by simp [Env.set], htyShRaw, htyLog⟩
                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                        rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv
                    have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                      rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                    exact ⟨Env.set cEnvExt outId tyVal, Nat.le_refl _, hShapeLt', hall', hTyped', hCTyped',
                      coreAliasEnvValid_alias hAliasValid hInSh hInEnv hInLog htyLog hPix hPresS (hPresShape outDims),
                      coreMatStateValid_mono (Nat.le_refl _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynth1 hMatValid,
                      hExtAgree1, hPresS, hPresSynth1, hPresShape outDims, fun _ hm => by cases hm⟩
                  simp only [hOp] at hext hopEval
                  split at hext
                  · cases hext
                  · cases hdims : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
                    | none => simp [hdims] at hext
                    | some outDims =>
                      simp only [hdims] at hext
                      have houtLog : logicalToDims? outTy.shape.toList = some outDims := outDims?_to_logicalToDims hdims
                      have houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w := logicalToDims_pos houtLog
                      have htyLog : logicalToDims? tyVal.shape = some outDims := by rw [htyShRaw]; exact houtLog
                      by_cases hSzLt2 : nd.inputs.size < 2
                      · simp only [hSzLt2, ↓reduceIte] at hext; cases hext
                      · simp only [hSzLt2, ↓reduceIte] at hext
                        cases hInDs : lookupLogicalShapeList sEnv nd.inputs.toList with
                        | none => simp [hInDs] at hext
                        | some inPairs =>
                          simp only [hInDs] at hext
                          let inDims := inPairs.map Prod.snd
                          obtain ⟨hMemIn, vals, ts, hLuVals, hCci, hMatch, hLenV, hShV⟩ :=
                            lookupLogicalShapeList_base htyped hInDs
                          obtain ⟨hCciR, hMemInR⟩ := coreConcatInputs_resolveAlias hAliasValid hInDs hCci
                          have hValsEq : inVals = vals := Option.some.inj (hlu.symm.trans hLuVals)
                          subst hValsEq
                          have hCatLaw := coreFp16Sem_viewLaw.concat_law (.concat axis) axis inVals outTy rfl
                          rw [hCatLaw] at hopEval
                          cases hEvCat : evalConcat axis inVals with
                          | none => simp [hEvCat] at hopEval
                          | some catVal =>
                            simp only [hEvCat, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                            subst hopEval
                            unfold evalConcat at hEvCat
                            cases hInValsCons : inVals with
                            | nil => simp [hInValsCons] at hEvCat
                            | cons v0 vsRest =>
                              simp only [hInValsCons] at hEvCat
                              split at hEvCat
                              · cases hEvCat
                              · split at hEvCat
                                · cases hEvCat
                                · split at hEvCat
                                  · simp only [Option.some.injEq] at hEvCat
                                    have hCciRSet : CoreConcatInputs (Env.set cEnv outId catVal)
                                        (nd.inputs.toList.map (resolveAlias aEnv)) inDims ts :=
                                      coreConcatInputs_of_agree hCciR fun v hv => by
                                        have hsome := hMemInR v hv
                                        cases hlv : lookupLogicalShape sEnv v with
                                        | none => simp [hlv] at hsome
                                        | some entry => exact hPresS v entry.1 entry.2 hlv
                                    cases hOutCases : outTy.shape.toList with
                                    | nil => simp [hOutCases] at hext
                                    | cons a0 r1 =>
                                      cases r1 with
                                      | nil => simp [hOutCases] at hext
                                      | cons a1 r2 =>
                                        cases r2 with
                                        | nil =>
                                          cases a0 with
                                          | zero => simp [hOutCases] at hext
                                          | succ a0' =>
                                            cases a0' with
                                            | succ _ => simp [hOutCases] at hext
                                            | zero =>
                                              simp only [hOutCases] at hext
                                              split at hext
                                              · rename_i hCond2
                                                simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                                rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                                simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hCond2
                                                rcases hCond2 with ⟨⟨rfl, hAll2⟩, hSum2⟩
                                                obtain ⟨hOutD2, ha1Pos⟩ := logicalToDims_2d_inv (hOutCases ▸ houtLog)
                                                have hOutC2 : outDims.c = a1 := congrArg TensorDims.c hOutD2
                                                have hOutH2 : outDims.h = 1 := congrArg TensorDims.h hOutD2
                                                have hOutW2 : outDims.w = 1 := congrArg TensorDims.w hOutD2
                                                have hv0Len : v0.shape.length = 2 := by
                                                  have h0 : 0 < inVals.length := by rw [hInValsCons]; simp
                                                  have h0p : 0 < inPairs.length := hLenV ▸ h0
                                                  have hsh0 := hShV 0 h0 h0p
                                                  simp only [hInValsCons, List.getElem_cons_zero] at hsh0
                                                  rw [hsh0]; exact hAll2 _ (List.getElem_mem h0p)
                                                rw [show [0 + 1, a1] = outLog from hOutCases.symm]
                                                refine finishSingle outDims (.cConcat (nd.inputs.toList.map (resolveAlias aEnv)) outId inDims outDims) houtPos htyLog rfl ?_ ?_
                                                · refine ⟨catVal, htyLog, ts, by simp [Env.set], hCciRSet, fun ch r col => ?_⟩
                                                  subst hEvCat
                                                  have hOutShCat : ((List.range v0.shape.length).map fun i =>
                                                      if i == 1 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
                                                      else v0.shape.getD i 0) = [1, a1] := by
                                                    simpa [hInValsCons] using htyShRaw.trans hOutCases
                                                  have hr0 : r.val = 0 := by have := r.isLt; omega
                                                  have hcol0 : col.val = 0 := by have := col.isLt; omega
                                                  dsimp only [tensorValToTensorLogical]
                                                  have hUnf : unflatten ((List.range v0.shape.length).map fun i =>
                                                      if i == 1 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
                                                      else v0.shape.getD i 0)
                                                      (flatIdx4D outDims ch.val r.val col.val) = [0, ch.val] := by
                                                    rw [hOutShCat, show flatIdx4D outDims ch.val r.val col.val =
                                                        flatIdx4D { c := a1, h := 1, w := 1 } ch.val 0 0 by
                                                      simp [flatIdx4D, hOutH2, hOutW2, hr0, hcol0]]
                                                    exact unflatten_flatIdx4D_2d a1 ⟨ch.val, hOutC2 ▸ ch.isLt⟩
                                                  obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
                                                    concatValsMatch_2d_c hMatch ch.val ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
                                                      (fun p hp => hAll2 p hp) (by rw [show inPairs.map Prod.snd = inDims from rfl, hSum2]; exact hOutC2 ▸ ch.isLt)
                                                  rw [hInValsCons] at hCL
                                                  have hInCoords : (List.range v0.shape.length).map
                                                      (fun i => if i == 1 then localAx
                                                        else (unflatten ((List.range v0.shape.length).map fun i =>
                                                          if i == 1 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
                                                          else v0.shape.getD i 0)
                                                          (flatIdx4D outDims ch.val r.val col.val)).getD i 0) =
                                                      [0, localAx] := by
                                                    rw [hUnf, hv0Len]; rfl
                                                  have hAxCoord : (unflatten ((List.range v0.shape.length).map fun i =>
                                                      if i == 1 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
                                                      else v0.shape.getD i 0)
                                                      (flatIdx4D outDims ch.val r.val col.val)).getD 1 0 = ch.val := by
                                                    rw [hUnf]; rfl
                                                  simp only [hAxCoord, hCL, hInCoords, hFlt, ↓reduceDIte]
                                                  rw [hEqPix]
                                                  have hCast : evalConcatPixel 1 1 ts ch.val ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ =
                                                      evalConcatPixel outDims.h outDims.w ts ch.val r col := by
                                                    cases hOutD2
                                                    have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext hr0
                                                    have hcolEq : col = ⟨0, Nat.zero_lt_one⟩ := Fin.ext hcol0
                                                    subst hrEq; subst hcolEq; rfl
                                                  exact hCast
                                                · intro v hv; exact hMemInR v hv
                                              · cases hext
                                        | cons a2 r3 =>
                                          cases r3 with
                                          | nil =>
                                            simp only [hOutCases] at hext
                                            split at hext
                                            · rename_i hCond3
                                              simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                              rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                              simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hCond3
                                              rcases hCond3 with ⟨⟨⟨rfl, hAll3⟩, _⟩, hSum3⟩
                                              obtain ⟨hOutD3, ha0Pos, ha1Pos, ha2Pos⟩ := logicalToDims_3d_inv (hOutCases ▸ houtLog)
                                              have hOutC3 : outDims.c = a0 * a1 := congrArg TensorDims.c hOutD3
                                              have hOutH3 : outDims.h = 1 := congrArg TensorDims.h hOutD3
                                              have hOutW3 : outDims.w = a2 := congrArg TensorDims.w hOutD3
                                              have hAll3Spec : ∀ p ∈ inPairs, ∃ kI, p.1 = [a0, a1, kI] ∧ p.2 = { c := a0 * a1, h := 1, w := kI } := by
                                                have hLogIn : ∀ {vs : List (TensorVal UInt16)} {es : List (List Nat × TensorDims)}
                                                    {ts' : List ((d : TensorDims) × Tensor UInt16 d)},
                                                    ConcatValsMatch vs es ts' → ∀ p ∈ es, logicalToDims? p.1 = some p.2 := by
                                                  intro vs
                                                  induction vs with
                                                  | nil =>
                                                    intro es ts' hm; cases es <;> cases ts' <;> first | exact False.elim hm | (intro _ hp; cases hp)
                                                  | cons v vs ih =>
                                                    intro es ts' hm
                                                    cases es with
                                                    | nil => exact False.elim hm
                                                    | cons e es =>
                                                      cases ts' with
                                                      | nil => exact False.elim hm
                                                      | cons t ts' =>
                                                        rcases e with ⟨ls, d⟩; rcases t with ⟨d', tv⟩
                                                        rcases hm with ⟨rfl, hvSh, ⟨hvLog, _⟩, hRest⟩
                                                        intro p hp
                                                        rcases List.mem_cons.mp hp with rfl | hp'
                                                        · rw [← hvSh]; exact hvLog
                                                        · exact ih hRest p hp'
                                                intro p hp
                                                have hpm := hAll3 p hp
                                                have hpl := hLogIn hMatch p hp
                                                cases hp1 : p.1 with
                                                | nil => simp [hp1] at hpm
                                                | cons hI t1 =>
                                                  cases t1 with
                                                  | nil => simp [hp1] at hpm
                                                  | cons mI t2 =>
                                                    cases t2 with
                                                    | nil => simp [hp1] at hpm
                                                    | cons kI t3 =>
                                                      cases t3 with
                                                      | cons _ _ => simp [hp1] at hpm
                                                      | nil =>
                                                        simp only [hp1, Bool.and_eq_true, beq_iff_eq] at hpm
                                                        rcases hpm with ⟨rfl, rfl⟩
                                                        rw [hp1] at hpl
                                                        exact ⟨kI, rfl, (logicalToDims_3d_inv hpl).1⟩
                                              have hv0Len : v0.shape.length = 3 := by
                                                have h0 : 0 < inVals.length := by rw [hInValsCons]; simp
                                                have h0p : 0 < inPairs.length := hLenV ▸ h0
                                                have hsh0 := hShV 0 h0 h0p
                                                simp only [hInValsCons, List.getElem_cons_zero] at hsh0
                                                obtain ⟨kI, hp1, _⟩ := hAll3Spec _ (List.getElem_mem h0p)
                                                rw [hsh0, hp1]; rfl
                                              rw [show [a0, a1, a2] = outLog from hOutCases.symm]
                                              refine finishSingle outDims (.hwConcat (nd.inputs.toList.map (resolveAlias aEnv)) outId inDims outDims 3) houtPos htyLog rfl ?_ ?_
                                              · refine ⟨catVal, htyLog, ts, by simp [Env.set], hCciRSet, fun ch r col => ?_⟩
                                                subst hEvCat
                                                have hOutShCat : ((List.range v0.shape.length).map fun i =>
                                                    if i == 2 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 2 0) 0
                                                    else v0.shape.getD i 0) = [a0, a1, a2] := by
                                                  simpa [hInValsCons] using htyShRaw.trans hOutCases
                                                have hr0 : r.val = 0 := by have := r.isLt; omega
                                                dsimp only [tensorValToTensorLogical]
                                                have hUnf : unflatten ((List.range v0.shape.length).map fun i =>
                                                    if i == 2 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 2 0) 0
                                                    else v0.shape.getD i 0)
                                                    (flatIdx4D outDims ch.val r.val col.val) = [ch.val / a1, ch.val % a1, col.val] := by
                                                  rw [hOutShCat, show flatIdx4D outDims ch.val r.val col.val =
                                                      flatIdx4D { c := a0 * a1, h := 1, w := a2 } ch.val 0 col.val by
                                                    simp [flatIdx4D, hOutH3, hOutW3, hr0]]
                                                  exact unflatten_flatIdx4D_3d a0 a1 a2
                                                    ⟨ch.val, hOutC3 ▸ ch.isLt⟩ ⟨col.val, hOutW3 ▸ col.isLt⟩
                                                obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
                                                  concatValsMatch_3d_w hMatch a0 a1 a2 ⟨ch.val, hOutC3 ▸ ch.isLt⟩
                                                    ⟨0, Nat.zero_lt_one⟩ ⟨col.val, hOutW3 ▸ col.isLt⟩ col.val
                                                    hAll3Spec (by rw [show inPairs.map Prod.snd = inDims from rfl, hSum3]; exact hOutW3 ▸ col.isLt)
                                                rw [hInValsCons] at hCL
                                                have hInCoords : (List.range v0.shape.length).map
                                                    (fun i => if i == 2 then localAx
                                                      else (unflatten ((List.range v0.shape.length).map fun i =>
                                                        if i == 2 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 2 0) 0
                                                        else v0.shape.getD i 0)
                                                        (flatIdx4D outDims ch.val r.val col.val)).getD i 0) =
                                                    [ch.val / a1, ch.val % a1, localAx] := by
                                                  rw [hUnf, hv0Len]; rfl
                                                have hAxCoord : (unflatten ((List.range v0.shape.length).map fun i =>
                                                    if i == 2 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 2 0) 0
                                                    else v0.shape.getD i 0)
                                                    (flatIdx4D outDims ch.val r.val col.val)).getD 2 0 = col.val := by
                                                  rw [hUnf]; rfl
                                                simp only [hAxCoord, hCL, hInCoords, hFlt, ↓reduceDIte]
                                                rw [hEqPix]
                                                cases hOutD3
                                                simp only [show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
                                                have hrEq : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = r := Fin.ext hr0.symm
                                                rw [hrEq]
                                              · intro v hv; exact hMemInR v hv
                                            · cases hext
                                          | cons a3 r4 =>
                                            cases r4 with
                                            | cons _ _ => simp [hOutCases] at hext
                                            | nil =>
                                              cases a0 with
                                              | zero => simp [hOutCases] at hext
                                              | succ a0' =>
                                                cases a0' with
                                                | succ _ => simp [hOutCases] at hext
                                                | zero =>
                                                  simp only [hOutCases] at hext
                                                  have hOutD4 : outDims = { c := a1, h := a2, w := a3 } :=
                                                    (logicalToDims_4d_inv (hOutCases ▸ houtLog)).1
                                                  have htySh4 : catVal.shape = [1, outDims.c, outDims.h, outDims.w] := by
                                                    rw [htyShRaw, hOutCases, hOutD4]
                                                  by_cases hNot4 : (!inPairs.all (fun p => p.1.length == 4)) = true
                                                  · rw [ite_eq_left_of_eq_true (h := eq_true hNot4)] at hext; cases hext
                                                  · rw [ite_eq_right_of_eq_false (h := eq_false hNot4)] at hext
                                                    have hAll4 : ∀ p ∈ inPairs, p.1.length = 4 := by
                                                      have hallB : inPairs.all (fun p => p.1.length == 4) = true := by
                                                        cases hb : inPairs.all (fun p => p.1.length == 4) with
                                                        | true => rfl
                                                        | false => exfalso; exact hNot4 (by simp [hb])
                                                      intro p hp; exact beq_iff_eq.mp (List.all_eq_true.mp hallB p hp)
                                                    have hv0Len : v0.shape.length = 4 := by
                                                      have h0 : 0 < inVals.length := by rw [hInValsCons]; simp
                                                      have h0p : 0 < inPairs.length := hLenV ▸ h0
                                                      have hsh0 := hShV 0 h0 h0p
                                                      simp only [hInValsCons, List.getElem_cons_zero] at hsh0
                                                      rw [hsh0]; exact hAll4 _ (List.getElem_mem h0p)
                                                    by_cases hAx1 : (axis == 1) = true
                                                    · rw [ite_eq_left_of_eq_true (h := eq_true hAx1)] at hext
                                                      have hAxEq1 : axis = 1 := beq_iff_eq.mp hAx1
                                                      subst hAxEq1
                                                      split at hext
                                                      · rename_i hCatCond
                                                        simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                                        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                                        simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hCatCond
                                                        rcases hCatCond with ⟨hAllHW, hSumC⟩
                                                        rw [show [0 + 1, a1, a2, a3] = outLog from hOutCases.symm]
                                                        refine finishSingle outDims (.cConcat (nd.inputs.toList.map (resolveAlias aEnv)) outId inDims outDims) houtPos htyLog rfl ?_ ?_
                                                        · refine ⟨catVal, htyLog, ts, by simp [Env.set], hCciRSet, fun ch r col => ?_⟩
                                                          subst hEvCat
                                                          have hOutShCat : ((List.range v0.shape.length).map fun i =>
                                                              if i == 1 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
                                                              else v0.shape.getD i 0) = [1, outDims.c, outDims.h, outDims.w] := by
                                                            simpa [hInValsCons] using htySh4
                                                          dsimp only [tensorValToTensorLogical]
                                                          have hUnf : unflatten ((List.range v0.shape.length).map fun i =>
                                                              if i == 1 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
                                                              else v0.shape.getD i 0)
                                                              (flatIdx4D outDims ch.val r.val col.val) = [0, ch.val, r.val, col.val] := by
                                                            rw [hOutShCat]; exact unflatten_flatIdx4D outDims ch r col
                                                          obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
                                                            concatValsMatch_4d_c hMatch outDims.h outDims.w ch.val r col
                                                              (fun p hp => ⟨hAll4 p hp, hAllHW p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩)
                                                              (by rw [show inPairs.map Prod.snd = inDims from rfl, hSumC]; exact ch.isLt)
                                                          rw [hInValsCons] at hCL
                                                          have hInCoords : (List.range v0.shape.length).map
                                                              (fun i => if i == 1 then localAx
                                                                else (unflatten ((List.range v0.shape.length).map fun i =>
                                                                  if i == 1 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
                                                                  else v0.shape.getD i 0)
                                                                  (flatIdx4D outDims ch.val r.val col.val)).getD i 0) =
                                                              [0, localAx, r.val, col.val] := by
                                                            rw [hUnf, hv0Len]; rfl
                                                          have hAxCoord : (unflatten ((List.range v0.shape.length).map fun i =>
                                                              if i == 1 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 1 0) 0
                                                              else v0.shape.getD i 0)
                                                              (flatIdx4D outDims ch.val r.val col.val)).getD 1 0 = ch.val := by
                                                            rw [hUnf]; rfl
                                                          simp only [hAxCoord, hCL, hInCoords, hFlt, ↓reduceDIte]
                                                          exact hEqPix
                                                        · intro v hv; exact hMemInR v hv
                                                      · cases hext
                                                    · rw [ite_eq_right_of_eq_false (h := eq_false hAx1)] at hext
                                                      by_cases hHwAx : (axis == 2 || axis == 3) = true
                                                      · rw [ite_eq_left_of_eq_true (h := eq_true hHwAx)] at hext
                                                        simp only [Bool.or_eq_true, beq_iff_eq] at hHwAx
                                                        let compatOk :=
                                                          if axis == 2 then inDims.all (fun d => d.c == outDims.c && d.w == outDims.w)
                                                          else inDims.all (fun d => d.c == outDims.c && d.h == outDims.h) && wConcatPrefixAligned 0 inDims
                                                        let sumOk := hwConcatSumAxis axis inDims == (if axis == 2 then outDims.h else outDims.w)
                                                        change (if (compatOk && sumOk) = true then _ else none) = _ at hext
                                                        by_cases hCatCond : (compatOk && sumOk) = true
                                                        · simp only [hCatCond, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
                                                          rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                                          simp only [Bool.and_eq_true] at hCatCond
                                                          rcases hCatCond with ⟨hCompat, hSumEq⟩
                                                          simp only [sumOk, beq_iff_eq] at hSumEq
                                                          have hAllD : ∀ p ∈ inPairs, p.1.length = 4 ∧ p.2.c = outDims.c ∧
                                                              (axis = 2 → p.2.w = outDims.w) ∧ (axis = 3 → p.2.h = outDims.h) := by
                                                            intro p hp
                                                            have hd : p.2 ∈ inDims := List.mem_map.mpr ⟨p, hp, rfl⟩
                                                            rcases hHwAx with h2 | h3
                                                            · simp only [compatOk, h2, beq_self_eq_true, ↓reduceIte, List.all_eq_true,
                                                                Bool.and_eq_true, beq_iff_eq] at hCompat
                                                              have ⟨hc, hw⟩ := hCompat p.2 hd
                                                              exact ⟨hAll4 p hp, hc, fun _ => hw, fun h => absurd (h2.symm.trans h) (by decide)⟩
                                                            · simp only [compatOk, h3, show ((3 : Nat) == 2) = false from rfl,
                                                                Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, List.all_eq_true,
                                                                beq_iff_eq] at hCompat
                                                              have ⟨hc, hh⟩ := hCompat.1 p.2 hd
                                                              exact ⟨hAll4 p hp, hc, fun h => absurd (h3.symm.trans h) (by decide), fun _ => hh⟩
                                                          rw [show [0 + 1, a1, a2, a3] = outLog from hOutCases.symm]
                                                          refine finishSingle outDims (.hwConcat (nd.inputs.toList.map (resolveAlias aEnv)) outId inDims outDims axis) houtPos htyLog rfl ?_ ?_
                                                          · refine ⟨catVal, htyLog, ts, by simp [Env.set], hCciRSet, fun ch r col => ?_⟩
                                                            subst hEvCat
                                                            have hOutShCat : ((List.range v0.shape.length).map fun i =>
                                                                if i == axis then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD axis 0) 0
                                                                else v0.shape.getD i 0) = [1, outDims.c, outDims.h, outDims.w] := by
                                                              simpa [hInValsCons] using htySh4
                                                            dsimp only [tensorValToTensorLogical]
                                                            have hUnf : unflatten ((List.range v0.shape.length).map fun i =>
                                                                if i == axis then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD axis 0) 0
                                                                else v0.shape.getD i 0)
                                                                (flatIdx4D outDims ch.val r.val col.val) = [0, ch.val, r.val, col.val] := by
                                                              rw [hOutShCat]; exact unflatten_flatIdx4D outDims ch r col
                                                            have hCoordLt : (if axis == 2 then r.val else col.val) < hwConcatSumAxis axis (inPairs.map Prod.snd) := by
                                                              rw [show inPairs.map Prod.snd = inDims from rfl, hSumEq]
                                                              rcases hHwAx with rfl | rfl
                                                              · exact r.isLt
                                                              · exact col.isLt
                                                            obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
                                                              concatValsMatch_4d_hw hMatch axis outDims ch r col (if axis == 2 then r.val else col.val) hHwAx hAllD hCoordLt
                                                            rw [hInValsCons] at hCL
                                                            rcases hHwAx with rfl | rfl
                                                            · have hInCoords : (List.range v0.shape.length).map
                                                                  (fun i => if i == 2 then localAx
                                                                    else (unflatten ((List.range v0.shape.length).map fun i =>
                                                                      if i == 2 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 2 0) 0
                                                                      else v0.shape.getD i 0)
                                                                      (flatIdx4D outDims ch.val r.val col.val)).getD i 0) =
                                                                  [0, ch.val, localAx, col.val] := by
                                                                rw [hUnf, hv0Len]; rfl
                                                              have hAxCoord : (unflatten ((List.range v0.shape.length).map fun i =>
                                                                  if i == 2 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 2 0) 0
                                                                  else v0.shape.getD i 0)
                                                                  (flatIdx4D outDims ch.val r.val col.val)).getD 2 0 = r.val := by
                                                                rw [hUnf]; rfl
                                                              simp only [beq_self_eq_true, ↓reduceIte] at hFlt hCL hEqPix ⊢
                                                              simp only [hAxCoord, hCL, hInCoords, hFlt, ↓reduceDIte]
                                                              exact hEqPix
                                                            · have hInCoords : (List.range v0.shape.length).map
                                                                  (fun i => if i == 3 then localAx
                                                                    else (unflatten ((List.range v0.shape.length).map fun i =>
                                                                      if i == 3 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 3 0) 0
                                                                      else v0.shape.getD i 0)
                                                                      (flatIdx4D outDims ch.val r.val col.val)).getD i 0) =
                                                                  [0, ch.val, r.val, localAx] := by
                                                                rw [hUnf, hv0Len]; rfl
                                                              have hAxCoord : (unflatten ((List.range v0.shape.length).map fun i =>
                                                                  if i == 3 then (v0 :: vsRest).foldl (fun acc t => acc + t.shape.getD 3 0) 0
                                                                  else v0.shape.getD i 0)
                                                                  (flatIdx4D outDims ch.val r.val col.val)).getD 3 0 = col.val := by
                                                                rw [hUnf]; rfl
                                                              simp only [show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hFlt hCL hEqPix ⊢
                                                              simp only [hAxCoord, hCL, hInCoords, hFlt, ↓reduceDIte]
                                                              exact hEqPix
                                                          · intro v hv; exact hMemInR v hv
                                                        · simp only [hCatCond] at hext; cases hext
                                                      · rw [ite_eq_right_of_eq_false (h := eq_false hHwAx)] at hext; cases hext
                                  · cases hEvCat
            · cases hev

private theorem extractCoreReduce_step
    {allowLogical : Bool}
    {synthBase nextSynthId nextSynthId' : ValueId}
    {sEnv sEnv' : CoreShapeEnv} {constEnv constEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState}
    {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    {cEnv cEnv' cEnvExt : Env UInt16}
    {op : Pool.ReduceOp} {axes : Array Nat} {keepDims : Bool} {eps : UInt16}
    (hOp : nd.op = .reduce op axes keepDims eps)
    (hBaseLe : synthBase ≤ nextSynthId)
    (hNdLt : maxGraphNodeValueId nd < synthBase)
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    (hall : ∀ p ∈ sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w)
    (htyped : CoreEnvTyped sEnv cEnv)
    (hctyped : CoreConstEnvTyped constEnv cEnv)
    (hAliasValid : CoreAliasEnvValid sEnv aEnv cEnv)
    (hMatValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat)
    (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId nd = some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId'))
    (hev : evalNode coreFp16Sem cEnv nd = some cEnv') :
    ∃ cEnvExt' : Env UInt16,
      nextSynthId ≤ nextSynthId' ∧
      (∀ p ∈ sEnv', p.1 < synthBase) ∧
      (∀ p ∈ sEnv', 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
      CoreEnvTyped sEnv' cEnv' ∧
      CoreConstEnvTyped constEnv' cEnv' ∧
      CoreAliasEnvValid sEnv' aEnv' cEnv' ∧
      CoreMatStateValid synthBase nextSynthId' sEnv' constEnv' cEnvExt' mat' ∧
      (∀ v < synthBase, cEnvExt' v = cEnv' v) ∧
      (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → cEnv' v = cEnv v) ∧
      (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
      (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → lookupLogicalShape sEnv' v = some (logSh, d)) ∧
      (∀ cn ∈ cNodes1,
        CoreNodeSatisfied cEnvExt' cn ∧
        cn.outId < nextSynthId' ∧
        (cn.outId < synthBase → (lookupLogicalShape sEnv' cn.outId).isSome = true) ∧
        (∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupLogicalShape sEnv' v).isSome = true))) := by
  unfold extractCoreDagNode at hext
  cases houtList : nd.outputs.toList with
  | nil => simp [houtList] at hext
  | cons o0 orest =>
    cases orest with
    | cons _ _ => simp [houtList] at hext
    | nil =>
      rcases o0 with ⟨outId, outTy⟩
      simp only [houtList] at hext
      have hOutLt : outId < synthBase :=
        Nat.lt_of_le_of_lt (maxGraphNodeValueId_ge_out (by rw [houtList]; exact List.mem_cons_self ..)) hNdLt
      by_cases hfresh : ((lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome ||
          (lookupCoreQuant mat.qEnv outId).isSome) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hfresh)] at hext; cases hext
      · rw [ite_eq_right_of_eq_false (h := eq_false hfresh)] at hext
        simp only [Bool.or_eq_true, not_or] at hfresh
        have hfreshS : lookupLogicalShape sEnv outId = none := by
          cases hl : lookupLogicalShape sEnv outId with | none => rfl | some _ => simp [hl] at hfresh
        have hfreshC : lookupCoreConst constEnv outId = none := by
          cases hl : lookupCoreConst constEnv outId with | none => rfl | some _ => simp [hl] at hfresh
        -- Common unpacking of `evalNode`
        unfold evalNode at hev
        cases hlu : lookupAll cEnv nd.inputs.toList with
        | none => simp [hlu] at hev
        | some inVals =>
          simp only [hlu, houtList, List.map_cons, List.map_nil] at hev
          cases hopEval : coreFp16Sem.evalOp nd.op inVals [outTy] with
          | none => simp [hopEval] at hev
          | some outVals =>
            simp only [hopEval] at hev
            split at hev
            · rename_i hsm
              cases hev
              have houtValsLen := coreFp16Sem.evalOp_len nd.op inVals [outTy] outVals hopEval
              cases outVals with
              | nil => simp at houtValsLen
              | cons tyVal restOut =>
                cases restOut with
                | cons _ _ => simp at houtValsLen
                | nil =>
                  simp only [shapesMatch, Bool.and_true] at hsm
                  have htyShRaw : tyVal.shape = outTy.shape.toList := list_eq_of_beq hsm
                  let outLog := outTy.shape.toList
                  have hcEnv'Eq : bindOutputs cEnv [(outId, outTy)] [tyVal] = Env.set cEnv outId tyVal := rfl
                  have hPresS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                      Env.set cEnv outId tyVal v = cEnv v := by
                    intro v logSh d hlv; unfold Env.set
                    have hne : (v == outId) = false := by
                      cases hbv : (v == outId) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hbv; subst heq; rw [hfreshS] at hlv; cases hlv
                    simp [hne]
                  have hPresC : ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
                      Env.set cEnv outId tyVal v = cEnv v := by
                    intro v sh ws hlv; unfold Env.set
                    have hne : (v == outId) = false := by
                      cases hbv : (v == outId) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hbv; subst heq; rw [hfreshC] at hlv; cases hlv
                    simp [hne]
                  have hLookupLt : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → v < synthBase := by
                    intro v logSh d hlv
                    obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hlv
                    rw [← hpid]; exact hShapeLt p hp
                  have hPresShape : ∀ (outDims : TensorDims) v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                      lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d) := by
                    intro outDims v logSh d hlv
                    have hne : (outId == v) = false := by
                      cases hb : (outId == v) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hb; subst heq; rw [hfreshS] at hlv; cases hlv
                    unfold lookupLogicalShape; simp [hne, hlv]
                  have hExtAgree1 : ∀ v < synthBase,
                      Env.set cEnvExt outId tyVal v = Env.set cEnv outId tyVal v := by
                    intro v hv; unfold Env.set
                    by_cases heq : v == outId
                    · simp [heq]
                    · simp [heq, hExtAgree v hv]
                  have hPresSynth1 : ∀ v, synthBase ≤ v → v < nextSynthId →
                      Env.set cEnvExt outId tyVal v = cEnvExt v := by
                    intro v hlo _; unfold Env.set
                    have hne : (v == outId) = false :=
                      beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo))
                    simp [hne]
                  have finishSingle :
                      ∀ (outDims : TensorDims) (cn : DagAneNode),
                        (0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) →
                        logicalToDims? tyVal.shape = some outDims →
                        cn.outId = outId →
                        CoreNodeSatisfied (Env.set cEnv outId tyVal) cn →
                        (∀ v ∈ cn.inIds, (lookupLogicalShape sEnv v).isSome = true) →
                        ∃ cEnvExt' : Env UInt16,
                          nextSynthId ≤ nextSynthId ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase) ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
                          CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) ∧
                          CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) ∧
                          CoreAliasEnvValid ((outId, outLog, outDims) :: sEnv) aEnv (Env.set cEnv outId tyVal) ∧
                          CoreMatStateValid synthBase nextSynthId ((outId, outLog, outDims) :: sEnv) constEnv cEnvExt' mat ∧
                          (∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v) ∧
                          (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                            lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d)) ∧
                          (∀ cn0 ∈ [cn],
                            CoreNodeSatisfied cEnvExt' cn0 ∧
                            cn0.outId < nextSynthId ∧
                            (cn0.outId < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) cn0.outId).isSome = true) ∧
                            (∀ v ∈ cn0.inIds, v < nextSynthId ∧
                              (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true))) := by
                    intro outDims cn houtPos htyLog hCnOut hSat hInSome
                    have hShapeLt' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact hOutLt
                      · exact hShapeLt p hm'
                    have hall' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact houtPos
                      · exact hall p hm'
                    have hTyped' : CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                      intro v lsh d hlv; unfold lookupLogicalShape at hlv
                      by_cases heq : outId == v
                      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                        rcases hlv with ⟨rfl, rfl⟩
                        have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                        exact ⟨tyVal, by simp [Env.set], htyShRaw, htyLog⟩
                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                        rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv
                    have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                      rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                    refine ⟨Env.set cEnvExt outId tyVal, Nat.le_refl _, hShapeLt', hall', hTyped', hCTyped',
                      coreAliasEnvValid_step hAliasValid hfreshS hPresS (hPresShape outDims),
                      coreMatStateValid_mono (Nat.le_refl _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynth1 hMatValid,
                      hExtAgree1, hPresS, hPresSynth1, hPresShape outDims, ?_⟩
                    intro cn0 hmem; simp only [List.mem_singleton] at hmem; subst hmem
                    refine ⟨coreNodeSatisfied_of_agree hSat (hExtAgree1 _ (hCnOut ▸ hOutLt)) (fun v hv => by
                        have hs := hInSome v hv
                        cases hlv : lookupLogicalShape sEnv v with
                        | none => simp [hlv] at hs
                        | some entry => exact hExtAgree1 v (hLookupLt v entry.1 entry.2 hlv)),
                      Nat.lt_of_lt_of_le (hCnOut ▸ hOutLt) hBaseLe,
                      fun _ => by rw [hCnOut]; simp [lookupLogicalShape], fun v hv => ?_⟩
                    have hs := hInSome v hv
                    cases hlv : lookupLogicalShape sEnv v with
                    | none => simp [hlv] at hs
                    | some entry =>
                      have hvLt := hLookupLt v entry.1 entry.2 hlv
                      exact ⟨Nat.lt_of_lt_of_le hvLt hBaseLe, fun _ => by rw [hPresShape outDims v entry.1 entry.2 hlv]; rfl⟩
                  have finishAlias :
                      ∀ (inId : ValueId) (inLog : List Nat) (outDims : TensorDims) (txVal : TensorVal UInt16),
                        (0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) →
                        lookupLogicalShape sEnv inId = some (inLog, outDims) →
                        cEnv inId = some txVal →
                        (hInLog : logicalToDims? txVal.shape = some outDims) →
                        (hOutLog : logicalToDims? tyVal.shape = some outDims) →
                        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
                          tensorValToTensorLogical outDims tyVal hOutLog ch r col =
                            tensorValToTensorLogical outDims txVal hInLog ch r col) →
                        ∃ cEnvExt' : Env UInt16,
                          nextSynthId ≤ nextSynthId ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase) ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
                          CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) ∧
                          CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) ∧
                          CoreAliasEnvValid ((outId, outLog, outDims) :: sEnv) ((outId, resolveAlias aEnv inId) :: aEnv) (Env.set cEnv outId tyVal) ∧
                          CoreMatStateValid synthBase nextSynthId ((outId, outLog, outDims) :: sEnv) constEnv cEnvExt' mat ∧
                          (∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v) ∧
                          (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                            lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d)) ∧
                          (∀ cn0 ∈ ([] : List DagAneNode),
                            CoreNodeSatisfied cEnvExt' cn0 ∧
                            cn0.outId < nextSynthId ∧
                            (cn0.outId < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) cn0.outId).isSome = true) ∧
                            (∀ v ∈ cn0.inIds, v < nextSynthId ∧
                              (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true))) := by
                    intro inId inLog outDims txVal houtPos hInSh hInEnv hInLog htyLog hPix
                    have hShapeLt' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact hOutLt
                      · exact hShapeLt p hm'
                    have hall' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact houtPos
                      · exact hall p hm'
                    have hTyped' : CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                      intro v lsh d hlv; unfold lookupLogicalShape at hlv
                      by_cases heq : outId == v
                      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                        rcases hlv with ⟨rfl, rfl⟩
                        have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                        exact ⟨tyVal, by simp [Env.set], htyShRaw, htyLog⟩
                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                        rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv
                    have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                      rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                    exact ⟨Env.set cEnvExt outId tyVal, Nat.le_refl _, hShapeLt', hall', hTyped', hCTyped',
                      coreAliasEnvValid_alias hAliasValid hInSh hInEnv hInLog htyLog hPix hPresS (hPresShape outDims),
                      coreMatStateValid_mono (Nat.le_refl _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynth1 hMatValid,
                      hExtAgree1, hPresS, hPresSynth1, hPresShape outDims, fun _ hm => by cases hm⟩
                  simp only [hOp] at hext hopEval
                  by_cases hdtype : (outTy.dtype != .fp16) = true
                  · rw [ite_eq_left_of_eq_true (h := eq_true hdtype)] at hext; cases hext
                  · rw [ite_eq_right_of_eq_false (h := eq_false hdtype)] at hext
                    have hfp16 : outTy.dtype = .fp16 := by
                      cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                    have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                    cases hdims : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
                    | none => simp [hdims] at hext
                    | some outDims =>
                      simp only [hdims] at hext
                      have houtLog : logicalToDims? outTy.shape.toList = some outDims := outDims?_to_logicalToDims hdims
                      have houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w := logicalToDims_pos houtLog
                      have htyLog : logicalToDims? tyVal.shape = some outDims := by rw [htyShRaw]; exact houtLog
                      have hShapeLt' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase := by
                        intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                        · exact hOutLt
                        · exact hShapeLt p hm'
                      have hall' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w := by
                        intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                        · exact houtPos
                        · exact hall p hm'
                      have hTyped' : CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                        intro v lsh d hlv; unfold lookupLogicalShape at hlv
                        by_cases heq : outId == v
                        · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                          rcases hlv with ⟨rfl, rfl⟩
                          have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                          exact ⟨tyVal, by simp [Env.set], htyShRaw, htyLog⟩
                        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                          rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv
                      have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                        rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                      cases hKeep : keepDims with
                      | false => simp [hKeep] at hext
                      | true =>
                        simp only [hKeep, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hext hopEval
                        cases hInList : nd.inputs.toList with
                        | nil => simp [hInList] at hext
                        | cons inId inRest =>
                          cases inRest with
                          | cons _ _ => simp [hInList] at hext
                          | nil =>
                            simp only [hInList] at hext hlu
                            cases hinSh : lookupLogicalShape sEnv inId with
                            | none => simp [hinSh] at hext
                            | some inPair =>
                              rcases inPair with ⟨inLog, inDims⟩
                              simp only [hinSh] at hext
                              cases hAx : parseCoreReduceAxesLogical? inLog.length axes with
                              | none => simp [hAx] at hext
                              | some axTriple =>
                                rcases axTriple with ⟨rc, rh, rw⟩
                                simp only [hAx] at hext
                                by_cases hExpSh : (expectedReduceLogicalShape? inLog rc rh rw != some outTy.shape.toList) = true
                                · rw [ite_eq_left_of_eq_true (h := eq_true hExpSh)] at hext; cases hext
                                · rw [ite_eq_right_of_eq_false (h := eq_false hExpSh)] at hext
                                  have hExpEq : (expectedReduceLogicalShape? inLog rc rh rw == some outTy.shape.toList) = true := by
                                    cases hb : (expectedReduceLogicalShape? inLog rc rh rw == some outTy.shape.toList) with
                                    | true => rfl
                                    | false => exfalso; exact hExpSh (by simp [bne, hb])
                                  obtain ⟨txVal, htxEnv, htxSh, htxLog⟩ := htyped inId inLog inDims hinSh
                                  obtain ⟨rxLog, hRInSh, hRInFn⟩ := hAliasValid.2 inId inLog inDims hinSh
                                  obtain ⟨rxVal, hrxLog, hrxEnv, hRPix⟩ := hRInFn txVal htxLog htxEnv
                                  simp only [lookupAll, htxEnv] at hlu; cases hlu
                                  have hinPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w := logicalToDims_pos htxLog
                                  have hInLt : resolveAlias aEnv inId < synthBase := hLookupLt _ rxLog inDims hRInSh
                                  have hopEval : (evalCoreReduceTensor? op rc rh rw eps inDims outDims
                                      (tensorValToTensorLogical inDims rxVal hrxLog)).map
                                      (fun outT => [tensorToTensorValLogical outTy.shape.toList outDims houtLog outT]) = some [tyVal] := by
                                    change coreFp16EvalCompute (.reduce op axes true eps) [txVal] [outTy] = some [tyVal] at hopEval
                                    simp only [coreFp16EvalCompute, evalCoreReduceVal, Bool.not_true, hBneFp16,
                                      Bool.or_self, Bool.false_eq_true, ↓reduceIte, htxSh, hAx] at hopEval
                                    split at hopEval
                                    · rename_i inD' outD' rc' rh' rw' hIn' hOut' hAx'
                                      have hInEq : inD' = inDims := Option.some.inj (hIn'.symm.trans htxLog)
                                      have hOutEq : outD' = outDims := Option.some.inj (hOut'.symm.trans houtLog)
                                      rcases Option.some.inj hAx' with ⟨rfl, rfl, rfl⟩
                                      cases hInEq; cases hOutEq
                                      simp only [hExpEq, ↓reduceIte] at hopEval
                                      rwa [show tensorValToTensorLogical inDims txVal hIn' = tensorValToTensorLogical inDims rxVal hrxLog by
                                        funext ch r col; exact (hRPix ch r col).symm] at hopEval
                                    · cases hopEval
                                  unfold evalCoreReduceTensor? at hopEval
                                  by_cases hBadOut : (outDims.c != (if rc then 1 else inDims.c) ||
                                      outDims.h != (if rh then 1 else inDims.h) ||
                                      outDims.w != (if rw then 1 else inDims.w)) = true
                                  · simp [hBadOut] at hext
                                  · simp only [hBadOut, Bool.false_eq_true, ↓reduceIte] at hext hopEval
                                    by_cases hPePath : (rw || inDims.w == 1) = true
                                    · simp only [hPePath, ↓reduceIte] at hext hopEval
                                      by_cases hPeOk : (decide (inDims.c ≤ 65535) && decide (inDims.h ≤ 65535) &&
                                          decide (inDims.w ≤ 65535) && (!op.usesEps ||
                                            (f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0)))) = true
                                      · simp only [hPeOk, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
                                        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                        simp only [hPeOk, ↓reduceIte, Option.map_some, Option.some.injEq,
                                          List.cons.injEq, and_true] at hopEval
                                        refine finishSingle outDims _ houtPos htyLog rfl ?_ ?_
                                        · refine ⟨rxVal, tyVal, hrxLog, htyLog, ?_, ?_, fun ch r col => ?_⟩
                                          · rw [hPresS _ rxLog inDims hRInSh]; exact hrxEnv
                                          · simp [Env.set]
                                          · subst hopEval
                                            exact tensorToTensorValLogical_data_flatIdx4D outLog outDims houtLog _ ch r col
                                        · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                          rw [hv]; simp [hRInSh]
                                      · rw [ite_eq_right_of_eq_false (h := eq_false hPeOk)] at hext; cases hext
                                    · simp only [hPePath, Bool.false_eq_true, ↓reduceIte] at hext hopEval
                                      by_cases hNeC : (rc && !rh && !rw && decide (inDims.w > 1)) = true
                                      · simp only [hNeC, ↓reduceIte] at hext hopEval
                                        by_cases hSup : op.isNeChannelSupported = true
                                        · simp only [hSup, ↓reduceIte] at hext hopEval
                                          have finishNeChan : ∀ (nKind : NeChannelReduceKind),
                                              (if inDims.c ≤ 65535 then
                                                some ([DagAneNode.neChannelReduce (resolveAlias aEnv inId) outId inDims outDims nKind],
                                                  (outId, outLog, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
                                               else none) = some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId') →
                                              Option.map (fun outT => [tensorToTensorValLogical outLog outDims houtLog outT])
                                                (if inDims.c ≤ 65535 then
                                                  some (fun _ r col =>
                                                    evalNeChannelReducePixel inDims.c nKind
                                                      (fun ch y x =>
                                                        if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                                                          tensorValToTensorLogical inDims rxVal hrxLog ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                                                        else 0x0000)
                                                      r.val col.val)
                                                 else none) = some [tyVal] →
                                              ∃ cEnvExt' : Env UInt16,
                                                nextSynthId ≤ nextSynthId' ∧
                                                (∀ p ∈ sEnv', p.1 < synthBase) ∧
                                                (∀ p ∈ sEnv', 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
                                                CoreEnvTyped sEnv' (bindOutputs cEnv [(outId, outTy)] [tyVal]) ∧
                                                CoreConstEnvTyped constEnv' (bindOutputs cEnv [(outId, outTy)] [tyVal]) ∧
                                                CoreAliasEnvValid sEnv' aEnv' (bindOutputs cEnv [(outId, outTy)] [tyVal]) ∧
                                                CoreMatStateValid synthBase nextSynthId' sEnv' constEnv' cEnvExt' mat' ∧
                                                (∀ v < synthBase, cEnvExt' v = bindOutputs cEnv [(outId, outTy)] [tyVal] v) ∧
                                                (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → bindOutputs cEnv [(outId, outTy)] [tyVal] v = cEnv v) ∧
                                                (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
                                                (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → lookupLogicalShape sEnv' v = some (logSh, d)) ∧
                                                (∀ cn ∈ cNodes1,
                                                  CoreNodeSatisfied cEnvExt' cn ∧
                                                  cn.outId < nextSynthId' ∧
                                                  (cn.outId < synthBase → (lookupLogicalShape sEnv' cn.outId).isSome = true) ∧
                                                  (∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupLogicalShape sEnv' v).isSome = true))) := by
                                            intro nKind hextN hopN
                                            by_cases hcLim : inDims.c ≤ 65535
                                            · simp only [hcLim, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hextN
                                              rcases hextN with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                              simp only [hcLim, ↓reduceIte, Option.map_some, Option.some.injEq,
                                                List.cons.injEq, and_true] at hopN
                                              refine finishSingle outDims (.neChannelReduce (resolveAlias aEnv inId) outId inDims outDims nKind) houtPos htyLog rfl ?_ ?_
                                              · refine ⟨rxVal, tyVal, hrxLog, htyLog, ?_, ?_, fun ch r col => ?_⟩
                                                · rw [hPresS _ rxLog inDims hRInSh]; exact hrxEnv
                                                · simp [Env.set]
                                                · subst hopN
                                                  exact tensorToTensorValLogical_data_flatIdx4D outLog outDims houtLog _ ch r col
                                              · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                                rw [hv]; simp [hRInSh]
                                            · simp [hcLim] at hextN
                                          cases op with
                                          | max => exact finishNeChan .max hext hopEval
                                          | min => exact finishNeChan .min hext hopEval
                                          | sum => exact finishNeChan (.sum 0x3c00) hext hopEval
                                          | mean =>
                                            by_cases hcMean : inDims.c ≤ 16384
                                            · simp only [hcMean, ↓reduceIte] at hext hopEval
                                              exact finishNeChan (.sum (invF16 inDims.c)) hext hopEval
                                            · simp [hcMean] at hext
                                          | l1 | sumSquare | l2 | invSum | rsqrtSumSquare | rsqrtMeanSquare =>
                                            simp [Pool.ReduceOp.isNeChannelSupported] at hSup
                                        · simp only [hSup, Bool.false_eq_true, ↓reduceIte] at hext hopEval
                                          by_cases hcLim : inDims.c ≤ 65535
                                          · simp only [hcLim, ↓reduceIte] at hext hopEval
                                            have hRxExt1 : Env.set cEnvExt outId tyVal (resolveAlias aEnv inId) = some rxVal := by
                                              rw [hExtAgree1 _ hInLt, hPresS _ rxLog inDims hRInSh]; exact hrxEnv
                                            have hNeLt : ∀ {a b : ValueId}, a < b → (a == b) = false :=
                                              fun h => beq_false_of_ne (Nat.ne_of_lt h)
                                            have hInLt0 : resolveAlias aEnv inId < nextSynthId := Nat.lt_of_lt_of_le hInLt hBaseLe
                                            have hInLt1 : resolveAlias aEnv inId < nextSynthId + 1 := Nat.lt_trans hInLt0 (Nat.lt_succ_self _)
                                            have hInLt2 : resolveAlias aEnv inId < nextSynthId + 2 := Nat.lt_trans hInLt1 (Nat.lt_succ_self _)
                                            have hInLt3 : resolveAlias aEnv inId < nextSynthId + 3 := Nat.lt_trans hInLt2 (Nat.lt_succ_self _)
                                            have hOutLt0 : outId < nextSynthId := Nat.lt_of_lt_of_le hOutLt hBaseLe
                                            have hOutLt1 : outId < nextSynthId + 1 := Nat.lt_trans hOutLt0 (Nat.lt_succ_self _)
                                            have hOutLt2 : outId < nextSynthId + 2 := Nat.lt_trans hOutLt1 (Nat.lt_succ_self _)
                                            have hOutLt3 : outId < nextSynthId + 3 := Nat.lt_trans hOutLt2 (Nat.lt_succ_self _)
                                            have hLt01 : nextSynthId < nextSynthId + 1 := Nat.lt_succ_self _
                                            have hLt12 : nextSynthId + 1 < nextSynthId + 2 := Nat.lt_succ_self _
                                            have hLt23 : nextSynthId + 2 < nextSynthId + 3 := Nat.lt_succ_self _
                                            have hLt02 : nextSynthId < nextSynthId + 2 := Nat.lt_trans hLt01 hLt12
                                            have hLt03 : nextSynthId < nextSynthId + 3 := Nat.lt_trans hLt02 hLt23
                                            have hLt13 : nextSynthId + 1 < nextSynthId + 3 := Nat.lt_trans hLt12 hLt23
                                            have hGe0 : synthBase ≤ nextSynthId := hBaseLe
                                            have hGe1 : synthBase ≤ nextSynthId + 1 := Nat.le_trans hBaseLe (Nat.le_succ _)
                                            have hGe2 : synthBase ≤ nextSynthId + 2 := Nat.le_trans hGe1 (Nat.le_succ _)
                                            let rx := tensorValToTensorLogical inDims rxVal hrxLog
                                            let tSq : Tensor UInt16 inDims := fun ch r col => evalDagUnaryOp .peSquare (rx ch r col)
                                            let tvSq := tensorToTensorVal inDims tSq
                                            have htvSqLog : logicalToDims? tvSq.shape = some inDims := logicalToDims_of_4D hinPos
                                            let envBase := Env.set cEnvExt outId tyVal
                                            have finishRsqrt : ∀ (rKind : NeChannelReduceKind),
                                                (match extractNeActOp? (.lut (.rsqrt 0.0)) with
                                                 | none => none
                                                 | some actOp =>
                                                   let vSq := nextSynthId
                                                   let vRd := nextSynthId + 1
                                                   if (eps &&& 0x7fff) == 0 then
                                                     some ([.unary (resolveAlias aEnv inId) vSq inDims .peSquare,
                                                            .neChannelReduce vSq vRd inDims outDims rKind,
                                                            .unary vRd outId outDims (.neAct actOp)],
                                                           (outId, outLog, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId + 2)
                                                   else
                                                     let vPre := nextSynthId + 2
                                                     some ([.unary (resolveAlias aEnv inId) vSq inDims .peSquare,
                                                            .neChannelReduce vSq vRd inDims outDims rKind,
                                                            .unary vRd vPre outDims (.peChain none (some eps) none),
                                                            .unary vPre outId outDims (.neAct actOp)],
                                                           (outId, outLog, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId + 3)) =
                                                  some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId') →
                                                Option.map (fun outT => [tensorToTensorValLogical outLog outDims houtLog outT])
                                                  (match extractNeActOp? (.lut (.rsqrt 0.0)) with
                                                   | none => none
                                                   | some actOp =>
                                                     let readSq (ch y x : Nat) : UInt16 :=
                                                       if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                                                         tSq ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                                                       else 0x0000
                                                     let tRd : Tensor UInt16 outDims := fun _ r col =>
                                                       evalNeChannelReducePixel inDims.c rKind readSq r.val col.val
                                                     let tPre : Tensor UInt16 outDims :=
                                                       if (eps &&& 0x7fff) == 0 then tRd
                                                       else fun ch r col => evalDagUnaryOp (.peChain none (some eps) none) (tRd ch r col)
                                                     some (fun ch r col => evalDagUnaryOp (.neAct actOp) (tPre ch r col))) =
                                                  some [tyVal] →
                                                ∃ cEnvExt' : Env UInt16,
                                                  nextSynthId ≤ nextSynthId' ∧
                                                  (∀ p ∈ sEnv', p.1 < synthBase) ∧
                                                  (∀ p ∈ sEnv', 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
                                                  CoreEnvTyped sEnv' (bindOutputs cEnv [(outId, outTy)] [tyVal]) ∧
                                                  CoreConstEnvTyped constEnv' (bindOutputs cEnv [(outId, outTy)] [tyVal]) ∧
                                                  CoreAliasEnvValid sEnv' aEnv' (bindOutputs cEnv [(outId, outTy)] [tyVal]) ∧
                                                  CoreMatStateValid synthBase nextSynthId' sEnv' constEnv' cEnvExt' mat' ∧
                                                  (∀ v < synthBase, cEnvExt' v = bindOutputs cEnv [(outId, outTy)] [tyVal] v) ∧
                                                  (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → bindOutputs cEnv [(outId, outTy)] [tyVal] v = cEnv v) ∧
                                                  (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
                                                  (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → lookupLogicalShape sEnv' v = some (logSh, d)) ∧
                                                  (∀ cn ∈ cNodes1,
                                                    CoreNodeSatisfied cEnvExt' cn ∧
                                                    cn.outId < nextSynthId' ∧
                                                    (cn.outId < synthBase → (lookupLogicalShape sEnv' cn.outId).isSome = true) ∧
                                                    (∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupLogicalShape sEnv' v).isSome = true))) := by
                                              intro rKind hextR hopR
                                              cases hAct : extractNeActOp? (.lut (.rsqrt 0.0)) with
                                              | none => simp [hAct] at hextR
                                              | some actOp =>
                                                simp only [hAct] at hextR hopR
                                                let readSq (ch y x : Nat) : UInt16 :=
                                                  if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                                                    tSq ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                                                  else 0x0000
                                                let tRd : Tensor UInt16 outDims := fun _ r col =>
                                                  evalNeChannelReducePixel inDims.c rKind readSq r.val col.val
                                                let tvRd := tensorToTensorVal outDims tRd
                                                have htvRdLog : logicalToDims? tvRd.shape = some outDims := logicalToDims_of_4D houtPos
                                                by_cases hEps0 : ((eps &&& 0x7fff) == 0) = true
                                                · simp only [hEps0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hextR
                                                  rcases hextR with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                                  simp only [hEps0, ↓reduceIte, Option.map_some, Option.some.injEq,
                                                    List.cons.injEq, and_true] at hopR
                                                  let cEnvExt' := Env.set (Env.set envBase nextSynthId tvSq) (nextSynthId + 1) tvRd
                                                  have hPresSynR : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := fun v hlo hhi => by
                                                    simp only [cEnvExt', Env.set,
                                                      hNeLt (Nat.lt_trans hhi hLt01), hNeLt hhi, Bool.false_eq_true, ↓reduceIte]
                                                    exact hPresSynth1 v hlo hhi
                                                  refine ⟨cEnvExt', Nat.le_add_right _ _, hShapeLt', hall', hTyped', hCTyped',
                                                    coreAliasEnvValid_step hAliasValid hfreshS hPresS (hPresShape outDims),
                                                    coreMatStateValid_mono (Nat.le_add_right _ _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynR hMatValid,
                                                    (fun v hv => by
                                                      simp only [cEnvExt', Env.set,
                                                        hNeLt (Nat.lt_of_lt_of_le hv hGe1),
                                                        hNeLt (Nat.lt_of_lt_of_le hv hGe0), Bool.false_eq_true, ↓reduceIte]
                                                      exact hExtAgree1 v hv),
                                                    hPresS, hPresSynR,
                                                    hPresShape outDims, ?_⟩
                                                  intro cn0 hm
                                                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                                  rcases hm with rfl | rfl | rfl
                                                  · refine ⟨⟨rxVal, tvSq, hrxLog, htvSqLog, ?_, ?_, fun ch r col => by
                                                        exact tensorToTensorVal_data_flatIdx4D inDims tSq ch r col⟩,
                                                      hLt02, fun hc => absurd hc (Nat.not_lt_of_ge hGe0), fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hInLt2, fun _ => by rw [hPresShape outDims _ rxLog inDims hRInSh]; rfl⟩⟩
                                                    · simp only [cEnvExt', Env.set, hNeLt hInLt1, hNeLt hInLt0, Bool.false_eq_true, ↓reduceIte]; exact hRxExt1
                                                    · simp only [cEnvExt', Env.set, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                  · refine ⟨⟨tvSq, tvRd, htvSqLog, htvRdLog, ?_, ?_, fun ch r col => by
                                                        rw [tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos)]
                                                        dsimp only [tRd, readSq]
                                                        congr 1; funext c' y' x'
                                                        split
                                                        · rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hinPos)]
                                                        · rfl⟩,
                                                      hLt12, fun hc => absurd hc (Nat.not_lt_of_ge hGe1), fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hLt02, fun hc => absurd hc (Nat.not_lt_of_ge hGe0)⟩⟩
                                                    · simp only [cEnvExt', Env.set, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                    · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                  · refine ⟨⟨tvRd, tyVal, htvRdLog, htyLog, ?_, ?_, fun ch r col => by
                                                        subst hopR
                                                        rw [tensorValToTensorLogical_tensorToTensorValLogical,
                                                            tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos)]⟩,
                                                      hOutLt2, fun _ => by simp [DagAneNode.outId, lookupLogicalShape], fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hLt12, fun hc => absurd hc (Nat.not_lt_of_ge hGe1)⟩⟩
                                                    · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                    · simp only [cEnvExt', envBase, Env.set, hNeLt hOutLt1, hNeLt hOutLt0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                · simp only [hEps0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hextR
                                                  rcases hextR with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                                  simp only [hEps0, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq,
                                                    List.cons.injEq, and_true] at hopR
                                                  let tPre : Tensor UInt16 outDims := fun ch r col =>
                                                    evalDagUnaryOp (.peChain none (some eps) none) (tRd ch r col)
                                                  let tvPre := tensorToTensorVal outDims tPre
                                                  have htvPreLog : logicalToDims? tvPre.shape = some outDims := logicalToDims_of_4D houtPos
                                                  let cEnvExt' := Env.set (Env.set (Env.set envBase nextSynthId tvSq) (nextSynthId + 1) tvRd) (nextSynthId + 2) tvPre
                                                  have hPresSynR : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := fun v hlo hhi => by
                                                    simp only [cEnvExt', Env.set,
                                                      hNeLt (Nat.lt_trans hhi hLt02),
                                                      hNeLt (Nat.lt_trans hhi hLt01), hNeLt hhi, Bool.false_eq_true, ↓reduceIte]
                                                    exact hPresSynth1 v hlo hhi
                                                  refine ⟨cEnvExt', Nat.le_add_right _ _, hShapeLt', hall', hTyped', hCTyped',
                                                    coreAliasEnvValid_step hAliasValid hfreshS hPresS (hPresShape outDims),
                                                    coreMatStateValid_mono (Nat.le_add_right _ _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynR hMatValid,
                                                    (fun v hv => by
                                                      simp only [cEnvExt', Env.set,
                                                        hNeLt (Nat.lt_of_lt_of_le hv hGe2),
                                                        hNeLt (Nat.lt_of_lt_of_le hv hGe1),
                                                        hNeLt (Nat.lt_of_lt_of_le hv hGe0), Bool.false_eq_true, ↓reduceIte]
                                                      exact hExtAgree1 v hv),
                                                    hPresS, hPresSynR,
                                                    hPresShape outDims, ?_⟩
                                                  intro cn0 hm
                                                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                                  rcases hm with rfl | rfl | rfl | rfl
                                                  · refine ⟨⟨rxVal, tvSq, hrxLog, htvSqLog, ?_, ?_, fun ch r col =>
                                                        tensorToTensorVal_data_flatIdx4D inDims tSq ch r col⟩,
                                                      hLt03, fun hc => absurd hc (Nat.not_lt_of_ge hGe0), fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hInLt3, fun _ => by rw [hPresShape outDims _ rxLog inDims hRInSh]; rfl⟩⟩
                                                    · simp only [cEnvExt', Env.set, hNeLt hInLt2, hNeLt hInLt1, hNeLt hInLt0, Bool.false_eq_true, ↓reduceIte]; exact hRxExt1
                                                    · simp only [cEnvExt', Env.set, hNeLt hLt02, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                  · refine ⟨⟨tvSq, tvRd, htvSqLog, htvRdLog, ?_, ?_, fun ch r col => by
                                                        rw [tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos)]
                                                        dsimp only [tRd, readSq]
                                                        congr 1; funext c' y' x'
                                                        split
                                                        · rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hinPos)]
                                                        · rfl⟩,
                                                      hLt13, fun hc => absurd hc (Nat.not_lt_of_ge hGe1), fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hLt03, fun hc => absurd hc (Nat.not_lt_of_ge hGe0)⟩⟩
                                                    · simp only [cEnvExt', Env.set, hNeLt hLt02, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                    · simp only [cEnvExt', Env.set, hNeLt hLt12, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                  · refine ⟨⟨tvRd, tvPre, htvRdLog, htvPreLog, ?_, ?_, fun ch r col => by
                                                        rw [tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos),
                                                            tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos)]⟩,
                                                      hLt23, fun hc => absurd hc (Nat.not_lt_of_ge hGe2), fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hLt13, fun hc => absurd hc (Nat.not_lt_of_ge hGe1)⟩⟩
                                                    · simp only [cEnvExt', Env.set, hNeLt hLt12, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                    · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                  · refine ⟨⟨tvPre, tyVal, htvPreLog, htyLog, ?_, ?_, fun ch r col => by
                                                        subst hopR
                                                        rw [tensorValToTensorLogical_tensorToTensorValLogical,
                                                            tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos)]⟩,
                                                      hOutLt3, fun _ => by simp [DagAneNode.outId, lookupLogicalShape], fun v hv => by
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                        exact ⟨hLt23, fun hc => absurd hc (Nat.not_lt_of_ge hGe2)⟩⟩
                                                    · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                    · simp only [cEnvExt', envBase, Env.set, hNeLt hOutLt2, hNeLt hOutLt1, hNeLt hOutLt0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                            cases op with
                                            | rsqrtMeanSquare =>
                                              have hEqRM : (Pool.ReduceOp.rsqrtMeanSquare == Pool.ReduceOp.rsqrtMeanSquare) = true := rfl
                                              simp only [hEqRM, ↓reduceIte] at hext hopEval
                                              by_cases hBadR : (!(f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0)) ||
                                                  (true && decide (inDims.c > 16384))) = true
                                              · rw [ite_eq_left_of_eq_true (h := eq_true hBadR)] at hext; cases hext
                                              · rw [ite_eq_right_of_eq_false (h := eq_false hBadR)] at hext hopEval
                                                exact finishRsqrt (.sum (invF16 inDims.c)) hext hopEval
                                            | rsqrtSumSquare =>
                                              have hNeRS : (Pool.ReduceOp.rsqrtSumSquare == Pool.ReduceOp.rsqrtMeanSquare) = false := rfl
                                              simp only [hNeRS, Bool.false_eq_true, ↓reduceIte] at hext hopEval
                                              by_cases hBadR : (!(f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0)) ||
                                                  (false && decide (inDims.c > 16384))) = true
                                              · rw [ite_eq_left_of_eq_true (h := eq_true hBadR)] at hext; cases hext
                                              · rw [ite_eq_right_of_eq_false (h := eq_false hBadR)] at hext hopEval
                                                exact finishRsqrt (.sum 0x3c00) hext hopEval
                                            | sumSquare =>
                                              simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                              rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                              simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                              let cEnvExt' := Env.set envBase nextSynthId tvSq
                                              have hPresSynR : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := fun v hlo hhi => by
                                                simp only [cEnvExt', Env.set, hNeLt hhi, Bool.false_eq_true, ↓reduceIte]
                                                exact hPresSynth1 v hlo hhi
                                              refine ⟨cEnvExt', Nat.le_succ _, hShapeLt', hall', hTyped', hCTyped',
                                                coreAliasEnvValid_step hAliasValid hfreshS hPresS (hPresShape outDims),
                                                coreMatStateValid_mono (Nat.le_succ _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynR hMatValid,
                                                (fun v hv => by
                                                  simp only [cEnvExt', Env.set,
                                                    hNeLt (Nat.lt_of_lt_of_le hv hBaseLe), Bool.false_eq_true, ↓reduceIte]
                                                  exact hExtAgree1 v hv),
                                                hPresS, hPresSynR,
                                                hPresShape outDims, ?_⟩
                                              intro cn0 hm
                                              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                              rcases hm with rfl | rfl
                                              · refine ⟨⟨rxVal, tvSq, hrxLog, htvSqLog, ?_, ?_, fun ch r col =>
                                                    tensorToTensorVal_data_flatIdx4D inDims tSq ch r col⟩,
                                                  hLt01, fun hc => absurd hc (Nat.not_lt_of_ge hGe0), fun v hv => by
                                                    simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                    exact ⟨hInLt1, fun _ => by rw [hPresShape outDims _ rxLog inDims hRInSh]; rfl⟩⟩
                                                · simp only [cEnvExt', Env.set, hNeLt hInLt0, Bool.false_eq_true, ↓reduceIte]; exact hRxExt1
                                                · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                              · refine ⟨⟨tvSq, tyVal, htvSqLog, htyLog, ?_, ?_, fun ch r col => by
                                                    subst hopEval
                                                    rw [tensorValToTensorLogical_tensorToTensorValLogical]
                                                    dsimp only
                                                    congr 1; funext c' y' x'
                                                    split
                                                    · rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hinPos)]
                                                    · rfl⟩,
                                                  hOutLt1, fun _ => by simp [DagAneNode.outId, lookupLogicalShape], fun v hv => by
                                                    simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                    exact ⟨hLt01, fun hc => absurd hc (Nat.not_lt_of_ge hGe0)⟩⟩
                                                · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                · simp only [cEnvExt', envBase, Env.set, hNeLt hOutLt0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                            | l2 =>
                                              cases hAct : extractNeActOp? (.lut .sqrt) with
                                              | none => simp [hAct] at hext
                                              | some actOp =>
                                                simp only [hAct, Option.some.injEq, Prod.mk.injEq] at hext
                                                rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                                simp only [hAct, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                                let readSq (ch y x : Nat) : UInt16 :=
                                                  if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                                                    tSq ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                                                  else 0x0000
                                                let tRd : Tensor UInt16 outDims := fun _ r col =>
                                                  evalNeChannelReducePixel inDims.c (.sum 0x3c00) readSq r.val col.val
                                                let tvRd := tensorToTensorVal outDims tRd
                                                have htvRdLog : logicalToDims? tvRd.shape = some outDims := logicalToDims_of_4D houtPos
                                                let cEnvExt' := Env.set (Env.set envBase nextSynthId tvSq) (nextSynthId + 1) tvRd
                                                have hPresSynR : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := fun v hlo hhi => by
                                                  simp only [cEnvExt', Env.set,
                                                    hNeLt (Nat.lt_trans hhi hLt01), hNeLt hhi, Bool.false_eq_true, ↓reduceIte]
                                                  exact hPresSynth1 v hlo hhi
                                                refine ⟨cEnvExt', Nat.le_add_right _ _, hShapeLt', hall', hTyped', hCTyped',
                                                  coreAliasEnvValid_step hAliasValid hfreshS hPresS (hPresShape outDims),
                                                  coreMatStateValid_mono (Nat.le_add_right _ _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynR hMatValid,
                                                  (fun v hv => by
                                                    simp only [cEnvExt', Env.set,
                                                      hNeLt (Nat.lt_of_lt_of_le hv hGe1),
                                                      hNeLt (Nat.lt_of_lt_of_le hv hGe0), Bool.false_eq_true, ↓reduceIte]
                                                    exact hExtAgree1 v hv),
                                                  hPresS, hPresSynR,
                                                  hPresShape outDims, ?_⟩
                                                intro cn0 hm
                                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                                rcases hm with rfl | rfl | rfl
                                                · refine ⟨⟨rxVal, tvSq, hrxLog, htvSqLog, ?_, ?_, fun ch r col =>
                                                      tensorToTensorVal_data_flatIdx4D inDims tSq ch r col⟩,
                                                    hLt02, fun hc => absurd hc (Nat.not_lt_of_ge hGe0), fun v hv => by
                                                      simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                      exact ⟨hInLt2, fun _ => by rw [hPresShape outDims _ rxLog inDims hRInSh]; rfl⟩⟩
                                                  · simp only [cEnvExt', Env.set, hNeLt hInLt1, hNeLt hInLt0, Bool.false_eq_true, ↓reduceIte]; exact hRxExt1
                                                  · simp only [cEnvExt', Env.set, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                · refine ⟨⟨tvSq, tvRd, htvSqLog, htvRdLog, ?_, ?_, fun ch r col => by
                                                      rw [tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos)]
                                                      dsimp only [tRd, readSq]
                                                      congr 1; funext c' y' x'
                                                      split
                                                      · rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hinPos)]
                                                      · rfl⟩,
                                                    hLt12, fun hc => absurd hc (Nat.not_lt_of_ge hGe1), fun v hv => by
                                                      simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                      exact ⟨hLt02, fun hc => absurd hc (Nat.not_lt_of_ge hGe0)⟩⟩
                                                  · simp only [cEnvExt', Env.set, hNeLt hLt01, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                                  · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                · refine ⟨⟨tvRd, tyVal, htvRdLog, htyLog, ?_, ?_, fun ch r col => by
                                                      subst hopEval
                                                      rw [tensorValToTensorLogical_tensorToTensorValLogical,
                                                          tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos)]⟩,
                                                    hOutLt2, fun _ => by simp [DagAneNode.outId, lookupLogicalShape], fun v hv => by
                                                      simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                      exact ⟨hLt12, fun hc => absurd hc (Nat.not_lt_of_ge hGe1)⟩⟩
                                                  · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                  · simp only [cEnvExt', envBase, Env.set, hNeLt hOutLt1, hNeLt hOutLt0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                            | invSum =>
                                              cases hAct : extractNeActOp? (.lut .inverse) with
                                              | none => simp [hAct] at hext
                                              | some actOp =>
                                                simp only [hAct, Option.some.injEq, Prod.mk.injEq] at hext
                                                rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                                simp only [hAct, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                                let readIn (ch y x : Nat) : UInt16 :=
                                                  if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                                                    rx ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                                                  else 0x0000
                                                let tRd : Tensor UInt16 outDims := fun _ r col =>
                                                  evalNeChannelReducePixel inDims.c (.sum 0x3c00) readIn r.val col.val
                                                let tvRd := tensorToTensorVal outDims tRd
                                                have htvRdLog : logicalToDims? tvRd.shape = some outDims := logicalToDims_of_4D houtPos
                                                let cEnvExt' := Env.set envBase nextSynthId tvRd
                                                have hPresSynR : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := fun v hlo hhi => by
                                                  simp only [cEnvExt', Env.set, hNeLt hhi, Bool.false_eq_true, ↓reduceIte]
                                                  exact hPresSynth1 v hlo hhi
                                                refine ⟨cEnvExt', Nat.le_succ _, hShapeLt', hall', hTyped', hCTyped',
                                                  coreAliasEnvValid_step hAliasValid hfreshS hPresS (hPresShape outDims),
                                                  coreMatStateValid_mono (Nat.le_succ _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynR hMatValid,
                                                  (fun v hv => by
                                                    simp only [cEnvExt', Env.set,
                                                      hNeLt (Nat.lt_of_lt_of_le hv hGe0), Bool.false_eq_true, ↓reduceIte]
                                                    exact hExtAgree1 v hv),
                                                  hPresS, hPresSynR,
                                                  hPresShape outDims, ?_⟩
                                                intro cn0 hm
                                                simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
                                                rcases hm with rfl | rfl
                                                · refine ⟨⟨rxVal, tvRd, hrxLog, htvRdLog, ?_, ?_, fun ch r col =>
                                                      tensorToTensorVal_data_flatIdx4D outDims tRd ch r col⟩,
                                                    hLt01, fun hc => absurd hc (Nat.not_lt_of_ge hGe0), fun v hv => by
                                                      simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                      exact ⟨hInLt1, fun _ => by rw [hPresShape outDims _ rxLog inDims hRInSh]; rfl⟩⟩
                                                  · simp only [cEnvExt', Env.set, hNeLt hInLt0, Bool.false_eq_true, ↓reduceIte]; exact hRxExt1
                                                  · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                · refine ⟨⟨tvRd, tyVal, htvRdLog, htyLog, ?_, ?_, fun ch r col => by
                                                      subst hopEval
                                                      rw [tensorValToTensorLogical_tensorToTensorValLogical,
                                                          tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos)]⟩,
                                                    hOutLt1, fun _ => by simp [DagAneNode.outId, lookupLogicalShape], fun v hv => by
                                                      simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                                      exact ⟨hLt01, fun hc => absurd hc (Nat.not_lt_of_ge hGe0)⟩⟩
                                                  · simp only [cEnvExt', Env.set, beq_self_eq_true, ↓reduceIte]
                                                  · simp only [cEnvExt', envBase, Env.set, hNeLt hOutLt0, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                                            | sum | mean | max | min | l1 => simp at hext
                                          · simp [hcLim] at hext
                                      · simp [hNeC] at hext
            · cases hev

private theorem extractCoreDagNode_step
    {allowLogical : Bool}
    {synthBase nextSynthId nextSynthId' : ValueId}
    {sEnv sEnv' : CoreShapeEnv} {constEnv constEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState}
    {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    {cEnv cEnv' cEnvExt : Env UInt16}
    (hBaseLe : synthBase ≤ nextSynthId)
    (hNdLt : maxGraphNodeValueId nd < synthBase)
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    (hall : ∀ p ∈ sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w)
    (htyped : CoreEnvTyped sEnv cEnv)
    (hctyped : CoreConstEnvTyped constEnv cEnv)
    (hAliasValid : CoreAliasEnvValid sEnv aEnv cEnv)
    (hMatValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat)
    (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v)
    (hNotQConst : ∀ q, nd.op ≠ .const (.quant q))
    (hNotDeq : ∀ fmt, nd.op ≠ .dequantize fmt)
    (hNotQConv : ∀ kh kw sh sw pads groups hasBias act,
      nd.op = .conv kh kw sh sw pads groups hasBias act →
      ∀ xId wId r, nd.inputs.toList = xId :: wId :: r →
        (lookupCoreConst constEnv wId).isSome = true)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId nd = some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId'))
    (hev : evalNode coreFp16Sem cEnv nd = some cEnv') :
    ∃ cEnvExt' : Env UInt16,
      nextSynthId ≤ nextSynthId' ∧
      (∀ p ∈ sEnv', p.1 < synthBase) ∧
      (∀ p ∈ sEnv', 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
      CoreEnvTyped sEnv' cEnv' ∧
      CoreConstEnvTyped constEnv' cEnv' ∧
      CoreAliasEnvValid sEnv' aEnv' cEnv' ∧
      CoreMatStateValid synthBase nextSynthId' sEnv' constEnv' cEnvExt' mat' ∧
      (∀ v < synthBase, cEnvExt' v = cEnv' v) ∧
      (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → cEnv' v = cEnv v) ∧
      (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
      (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → lookupLogicalShape sEnv' v = some (logSh, d)) ∧
      (∀ cn ∈ cNodes1,
        CoreNodeSatisfied cEnvExt' cn ∧
        cn.outId < nextSynthId' ∧
        (cn.outId < synthBase → (lookupLogicalShape sEnv' cn.outId).isSome = true) ∧
        (∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupLogicalShape sEnv' v).isSome = true))) := by
  by_cases hEarlyUnary : ∃ uop, nd.op = .elemUnary uop
  · rcases hEarlyUnary with ⟨uop, hOp⟩
    exact extractCoreElemUnary_step hOp hBaseLe hNdLt hShapeLt hall htyped hctyped
      hAliasValid hMatValid hExtAgree hext hev
  by_cases hEarlyRtm : (∃ sh, nd.op = .reshape sh) ∨ (∃ perm, nd.op = .transpose perm) ∨
      (∃ trA trB sb, nd.op = .matmul trA trB sb)
  · exact extractCoreRtm_step hEarlyRtm hBaseLe hNdLt hShapeLt hall htyped hctyped
      hAliasValid hMatValid hExtAgree hext hev
  by_cases hEarlySlice : ∃ beg en st, nd.op = .slice beg en st
  · rcases hEarlySlice with ⟨beg, en, st, hOp⟩
    exact extractCoreSlice_step hOp hBaseLe hNdLt hShapeLt hall htyped hctyped
      hAliasValid hMatValid hExtAgree hext hev
  by_cases hEarlyConcat : ∃ axis, nd.op = .concat axis
  · rcases hEarlyConcat with ⟨axis, hOp⟩
    exact extractCoreConcat_step hOp hBaseLe hNdLt hShapeLt hall htyped hctyped
      hAliasValid hMatValid hExtAgree hext hev
  by_cases hEarlyReduce : ∃ op axes keepDims eps, nd.op = .reduce op axes keepDims eps
  · rcases hEarlyReduce with ⟨op, axes, keepDims, eps, hOp⟩
    exact extractCoreReduce_step hOp hBaseLe hNdLt hShapeLt hall htyped hctyped
      hAliasValid hMatValid hExtAgree hext hev
  unfold extractCoreDagNode at hext
  cases houtList : nd.outputs.toList with
  | nil => simp [houtList] at hext
  | cons o0 orest =>
    cases orest with
    | cons _ _ => simp [houtList] at hext
    | nil =>
      rcases o0 with ⟨outId, outTy⟩
      simp only [houtList] at hext
      have hOutLt : outId < synthBase :=
        Nat.lt_of_le_of_lt (maxGraphNodeValueId_ge_out (by rw [houtList]; exact List.mem_cons_self ..)) hNdLt
      by_cases hfresh : ((lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome ||
          (lookupCoreQuant mat.qEnv outId).isSome) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hfresh)] at hext; cases hext
      · rw [ite_eq_right_of_eq_false (h := eq_false hfresh)] at hext
        simp only [Bool.or_eq_true, not_or] at hfresh
        have hfreshS : lookupLogicalShape sEnv outId = none := by
          cases hl : lookupLogicalShape sEnv outId with | none => rfl | some _ => simp [hl] at hfresh
        have hfreshC : lookupCoreConst constEnv outId = none := by
          cases hl : lookupCoreConst constEnv outId with | none => rfl | some _ => simp [hl] at hfresh
        -- Common unpacking of `evalNode`
        unfold evalNode at hev
        cases hlu : lookupAll cEnv nd.inputs.toList with
        | none => simp [hlu] at hev
        | some inVals =>
          simp only [hlu, houtList, List.map_cons, List.map_nil] at hev
          cases hopEval : coreFp16Sem.evalOp nd.op inVals [outTy] with
          | none => simp [hopEval] at hev
          | some outVals =>
            simp only [hopEval] at hev
            split at hev
            · rename_i hsm
              cases hev
              have houtValsLen := coreFp16Sem.evalOp_len nd.op inVals [outTy] outVals hopEval
              cases outVals with
              | nil => simp at houtValsLen
              | cons tyVal restOut =>
                cases restOut with
                | cons _ _ => simp at houtValsLen
                | nil =>
                  simp only [shapesMatch, Bool.and_true] at hsm
                  have htyShRaw : tyVal.shape = outTy.shape.toList := list_eq_of_beq hsm
                  let outLog := outTy.shape.toList
                  have hcEnv'Eq : bindOutputs cEnv [(outId, outTy)] [tyVal] = Env.set cEnv outId tyVal := rfl
                  have hPresS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                      Env.set cEnv outId tyVal v = cEnv v := by
                    intro v logSh d hlv; unfold Env.set
                    have hne : (v == outId) = false := by
                      cases hbv : (v == outId) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hbv; subst heq; rw [hfreshS] at hlv; cases hlv
                    simp [hne]
                  have hPresC : ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
                      Env.set cEnv outId tyVal v = cEnv v := by
                    intro v sh ws hlv; unfold Env.set
                    have hne : (v == outId) = false := by
                      cases hbv : (v == outId) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hbv; subst heq; rw [hfreshC] at hlv; cases hlv
                    simp [hne]
                  have hLookupLt : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → v < synthBase := by
                    intro v logSh d hlv
                    obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hlv
                    rw [← hpid]; exact hShapeLt p hp
                  have hPresShape : ∀ (outDims : TensorDims) v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                      lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d) := by
                    intro outDims v logSh d hlv
                    have hne : (outId == v) = false := by
                      cases hb : (outId == v) with
                      | false => rfl
                      | true => have heq := beq_iff_eq.mp hb; subst heq; rw [hfreshS] at hlv; cases hlv
                    unfold lookupLogicalShape; simp [hne, hlv]
                  have hExtAgree1 : ∀ v < synthBase,
                      Env.set cEnvExt outId tyVal v = Env.set cEnv outId tyVal v := by
                    intro v hv; unfold Env.set
                    by_cases heq : v == outId
                    · simp [heq]
                    · simp [heq, hExtAgree v hv]
                  have hPresSynth1 : ∀ v, synthBase ≤ v → v < nextSynthId →
                      Env.set cEnvExt outId tyVal v = cEnvExt v := by
                    intro v hlo _; unfold Env.set
                    have hne : (v == outId) = false :=
                      beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo))
                    simp [hne]
                  have finishSingle :
                      ∀ (outDims : TensorDims) (cn : DagAneNode),
                        (0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) →
                        logicalToDims? tyVal.shape = some outDims →
                        cn.outId = outId →
                        CoreNodeSatisfied (Env.set cEnv outId tyVal) cn →
                        (∀ v ∈ cn.inIds, (lookupLogicalShape sEnv v).isSome = true) →
                        ∃ cEnvExt' : Env UInt16,
                          nextSynthId ≤ nextSynthId ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase) ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
                          CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) ∧
                          CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) ∧
                          CoreAliasEnvValid ((outId, outLog, outDims) :: sEnv) aEnv (Env.set cEnv outId tyVal) ∧
                          CoreMatStateValid synthBase nextSynthId ((outId, outLog, outDims) :: sEnv) constEnv cEnvExt' mat ∧
                          (∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v) ∧
                          (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                            lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d)) ∧
                          (∀ cn0 ∈ [cn],
                            CoreNodeSatisfied cEnvExt' cn0 ∧
                            cn0.outId < nextSynthId ∧
                            (cn0.outId < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) cn0.outId).isSome = true) ∧
                            (∀ v ∈ cn0.inIds, v < nextSynthId ∧
                              (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true))) := by
                    intro outDims cn houtPos htyLog hCnOut hSat hInSome
                    have hShapeLt' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact hOutLt
                      · exact hShapeLt p hm'
                    have hall' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact houtPos
                      · exact hall p hm'
                    have hTyped' : CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                      intro v lsh d hlv; unfold lookupLogicalShape at hlv
                      by_cases heq : outId == v
                      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                        rcases hlv with ⟨rfl, rfl⟩
                        have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                        exact ⟨tyVal, by simp [Env.set], htyShRaw, htyLog⟩
                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                        rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv
                    have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                      rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                    refine ⟨Env.set cEnvExt outId tyVal, Nat.le_refl _, hShapeLt', hall', hTyped', hCTyped',
                      coreAliasEnvValid_step hAliasValid hfreshS hPresS (hPresShape outDims),
                      coreMatStateValid_mono (Nat.le_refl _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynth1 hMatValid,
                      hExtAgree1, hPresS, hPresSynth1, hPresShape outDims, ?_⟩
                    intro cn0 hmem; simp only [List.mem_singleton] at hmem; subst hmem
                    refine ⟨coreNodeSatisfied_of_agree hSat (hExtAgree1 _ (hCnOut ▸ hOutLt)) (fun v hv => by
                        have hs := hInSome v hv
                        cases hlv : lookupLogicalShape sEnv v with
                        | none => simp [hlv] at hs
                        | some entry => exact hExtAgree1 v (hLookupLt v entry.1 entry.2 hlv)),
                      Nat.lt_of_lt_of_le (hCnOut ▸ hOutLt) hBaseLe,
                      fun _ => by rw [hCnOut]; simp [lookupLogicalShape], fun v hv => ?_⟩
                    have hs := hInSome v hv
                    cases hlv : lookupLogicalShape sEnv v with
                    | none => simp [hlv] at hs
                    | some entry =>
                      have hvLt := hLookupLt v entry.1 entry.2 hlv
                      exact ⟨Nat.lt_of_lt_of_le hvLt hBaseLe, fun _ => by rw [hPresShape outDims v entry.1 entry.2 hlv]; rfl⟩
                  have finishAlias :
                      ∀ (inId : ValueId) (inLog : List Nat) (outDims : TensorDims) (txVal : TensorVal UInt16),
                        (0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) →
                        lookupLogicalShape sEnv inId = some (inLog, outDims) →
                        cEnv inId = some txVal →
                        (hInLog : logicalToDims? txVal.shape = some outDims) →
                        (hOutLog : logicalToDims? tyVal.shape = some outDims) →
                        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
                          tensorValToTensorLogical outDims tyVal hOutLog ch r col =
                            tensorValToTensorLogical outDims txVal hInLog ch r col) →
                        ∃ cEnvExt' : Env UInt16,
                          nextSynthId ≤ nextSynthId ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase) ∧
                          (∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
                          CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) ∧
                          CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) ∧
                          CoreAliasEnvValid ((outId, outLog, outDims) :: sEnv) ((outId, resolveAlias aEnv inId) :: aEnv) (Env.set cEnv outId tyVal) ∧
                          CoreMatStateValid synthBase nextSynthId ((outId, outLog, outDims) :: sEnv) constEnv cEnvExt' mat ∧
                          (∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v) ∧
                          (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
                          (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
                            lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d)) ∧
                          (∀ cn0 ∈ ([] : List DagAneNode),
                            CoreNodeSatisfied cEnvExt' cn0 ∧
                            cn0.outId < nextSynthId ∧
                            (cn0.outId < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) cn0.outId).isSome = true) ∧
                            (∀ v ∈ cn0.inIds, v < nextSynthId ∧
                              (v < synthBase → (lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v).isSome = true))) := by
                    intro inId inLog outDims txVal houtPos hInSh hInEnv hInLog htyLog hPix
                    have hShapeLt' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact hOutLt
                      · exact hShapeLt p hm'
                    have hall' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w := by
                      intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                      · exact houtPos
                      · exact hall p hm'
                    have hTyped' : CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                      intro v lsh d hlv; unfold lookupLogicalShape at hlv
                      by_cases heq : outId == v
                      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                        rcases hlv with ⟨rfl, rfl⟩
                        have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                        exact ⟨tyVal, by simp [Env.set], htyShRaw, htyLog⟩
                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                        rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv
                    have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                      rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                    exact ⟨Env.set cEnvExt outId tyVal, Nat.le_refl _, hShapeLt', hall', hTyped', hCTyped',
                      coreAliasEnvValid_alias hAliasValid hInSh hInEnv hInLog htyLog hPix hPresS (hPresShape outDims),
                      coreMatStateValid_mono (Nat.le_refl _) (hPresShape outDims) (fun _ _ _ h => h) hPresSynth1 hMatValid,
                      hExtAgree1, hPresS, hPresSynth1, hPresShape outDims, fun _ hm => by cases hm⟩
                  cases hOp : nd.op with
                  | const payload =>
                    have hNotQ : ∀ q, payload ≠ .quant q := fun q hq =>
                      hNotQConst q (hOp.trans (congrArg CoreOp.const hq))
                    have hExtC :
                        (if (!nd.inputs.isEmpty || !outTy.hasPositiveDims) = true then none
                         else match constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
                           | some words => some ([], sEnv, (outId, outTy.shape.toList, words) :: constEnv, aEnv, mat, nextSynthId)
                           | none => none) =
                        some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId') := by
                      cases payload with
                      | quant q => exact absurd rfl (hNotQ q)
                      | fp16 _ | f32 _ => simp only [hOp] at hext; exact hext
                    simp only [hOp] at hopEval
                    split at hExtC
                    · cases hExtC
                    · rename_i hci
                      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hci
                      rcases hci with ⟨hInEmpty, hPosDims⟩
                      have hInNil : nd.inputs.toList = [] := by
                        cases hl : nd.inputs.toList with
                        | nil => rfl
                        | cons a t =>
                          have : nd.inputs.size = (a :: t).length := by rw [← Array.length_toList, hl]
                          have hsz0 : nd.inputs.size = 0 := by simpa [Array.isEmpty] using hInEmpty
                          simp [hsz0] at this
                      simp only [hInNil, lookupAll, Option.some.injEq] at hlu
                      subst hlu
                      cases hcw : constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
                      | none => simp [hcw] at hExtC
                      | some words =>
                        simp only [hcw, Option.some.injEq, Prod.mk.injEq] at hExtC
                        rcases hExtC with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                        change coreFp16EvalCompute (.const payload) [] [outTy] = some [tyVal] at hopEval
                        simp only [coreFp16EvalCompute, hPosDims, Bool.not_true, Bool.false_eq_true,
                          ↓reduceIte, hcw, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                        have hTyped' : CoreEnvTyped sEnv (Env.set cEnv outId tyVal) := fun v lsh d hlv => by
                          rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv
                        have hCTyped' : CoreConstEnvTyped ((outId, outTy.shape.toList, words) :: constEnv)
                            (Env.set cEnv outId tyVal) := by
                          intro v sh ws hlv
                          unfold lookupCoreConst at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                            rcases hlv with ⟨rfl, rfl⟩
                            have hvEq : v = outId := (beq_iff_eq.mp heq).symm; subst hvEq
                            refine ⟨constPayloadToF16Words?_size hcw, tyVal, by simp [Env.set], htyShRaw, fun idx => ?_⟩
                            subst hopEval; rfl
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hPresConst : ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
                            lookupCoreConst ((outId, outTy.shape.toList, words) :: constEnv) v = some (sh, ws) := by
                          intro v sh ws hlv
                          have hne : (outId == v) = false := by
                            cases hb : (outId == v) with
                            | false => rfl
                            | true => have heq := beq_iff_eq.mp hb; subst heq; rw [hfreshC] at hlv; cases hlv
                          unfold lookupCoreConst; simp [hne, hlv]
                        exact ⟨Env.set cEnvExt outId tyVal, Nat.le_refl _, hShapeLt, hall, hTyped', hCTyped',
                          coreAliasEnvValid_const hAliasValid hPresS,
                          coreMatStateValid_mono (Nat.le_refl _) (fun _ _ _ h => h) hPresConst hPresSynth1 hMatValid,
                          hExtAgree1, hPresS, hPresSynth1, fun _ _ _ h => h, fun _ hm => by cases hm⟩
                  | elemUnary uop =>
                    exact absurd ⟨uop, hOp⟩ hEarlyUnary
                  | lut act =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hdtype
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have hOutLog : logicalToDims? outTy.shape.toList = some outDims :=
                          outDims?_to_logicalToDims hdims
                        have houtPos := logicalToDims_pos hOutLog
                        have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
                        cases hInList : nd.inputs.toList with
                        | nil => simp [hInList] at hext
                        | cons inId inRest =>
                          cases inRest with
                          | cons _ _ => simp [hInList] at hext
                          | nil =>
                            simp only [hInList] at hext hlu
                            cases hinSh : lookupLogicalShape sEnv inId with
                            | none => simp [hinSh] at hext
                            | some inEntry =>
                              rcases inEntry with ⟨inLog, inDims⟩
                              cases hact : extractNeActOp? act with
                              | none => simp [hinSh, hact] at hext
                              | some actOp =>
                                simp only [hinSh, hact] at hext
                                split at hext
                                · cases hext
                                · rename_i hdeq
                                  simp only [Bool.or_eq_true, not_or] at hdeq
                                  have hLogEq : inLog = outLog :=
                                    Classical.byContradiction fun hne => hdeq.1 (bne_iff_ne.mpr hne)
                                  have hdeq' : inDims = outDims := tensorDims_eq_of_not_bne_c2a hdeq.2
                                  subst hdeq'
                                  cases hext
                                  obtain ⟨txVal, htxEnv, htxSh, htxLog⟩ := htyped inId inLog inDims hinSh
                                  obtain ⟨rLogSh, hRInSh, hRInFn⟩ := hAliasValid.2 inId inLog inDims hinSh
                                  obtain ⟨rxVal, hrxLog, hrxEnv, hRPix⟩ := hRInFn txVal htxLog htxEnv
                                  simp only [lookupAll, htxEnv] at hlu
                                  cases hlu
                                  have hTxShOut : txVal.shape = outTy.shape.toList := htxSh.trans hLogEq
                                  change coreFp16EvalCompute (.lut act) [txVal] [outTy] = some [tyVal] at hopEval
                                  unfold coreFp16EvalCompute at hopEval
                                  simp only [hBneFp16, Bool.false_eq_true, ↓reduceIte] at hopEval
                                  split at hopEval
                                  · rename_i actOp' outD' hAct' hOut'
                                    have hActEq : actOp' = actOp := Option.some.inj (hAct'.symm.trans hact)
                                    have hOEq : outD' = inDims := Option.some.inj (hOut'.symm.trans hOutLog)
                                    cases hActEq; cases hOEq
                                    rw [dite_eq_left_of_eq_true (eq_true hTxShOut)] at hopEval
                                    simp only [Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                    refine finishSingle inDims (.unary (resolveAlias aEnv inId) outId inDims (.neAct actOp)) houtPos htyLog rfl ?_ ?_
                                    · refine ⟨rxVal, tyVal, hrxLog, htyLog, ?_, ?_, fun ch r col => ?_⟩
                                      · rw [hPresS _ rLogSh inDims hRInSh]; exact hrxEnv
                                      · simp [Env.set]
                                      · subst hopEval
                                        rw [tensorValToTensorLogical_tensorToTensorValLogical, hRPix ch r col]
                                        rfl
                                    · intro v hv
                                      simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                      subst hv; simp [hRInSh]
                                  · rename_i hN
                                    exact False.elim (hN actOp inDims hact hOutLog)
                  | elemBinary bop =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hdtype
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have hOutLog : logicalToDims? outTy.shape.toList = some outDims :=
                          outDims?_to_logicalToDims hdims
                        have houtPos := logicalToDims_pos hOutLog
                        have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
                        have hTyped' : CoreEnvTyped ((outId, outLog, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v lsh d hlv; unfold lookupLogicalShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                            rcases hlv with ⟨rfl, rfl⟩
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htyShRaw, htyLog⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact houtPos
                          · exact hall p hm'
                        cases hInList : nd.inputs.toList with
                        | nil => simp [hInList] at hext
                        | cons xId r1 =>
                          cases r1 with
                          | nil => simp [hInList] at hext
                          | cons zId r2 =>
                            cases r2 with
                            | cons _ _ => simp [hInList] at hext
                            | nil =>
                              simp only [hInList] at hext hlu
                              cases hxSh : lookupLogicalShape sEnv xId with
                              | some xEntry =>
                                rcases xEntry with ⟨xLog, xDims⟩
                                cases hzSh : lookupLogicalShape sEnv zId with
                                | some zEntry =>
                                  rcases zEntry with ⟨zLog, zDims⟩
                                  simp only [hxSh, hzSh] at hext
                                  obtain ⟨txVal, htxEnv, htxSh, htxLog⟩ := htyped xId xLog xDims hxSh
                                  obtain ⟨tzVal, htzEnv, htzSh, htzLog⟩ := htyped zId zLog zDims hzSh
                                  obtain ⟨rxLog, hRXSh, hRXFn⟩ := hAliasValid.2 xId xLog xDims hxSh
                                  obtain ⟨rzLog, hRZSh, hRZFn⟩ := hAliasValid.2 zId zLog zDims hzSh
                                  obtain ⟨rxVal, hrxLog, hrxEnv, hRXPix⟩ := hRXFn txVal htxLog htxEnv
                                  obtain ⟨rzVal, hrzLog, hrzEnv, hRZPix⟩ := hRZFn tzVal htzLog htzEnv
                                  simp only [lookupAll, htxEnv, htzEnv] at hlu
                                  cases hlu
                                  have hxp := logicalToDims_pos htxLog
                                  have hzp := logicalToDims_pos htzLog
                                  have hXProd : shapeProd txVal.shape = xDims.c * (xDims.h * xDims.w) :=
                                    shapeProd_of_logicalToDims htxLog
                                  have hZProd : shapeProd tzVal.shape = zDims.c * (zDims.h * zDims.w) :=
                                    shapeProd_of_logicalToDims htzLog
                                  split at hext
                                  · cases hext
                                  · rename_i hCondF
                                    simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', not_or] at hCondF
                                    have hMaxLen : max xLog.length zLog.length = outLog.length :=
                                      Classical.byContradiction hCondF.1.1.1.1.1
                                    have hAlignX : alignToLogical? xLog outLog = some xDims := by
                                      have hNe := hCondF.1.1.2
                                      cases ha : alignToLogical? xLog outLog with
                                      | none => exfalso; exact hNe (by show (alignToLogical? xLog outLog != some xDims) = true; rw [ha]; rfl)
                                      | some d =>
                                        have hdEq : d = xDims := by
                                          cases hb : (d == xDims) with
                                          | true => exact tensorDims_eq_of_beq hb
                                          | false =>
                                            exfalso; apply hNe
                                            show (alignToLogical? xLog outLog != some xDims) = true
                                            rw [ha]; simp [bne, hb]
                                        rw [hdEq]
                                    have hAlignZ : alignToLogical? zLog outLog = some zDims := by
                                      have hNe := hCondF.1.2
                                      cases ha : alignToLogical? zLog outLog with
                                      | none => exfalso; exact hNe (by show (alignToLogical? zLog outLog != some zDims) = true; rw [ha]; rfl)
                                      | some d =>
                                        have hdEq : d = zDims := by
                                          cases hb : (d == zDims) with
                                          | true => exact tensorDims_eq_of_beq hb
                                          | false =>
                                            exfalso; apply hNe
                                            show (alignToLogical? zLog outLog != some zDims) = true
                                            rw [ha]; simp [bne, hb]
                                        rw [hdEq]
                                    have hbc : bcastCompatible xDims zDims outDims = true := by
                                      cases hb : bcastCompatible xDims zDims outDims with
                                      | true => rfl
                                      | false => exact absurd hb hCondF.2
                                    have ⟨houtEq, hbx, hbz⟩ := bcastCompatible_props hxp hzp hbc
                                    have hcond : shapeProd txVal.shape = xDims.c * (xDims.h * xDims.w) ∧
                                        shapeProd tzVal.shape = zDims.c * (zDims.h * zDims.w) ∧
                                        outDims = bcastDims xDims zDims := ⟨hXProd, hZProd, houtEq⟩
                                    have hb : BcastValid xDims outDims ∧ BcastValid zDims outDims := ⟨hbx, hbz⟩
                                    have hAlignX' : alignToLogical? txVal.shape outTy.shape.toList = some xDims :=
                                      htxSh.symm ▸ hAlignX
                                    have hAlignZ' : alignToLogical? tzVal.shape outTy.shape.toList = some zDims :=
                                      htzSh.symm ▸ hAlignZ
                                    have hMaxF : (max txVal.shape.length tzVal.shape.length != outTy.shape.toList.length) = false := by
                                      rw [htxSh, htzSh, hMaxLen]; simp [outLog]
                                    change evalCoreBinaryVal bop txVal tzVal outTy = some [tyVal] at hopEval
                                    unfold evalCoreBinaryVal at hopEval
                                    simp only [hBneFp16, hMaxF, Bool.false_eq_true, ↓reduceIte] at hopEval
                                    split at hopEval
                                    · cases hopEval
                                    · rename_i outD' hOut'
                                      have hOEq : outD' = outDims := Option.some.inj (hOut'.symm.trans hOutLog)
                                      cases hOEq
                                      simp only [hAlignX', hAlignZ'] at hopEval
                                      rw [dite_eq_left_of_eq_true (h := eq_true hcond),
                                        dite_eq_left_of_eq_true (h := eq_true hb)] at hopEval
                                      have hAlignedXEq : tensorValToTensorAligned xDims txVal hXProd =
                                          tensorValToTensorLogical xDims rxVal hrxLog := by
                                        funext ch r col; exact (hRXPix ch r col).symm
                                      have hAlignedZEq : tensorValToTensorAligned zDims tzVal hZProd =
                                          tensorValToTensorLogical zDims rzVal hrzLog := by
                                        funext ch r col; exact (hRZPix ch r col).symm
                                      cases hbin : coreBinaryToPeBinOp? bop with
                                      | some peBin =>
                                        simp only [hbin, Option.some.injEq, Prod.mk.injEq] at hext
                                        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                        simp only [hbin, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                        refine finishSingle outDims (.binary (resolveAlias aEnv xId) (resolveAlias aEnv zId) outId xDims zDims outDims peBin false) houtPos htyLog rfl ?_ ?_
                                        · refine ⟨rfl, rxVal, rzVal, tyVal, hrxLog, hrzLog, htyLog, hbx, hbz,
                                            ?_, ?_, ?_, fun ch r col => ?_⟩
                                          · rw [hPresS _ rxLog xDims hRXSh]; exact hrxEnv
                                          · rw [hPresS _ rzLog zDims hRZSh]; exact hrzEnv
                                          · simp [Env.set]
                                          · subst hopEval
                                            rw [tensorValToTensorLogical_tensorToTensorValLogical,
                                                hAlignedXEq, hAlignedZEq]
                                        · intro v hv
                                          simp only [DagAneNode.inIds, List.mem_cons, List.not_mem_nil,
                                            or_false] at hv
                                          rcases hv with rfl | rfl
                                          · simp [hRXSh]
                                          · simp [hRZSh]
                                      | none =>
                                        simp only [hbin] at hext hopEval
                                        cases hInv : extractNeActOp? (.lut .inverse) with
                                        | none => simp [hInv] at hext
                                        | some invAct =>
                                          simp only [hInv, Option.some.injEq, Prod.mk.injEq] at hext
                                          rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                          simp only [hInv, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                          have hXLt := hLookupLt _ rxLog xDims hRXSh
                                          have hZLt := hLookupLt _ rzLog zDims hRZSh
                                          have hShapeLt' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase := fun p hm => by
                                            rcases List.mem_cons.mp hm with rfl | hm'
                                            · exact hOutLt
                                            · exact hShapeLt p hm'
                                          let tInv : TensorVal UInt16 := tensorToTensorVal zDims
                                            (fun ch r col => invAct.eval (tensorValToTensorLogical zDims rzVal hrzLog ch r col))
                                          have hTInvLog : logicalToDims? tInv.shape = some zDims :=
                                            logicalToDims_of_4D hzp
                                          let cEnvExt' := Env.set (Env.set cEnvExt nextSynthId tInv) outId tyVal
                                          have hAgree' : ∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v := fun v hv => by
                                            unfold cEnvExt' Env.set
                                            by_cases heq : v == outId
                                            · simp [heq]
                                            · simp [heq, beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hBaseLe)), hExtAgree v hv]
                                          have hPresSyn' : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := fun v hlo hhi => by
                                            unfold cEnvExt' Env.set
                                            simp [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo)),
                                                  beq_false_of_ne (Nat.ne_of_lt hhi)]
                                          refine ⟨cEnvExt', Nat.le_succ _, hShapeLt', hall', hTyped', hCTyped',
                                            coreAliasEnvValid_step hAliasValid hfreshS hPresS (hPresShape outDims),
                                            coreMatStateValid_mono (Nat.le_succ _) (hPresShape outDims) (fun _ _ _ h => h) hPresSyn' hMatValid,
                                            hAgree', hPresS, hPresSyn', hPresShape outDims, fun cn hcn => ?_⟩
                                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
                                          rcases hcn with rfl | rfl
                                          · refine ⟨?_, Nat.lt_succ_self _, fun hlt => absurd hlt (Nat.not_lt_of_ge hBaseLe), fun v hv => by
                                              simp only [DagAneNode.inIds, List.mem_singleton] at hv; rw [hv]
                                              exact ⟨Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hZLt hBaseLe),
                                                fun _ => by rw [hPresShape outDims _ rzLog zDims hRZSh]; rfl⟩⟩
                                            refine ⟨rzVal, tInv, hrzLog, hTInvLog, ?_, ?_, fun ch r col => ?_⟩
                                            · rw [hAgree' _ hZLt, hPresS _ rzLog zDims hRZSh]; exact hrzEnv
                                            · unfold cEnvExt' Env.set; simp [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hBaseLe))]
                                            · exact tensorToTensorVal_data_flatIdx4D zDims _ ch r col
                                          · refine ⟨?_, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hOutLt hBaseLe),
                                              fun _ => by simp [DagAneNode.outId, lookupLogicalShape], fun v hv => ?_⟩
                                            · refine ⟨rfl, rxVal, tInv, tyVal, hrxLog, hTInvLog, htyLog, hbx, hbz,
                                                ?_, ?_, by simp [cEnvExt', Env.set], fun ch r col => ?_⟩
                                              · rw [hAgree' _ hXLt, hPresS _ rxLog xDims hRXSh]; exact hrxEnv
                                              · unfold cEnvExt' Env.set; simp [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hBaseLe))]
                                              · subst hopEval
                                                rw [tensorValToTensorLogical_tensorToTensorValLogical, hAlignedXEq, hAlignedZEq]
                                                have hInvBget : (tensorValToTensorLogical zDims tInv hTInvLog).bget hbz ch r col =
                                                    invAct.eval ((tensorValToTensorLogical zDims rzVal hrzLog).bget hbz ch r col) := by
                                                  unfold Tensor.bget
                                                  exact tensorToTensorVal_data_flatIdx4D zDims _ _ _ _
                                                rw [hInvBget]; rfl
                                            · simp only [DagAneNode.inIds, List.mem_cons, List.not_mem_nil, or_false] at hv
                                              rcases hv with rfl | rfl
                                              · exact ⟨Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hXLt hBaseLe),
                                                  fun _ => by rw [hPresShape outDims _ rxLog xDims hRXSh]; rfl⟩
                                              · exact ⟨Nat.lt_succ_self _, fun hlt => absurd hlt (Nat.not_lt_of_ge hBaseLe)⟩
                                | none =>
                                  simp only [hxSh, hzSh] at hext
                                  cases hCLu : lookupCoreConst constEnv zId with
                                  | none => simp [hCLu] at hext
                                  | some cPair =>
                                    rcases cPair with ⟨cSh, cWords⟩
                                    simp only [hCLu] at hext
                                    cases hCb : extractCoreConstBinary? bop outId outTy.shape.toList outDims (resolveAlias aEnv xId) xLog xDims zId cSh cWords false mat nextSynthId with
                                    | none => simp [hCb] at hext
                                    | some tup =>
                                      rcases tup with ⟨nodes, mat1, nid1⟩
                                      simp only [hCb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hext
                                      rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                      obtain ⟨txVal, htxEnv, htxSh, htxLog⟩ := htyped xId xLog xDims hxSh
                                      obtain ⟨rxLog, hRXSh, hRXFn⟩ := hAliasValid.2 xId xLog xDims hxSh
                                      obtain ⟨rxVal, hrxLog, hrxEnv, hRXPix⟩ := hRXFn txVal htxLog htxEnv
                                      obtain ⟨_, tcVal, htcEnv, htcSh, htcData⟩ := hctyped zId cSh cWords hCLu
                                      simp only [lookupAll, htxEnv, htcEnv] at hlu
                                      cases hlu
                                      have hShapeLt' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase := fun p hm => by
                                        rcases List.mem_cons.mp hm with rfl | hm'
                                        · exact hOutLt
                                        · exact hShapeLt p hm'
                                      have hEvalB : evalCoreBinaryVal bop txVal tcVal outTy = some [tyVal] := hopEval
                                      obtain ⟨cEnvExt', hNextLe, hAgree', hPresSyn', hMatValid', hNodesSat⟩ :=
                                        extractCoreConstBinary_step (constOnLeft := false)
                                          hBaseLe hOutLt hfreshS hRXSh hCLu hShapeLt hall htyped houtPos rfl hOutLog hfp16
                                          hrxEnv hrxLog htxSh htxLog hRXPix htcEnv htcSh htcData htyLog hExtAgree hPresS (hPresShape outDims)
                                          hMatValid hCb hEvalB
                                      exact ⟨cEnvExt', hNextLe, hShapeLt', hall', hTyped', hCTyped',
                                        coreAliasEnvValid_step hAliasValid hfreshS hPresS (hPresShape outDims), hMatValid',
                                        hAgree', hPresS, hPresSyn', hPresShape outDims, hNodesSat⟩
                              | none =>
                                cases hzSh : lookupLogicalShape sEnv zId with
                                | none => simp [hxSh, hzSh] at hext
                                | some zEntry =>
                                  rcases zEntry with ⟨zLog, zDims⟩
                                  simp only [hxSh, hzSh] at hext
                                  cases hCLu : lookupCoreConst constEnv xId with
                                  | none => simp [hCLu] at hext
                                  | some cPair =>
                                    rcases cPair with ⟨cSh, cWords⟩
                                    simp only [hCLu] at hext
                                    cases hCb : extractCoreConstBinary? bop outId outTy.shape.toList outDims (resolveAlias aEnv zId) zLog zDims xId cSh cWords true mat nextSynthId with
                                    | none => simp [hCb] at hext
                                    | some tup =>
                                      rcases tup with ⟨nodes, mat1, nid1⟩
                                      simp only [hCb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hext
                                      rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                      obtain ⟨_, tcVal, htcEnv, htcSh, htcData⟩ := hctyped xId cSh cWords hCLu
                                      obtain ⟨tzVal, htzEnv, htzSh, htzLog⟩ := htyped zId zLog zDims hzSh
                                      obtain ⟨rzLog, hRZSh, hRZFn⟩ := hAliasValid.2 zId zLog zDims hzSh
                                      obtain ⟨rzVal, hrzLog, hrzEnv, hRZPix⟩ := hRZFn tzVal htzLog htzEnv
                                      simp only [lookupAll, htcEnv, htzEnv] at hlu
                                      cases hlu
                                      have hShapeLt' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase := fun p hm => by
                                        rcases List.mem_cons.mp hm with rfl | hm'
                                        · exact hOutLt
                                        · exact hShapeLt p hm'
                                      have hEvalB : evalCoreBinaryVal bop tcVal tzVal outTy = some [tyVal] := hopEval
                                      obtain ⟨cEnvExt', hNextLe, hAgree', hPresSyn', hMatValid', hNodesSat⟩ :=
                                        extractCoreConstBinary_step (constOnLeft := true)
                                          hBaseLe hOutLt hfreshS hRZSh hCLu hShapeLt hall htyped houtPos rfl hOutLog hfp16
                                          hrzEnv hrzLog htzSh htzLog hRZPix htcEnv htcSh htcData htyLog hExtAgree hPresS (hPresShape outDims)
                                          hMatValid hCb hEvalB
                                      exact ⟨cEnvExt', hNextLe, hShapeLt', hall', hTyped', hCTyped',
                                        coreAliasEnvValid_step hAliasValid hfreshS hPresS (hPresShape outDims), hMatValid',
                                        hAgree', hPresS, hPresSyn', hPresShape outDims, hNodesSat⟩
                  | conv kh kw sh sw pads groups hasBias act =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hdtype
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have hOutLog : logicalToDims? outTy.shape.toList = some outDims :=
                          outDims?_to_logicalToDims hdims
                        have houtPos := logicalToDims_pos hOutLog
                        have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
                        cases hInList : nd.inputs.toList with
                        | nil => simp [hInList] at hext
                        | cons xId r1 =>
                          cases r1 with
                          | nil => simp [hInList] at hext
                          | cons wId r2 =>
                            cases r2 with
                            | nil =>
                              cases hasBias with
                              | true => simp [hInList] at hext
                              | false =>
                                simp only [hInList, Bool.not_false, ↓reduceIte] at hext hlu
                                cases hxSh : lookupLogicalShape sEnv xId with
                                | none => simp [hxSh] at hext
                                | some inEntry =>
                                  rcases inEntry with ⟨inLog, inDims⟩
                                  cases hwLu : lookupCoreConst constEnv wId with
                                  | none =>
                                    have hIs := hNotQConv kh kw sh sw pads groups false act hOp xId wId [] hInList
                                    simp [hwLu] at hIs
                                  | some wPair =>
                                    rcases wPair with ⟨wShape, wWords⟩
                                    simp only [hxSh, hwLu] at hext
                                    cases hact : extractConvAct? act with
                                    | none => simp [hact] at hext
                                    | some actDesc =>
                                      simp only [hact] at hext
                                      by_cases hPairOk : convShapePairOk inLog outTy.shape.toList kh kw sh sw pads groups = true
                                      · simp only [hPairOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hext
                                        cases hGeom : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with
                                        | none => simp [hGeom] at hext
                                        | some gTriple =>
                                          rcases gTriple with ⟨pt, pl, isDw⟩
                                          simp only [hGeom] at hext
                                          by_cases hwShEq : wShape = [outDims.c, if isDw then 1 else inDims.c, kh, kw]
                                          · have hwBneF : (wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw]) = false := by
                                              simp [bne, hwShEq]
                                            simp only [hwBneF, Bool.false_eq_true, ↓reduceIte] at hext
                                            cases hEff : effectiveConvBias? outDims.c none actDesc with
                                            | none => simp [hEff] at hext
                                            | some effBias? =>
                                              simp only [hEff, Option.isSome_some, ↓reduceIte,
                                                Option.some.injEq, Prod.mk.injEq] at hext
                                              rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                              obtain ⟨txVal, htxEnv, htxSh, htxLog⟩ := htyped xId inLog inDims hxSh
                                              obtain ⟨rxLog, hRXSh, hRXFn⟩ := hAliasValid.2 xId inLog inDims hxSh
                                              obtain ⟨rxVal, hrxLog, hrxEnv, hRXPix⟩ := hRXFn txVal htxLog htxEnv
                                              obtain ⟨_, twVal, htwEnv, htwSh, htwData⟩ := hctyped wId wShape wWords hwLu
                                              simp only [lookupAll, htxEnv, htwEnv] at hlu
                                              cases hlu
                                              have htwSh' : twVal.shape = [outDims.c, if isDw then 1 else inDims.c, kh, kw] :=
                                                htwSh.trans hwShEq
                                              have hPairTx : convShapePairOk txVal.shape outTy.shape.toList kh kw sh sw pads groups = true := by
                                                rw [htxSh]; exact hPairOk
                                              change coreFp16EvalCompute (.conv kh kw sh sw pads groups false act)
                                                [txVal, twVal] [outTy] = some [tyVal] at hopEval
                                              unfold coreFp16EvalCompute evalCoreConvVal at hopEval
                                              simp only [Bool.false_eq_true, ↓reduceIte, hBneFp16, hPairTx,
                                                Bool.not_true, Bool.or_self] at hopEval
                                              split at hopEval
                                              · rename_i inD' outD' actD' hIn' hOut' hAct'
                                                have hInEq : inD' = inDims := Option.some.inj (hIn'.symm.trans htxLog)
                                                have hOutEq : outD' = outDims := Option.some.inj (hOut'.symm.trans hOutLog)
                                                have hActEq : actD' = actDesc := Option.some.inj (hAct'.symm.trans hact)
                                                cases hInEq; cases hOutEq; cases hActEq
                                                simp only [hGeom, coreConvWBShapeOk, htwSh', beq_self_eq_true,
                                                  Bool.and_self, ↓reduceIte, Option.map_none, hEff,
                                                  Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                                refine finishSingle outDims (.neConv (resolveAlias aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords none actDesc) houtPos htyLog rfl ?_ ?_
                                                · refine ⟨effBias?, hEff, rxVal, tyVal, hrxLog, htyLog, ?_, ?_, fun ch r col => ?_⟩
                                                  · rw [hPresS _ rxLog inDims hRXSh]; exact hrxEnv
                                                  · simp [Env.set]
                                                  · subst hopEval
                                                    rw [tensorValToTensorLogical_tensorToTensorValLogical]
                                                    exact congrArg actDesc.eval (evalNeConvPixel_congr rfl
                                                      (fun ci hci tp htp _ => by
                                                        have hlt : (ch.val * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp <
                                                            shapeProd [outDims.c, if isDw then 1 else inDims.c, kh, kw] :=
                                                          conv_weight_idx_lt ch.isLt hci htp
                                                        simp only [hlt, ↓reduceDIte, htwData])
                                                      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun ci _ y hy x hx => by
                                                        split
                                                        · split
                                                          · exact (hRXPix _ _ _).symm
                                                          · rfl
                                                        · split
                                                          · exact (hRXPix _ _ _).symm
                                                          · rfl))
                                                · intro v hv
                                                  simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                                  subst hv; simp [hRXSh]
                                              · rename_i hN
                                                exact False.elim (hN inDims outDims actDesc htxLog hOutLog hact)
                                          · have hwBneT : (wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw]) = true := by
                                              simp [bne, hwShEq]
                                            simp [hwBneT] at hext
                                      · simp [hPairOk] at hext
                            | cons bId r3 =>
                              cases r3 with
                              | cons _ _ => simp [hInList] at hext
                              | nil =>
                                cases hasBias with
                                | false => simp [hInList] at hext
                                | true =>
                                  simp only [hInList, ↓reduceIte] at hext hlu
                                  cases hxSh : lookupLogicalShape sEnv xId with
                                  | none => simp [hxSh] at hext
                                  | some inEntry =>
                                    rcases inEntry with ⟨inLog, inDims⟩
                                    cases hwLu : lookupCoreConst constEnv wId with
                                    | none =>
                                      have hIs := hNotQConv kh kw sh sw pads groups true act hOp xId wId [bId] hInList
                                      simp [hwLu] at hIs
                                    | some wPair =>
                                      rcases wPair with ⟨wShape, wWords⟩
                                      simp only [hxSh, hwLu] at hext
                                      cases hact : extractConvAct? act with
                                      | none => simp [hact] at hext
                                      | some actDesc =>
                                        simp only [hact] at hext
                                        by_cases hPairOk : convShapePairOk inLog outTy.shape.toList kh kw sh sw pads groups = true
                                        · simp only [hPairOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hext
                                          cases hGeom : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with
                                          | none => simp [hGeom] at hext
                                          | some gTriple =>
                                            rcases gTriple with ⟨pt, pl, isDw⟩
                                            simp only [hGeom] at hext
                                            by_cases hwShEq : wShape = [outDims.c, if isDw then 1 else inDims.c, kh, kw]
                                            · have hwBneF : (wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw]) = false := by
                                                simp [bne, hwShEq]
                                              simp only [hwBneF, Bool.false_eq_true, ↓reduceIte] at hext
                                              cases hbLu : lookupCoreConst constEnv bId with
                                              | none => simp [hbLu] at hext
                                              | some bPair =>
                                                rcases bPair with ⟨bShape, bWords⟩
                                                simp only [hbLu] at hext
                                                by_cases hbShEq : bShape = [outDims.c]
                                                · have hbBneF : (bShape != [outDims.c]) = false := by simp [bne, hbShEq]
                                                  simp only [hbBneF, Bool.false_eq_true, ↓reduceIte] at hext
                                                  cases hEff : effectiveConvBias? outDims.c (some bWords) actDesc with
                                                  | none => simp [hEff] at hext
                                                  | some effBias? =>
                                                    simp only [hEff, Option.isSome_some, ↓reduceIte,
                                                      Option.some.injEq, Prod.mk.injEq] at hext
                                                    rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                                    obtain ⟨txVal, htxEnv, htxSh, htxLog⟩ := htyped xId inLog inDims hxSh
                                                    obtain ⟨rxLog, hRXSh, hRXFn⟩ := hAliasValid.2 xId inLog inDims hxSh
                                                    obtain ⟨rxVal, hrxLog, hrxEnv, hRXPix⟩ := hRXFn txVal htxLog htxEnv
                                                    obtain ⟨_, twVal, htwEnv, htwSh, htwData⟩ := hctyped wId wShape wWords hwLu
                                                    obtain ⟨hbSz, tbVal, htbEnv, htbSh, htbData⟩ := hctyped bId bShape bWords hbLu
                                                    simp only [lookupAll, htxEnv, htwEnv, htbEnv] at hlu
                                                    cases hlu
                                                    have htwSh' : twVal.shape = [outDims.c, if isDw then 1 else inDims.c, kh, kw] :=
                                                      htwSh.trans hwShEq
                                                    have hPairTx : convShapePairOk txVal.shape outTy.shape.toList kh kw sh sw pads groups = true := by
                                                      rw [htxSh]; exact hPairOk
                                                    cases tbVal with | mk tbSh tbData =>
                                                    dsimp only at htbSh htbData
                                                    have htbSh' : tbSh = [outDims.c] := htbSh.trans hbShEq
                                                    subst htbSh'
                                                    have hbSz' : bWords.size = outDims.c := by
                                                      rw [hbSz, hbShEq, shapeProd_1d_eq]
                                                    change coreFp16EvalCompute (.conv kh kw sh sw pads groups true act)
                                                      [txVal, twVal, ⟨[outDims.c], tbData⟩] [outTy] = some [tyVal] at hopEval
                                                    unfold coreFp16EvalCompute evalCoreConvVal at hopEval
                                                    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hBneFp16,
                                                      hPairTx, Bool.or_self] at hopEval
                                                    split at hopEval
                                                    · rename_i inD' outD' actD' hIn' hOut' hAct'
                                                      have hInEq : inD' = inDims := Option.some.inj (hIn'.symm.trans htxLog)
                                                      have hOutEq : outD' = outDims := Option.some.inj (hOut'.symm.trans hOutLog)
                                                      have hActEq : actD' = actDesc := Option.some.inj (hAct'.symm.trans hact)
                                                      cases hInEq; cases hOutEq; cases hActEq
                                                      simp only [hGeom, coreConvWBShapeOk, htwSh', beq_self_eq_true,
                                                        Bool.and_self, ↓reduceIte, Option.map_some] at hopEval
                                                      rw [show (Array.ofFn (n := outDims.c) fun i =>
                                                          if hi : i.val < shapeProd [outDims.c] then
                                                            tbData ⟨i.val, hi⟩
                                                          else 0x0000) = bWords by
                                                        apply Array.ext
                                                        · simp [hbSz']
                                                        · intro i hi1 hi2
                                                          have hiLt : i < outDims.c := by simpa using hi1
                                                          have hiSh : i < shapeProd [outDims.c] := by
                                                            rw [shapeProd_1d_eq]; exact hiLt
                                                          simp only [Array.getElem_ofFn, hiSh, ↓reduceDIte]
                                                          rw [htbData ⟨i, hiSh⟩]
                                                          simp [Array.getD_eq_getD_getElem?, hi2]] at hopEval
                                                      simp only [hEff, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                                      refine finishSingle outDims (.neConv (resolveAlias aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords (some bWords) actDesc) houtPos htyLog rfl ?_ ?_
                                                      · refine ⟨effBias?, hEff, rxVal, tyVal, hrxLog, htyLog, ?_, ?_, fun ch r col => ?_⟩
                                                        · rw [hPresS _ rxLog inDims hRXSh]; exact hrxEnv
                                                        · simp [Env.set]
                                                        · subst hopEval
                                                          rw [tensorValToTensorLogical_tensorToTensorValLogical]
                                                          exact congrArg actDesc.eval (evalNeConvPixel_congr rfl
                                                            (fun ci hci tp htp _ => by
                                                              have hlt : (ch.val * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp <
                                                                  shapeProd [outDims.c, if isDw then 1 else inDims.c, kh, kw] :=
                                                                conv_weight_idx_lt ch.isLt hci htp
                                                              simp only [hlt, ↓reduceDIte, htwData])
                                                            (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun ci _ y hy x hx => by
                                                              split
                                                              · split
                                                                · exact (hRXPix _ _ _).symm
                                                                · rfl
                                                              · split
                                                                · exact (hRXPix _ _ _).symm
                                                                · rfl))
                                                      · intro v hv
                                                        simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                                        subst hv; simp [hRXSh]
                                                    · rename_i hN
                                                      exact False.elim (hN inDims outDims actDesc htxLog hOutLog hact)
                                                · have hbBneT : (bShape != [outDims.c]) = true := by simp [bne, hbShEq]
                                                  simp [hbBneT] at hext
                                            · have hwBneT : (wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw]) = true := by
                                                simp [bne, hwShEq]
                                              simp [hwBneT] at hext
                                        · simp [hPairOk] at hext
                  | pool kind kh kw sh sw pad excl =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hdtype
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have hOutLog : logicalToDims? outTy.shape.toList = some outDims :=
                          outDims?_to_logicalToDims hdims
                        have houtPos := logicalToDims_pos hOutLog
                        have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
                        by_cases hOutLen4 : (outTy.shape.toList.length != 4) = true
                        · simp only [hOutLen4, ↓reduceIte] at hext; cases hext
                        · simp only [hOutLen4, Bool.false_eq_true, ↓reduceIte] at hext
                          have hOutLenEq4 : outTy.shape.toList.length = 4 :=
                            Classical.byContradiction fun hne => hOutLen4 (bne_iff_ne.mpr hne)
                          have hParseOut4D : parseDims4D? outTy.shape = some outDims := by
                            unfold parseDims4D?
                            have h1 := hOutLog
                            cases hs : outTy.shape.toList with
                            | nil => rw [hs] at hOutLenEq4; simp at hOutLenEq4
                            | cons a s1 =>
                              cases s1 with
                              | nil => rw [hs] at hOutLenEq4; simp at hOutLenEq4
                              | cons b s2 =>
                                cases s2 with
                                | nil => rw [hs] at hOutLenEq4; simp at hOutLenEq4
                                | cons c s3 =>
                                  cases s3 with
                                  | nil => rw [hs] at hOutLenEq4; simp at hOutLenEq4
                                  | cons d s4 =>
                                    cases s4 with
                                    | cons _ _ => rw [hs] at hOutLenEq4; simp at hOutLenEq4
                                    | nil =>
                                      rw [hs] at h1
                                      cases a with
                                      | zero => simp [logicalToDims?] at h1
                                      | succ a' =>
                                        cases a' with
                                        | succ _ => simp [logicalToDims?] at h1
                                        | zero => exact h1
                          cases hInList : nd.inputs.toList with
                          | nil => simp [hInList] at hext
                          | cons inId inRest =>
                            cases inRest with
                            | cons _ _ => simp [hInList] at hext
                            | nil =>
                              simp only [hInList] at hext hlu
                              cases hinSh : lookupLogicalShape sEnv inId with
                              | none => simp [hinSh] at hext
                              | some inEntry =>
                                rcases inEntry with ⟨inLog, inDims⟩
                                simp only [hinSh] at hext
                                by_cases hInLen4 : (inLog.length != 4) = true
                                · simp only [hInLen4, ↓reduceIte] at hext; cases hext
                                · simp only [hInLen4, Bool.false_eq_true, ↓reduceIte] at hext
                                  have hInLenEq4 : inLog.length = 4 :=
                                    Classical.byContradiction fun hne => hInLen4 (bne_iff_ne.mpr hne)
                                  obtain ⟨txVal, htxEnv, htxSh, htxLog⟩ := htyped inId inLog inDims hinSh
                                  obtain ⟨rxLog, hRInSh, hRInFn⟩ := hAliasValid.2 inId inLog inDims hinSh
                                  obtain ⟨rxVal, hrxLog, hrxEnv, hRPix⟩ := hRInFn txVal htxLog htxEnv
                                  simp only [lookupAll, htxEnv] at hlu; cases hlu
                                  have hinPos := logicalToDims_pos htxLog
                                  have htxSh4D : txVal.shape = [1, inDims.c, inDims.h, inDims.w] := by
                                    have hL : txVal.shape.length = 4 := by rw [htxSh]; exact hInLenEq4
                                    have h1 := htxLog
                                    cases hs : txVal.shape with
                                    | nil => rw [hs] at hL; simp at hL
                                    | cons a s1 =>
                                      cases s1 with
                                      | nil => rw [hs] at hL; simp at hL
                                      | cons b s2 =>
                                        cases s2 with
                                        | nil => rw [hs] at hL; simp at hL
                                        | cons c s3 =>
                                          cases s3 with
                                          | nil => rw [hs] at hL; simp at hL
                                          | cons d s4 =>
                                            cases s4 with
                                            | cons _ _ => rw [hs] at hL; simp at hL
                                            | nil =>
                                              rw [hs] at h1
                                              cases a with
                                              | zero => simp [logicalToDims?] at h1
                                              | succ a' =>
                                                cases a' with
                                                | succ _ => simp [logicalToDims?] at h1
                                                | zero =>
                                                  have hEq := (logicalToDims_4d_inv h1).1
                                                  rw [hEq]
                                  have hpX : parseDims4DList? [1, inDims.c, inDims.h, inDims.w] = some inDims :=
                                    parseDims4DList_of_pos hinPos
                                  have hEqT : tensorValToTensorLogical inDims rxVal hrxLog =
                                      tensorValToTensor inDims txVal htxSh4D := by
                                    funext c0 r0 col0; exact hRPix c0 r0 col0
                                  cases hRes : Vane.Pool.resolvePoolBackend
                                    { target := .h16, op := kind, dims := inDims,
                                      kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl } with
                                  | error _ => rw [hRes] at hext; cases hext
                                  | ok triple =>
                                    rcases triple with ⟨backend, gh, gw⟩
                                    rw [hRes] at hext; dsimp only at hext
                                    split at hext
                                    · rename_i hOutOk
                                      change coreFp16EvalCompute (.pool kind kh kw sh sw pad excl) [txVal] [outTy] = some [tyVal] at hopEval
                                      simp only [coreFp16EvalCompute, evalCorePoolVal, hBneFp16,
                                        Bool.false_eq_true, ↓reduceIte, htxSh4D, hpX, hParseOut4D, ↓reduceDIte,
                                        hRes, hOutOk] at hopEval
                                      cases backend with
                                      | peReduceGlobal =>
                                        cases kind <;> dsimp only at hext hopEval
                                        all_goals
                                          split at hext
                                          · rename_i hRedOk
                                            simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                            rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                            simp only [hRedOk, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                            refine finishSingle outDims _ houtPos htyLog rfl ?_ ?_
                                            · refine ⟨rxVal, tyVal, hrxLog, htyLog, ?_, ?_, fun ch r col => ?_⟩
                                              · rw [hPresS _ rxLog inDims hRInSh]; exact hrxEnv
                                              · simp [Env.set]
                                              · subst hopEval
                                                rw [hEqT]
                                                exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col
                                            · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                              subst hv; simp [hRInSh]
                                          · cases hext
                                      | pePool =>
                                        cases kind <;> dsimp only at hext hopEval
                                        all_goals
                                          split at hext
                                          · rename_i hPeOk
                                            simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                            rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                            simp only [hPeOk, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                            refine finishSingle outDims _ houtPos htyLog rfl ?_ ?_
                                            · refine ⟨rxVal, tyVal, hrxLog, htyLog, ?_, ?_, fun ch r col => ?_⟩
                                              · rw [hPresS _ rxLog inDims hRInSh]; exact hrxEnv
                                              · simp [Env.set]
                                              · subst hopEval
                                                rw [hEqT]
                                                exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col
                                            · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                              subst hv; simp [hRInSh]
                                          · cases hext
                                      | nePool =>
                                        cases kind <;> dsimp only at hext hopEval
                                        all_goals
                                          split at hext
                                          · rename_i hNeOk
                                            simp only [Option.some.injEq, Prod.mk.injEq] at hext
                                            rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                                            simp only [hNeOk, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                            refine finishSingle outDims _ houtPos htyLog rfl ?_ ?_
                                            · refine ⟨rxVal, tyVal, hrxLog, htyLog, ?_, ?_, fun ch r col => ?_⟩
                                              · rw [hPresS _ rxLog inDims hRInSh]; exact hrxEnv
                                              · simp [Env.set]
                                              · subst hopEval
                                                rw [hEqT]
                                                exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col
                                            · intro v hv; simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                              subst hv; simp [hRInSh]
                                          · cases hext
                                    · cases hext
                  | slice beg en st =>
                    exact absurd ⟨beg, en, st, hOp⟩ hEarlySlice
                  | concat axis =>
                    exact absurd ⟨axis, hOp⟩ hEarlyConcat
                  | reduce op axes keepDims eps =>
                    exact absurd ⟨op, axes, keepDims, eps, hOp⟩ hEarlyReduce
                  | reshape targetShape =>
                    exact absurd (Or.inl ⟨targetShape, hOp⟩) hEarlyRtm
                  | transpose perm =>
                    exact absurd (Or.inr (Or.inl ⟨perm, hOp⟩)) hEarlyRtm
                  | matmul trA trB scaleBits =>
                    exact absurd (Or.inr (Or.inr ⟨trA, trB, scaleBits, hOp⟩)) hEarlyRtm
                  | dequantize fmt =>
                    exact absurd hOp (hNotDeq fmt)
            · cases hev

private theorem extractCoreConstBinary?_qEnv_eq
    {bop : ElemBinaryOp} {outId xId cId : ValueId} {outLog xLog : List Nat}
    {outDims xDims : TensorDims} {cSh : List Nat} {cWords : Array UInt16}
    {constOnLeft : Bool} {mat mat' : CoreMatState} {nextSynthId nextSynthId' : ValueId}
    {nds : List DagAneNode}
    (h : extractCoreConstBinary? bop outId outLog outDims xId xLog xDims cId cSh cWords
        constOnLeft mat nextSynthId = some (nds, mat', nextSynthId')) :
    mat'.qEnv = mat.qEnv := by
  unfold extractCoreConstBinary? at h
  have hRet : ∀ {n : List DagAneNode} {m : CoreMatState} {nid : ValueId},
      some (n, m, nid) = some (nds, mat', nextSynthId') → m.qEnv = mat.qEnv → mat'.qEnv = mat.qEnv := by
    intro _ _ _ hEq hm; cases hEq; exact hm
  by_cases h1 : (max xLog.length cSh.length != outLog.length) = true
  · rw [ite_eq_left_of_eq_true (h := eq_true h1)] at h; cases h
  · rw [ite_eq_right_of_eq_false (h := eq_false h1)] at h
    by_cases h2 : (!(xDims == { c := 1, h := 1, w := 1 } || xLog.length == outLog.length)) = true
    · rw [ite_eq_left_of_eq_true (h := eq_true h2)] at h; cases h
    · rw [ite_eq_right_of_eq_false (h := eq_false h2)] at h
      cases hax : alignToLogical? xLog outLog with
      | none => simp [hax] at h
      | some xAlDims =>
        cases hac : alignToLogical? cSh outLog with
        | none => simp [hax, hac] at h
        | some cDims =>
          simp only [hax, hac] at h
          by_cases h3 : (xAlDims != xDims) = true
          · rw [ite_eq_left_of_eq_true (h := eq_true h3)] at h; cases h
          · rw [ite_eq_right_of_eq_false (h := eq_false h3)] at h
            by_cases h4 : (cWords.size != cDims.c * (cDims.h * cDims.w) ||
                !bcastCompatible (if constOnLeft then cDims else xDims) (if constOnLeft then xDims else cDims) outDims) = true
            · rw [ite_eq_left_of_eq_true (h := eq_true h4)] at h; cases h
            · rw [ite_eq_right_of_eq_false (h := eq_false h4)] at h
              cases hu : (if (outDims == xDims && (bop == .add || bop == .sub || bop == .mul || bop == .div)) = true then
                  uniformFiniteF16? cWords else none) with
              | some scBits =>
                simp only [hu] at h
                cases bop <;> dsimp only at h
                · split at h
                  · exact hRet h rfl
                  · cases h
                · cases constOnLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> (split at h; exact hRet h rfl; cases h)
                · split at h
                  · exact hRet h rfl
                  · cases h
                · cases hInv : extractNeActOp? (.lut .inverse) with
                  | none => simp [hInv] at h
                  | some invAct =>
                    simp only [hInv] at h
                    cases constOnLeft <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h <;>
                      (split at h; exact hRet h rfl; cases h)
                · cases h
                · cases h
              | none =>
                simp only [hu] at h
                by_cases h5 : (!q15BiasRoundtripOk cWords) = true
                · rw [ite_eq_left_of_eq_true (h := eq_true h5)] at h; cases h
                · rw [ite_eq_right_of_eq_false (h := eq_false h5)] at h
                  cases hbin : coreBinaryToPeBinOp? bop with
                  | some peBin =>
                    simp only [hbin] at h
                    cases hlm : lookupMatConst mat.matCache cId cDims with
                    | some _ =>
                      simp only [hlm, List.nil_append] at h
                      cases constOnLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> exact hRet h rfl
                    | none =>
                      simp only [hlm] at h
                      cases hAnc : mat.anchor? with
                      | some _ =>
                        simp only [hAnc, List.nil_append] at h
                        cases constOnLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> exact hRet h rfl
                      | none =>
                        simp only [hAnc, List.singleton_append] at h
                        cases constOnLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> exact hRet h rfl
                  | none =>
                    simp only [hbin] at h
                    cases hInv : extractNeActOp? (.lut .inverse) with
                    | none => simp [hInv] at h
                    | some _ =>
                      simp only [hInv] at h
                      cases hlm : lookupMatConst mat.matCache cId cDims with
                      | some _ =>
                        simp only [hlm, List.nil_append] at h
                        cases constOnLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> exact hRet h rfl
                      | none =>
                        simp only [hlm] at h
                        cases hAnc : mat.anchor? with
                        | some _ =>
                          simp only [hAnc, List.nil_append] at h
                          cases constOnLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> exact hRet h rfl
                        | none =>
                          simp only [hAnc, List.singleton_append] at h
                          cases constOnLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at h <;> exact hRet h rfl

private theorem extractCoreDagNode_qEnv_eq
    {allowLogical : Bool} {sEnv sEnv' : CoreShapeEnv} {constEnv constEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState}
    {nextSynthId nextSynthId' : ValueId} {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    (hNotQConst : ∀ q, nd.op ≠ .const (.quant q))
    (hNotDeq : ∀ fmt, nd.op ≠ .dequantize fmt)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId nd =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    mat'.qEnv = mat.qEnv := by
  have hRet : ∀ {n : List DagAneNode} {e : CoreShapeEnv} {ce : CoreConstEnv} {ae : CoreAliasEnv} {nid : ValueId},
      some (n, e, ce, ae, mat, nid) = some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId') →
      mat'.qEnv = mat.qEnv := fun hEq => by cases hEq; rfl
  unfold extractCoreDagNode at hext
  cases hOut : nd.outputs.toList with
  | nil => simp [hOut] at hext
  | cons o0 orest =>
    cases orest with
    | cons _ _ => simp [hOut] at hext
    | nil =>
      rcases o0 with ⟨outId, outTy⟩
      simp only [hOut] at hext
      cases hFr : ((lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome || (lookupCoreQuant mat.qEnv outId).isSome) with
      | true => simp [hFr] at hext
      | false =>
        simp only [hFr, Bool.false_eq_true, ↓reduceIte] at hext
        cases hOp : nd.op with
        | const payload =>
          cases payload with
          | quant q => exact absurd hOp (hNotQConst q)
          | fp16 _ | f32 _ =>
            simp only [hOp] at hext
            split at hext
            · cases hext
            · split at hext
              · exact hRet hext
              · cases hext
        | dequantize fmt => exact absurd hOp (hNotDeq fmt)
        | elemBinary bop =>
          simp only [hOp] at hext
          cases hDt : (outTy.dtype != .fp16) with
          | true => simp [hDt] at hext
          | false =>
            simp only [hDt, Bool.false_eq_true, ↓reduceIte] at hext
            cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => simp [hOD] at hext
            | some outDims =>
              simp only [hOD] at hext
              cases hIn : nd.inputs.toList with
              | nil => simp [hIn] at hext
              | cons xId r1 =>
                cases r1 with
                | nil => simp [hIn] at hext
                | cons zId r2 =>
                  cases r2 with
                  | cons _ _ => simp [hIn] at hext
                  | nil =>
                    simp only [hIn] at hext
                    cases hx : lookupLogicalShape sEnv xId with
                    | some xP =>
                      cases hz : lookupLogicalShape sEnv zId with
                      | some zP =>
                        simp only [hx, hz] at hext
                        split at hext
                        · cases hext
                        · split at hext
                          · exact hRet hext
                          · split at hext
                            · cases hext
                            · exact hRet hext
                      | none =>
                        simp only [hx, hz] at hext
                        cases hc : lookupCoreConst constEnv zId with
                        | none => simp [hc] at hext
                        | some cP =>
                          simp only [hc] at hext
                          cases hcb : extractCoreConstBinary? bop outId outTy.shape.toList outDims
                              (resolveAlias aEnv xId) xP.1 xP.2 zId cP.1 cP.2 false mat nextSynthId with
                          | none => simp [hcb] at hext
                          | some tup =>
                            simp only [hcb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hext
                            rcases hext with ⟨_, _, _, _, rfl, _⟩
                            exact extractCoreConstBinary?_qEnv_eq hcb
                    | none =>
                      cases hz : lookupLogicalShape sEnv zId with
                      | none => simp [hx, hz] at hext
                      | some zP =>
                        simp only [hx, hz] at hext
                        cases hc : lookupCoreConst constEnv xId with
                        | none => simp [hc] at hext
                        | some cP =>
                          simp only [hc] at hext
                          cases hcb : extractCoreConstBinary? bop outId outTy.shape.toList outDims
                              (resolveAlias aEnv zId) zP.1 zP.2 xId cP.1 cP.2 true mat nextSynthId with
                          | none => simp [hcb] at hext
                          | some tup =>
                            simp only [hcb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hext
                            rcases hext with ⟨_, _, _, _, rfl, _⟩
                            exact extractCoreConstBinary?_qEnv_eq hcb
        | reduce op axes keepDims eps =>
          simp only [hOp] at hext
          cases hDt : (outTy.dtype != .fp16) with
          | true => simp [hDt] at hext
          | false =>
            simp only [hDt, Bool.false_eq_true, ↓reduceIte] at hext
            cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => simp [hOD] at hext
            | some outDims =>
              simp only [hOD] at hext
              cases keepDims with
              | false => simp at hext
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hext
                cases hIn : nd.inputs.toList with
                | nil => simp [hIn] at hext
                | cons inId rIn =>
                  cases rIn with
                  | cons _ _ => simp [hIn] at hext
                  | nil =>
                    simp only [hIn] at hext
                    cases hl : lookupLogicalShape sEnv inId with
                    | none => simp [hl] at hext
                    | some inP =>
                      simp only [hl] at hext
                      cases ha : parseCoreReduceAxesLogical? inP.1.length axes with
                      | none => simp [ha] at hext
                      | some axT =>
                        simp only [ha] at hext
                        rcases axT with ⟨rc, rh, rw⟩
                        cases h1 : (expectedReduceLogicalShape? inP.1 rc rh rw != some outTy.shape.toList) with
                        | true => simp [h1] at hext
                        | false =>
                          simp only [h1, Bool.false_eq_true, ↓reduceIte] at hext
                          cases h2 : (outDims.c != (if rc then 1 else inP.2.c) ||
                              outDims.h != (if rh then 1 else inP.2.h) ||
                              outDims.w != (if rw then 1 else inP.2.w)) with
                          | true => simp [h2] at hext
                          | false =>
                            simp only [h2, Bool.false_eq_true, ↓reduceIte] at hext
                            cases h3 : (rw || inP.2.w == 1) with
                            | true =>
                              simp only [h3, ↓reduceIte] at hext
                              split at hext
                              · exact hRet hext
                              · cases hext
                            | false =>
                              simp only [h3, Bool.false_eq_true, ↓reduceIte] at hext
                              cases h4 : (rc && !rh && !rw && inP.2.w > 1) with
                              | false => simp [h4] at hext
                              | true =>
                                simp only [h4, ↓reduceIte] at hext
                                cases h5 : op.isNeChannelSupported with
                                | true =>
                                  simp only [h5, ↓reduceIte] at hext
                                  cases op <;> (repeat (first | exact hRet hext | cases hext | split at hext))
                                | false =>
                                  simp only [h5, Bool.false_eq_true, ↓reduceIte] at hext
                                  by_cases h6 : inP.2.c ≤ 65535
                                  · simp only [h6, ↓reduceIte] at hext
                                    cases op <;> (repeat (first | exact hRet hext | cases hext | split at hext))
                                  · simp [h6] at hext
        | conv _ _ _ _ _ _ hasBias _ =>
          simp only [hOp] at hext
          cases hDt : (outTy.dtype != .fp16) with
          | true => simp [hDt] at hext
          | false =>
            simp only [hDt, Bool.false_eq_true, ↓reduceIte] at hext
            cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => simp [hOD] at hext
            | some outDims =>
              simp only [hOD] at hext
              cases hIn : nd.inputs.toList with
              | nil => simp [hIn] at hext
              | cons xId r1 =>
                cases r1 with
                | nil => simp [hIn] at hext
                | cons wId r2 =>
                  cases r2 with
                  | nil =>
                    simp only [hIn] at hext
                    cases hasBias with
                    | true => simp at hext
                    | false =>
                      simp only [Bool.not_false, ↓reduceIte] at hext
                      cases hx : lookupLogicalShape sEnv xId with
                      | none => simp [hx] at hext
                      | some _ =>
                        cases hw : lookupCoreConst constEnv wId with
                        | some _ =>
                          simp only [hx, hw] at hext
                          repeat (first | exact hRet hext | cases hext | split at hext)
                        | none =>
                          simp only [hx, hw] at hext
                          cases hq : lookupCoreQuant mat.qEnv wId with
                          | none => simp [hq] at hext
                          | some qE =>
                            simp only [hq] at hext
                            repeat (first | exact hRet hext | cases hext | split at hext)
                  | cons bId r3 =>
                    cases r3 with
                    | cons _ _ => simp [hIn] at hext
                    | nil =>
                      simp only [hIn] at hext
                      cases hasBias with
                      | false => simp at hext
                      | true =>
                        simp only [↓reduceIte] at hext
                        cases hx : lookupLogicalShape sEnv xId with
                        | none => simp [hx] at hext
                        | some _ =>
                          cases hw : lookupCoreConst constEnv wId with
                          | some _ =>
                            simp only [hx, hw] at hext
                            repeat (first | exact hRet hext | cases hext | split at hext)
                          | none =>
                            simp only [hx, hw] at hext
                            cases hq : lookupCoreQuant mat.qEnv wId with
                            | none => simp [hq] at hext
                            | some qE =>
                              simp only [hq] at hext
                              repeat (first | exact hRet hext | cases hext | split at hext)
        | elemUnary _ | lut _ | pool _ _ _ _ _ _ _
        | slice _ _ _ | concat _ | reshape _ | transpose _ | matmul _ _ _ =>
          simp only [hOp] at hext
          cases hDt : (outTy.dtype != .fp16) with
          | true => simp [hDt] at hext
          | false =>
            simp only [hDt, Bool.false_eq_true, ↓reduceIte] at hext
            cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => simp [hOD] at hext
            | some outDims =>
              simp only [hOD] at hext
              repeat (first | exact hRet hext | cases hext | split at hext)

private theorem lookupLogicalShapeList_mem {sEnv : CoreShapeEnv} :
    ∀ {vs : List ValueId} {pairs : List (List Nat × TensorDims)},
      lookupLogicalShapeList sEnv vs = some pairs →
      ∀ v ∈ vs, (lookupLogicalShape sEnv v).isSome = true
  | [], _, _, _, hv => by cases hv
  | u :: rest, _, h, v, hv => by
    unfold lookupLogicalShapeList at h
    cases hu : lookupLogicalShape sEnv u with
    | none => simp [hu] at h
    | some p =>
      cases hr : lookupLogicalShapeList sEnv rest with
      | none => simp [hu, hr] at h
      | some ps =>
        rcases List.mem_cons.mp hv with rfl | hv'
        · simp [hu]
        · exact lookupLogicalShapeList_mem hr v hv'

private theorem extractCoreDagNode_inputs_fp16
    {allowLogical : Bool} {sEnv sEnv' : CoreShapeEnv} {constEnv constEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState}
    {nextSynthId nextSynthId' : ValueId} {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    (hNotQConst : ∀ q, nd.op ≠ .const (.quant q))
    (hNotDeq : ∀ fmt, nd.op ≠ .dequantize fmt)
    (hNotQConv : ∀ kh kw sh sw pads groups hasBias act,
      nd.op = .conv kh kw sh sw pads groups hasBias act →
      ∀ xId wId r, nd.inputs.toList = xId :: wId :: r →
        (lookupCoreConst constEnv wId).isSome = true)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId nd =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    ∀ v ∈ nd.inputs.toList, (lookupLogicalShape sEnv v).isSome = true ∨ (lookupCoreConst constEnv v).isSome = true := by
  unfold extractCoreDagNode at hext
  cases hOut : nd.outputs.toList with
  | nil => simp [hOut] at hext
  | cons o0 orest =>
    cases orest with
    | cons _ _ => simp [hOut] at hext
    | nil =>
      rcases o0 with ⟨outId, outTy⟩
      simp only [hOut] at hext
      cases hFr : ((lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome || (lookupCoreQuant mat.qEnv outId).isSome) with
      | true => simp [hFr] at hext
      | false =>
        simp only [hFr, Bool.false_eq_true, ↓reduceIte] at hext
        cases hOp : nd.op with
        | const payload =>
          cases payload with
          | quant q => exact absurd hOp (hNotQConst q)
          | fp16 _ | f32 _ =>
            simp only [hOp] at hext
            split at hext
            · cases hext
            · rename_i hci
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hci
              have hsz0 : nd.inputs.size = 0 := by simpa [Array.isEmpty] using hci.1
              intro v hv
              have : nd.inputs.toList.length = 0 := by rw [Array.length_toList, hsz0]
              cases hL : nd.inputs.toList with
              | nil => rw [hL] at hv; cases hv
              | cons _ _ => rw [hL] at this; simp at this
        | dequantize fmt => exact absurd hOp (hNotDeq fmt)
        | concat axis =>
          simp only [hOp] at hext
          split at hext
          · cases hext
          · split at hext
            · cases hext
            · split at hext
              · cases hext
              · cases hll : lookupLogicalShapeList sEnv nd.inputs.toList with
                | none => simp [hll] at hext
                | some pairs => intro v hv; exact Or.inl (lookupLogicalShapeList_mem hll v hv)
        | conv kh kw sh sw pads groups hasBias act =>
          simp only [hOp] at hext
          split at hext
          · cases hext
          · split at hext
            · cases hext
            · cases hIn : nd.inputs.toList with
              | nil => simp [hIn] at hext
              | cons xId r1 =>
                cases r1 with
                | nil => simp [hIn] at hext
                | cons wId r2 =>
                  cases r2 with
                  | nil =>
                    simp only [hIn] at hext
                    cases hasBias with
                    | true => simp at hext
                    | false =>
                      simp only [Bool.not_false, ↓reduceIte] at hext
                      cases hx : lookupLogicalShape sEnv xId with
                      | none => simp [hx] at hext
                      | some _ =>
                        have hw := hNotQConv kh kw sh sw pads groups false act hOp xId wId [] hIn
                        intro v hv
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                        rcases hv with rfl | rfl
                        · exact Or.inl (by simp [hx])
                        · exact Or.inr hw
                  | cons bId r3 =>
                    cases r3 with
                    | cons _ _ => simp [hIn] at hext
                    | nil =>
                      simp only [hIn] at hext
                      cases hasBias with
                      | false => simp at hext
                      | true =>
                        simp only [↓reduceIte] at hext
                        cases hx : lookupLogicalShape sEnv xId with
                        | none => simp [hx] at hext
                        | some _ =>
                          have hw := hNotQConv kh kw sh sw pads groups true act hOp xId wId [bId] hIn
                          cases hwLu : lookupCoreConst constEnv wId with
                          | none => simp [hwLu] at hw
                          | some _ =>
                            simp only [hx, hwLu] at hext
                            have hb : (lookupCoreConst constEnv bId).isSome = true := by
                              cases hbLu : lookupCoreConst constEnv bId with
                              | some _ => rfl
                              | none =>
                                exfalso
                                simp only [hbLu] at hext
                                cases ha : extractConvAct? act with
                                | none => simp [ha] at hext
                                | some _ =>
                                  simp only [ha] at hext
                                  split at hext
                                  · cases hext
                                  · split at hext
                                    · cases hext
                                    · rename_i pt pl isDw _
                                      cases isDw <;> simp at hext
                            intro v hv
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                            rcases hv with rfl | rfl | rfl
                            · exact Or.inl (by simp [hx])
                            · exact Or.inr hw
                            · exact Or.inr hb
        | elemBinary bop =>
          simp only [hOp] at hext
          split at hext
          · cases hext
          · split at hext
            · cases hext
            · cases hIn : nd.inputs.toList with
              | nil => simp [hIn] at hext
              | cons xId r1 =>
                cases r1 with
                | nil => simp [hIn] at hext
                | cons zId r2 =>
                  cases r2 with
                  | cons _ _ => simp [hIn] at hext
                  | nil =>
                    simp only [hIn] at hext
                    cases hx : lookupLogicalShape sEnv xId with
                    | some _ =>
                      cases hz : lookupLogicalShape sEnv zId with
                      | some _ =>
                        intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                        rcases hv with rfl | rfl <;> exact Or.inl (by simp [hx, hz])
                      | none =>
                        simp only [hx, hz] at hext
                        cases hcz : lookupCoreConst constEnv zId with
                        | none => simp [hcz] at hext
                        | some _ =>
                          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                          rcases hv with rfl | rfl
                          · exact Or.inl (by simp [hx])
                          · exact Or.inr (by simp [hcz])
                    | none =>
                      cases hz : lookupLogicalShape sEnv zId with
                      | none => simp [hx, hz] at hext
                      | some _ =>
                        simp only [hx, hz] at hext
                        cases hcx : lookupCoreConst constEnv xId with
                        | none => simp [hcx] at hext
                        | some _ =>
                          intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                          rcases hv with rfl | rfl
                          · exact Or.inr (by simp [hcx])
                          · exact Or.inl (by simp [hz])
        | matmul _ _ _ =>
          simp only [hOp] at hext
          split at hext
          · cases hext
          · split at hext
            · cases hext
            · cases hIn : nd.inputs.toList with
              | nil => simp [hIn] at hext
              | cons aId r1 =>
                cases r1 with
                | nil => simp [hIn] at hext
                | cons bId r2 =>
                  cases r2 with
                  | cons _ _ => simp [hIn] at hext
                  | nil =>
                    simp only [hIn] at hext
                    cases ha : lookupLogicalShape sEnv aId with
                    | none => simp [ha] at hext
                    | some _ =>
                      cases hb : lookupLogicalShape sEnv bId with
                      | none => simp [ha, hb] at hext
                      | some _ =>
                        intro v hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
                        rcases hv with rfl | rfl <;> exact Or.inl (by simp [ha, hb])
        | elemUnary _ | lut _ | pool _ _ _ _ _ _ _ | reduce _ _ _ _ | slice _ _ _ | reshape _ | transpose _ =>
          simp only [hOp] at hext
          cases hDt : (outTy.dtype != .fp16) with
          | true => simp [hDt] at hext
          | false =>
            simp only [hDt, Bool.false_eq_true, ↓reduceIte] at hext
            cases hOD : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => simp [hOD] at hext
            | some outDims =>
              simp only [hOD] at hext
              have hSingle : ∃ inId, nd.inputs.toList = [inId] ∧ (lookupLogicalShape sEnv inId).isSome = true := by
                cases hIn : nd.inputs.toList with
                | nil =>
                  exfalso; simp only [hIn] at hext
                  repeat (first | cases hext | split at hext)
                | cons inId r1 =>
                  cases r1 with
                  | cons _ _ =>
                    exfalso; simp only [hIn] at hext
                    repeat (first | cases hext | split at hext)
                  | nil =>
                    cases hl : lookupLogicalShape sEnv inId with
                    | some _ => exact ⟨inId, rfl, by simp [hl]⟩
                    | none =>
                      exfalso; simp only [hIn, hl] at hext
                      repeat (first | cases hext | split at hext)
              rcases hSingle with ⟨inId, hIn, hLu⟩
              intro v hv; rw [hIn] at hv; simp only [List.mem_singleton] at hv; subst hv
              exact Or.inl hLu

private theorem foldQuantBiasesExact_of_scales_eq
    {s1 s2 biasWords : Array UInt16} {scalePexp : Nat} {forcedShift? : Option Nat}
    (hPos : 0 < biasWords.size)
    (hSz1 : s1.size = 1 ∨ s1.size = biasWords.size)
    (hSz2 : s2.size = 1 ∨ s2.size = biasWords.size)
    (hEq : ∀ i < biasWords.size,
      (if s1.size == 1 then s1.getD 0 0x3c00 else s1.getD i 0x3c00) =
      (if s2.size == 1 then s2.getD 0 0x3c00 else s2.getD i 0x3c00)) :
    Vane.Quant.foldQuantBiasesExact s1 scalePexp biasWords forcedShift? =
      Vane.Quant.foldQuantBiasesExact s2 scalePexp biasWords forcedShift? := by
  have hSzOk1 : (s1.size != 1 && s1.size != biasWords.size) = false := by
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]; exact hSz1
  have hSzOk2 : (s2.size != 1 && s2.size != biasWords.size) = false := by
    simp only [Bool.and_eq_false_iff, bne_eq_false_iff_eq]; exact hSz2
  have hAllEq : ∀ (pred : UInt16 → Bool), s1.all pred = s2.all pred := by
    intro pred
    apply Bool.eq_iff_iff.mpr
    simp only [Array.all_eq_true]
    constructor
    · intro h i hi
      have hiLt : i < biasWords.size := by rcases hSz2 with h1 | hE <;> omega
      have hElem2 : s2[i] = (if s2.size == 1 then s2.getD 0 0x3c00 else s2.getD i 0x3c00) := by
        rcases hSz2 with h1 | hE
        · have hi0 : i = 0 := by omega
          subst hi0; simp [Array.getD, h1]
        · by_cases h1 : s2.size = 1
          · have hi0 : i = 0 := by omega
            subst hi0; simp [Array.getD, h1]
          · have hn1 : (s2.size == 1) = false := beq_false_of_ne h1
            simp [hn1, Array.getD, hi]
      rw [hElem2, ← hEq i hiLt]
      rcases hSz1 with h1 | hE
      · simp [h1, Array.getD]; exact h 0 (by omega)
      · by_cases h1 : s1.size = 1
        · simp [h1, Array.getD]; exact h 0 (by omega)
        · have hn1 : (s1.size == 1) = false := beq_false_of_ne h1
          simp [hn1, Array.getD, show i < s1.size by omega]; exact h i (by omega)
    · intro h i hi
      have hiLt : i < biasWords.size := by rcases hSz1 with h1 | hE <;> omega
      have hElem1 : s1[i] = (if s1.size == 1 then s1.getD 0 0x3c00 else s1.getD i 0x3c00) := by
        rcases hSz1 with h1 | hE
        · have hi0 : i = 0 := by omega
          subst hi0; simp [Array.getD, h1]
        · by_cases h1 : s1.size = 1
          · have hi0 : i = 0 := by omega
            subst hi0; simp [Array.getD, h1]
          · have hn1 : (s1.size == 1) = false := beq_false_of_ne h1
            simp [hn1, Array.getD, hi]
      rw [hElem1, hEq i hiLt]
      rcases hSz2 with h1 | hE
      · simp [h1, Array.getD]; exact h 0 (by omega)
      · by_cases h1 : s2.size = 1
        · simp [h1, Array.getD]; exact h 0 (by omega)
        · have hn1 : (s2.size == 1) = false := beq_false_of_ne h1
          simp [hn1, Array.getD, show i < s2.size by omega]; exact h i (by omega)
  have hOfFnEq : ∀ sh : Nat,
      (Array.ofFn (n := biasWords.size) fun o =>
        let s := if s1.size == 1 then s1.getD 0 0x3c00 else s1.getD o.val 0x3c00
        Vane.Quant.divExactToF16Rne biasWords[o] s scalePexp sh) =
      (Array.ofFn (n := biasWords.size) fun o =>
        let s := if s2.size == 1 then s2.getD 0 0x3c00 else s2.getD o.val 0x3c00
        Vane.Quant.divExactToF16Rne biasWords[o] s scalePexp sh) := by
    intro sh
    apply Array.ext
    · simp
    · intro i hi1 hi2
      simp only [Array.size_ofFn] at hi1
      simp only [Array.getElem_ofFn, hEq i hi1]
  have hBelowEq : ∀ sh : Nat,
      Vane.Quant.biasShiftAllBelow32768 s1 scalePexp sh biasWords =
      Vane.Quant.biasShiftAllBelow32768 s2 scalePexp sh biasWords := by
    intro sh
    unfold Vane.Quant.biasShiftAllBelow32768
    have hArr :
        (Array.ofFn (n := biasWords.size) fun o =>
          let s := if s1.size == 1 then s1.getD 0 0x3c00 else s1.getD o.val 0x3c00
          Vane.Quant.biasRatioBelow32768 biasWords[o] s scalePexp sh) =
        (Array.ofFn (n := biasWords.size) fun o =>
          let s := if s2.size == 1 then s2.getD 0 0x3c00 else s2.getD o.val 0x3c00
          Vane.Quant.biasRatioBelow32768 biasWords[o] s scalePexp sh) := by
      apply Array.ext
      · simp
      · intro i hi1 _
        simp only [Array.size_ofFn] at hi1
        simp only [Array.getElem_ofFn, hEq i hi1]
    rw [hArr]
  have hAuxEq : ∀ n cur : Nat, maxQuantBiasShift - cur ≤ n →
      Vane.Quant.computeBiasShiftExactAux s1 scalePexp biasWords cur =
      Vane.Quant.computeBiasShiftExactAux s2 scalePexp biasWords cur := by
    intro n
    induction n with
    | zero =>
      intro cur hle
      have hge : cur ≥ maxQuantBiasShift := by omega
      unfold Vane.Quant.computeBiasShiftExactAux
      simp [hge]
    | succ k ih =>
      intro cur hle
      by_cases hge : cur ≥ maxQuantBiasShift
      · unfold Vane.Quant.computeBiasShiftExactAux; simp [hge]
      · conv => lhs; unfold Vane.Quant.computeBiasShiftExactAux
        conv => rhs; unfold Vane.Quant.computeBiasShiftExactAux
        rw [← hBelowEq cur]
        by_cases hAll : Vane.Quant.biasShiftAllBelow32768 s1 scalePexp cur biasWords = true
        · simp [hge, hAll]
        · simp only [hge, hAll, ↓reduceIte]
          exact ih (cur + 1) (by omega)
  have hCompEq :
      Vane.Quant.computeBiasShiftExact s1 scalePexp biasWords =
      Vane.Quant.computeBiasShiftExact s2 scalePexp biasWords := by
    have hbEmpty : biasWords.isEmpty = false := by
      cases hb : biasWords.isEmpty with
      | false => rfl
      | true => rw [Array.isEmpty_iff] at hb; subst hb; simp at hPos
    have hs1Empty : s1.isEmpty = false := by
      cases hs : s1.isEmpty with
      | false => rfl
      | true =>
        rw [Array.isEmpty_iff] at hs; subst hs
        rcases hSz1 with h1 | hE
        · simp at h1
        · rw [← hE] at hPos; simp at hPos
    have hs2Empty : s2.isEmpty = false := by
      cases hs : s2.isEmpty with
      | false => rfl
      | true =>
        rw [Array.isEmpty_iff] at hs; subst hs
        rcases hSz2 with h1 | hE
        · simp at h1
        · rw [← hE] at hPos; simp at hPos
    unfold Vane.Quant.computeBiasShiftExact
    simp only [hbEmpty, hs1Empty, hs2Empty, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact hAuxEq maxQuantBiasShift 0 (by omega)
  unfold Vane.Quant.foldQuantBiasesExact
  simp only [hSzOk1, hSzOk2, Bool.false_eq_true, ↓reduceIte, hAllEq, hCompEq]
  split
  · rfl
  · split
    · rfl
    · cases forcedShift? with
      | some fs =>
        by_cases hgt : fs > maxQuantBiasShift
        · simp [hgt]
        · simp only [hgt, ↓reduceIte, hOfFnEq]
      | none =>
        dsimp only
        simp only [hOfFnEq]

private theorem evalCoreConvQuantOutTensor_eq_evalNeConvQuantTensor
    {kh kw pt pl : Nat} {act : ConvActDesc} {inD outD : TensorDims}
    {tx : Tensor UInt16 inD} {w : TensorVal CoreQuantScalar}
    {qWeights : QuantConvWeights} {bWords? : Option (Array UInt16)}
    (hPos : 0 < outD.c ∧ 0 < inD.c ∧ 0 < kh ∧ 0 < kw)
    (hQW : qWeights.Valid outD.c inD.c (kh * kw))
    (hWSh : w.shape = [outD.c, inD.c, kh, kw])
    (hWData : ∀ (i : Fin (shapeProd w.shape)),
      w.data i =
        match (generalizing := false) qWeights with
        | .pal wWidth pal codes =>
          let code := codes.getD i.val 0
          .deqPal wWidth code (pal.getD code.toNat 0x0000)
        | .int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? =>
          let stride := inD.c * kh * kw
          let oc := if stride == 0 then 0 else i.val / stride
          let sc := if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00
          let zp? := zeroPoints?.map fun zps => zps.getD oc 0
          .deqInt wKind (codes.getD i.val 0) zp? sc scalePexp forcedBiasShift?)
    (hBiasOk : neConvQuantBiasOk qWeights outD.c bWords? = true)
    (hActSup : act.quantSupported qWeights.isPalette = true) :
    evalCoreConvQuantOutTensor? kh kw pt pl act inD outD tx w bWords? =
      evalNeConvQuantTensor inD outD kh kw pt pl qWeights bWords? act tx := by
  have hNW : shapeProd w.shape = outD.c * inD.c * (kh * kw) := by
    rw [hWSh]; simp only [shapeProd, Nat.mul_one, Nat.mul_assoc]
  have hTapsPos : 0 < kh * kw := Nat.mul_pos hPos.2.2.1 hPos.2.2.2
  have hInnerPos : 0 < inD.c * (kh * kw) := Nat.mul_pos hPos.2.1 hTapsPos
  have hNWPos : 0 < shapeProd w.shape := by rw [hNW]; exact Nat.mul_pos (Nat.mul_pos hPos.1 hPos.2.1) hTapsPos
  have hIfNotTrue : ∀ {b : Bool} {α : Type} {x y : α}, b = true → (if !b then x else y) = y :=
    fun hb => by simp [hb]
  unfold evalCoreConvQuantOutTensor?
  dsimp only
  rw [hIfNotTrue (by
    cases hb : bWords? with
    | none => rfl
    | some bs =>
      rw [hb] at hBiasOk
      unfold neConvQuantBiasOk at hBiasOk
      simp only [Bool.and_eq_true] at hBiasOk
      exact hBiasOk.1.2)]
  simp only [hNWPos, ↓reduceDIte]
  cases qWeights with
  | pal wWidth pal codes =>
    unfold evalNeConvQuantTensor
    dsimp only
    rcases hQW with ⟨hWW, hPalSz, hPalFin, hCodesSz, hCodesLt⟩
    have h0 : w.data ⟨0, hNWPos⟩ = .deqPal wWidth (codes.getD 0 0) (pal.getD (codes.getD 0 0).toNat 0x0000) :=
      hWData ⟨0, hNWPos⟩
    rw [h0]
    dsimp only
    have hFmtV : (Vane.Quant.QuantFormat.pal wWidth).isValid = true := by
      rcases hWW with rfl | rfl | rfl | rfl | rfl <;> rfl
    simp only [QuantConvWeights.isPalette] at hActSup
    split
    · rename_i hBad
      simp only [hActSup, Bool.not_true, Bool.or_false, Bool.not_eq_true',
        hFmtV, Bool.true_and, List.all_eq_false] at hBad
      rcases hBad with ⟨i, hi, hBadI⟩
      rw [List.mem_range] at hi
      simp only [hi, ↓reduceDIte, hWData ⟨i, hi⟩, beq_self_eq_true, Bool.true_and] at hBadI
      have hiC : i < codes.size := by omega
      rw [Array.all_eq_true] at hCodesLt hPalFin
      have hLt : (codes[i]'hiC).toNat < pal.size := of_decide_eq_true (hCodesLt i hiC)
      have hGetC : codes.getD i 0 = codes[i]'hiC := by simp [Array.getD, hiC]
      rw [hGetC] at hBadI
      have hGetP : pal.getD (codes[i]'hiC).toNat 0x0000 = pal[(codes[i]'hiC).toNat]'hLt := by
        simp [Array.getD, hLt]
      rw [hGetP] at hBadI
      exact False.elim (hBadI (hPalFin _ hLt))
    simp only [Option.some.injEq]
    funext ch r col
    have hPix :
        evalNeConvPixel inD.h inD.w inD.c kh kw 1 1 pt pl false
          (fun ch y x => if hc : ch < inD.c ∧ y < inD.h ∧ x < inD.w then tx ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
          (fun oc ci tp =>
            if hi : (oc * inD.c + ci) * (kh * kw) + tp < shapeProd w.shape then
              match w.data ⟨(oc * inD.c + ci) * (kh * kw) + tp, hi⟩ with | .deqPal _ _ v => v | _ => 0x0000
            else 0x0000)
          (fun oc => match (generalizing := false) bWords? with | none => 0x0000 | some bs => bs.getD oc 0x0000)
          ch.val r.val col.val =
        evalNeConvPixel inD.h inD.w inD.c kh kw 1 1 pt pl false
          (fun ch y x => if hc : ch < inD.c ∧ y < inD.h ∧ x < inD.w then tx ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
          (fun oc ci tp => pal.getD (codes.getD ((oc * inD.c + ci) * (kh * kw) + tp) 0).toNat 0x0000)
          (fun oc => match (generalizing := false) bWords? with | none => 0x0000 | some bs => bs.getD oc 0x0000)
          ch.val r.val col.val := by
      apply evalNeConvPixel_congr
      · rfl
      · intro ci hci tp htp _
        have hlt : (ch.val * inD.c + ci) * (kh * kw) + tp < shapeProd w.shape := by
          rw [hNW]
          have h1 : ch.val * inD.c + ci < outD.c * inD.c := by
            have h2 : (ch.val + 1) * inD.c ≤ outD.c * inD.c := Nat.mul_le_mul_right _ ch.isLt
            rw [Nat.add_mul, Nat.one_mul] at h2; omega
          have h3 : (ch.val * inD.c + ci + 1) * (kh * kw) ≤ outD.c * inD.c * (kh * kw) :=
            Nat.mul_le_mul_right _ h1
          rw [Nat.add_mul, Nat.one_mul] at h3; omega
        simp only [hlt, ↓reduceDIte, hWData ⟨_, hlt⟩]
      · intro _ _; exact Iff.rfl
      · intro _ _; exact Iff.rfl
      · intro _ _ _ _ _ _; rfl
    exact congrArg act.eval hPix
  | int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? =>
    rcases hQW with ⟨hWK, hCodesSz, hScSz, hScFin, hPexpLe, hZpSz, hFbsLe⟩
    have hStrideEq : inD.c * kh * kw = inD.c * (kh * kw) := Nat.mul_assoc _ _ _
    have hStrideNe0 : (inD.c * kh * kw == 0) = false := beq_false_of_ne (by rw [hStrideEq]; omega)
    have hDivEq : ∀ oc j, j < inD.c * (kh * kw) → (oc * (inD.c * (kh * kw)) + j) / (inD.c * kh * kw) = oc := by
      intro oc j hj
      rw [hStrideEq, Nat.mul_comm oc (inD.c * (kh * kw)), Nat.add_comm,
        Nat.add_mul_div_left _ _ hInnerPos, Nat.div_eq_of_lt hj, Nat.zero_add]
    have hBaseDiv : ∀ oc, (oc * (inD.c * (kh * kw))) / (inD.c * kh * kw) = oc := fun oc => by
      simpa using hDivEq oc 0 hInnerPos
    have h0 := hWData ⟨0, hNWPos⟩
    simp only [hStrideNe0, Bool.false_eq_true, ↓reduceIte, Nat.zero_div] at h0
    rw [h0]
    dsimp only
    have hHasZPEq : (Option.map (fun zps => zps.getD 0 0) zeroPoints?).isSome = zeroPoints?.isSome := by
      cases zeroPoints? <;> rfl
    have hScAtFin : ∀ oc < outD.c,
        let s := if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00
        (f16IsFinite s && s != 0 && (s &&& 0x8000) == 0) = true := by
      intro oc hoc
      rw [Array.all_eq_true] at hScFin
      rcases hScSz with h1 | hEq
      · simp only [h1, beq_self_eq_true, ↓reduceIte, Array.getD, show 0 < 1 by omega, ↓reduceDIte]
        exact hScFin 0 (by omega)
      · by_cases h1 : storedScales.size = 1
        · simp only [h1, beq_self_eq_true, ↓reduceIte, Array.getD, show 0 < 1 by omega, ↓reduceDIte]
          exact hScFin 0 (by omega)
        · have hn1 : (storedScales.size == 1) = false := beq_false_of_ne h1
          have hocS : oc < storedScales.size := by omega
          simp only [hn1, Bool.false_eq_true, ↓reduceIte, Array.getD, hocS, ↓reduceDIte]
          exact hScFin oc hocS
    simp only [QuantConvWeights.isPalette] at hActSup
    have hIteFalse : ∀ {c : Prop} [Decidable c] {α : Type} {x y z : α},
        ¬ c → y = z → (if c then x else y) = z :=
      fun hnc hyz => by simp [hnc, hyz]
    refine hIteFalse (fun hBad => ?_) ?_
    · simp only [hActSup, Bool.not_true, Bool.or_false, Bool.not_eq_true',
        hWK, hPexpLe, decide_true, Bool.true_and, Bool.and_eq_false_iff, List.all_eq_false] at hBad
      rcases hBad with hFbsBad | ⟨oc, hoc, hOcBad⟩
      · cases hF : forcedBiasShift? with
        | none => rw [hF] at hFbsBad; cases hFbsBad
        | some fbs => rw [hF] at hFbsBad; simp [hFbsLe fbs hF] at hFbsBad
      · rw [List.mem_range] at hoc
        have hBaseLt : oc * (inD.c * (kh * kw)) < shapeProd w.shape := by
          rw [hNW, Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hoc hInnerPos
        simp only [hBaseLt, ↓reduceDIte, hWData ⟨_, hBaseLt⟩, hStrideNe0, Bool.false_eq_true, ↓reduceIte, hBaseDiv] at hOcBad
        have hZpSome : (Option.map (fun zps => zps.getD oc 0) zeroPoints?).isSome =
            (Option.map (fun zps => zps.getD 0 0) zeroPoints?).isSome := by cases zeroPoints? <;> rfl
        have hFinOc := hScAtFin oc hoc
        dsimp only at hFinOc
        simp only [Bool.and_eq_true] at hFinOc
        simp only [beq_self_eq_true, hZpSome, hFinOc.1.1, hFinOc.1.2, hFinOc.2, Bool.true_and] at hOcBad
        apply hOcBad
        rw [List.all_eq_true]
        intro j hj
        rw [List.mem_range] at hj
        have hAddLt : oc * (inD.c * (kh * kw)) + j < shapeProd w.shape := by
          rw [hNW, Nat.mul_assoc]
          have h1 : (oc + 1) * (inD.c * (kh * kw)) ≤ outD.c * (inD.c * (kh * kw)) :=
            Nat.mul_le_mul_right _ hoc
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        simp only [hAddLt, ↓reduceDIte, hWData ⟨_, hAddLt⟩, hStrideNe0, Bool.false_eq_true, ↓reduceIte,
          hDivEq oc j hj, beq_self_eq_true, Bool.and_self]
    have hCodesRec :
        (Array.ofFn (n := outD.c * inD.c * (kh * kw)) fun i =>
          if hi : i.val < shapeProd w.shape then
            match w.data ⟨i.val, hi⟩ with | .deqInt _ c _ _ _ _ => c | _ => 0
          else 0) = codes := by
      apply Array.ext
      · simp [hCodesSz]
      · intro i hi1 hi2
        simp only [Array.size_ofFn] at hi1
        have hiW : i < shapeProd w.shape := by omega
        simp only [Array.getElem_ofFn, hiW, ↓reduceDIte, hWData ⟨i, hiW⟩, Array.getD, hi2]
        rfl
    have hZpRec :
        (if (Option.map (fun zps => zps.getD 0 0) zeroPoints?).isSome = true then
          some (Array.ofFn (n := outD.c) fun oc =>
            let baseIdx := oc.val * (inD.c * (kh * kw))
            if hi : baseIdx < shapeProd w.shape then
              match w.data ⟨baseIdx, hi⟩ with | .deqInt _ _ (some z) _ _ _ => z | _ => 0
            else 0)
        else none) = zeroPoints? := by
      cases hzp : zeroPoints? with
      | none => rfl
      | some zps =>
        simp only [Option.map_some, Option.isSome_some, ↓reduceIte, Option.some.injEq]
        have hZLen : zps.size = outD.c := hZpSz zps hzp
        apply Array.ext
        · simp [hZLen]
        · intro oc hoc1 hoc2
          simp only [Array.size_ofFn] at hoc1
          have hBaseLt : oc * (inD.c * (kh * kw)) < shapeProd w.shape := by
            rw [hNW, Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hoc1 hInnerPos
          simp only [Array.getElem_ofFn, hBaseLt, ↓reduceDIte, hWData ⟨_, hBaseLt⟩,
            hStrideNe0, Bool.false_eq_true, ↓reduceIte, hBaseDiv, hzp, Option.map_some, Array.getD, hoc2]
          rfl
    let scalesRec : Array UInt16 := Array.ofFn (n := outD.c) fun oc =>
      let baseIdx := oc.val * (inD.c * (kh * kw))
      if hi : baseIdx < shapeProd w.shape then
        match w.data ⟨baseIdx, hi⟩ with | .deqInt _ _ _ sc _ _ => sc | _ => 0x3c00
      else 0x3c00
    have hScRecEq : ∀ oc < outD.c,
        (if scalesRec.size == 1 then scalesRec.getD 0 0x3c00 else scalesRec.getD oc 0x3c00) =
        (if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00) := by
      intro oc hoc
      have hBaseLt : oc * (inD.c * (kh * kw)) < shapeProd w.shape := by
        rw [hNW, Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hoc hInnerPos
      have hAt : scalesRec.getD oc 0x3c00 =
          (if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00) := by
        have hSzR : oc < scalesRec.size := by simp [scalesRec, hoc]
        simp only [Array.getD, hSzR, ↓reduceDIte]
        change scalesRec[oc]'hSzR = _
        dsimp only [scalesRec]
        simp only [Array.getElem_ofFn, hBaseLt, ↓reduceDIte, hWData ⟨_, hBaseLt⟩,
          hStrideNe0, Bool.false_eq_true, ↓reduceIte, hBaseDiv]
      by_cases h1 : outD.c = 1
      · have hoc0 : oc = 0 := by omega
        subst hoc0
        have hSz1 : scalesRec.size = 1 := by simp [scalesRec, h1]
        rw [hSz1]; simp only [beq_self_eq_true, ↓reduceIte]; exact hAt
      · have hNot1 : (scalesRec.size == 1) = false := beq_false_of_ne (by simp [scalesRec, h1])
        rw [hNot1]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hAt
    have hEqInt : ∀ (c1 : Array UInt8) (s1 : Array UInt16) (z1 : Option (Array UInt8)),
        c1 = codes → z1 = zeroPoints? → s1.size = outD.c →
        (∀ oc < outD.c,
          (if s1.size == 1 then s1.getD 0 0x3c00 else s1.getD oc 0x3c00) =
          (if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00)) →
        evalNeConvQuantTensor inD outD kh kw pt pl (.int wKind c1 s1 scalePexp z1 forcedBiasShift?) bWords? act tx =
        evalNeConvQuantTensor inD outD kh kw pt pl (.int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift?) bWords? act tx := by
      intro c1 s1 z1 hc1 hz1 hs1Sz hs1Eq
      subst hc1 hz1
      unfold evalNeConvQuantTensor
      dsimp only
      cases hbi : bWords? with
      | none =>
        simp only [Option.some.injEq]
        funext ch r col
        apply congrArg act.eval
        apply evalNeConvQuantIntPixel_congr
        · intro hc; cases hc
        · exact hs1Eq ch.val ch.isLt
        · intro _ _ _ _; exact Iff.rfl
        · intro _ _ _ _ _ _ _ _; rfl
      | some bWords =>
        have hbLen : bWords.size = outD.c := by
          rw [hbi] at hBiasOk; unfold neConvQuantBiasOk at hBiasOk
          simp only [Bool.and_eq_true, beq_iff_eq] at hBiasOk; exact hBiasOk.1.1
        have hFoldEq := foldQuantBiasesExact_of_scales_eq (s1 := s1) (s2 := storedScales)
          (biasWords := bWords) (scalePexp := scalePexp) (forcedShift? := forcedBiasShift?)
          (by omega) (Or.inr (by omega))
          (by rcases hScSz with h1 | hE; exact Or.inl h1; exact Or.inr (by omega))
          (fun i hi => hs1Eq i (by omega))
        dsimp only
        rw [hFoldEq]
        cases Vane.Quant.foldQuantBiasesExact storedScales scalePexp bWords forcedBiasShift? with
        | error _ => rfl
        | ok bf =>
          rcases bf with ⟨bShift, folded⟩
          simp only [Option.some.injEq]
          funext ch r col
          apply congrArg act.eval
          apply evalNeConvQuantIntPixel_congr
          · intro _; rfl
          · exact hs1Eq ch.val ch.isLt
          · intro _ _ _ _; exact Iff.rfl
          · intro _ _ _ _ _ _ _ _; rfl
    exact hEqInt _ _ _ hCodesRec hZpRec (by simp) hScRecEq

private theorem coreAliasEnvValid_of_agree {sEnv : CoreShapeEnv} {aEnv : CoreAliasEnv}
    {cEnv1 cEnv2 : Env UInt16}
    (hVal : CoreAliasEnvValid sEnv aEnv cEnv1)
    (hPres : ∀ v lsh d, lookupLogicalShape sEnv v = some (lsh, d) → cEnv2 v = cEnv1 v) :
    CoreAliasEnvValid sEnv aEnv cEnv2 :=
  ⟨hVal.1, fun v lsh d hlu => by
    obtain ⟨rLog, hrLu, hrFn⟩ := hVal.2 v lsh d hlu
    exact ⟨rLog, hrLu, fun t hsh ht => by
      rw [hPres v lsh d hlu] at ht
      obtain ⟨rt, hrtSh, hrtEnv, hPix⟩ := hrFn t hsh ht
      exact ⟨rt, hrtSh, by rw [hPres _ rLog d hrLu]; exact hrtEnv, hPix⟩⟩⟩

private theorem extractQuantConvWeights?_valid {q : Vane.Quant.QuantWeightSpec}
    {cout cin taps : Nat} {qw : QuantConvWeights}
    (h : extractQuantConvWeights? q cout cin taps = some qw) :
    qw.Valid cout cin taps := by
  unfold extractQuantConvWeights? at h
  split at h
  · cases h
  · rename_i hV
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hV
    have hFmtV : q.format.isValid = true := hV.1
    have hSz : q.codes.size = cout * cin * taps :=
      Classical.byContradiction fun hne => hV.2 (bne_iff_ne.mpr hne)
    split at h
    · rename_i hPal
      dsimp only at h
      split at h
      · rename_i hCond
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        rcases hCond with ⟨⟨⟨⟨_, _⟩, hPalSz⟩, hPalFin⟩, hCodesLt⟩
        have hWW : q.format.wWidth = 1 ∨ q.format.wWidth = 2 ∨ q.format.wWidth = 4 ∨
            q.format.wWidth = 6 ∨ q.format.wWidth = 8 := by
          cases hf : q.format with
          | int8 | uint8 | int4 | uint4 => simp [hf, Vane.Quant.QuantFormat.isPalette] at hPal
          | pal b =>
            simp only [hf, Vane.Quant.QuantFormat.isValid, Bool.or_eq_true, beq_iff_eq] at hFmtV
            simp only [Vane.Quant.QuantFormat.wWidth]
            rcases hFmtV with (((h1 | h2) | h4) | h6) | h8
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h4))
            · exact Or.inr (Or.inr (Or.inr (Or.inl h6)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h8)))
        refine ⟨hWW, hPalSz, hPalFin, ?_, ?_⟩
        · exact hSz
        · rw [Array.all_eq_true] at hCodesLt ⊢
          intro i hi; rw [hPalSz]; exact hCodesLt i hi
      · cases h
    · split at h
      · rename_i hInt
        split at h
        · rename_i hCond
          simp only [Option.some.injEq] at h; subst h
          unfold quantIntValidCond at hCond
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
          rcases hCond with ⟨⟨⟨⟨⟨⟨_, hPexp⟩, hScSz⟩, hScFin⟩, hFbs⟩, hZp⟩, _⟩
          have hWK : isIntegerWeightKind q.format.wKind = true := by
            cases hf : q.format with
            | int8 | uint8 | int4 | uint4 => rfl
            | pal _ => simp [hf, Vane.Quant.QuantFormat.isInteger] at hInt
          have hNormSz : (match q.format with
              | .int4 | .uint4 => q.codes.data.map (· &&& 0x0f)
              | _ => q.codes.data).size = cout * cin * taps := by
            have hD : q.codes.data.size = cout * cin * taps := hSz
            cases q.format <;> simp only [Array.size_map] <;> exact hD
          refine ⟨hWK, hNormSz, hScSz, hScFin, hPexp, ?_, ?_⟩
          · intro zps hz; rw [hz] at hZp; simp only [Bool.and_eq_true, beq_iff_eq] at hZp; exact hZp.1
          · intro fbs hf; rw [hf] at hFbs; exact of_decide_eq_true hFbs
        · cases h
      · cases h

private theorem extractCoreDagNode_quant_step
    {allowLogical : Bool}
    {synthBase nextSynthId nextSynthId' : ValueId}
    {sEnv sEnv' : CoreShapeEnv} {constEnv constEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState}
    {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    {qEnv qEnv' : Env CoreQuantScalar} {cEnvExt : Env UInt16}
    (hBaseLe : synthBase ≤ nextSynthId)
    (hNdLt : maxGraphNodeValueId nd < synthBase)
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    (hall : ∀ p ∈ sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w)
    (htyped : CoreEnvTyped sEnv (unliftFp16Env qEnv))
    (hctyped : CoreConstEnvTyped constEnv (unliftFp16Env qEnv))
    (hqtyped : CoreQuantEnvTyped mat.qEnv qEnv)
    (hAliasValid : CoreAliasEnvValid sEnv aEnv (unliftFp16Env qEnv))
    (hMatValid : CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat)
    (hExtAgree : ∀ v < synthBase, cEnvExt v = unliftFp16Env qEnv v)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId nd =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId'))
    (hev : evalNode coreFp16QuantSem qEnv nd = some qEnv') :
    ∃ cEnvExt' : Env UInt16,
      nextSynthId ≤ nextSynthId' ∧
      (∀ p ∈ sEnv', p.1 < synthBase) ∧
      (∀ p ∈ sEnv', 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
      CoreEnvTyped sEnv' (unliftFp16Env qEnv') ∧
      CoreConstEnvTyped constEnv' (unliftFp16Env qEnv') ∧
      CoreQuantEnvTyped mat'.qEnv qEnv' ∧
      CoreAliasEnvValid sEnv' aEnv' (unliftFp16Env qEnv') ∧
      CoreMatStateValid synthBase nextSynthId' sEnv' constEnv' cEnvExt' mat' ∧
      (∀ v < synthBase, cEnvExt' v = unliftFp16Env qEnv' v) ∧
      (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → unliftFp16Env qEnv' v = unliftFp16Env qEnv v) ∧
      (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v) ∧
      (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → lookupLogicalShape sEnv' v = some (logSh, d)) ∧
      (∀ cn ∈ cNodes1,
        CoreNodeSatisfied cEnvExt' cn ∧
        cn.outId < nextSynthId' ∧
        (cn.outId < synthBase → (lookupLogicalShape sEnv' cn.outId).isSome = true) ∧
        (∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupLogicalShape sEnv' v).isSome = true))) := by
  have hOutSingle : ∃ outId outTy, nd.outputs.toList = [(outId, outTy)] ∧
      lookupLogicalShape sEnv outId = none ∧
      lookupCoreConst constEnv outId = none ∧
      lookupCoreQuant mat.qEnv outId = none ∧
      outId < synthBase := by
    have hE := hext
    unfold extractCoreDagNode at hE
    cases hOut : nd.outputs.toList with
    | nil => simp [hOut] at hE
    | cons o0 orest =>
      cases orest with
      | cons _ _ => simp [hOut] at hE
      | nil =>
        rcases o0 with ⟨outId, outTy⟩
        simp only [hOut] at hE
        by_cases hf : ((lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome ||
            (lookupCoreQuant mat.qEnv outId).isSome) = true
        · rw [ite_eq_left_of_eq_true (h := eq_true hf)] at hE; cases hE
        · simp only [Bool.or_eq_true, not_or] at hf
          refine ⟨outId, outTy, rfl, ?_, ?_, ?_,
            Nat.lt_of_le_of_lt (maxGraphNodeValueId_ge_out (by rw [hOut]; exact List.mem_cons_self ..)) hNdLt⟩
          · cases hl : lookupLogicalShape sEnv outId with | none => rfl | some _ => simp [hl] at hf
          · cases hl : lookupCoreConst constEnv outId with | none => rfl | some _ => simp [hl] at hf
          · cases hl : lookupCoreQuant mat.qEnv outId with | none => rfl | some _ => simp [hl] at hf
  rcases hOutSingle with ⟨outId, outTy, hOutList, hfreshS, hfreshC, hfreshQ, hOutLt⟩
  by_cases hQConst : ∃ q, nd.op = .const (.quant q)
  · rcases hQConst with ⟨q, hOp⟩
    unfold extractCoreDagNode at hext
    simp only [hOutList, hfreshS, hfreshC, hfreshQ, Option.isSome_none, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hOp] at hext
    split at hext
    · cases hext
    · rename_i hCond
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hCond
      rcases hCond with ⟨⟨hInEmpty, hPosDims⟩, hDtNotNe⟩
      have hInNil : nd.inputs.toList = [] := by
        cases hl : nd.inputs.toList with
        | nil => rfl
        | cons a t =>
          have : nd.inputs.size = (a :: t).length := by rw [← Array.length_toList, hl]
          have hsz0 : nd.inputs.size = 0 := by simpa [Array.isEmpty] using hInEmpty
          simp [hsz0] at this
      cases hSh : outTy.shape.toList with
      | nil => simp [hSh] at hext
      | cons cout r1 =>
        cases r1 with
        | nil => simp [hSh] at hext
        | cons cin r2 =>
          cases r2 with
          | nil => simp [hSh] at hext
          | cons kh r3 =>
            cases r3 with
            | nil => simp [hSh] at hext
            | cons kw r4 =>
              cases r4 with
              | cons _ _ => simp [hSh] at hext
              | nil =>
                simp only [hSh] at hext
                cases hQW : extractQuantConvWeights? q cout cin (kh * kw) with
                | none => simp [hQW] at hext
                | some qWeights =>
                  simp only [hQW, Option.some.injEq, Prod.mk.injEq] at hext
                  rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                  unfold evalNode at hev
                  simp only [hInNil, lookupAll, hOutList, List.map_cons, List.map_nil, hOp] at hev
                  unfold coreFp16QuantSem mkCoreSemantics at hev
                  dsimp only at hev
                  have hDtF : (outTy.dtype != DType.ofQuantFormat q.format) = false := by
                    cases hb : (outTy.dtype != DType.ofQuantFormat q.format) with | false => rfl | true => exact absurd hb hDtNotNe
                  let qVal := quantWeightsToTensorVal cout cin kh kw qWeights
                  have hQValSh : (quantWeightsToTensorVal cout cin kh kw qWeights).shape = [cout, cin, kh, kw] := rfl
                  simp only [coreFp16QuantEvalCompute, hPosDims, Bool.not_true, hDtF, Bool.or_self,
                    Bool.false_eq_true, ↓reduceIte, hSh, hQW, shapesMatch, hQValSh,
                    beq_self_eq_true, Bool.and_self, bindOutputs, Option.some.injEq] at hev
                  have hQEnv'Eq : qEnv' = Env.set qEnv outId qVal := hev.symm
                  rw [hQEnv'Eq]
                  have hPos4 : 0 < cout ∧ 0 < cin ∧ 0 < kh ∧ 0 < kw := by
                    unfold TensorType.hasPositiveDims at hPosDims
                    rw [Array.all_eq_true] at hPosDims
                    have hLen4 : outTy.shape.size = 4 := by rw [← Array.length_toList, hSh]; rfl
                    have hGet : ∀ i (hi : i < 4), outTy.shape[i]'(by omega) = [cout, cin, kh, kw][i] := fun i hi => by
                      rw [← Array.getElem_toList]; simp [hSh]
                    refine ⟨?_, ?_, ?_, ?_⟩
                    · have := of_decide_eq_true (hPosDims 0 (by omega)); rw [hGet 0 (by omega)] at this; exact this
                    · have := of_decide_eq_true (hPosDims 1 (by omega)); rw [hGet 1 (by omega)] at this; exact this
                    · have := of_decide_eq_true (hPosDims 2 (by omega)); rw [hGet 2 (by omega)] at this; exact this
                    · have := of_decide_eq_true (hPosDims 3 (by omega)); rw [hGet 3 (by omega)] at this; exact this
                  have hQEnvEq : ∀ v, v ≠ outId → Env.set qEnv outId qVal v = qEnv v := fun v hne => by
                    unfold Env.set; simp [beq_false_of_ne hne]
                  have hUnlEq : ∀ v, v ≠ outId → unliftFp16Env (Env.set qEnv outId qVal) v = unliftFp16Env qEnv v :=
                    fun v hne => by unfold unliftFp16Env; rw [hQEnvEq v hne]
                  have hPresS : ∀ v lsh d, lookupLogicalShape sEnv v = some (lsh, d) →
                      unliftFp16Env (Env.set qEnv outId qVal) v = unliftFp16Env qEnv v := fun v lsh d hlv =>
                    hUnlEq v (fun hEq => by subst hEq; rw [hfreshS] at hlv; cases hlv)
                  have hPresC : ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
                      unliftFp16Env (Env.set qEnv outId qVal) v = unliftFp16Env qEnv v := fun v sh ws hlv =>
                    hUnlEq v (fun hEq => by subst hEq; rw [hfreshC] at hlv; cases hlv)
                  let cEnvExt' : Env UInt16 := fun v =>
                    if v == outId then unliftFp16Env (Env.set qEnv outId qVal) outId
                    else cEnvExt v
                  have hAgree' : ∀ v < synthBase, cEnvExt' v = unliftFp16Env (Env.set qEnv outId qVal) v := by
                    intro v hv; dsimp only [cEnvExt']
                    by_cases hveq : v = outId
                    · subst hveq; simp
                    · simp only [beq_false_of_ne hveq, Bool.false_eq_true, ↓reduceIte]
                      rw [hExtAgree v hv, hUnlEq v hveq]
                  have hPresSynth : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := by
                    intro v hlo _; dsimp only [cEnvExt']
                    simp [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo))]
                  have hQTyped' : CoreQuantEnvTyped ((outId, false, [cout, cin, kh, kw], qWeights) :: mat.qEnv)
                      (Env.set qEnv outId qVal) := by
                    intro v isDeq qSh qW' hlu
                    unfold lookupCoreQuant at hlu
                    by_cases heq : outId == v
                    · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlu
                      rcases hlu with ⟨rfl, rfl, rfl⟩
                      have hvEq : v = outId := (beq_iff_eq.mp heq).symm; subst hvEq
                      refine ⟨cout, cin, kh, kw, rfl, hPos4.1, hPos4.2.1, hPos4.2.2.1, hPos4.2.2.2,
                        extractQuantConvWeights?_valid hQW, ?_⟩
                      simp [Env.set, qVal]
                    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlu
                      have hne : v ≠ outId := fun hEq => by subst hEq; simp at heq
                      obtain ⟨co, ci, kh', kw', h1, h2, h3, h4, h5, h6, h7⟩ := hqtyped v isDeq qSh qW' hlu
                      refine ⟨co, ci, kh', kw', h1, h2, h3, h4, h5, h6, ?_⟩
                      cases isDeq with
                      | false => dsimp only at h7 ⊢; rw [hQEnvEq v hne]; exact h7
                      | true =>
                        rcases h7 with ⟨t, ht, hShT, hDataT⟩
                        exact ⟨t, by rw [hQEnvEq v hne]; exact ht, hShT, hDataT⟩
                  refine ⟨cEnvExt', Nat.le_refl _, hShapeLt, hall,
                    (fun v lsh d hlv => by rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv),
                    (fun v sh ws hlv => by rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv),
                    hQTyped', coreAliasEnvValid_of_agree hAliasValid hPresS,
                    coreMatStateValid_mono (Nat.le_refl _) (fun _ _ _ h => h) (fun _ _ _ h => h) hPresSynth hMatValid,
                    hAgree', hPresS, hPresSynth, fun _ _ _ h => h, fun _ hm => by cases hm⟩
  by_cases hDeq : ∃ fmt, nd.op = .dequantize fmt
  · rcases hDeq with ⟨fmt, hOp⟩
    unfold extractCoreDagNode at hext
    simp only [hOutList, hfreshS, hfreshC, hfreshQ, Option.isSome_none, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hOp] at hext
    split at hext
    · cases hext
    · rename_i hDtNotNe
      cases hIn : nd.inputs.toList with
      | nil => simp [hIn] at hext
      | cons qId rIn =>
        cases rIn with
        | cons _ _ => simp [hIn] at hext
        | nil =>
          simp only [hIn] at hext
          cases hQLu : lookupCoreQuant mat.qEnv qId with
          | none => simp [hQLu] at hext
          | some qEntry =>
            rcases qEntry with ⟨isDeqQ, qShape, qWeights⟩
            cases isDeqQ with
            | true => simp [hQLu] at hext
            | false =>
              simp only [hQLu] at hext
              split at hext
              · rename_i hCond
                simp only [Option.some.injEq, Prod.mk.injEq] at hext
                rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                simp only [Bool.and_eq_true, beq_iff_eq] at hCond
                rcases hCond with ⟨⟨hShEq, hFmtV⟩, hMatchFmt⟩
                obtain ⟨cout, cin, kh, kw, hQSh, hco, hci, hkh, hkw, hQWV, hQInEnv⟩ :=
                  hqtyped qId false qShape qWeights hQLu
                dsimp only at hQInEnv
                unfold evalNode at hev
                simp only [hIn, lookupAll, hOutList, List.map_cons, List.map_nil, hOp] at hev
                rw [hQInEnv] at hev
                unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hev
                dsimp only at hev
                have hDtF : (outTy.dtype != .fp16) = false := by
                  cases hb : (outTy.dtype != .fp16) with | false => rfl | true => exact absurd hb hDtNotNe
                have hShBneF : (outTy.shape.toList != [cout, cin, kh, kw]) = false := by
                  simp [bne, ← hShEq, hQSh]
                have hIsQ : isQuantTensorOfFormat fmt (quantWeightsToTensorVal cout cin kh kw qWeights) = true := by
                  unfold isQuantTensorOfFormat
                  rw [hFmtV, Bool.true_and, List.all_eq_true]
                  intro i hi; rw [List.mem_range] at hi
                  simp only [hi, ↓reduceDIte]
                  dsimp only [quantWeightsToTensorVal]
                  cases qWeights with
                  | pal wWidth pal codes =>
                    dsimp only [QuantConvWeights.matchesFormat] at hMatchFmt
                    have hFmtEq : fmt = .pal wWidth := by
                      cases fmt with
                      | int8 | uint8 | int4 | uint4 => cases hMatchFmt
                      | pal b =>
                        have hB : b = wWidth := beq_iff_eq.mp (by simpa [BEq.beq, Vane.Quant.instBEqQuantFormat.beq] using hMatchFmt)
                        subst hB; rfl
                    simp [hFmtEq, BEq.beq, Vane.Quant.instBEqQuantFormat.beq]
                  | int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? =>
                    unfold QuantConvWeights.matchesFormat at hMatchFmt
                    simp only [Bool.and_eq_true, beq_iff_eq] at hMatchFmt
                    simp [hMatchFmt.1, hMatchFmt.2]
                let deqVal : TensorVal CoreQuantScalar := {
                  shape := [cout, cin, kh, kw]
                  data := fun idx =>
                    match (quantWeightsToTensorVal cout cin kh kw qWeights).data idx with
                    | .quantPal wWidth c v => .deqPal wWidth c v
                    | .quantInt wKind c zp? sc pexp fbs? => .deqInt wKind c zp? sc pexp fbs?
                    | other => other
                }
                unfold evalCoreDeqVal at hev
                rw [hIsQ] at hev
                have hQShEq : (quantWeightsToTensorVal cout cin kh kw qWeights).shape = [cout, cin, kh, kw] := rfl
                simp only [hDtF, hQShEq, bne_self_eq_false, Bool.not_true, Bool.or_self,
                  Bool.false_eq_true, ↓reduceIte, shapesMatch, ← hShEq, hQSh, beq_self_eq_true,
                  Bool.and_self, bindOutputs, Option.some.injEq] at hev
                have hQEnv'Eq : qEnv' = Env.set qEnv outId deqVal := hev.symm
                rw [hQEnv'Eq]
                have hQEnvEq : ∀ v, v ≠ outId → Env.set qEnv outId deqVal v = qEnv v := fun v hne => by
                  unfold Env.set; simp [beq_false_of_ne hne]
                have hUnlEq : ∀ v, v ≠ outId → unliftFp16Env (Env.set qEnv outId deqVal) v = unliftFp16Env qEnv v :=
                  fun v hne => by unfold unliftFp16Env; rw [hQEnvEq v hne]
                have hPresS : ∀ v lsh d, lookupLogicalShape sEnv v = some (lsh, d) →
                    unliftFp16Env (Env.set qEnv outId deqVal) v = unliftFp16Env qEnv v := fun v lsh d hlv =>
                  hUnlEq v (fun hEq => by subst hEq; rw [hfreshS] at hlv; cases hlv)
                have hPresC : ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
                    unliftFp16Env (Env.set qEnv outId deqVal) v = unliftFp16Env qEnv v := fun v sh ws hlv =>
                  hUnlEq v (fun hEq => by subst hEq; rw [hfreshC] at hlv; cases hlv)
                let cEnvExt' : Env UInt16 := fun v =>
                  if v == outId then unliftFp16Env (Env.set qEnv outId deqVal) outId else cEnvExt v
                have hAgree' : ∀ v < synthBase, cEnvExt' v = unliftFp16Env (Env.set qEnv outId deqVal) v := by
                  intro v hv; dsimp only [cEnvExt']
                  by_cases hveq : v = outId
                  · subst hveq; simp
                  · simp only [beq_false_of_ne hveq, Bool.false_eq_true, ↓reduceIte]
                    rw [hExtAgree v hv, hUnlEq v hveq]
                have hPresSynth : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := by
                  intro v hlo _; dsimp only [cEnvExt']
                  simp [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo))]
                have hQTyped' : CoreQuantEnvTyped ((outId, true, qShape, qWeights) :: mat.qEnv)
                    (Env.set qEnv outId deqVal) := by
                  intro v isDeq qSh qW' hlu
                  unfold lookupCoreQuant at hlu
                  by_cases heq : outId == v
                  · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlu
                    rcases hlu with ⟨rfl, rfl, rfl⟩
                    have hvEq : v = outId := (beq_iff_eq.mp heq).symm; subst hvEq
                    refine ⟨cout, cin, kh, kw, hQSh, hco, hci, hkh, hkw, hQWV, deqVal, by simp [Env.set], rfl, fun i => ?_⟩
                    dsimp only [deqVal, quantWeightsToTensorVal]
                    cases qWeights with
                    | pal _ _ _ => rfl
                    | int _ _ _ _ _ _ =>
                      have hStr : cin * (kh * kw) = cin * kh * kw := (Nat.mul_assoc _ _ _).symm
                      simp only [hStr]
                  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlu
                    have hne : v ≠ outId := fun hEq => by subst hEq; simp at heq
                    obtain ⟨co, ci, kh', kw', h1, h2, h3, h4, h5, h6, h7⟩ := hqtyped v isDeq qSh qW' hlu
                    refine ⟨co, ci, kh', kw', h1, h2, h3, h4, h5, h6, ?_⟩
                    cases isDeq with
                    | false => dsimp only at h7 ⊢; rw [hQEnvEq v hne]; exact h7
                    | true =>
                      rcases h7 with ⟨t, ht, hShT, hDataT⟩
                      exact ⟨t, by rw [hQEnvEq v hne]; exact ht, hShT, hDataT⟩
                refine ⟨cEnvExt', Nat.le_refl _, hShapeLt, hall,
                  (fun v lsh d hlv => by rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv),
                  (fun v sh ws hlv => by rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv),
                  hQTyped', coreAliasEnvValid_of_agree hAliasValid hPresS,
                  coreMatStateValid_mono (Nat.le_refl _) (fun _ _ _ h => h) (fun _ _ _ h => h) hPresSynth hMatValid,
                  hAgree', hPresS, hPresSynth, fun _ _ _ h => h, fun _ hm => by cases hm⟩
              · cases hext
  by_cases hQConv : ∃ kh kw sh sw pads groups hasBias act xId wId r,
      nd.op = .conv kh kw sh sw pads groups hasBias act ∧
      nd.inputs.toList = xId :: wId :: r ∧
      lookupCoreConst constEnv wId = none
  · rcases hQConv with ⟨kh, kw, sh, sw, pads, groups, hasBias, act, xId, wId, rIn, hOp, hInList, hwConstNone⟩
    unfold extractCoreDagNode at hext
    simp only [hOutList, hfreshS, hfreshC, hfreshQ, Option.isSome_none, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hOp] at hext
    split at hext
    · cases hext
    · rename_i hDtNotNe
      have hDtF : (outTy.dtype != .fp16) = false := by
        cases hb : (outTy.dtype != .fp16) with | false => rfl | true => exact absurd hb hDtNotNe
      cases hdims : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
      | none => simp [hdims] at hext
      | some outDims =>
        simp only [hdims] at hext
        have hOutLog : logicalToDims? outTy.shape.toList = some outDims := outDims?_to_logicalToDims hdims
        have houtPos := logicalToDims_pos hOutLog
        rw [hInList] at hext
        have hParseRes : ∃ bId? : Option ValueId,
            (match bId? with
             | none => rIn = [] ∧ hasBias = false
             | some bId => rIn = [bId] ∧ hasBias = true) ∧
            (match lookupLogicalShape sEnv xId with
             | none => none
             | some (inLog, inDims) =>
               match lookupCoreConst constEnv wId with
               | some _ => none
               | none =>
                 match lookupCoreQuant mat.qEnv wId, extractConvAct? act with
                 | some (true, wShape, qWeights), some actDesc =>
                   if groups != 1 || sh != 1 || sw != 1 ||
                      !((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) ||
                      !actDesc.quantSupported qWeights.isPalette ||
                      !convShapePairOk inLog outTy.shape.toList kh kw 1 1 pads 1 ||
                      wShape != [outDims.c, inDims.c, kh, kw] then none
                   else match checkCoreConvGeom? inDims outDims kh kw 1 1 pads 1 with
                     | some (pt, pl, false) =>
                       let rX := resolveAlias aEnv xId
                       match bId? with
                       | none =>
                         some ([.neConvQuant rX outId inDims outDims kh kw pt pl qWeights none actDesc],
                           (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
                       | some bId =>
                         match lookupCoreConst constEnv bId with
                         | some (bShape, bWords) =>
                           if bShape == [outDims.c] && neConvQuantBiasOk qWeights outDims.c (some bWords) then
                             some ([.neConvQuant rX outId inDims outDims kh kw pt pl qWeights (some bWords) actDesc],
                               (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
                           else none
                         | none => none
                     | _ => none
                 | _, _ => none) =
              some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId') := by
          cases rIn with
          | nil =>
            cases hasBias with
            | true => simp at hext
            | false =>
              simp only [Bool.not_false, ↓reduceIte] at hext
              exact ⟨none, ⟨rfl, rfl⟩, by rw [hwConstNone] at hext ⊢; exact hext⟩
          | cons bId rr =>
            cases rr with
            | cons _ _ => simp at hext
            | nil =>
              cases hasBias with
              | false => simp at hext
              | true =>
                simp only [↓reduceIte] at hext
                exact ⟨some bId, ⟨rfl, rfl⟩, by rw [hwConstNone] at hext ⊢; exact hext⟩
        rcases hParseRes with ⟨bId?, hInSplit, hextQ⟩
        cases hxSh : lookupLogicalShape sEnv xId with
        | none => simp [hxSh] at hextQ
        | some inEntry =>
          rcases inEntry with ⟨inLog, inDims⟩
          simp only [hxSh, hwConstNone] at hextQ
          cases hQLu : lookupCoreQuant mat.qEnv wId with
          | none => simp [hQLu] at hextQ
          | some qEntry =>
            rcases qEntry with ⟨isDeqW, wShape, qWeights⟩
            cases isDeqW with
            | false => simp [hQLu] at hextQ
            | true =>
              cases hActExt : extractConvAct? act with
              | none => simp [hQLu, hActExt] at hextQ
              | some actDesc =>
                simp only [hQLu, hActExt] at hextQ
                split at hextQ
                · cases hextQ
                · rename_i hCond
                  simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hCond
                  rcases hCond with ⟨⟨⟨⟨⟨⟨hGrp, hSh1⟩, hSw1⟩, hKwKh⟩, hActSup⟩, hPairOk⟩, hWShOk⟩
                  have hGrp1 : groups = 1 := Classical.byContradiction fun hne => by rw [bne_iff_ne.mpr hne] at hGrp; cases hGrp
                  have hShEq1 : sh = 1 := Classical.byContradiction fun hne => by rw [bne_iff_ne.mpr hne] at hSh1; cases hSh1
                  have hSwEq1 : sw = 1 := Classical.byContradiction fun hne => by rw [bne_iff_ne.mpr hne] at hSw1; cases hSw1
                  have hActSupT : actDesc.quantSupported qWeights.isPalette = true := by
                    cases hb : actDesc.quantSupported qWeights.isPalette with
                    | true => rfl
                    | false => rw [hb] at hActSup; cases hActSup
                  have hWShEq : wShape = [outDims.c, inDims.c, kh, kw] :=
                    Classical.byContradiction fun hne => by rw [bne_iff_ne.mpr hne] at hWShOk; cases hWShOk
                  cases hGeom : checkCoreConvGeom? inDims outDims kh kw 1 1 pads 1 with
                  | none => simp [hGeom] at hextQ
                  | some geom =>
                    rcases geom with ⟨pt, pl, isDw⟩
                    cases isDw with
                    | true => simp [hGeom] at hextQ
                    | false =>
                      simp only [hGeom] at hextQ
                      obtain ⟨coutW, cinW, khW, kwW, hQShW, hcoW, hciW, hkhW, hkwW, hQWV, twVal, htwEnv, htwSh, htwData⟩ :=
                        hqtyped wId true wShape qWeights hQLu
                      have hDimEq4 : [coutW, cinW, khW, kwW] = [outDims.c, inDims.c, kh, kw] := hQShW.symm.trans hWShEq
                      injection hDimEq4 with hCeq hTail1
                      injection hTail1 with hCieq hTail2
                      injection hTail2 with hKheq hTail3
                      injection hTail3 with hKweq _
                      subst coutW cinW khW kwW
                      obtain ⟨txVal, htxEnv, htxSh, htxLog⟩ := htyped xId inLog inDims hxSh
                      obtain ⟨rxLog, hRXSh, hRXFn⟩ := hAliasValid.2 xId inLog inDims hxSh
                      obtain ⟨rxVal, hrxLog, hrxEnv, hRXPix⟩ := hRXFn txVal htxLog htxEnv
                      have htxQ : qEnv xId = some (liftFp16Tensor txVal) := by
                        unfold unliftFp16Env at htxEnv
                        cases hqx : qEnv xId with
                        | none => simp [hqx] at htxEnv
                        | some qx =>
                          simp only [hqx, Option.bind_some] at htxEnv
                          exact congrArg some (liftFp16Tensor_of_unlift htxEnv)
                      have htwUnlNone : unliftFp16Tensor? twVal = none := by
                        have hNWPos : 0 < shapeProd twVal.shape := by
                          rw [htwSh]; simp only [shapeProd, Nat.mul_one]
                          exact Nat.mul_pos hcoW (Nat.mul_pos hciW (Nat.mul_pos hkhW hkwW))
                        unfold unliftFp16Tensor?
                        have hNotAll : isAllFp16Tensor twVal = false := by
                          unfold isAllFp16Tensor
                          rw [List.all_eq_false]
                          refine ⟨0, List.mem_range.mpr hNWPos, ?_⟩
                          simp only [hNWPos, ↓reduceDIte, htwData ⟨0, hNWPos⟩]
                          cases qWeights <;> simp
                        simp [hNotAll]
                      have hBiasAndOut : ∃ (bWords? : Option (Array UInt16)),
                          neConvQuantBiasOk qWeights outDims.c bWords? = true ∧
                          cNodes1 = [.neConvQuant (resolveAlias aEnv xId) outId inDims outDims kh kw pt pl qWeights bWords? actDesc] ∧
                          sEnv' = (outId, outTy.shape.toList, outDims) :: sEnv ∧
                          constEnv' = constEnv ∧ aEnv' = aEnv ∧ mat' = mat ∧ nextSynthId' = nextSynthId ∧
                          ∃ outT : Tensor UInt16 outDims,
                            evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bWords? actDesc
                              (tensorValToTensorLogical inDims txVal htxLog) = some outT ∧
                            qEnv' = Env.set qEnv outId (liftFp16Tensor (tensorToTensorValLogical outTy.shape.toList outDims hOutLog outT)) := by
                        cases bId? with
                        | none =>
                          rcases hInSplit with ⟨rfl, rfl⟩
                          simp only [Option.some.injEq, Prod.mk.injEq] at hextQ
                          rcases hextQ with ⟨hCN, hSE, hCE, hAE, hME, hNE⟩
                          unfold evalNode at hev
                          simp only [hInList, lookupAll, htxQ, htwEnv, hOutList, List.map_cons, List.map_nil, hOp] at hev
                          unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hev
                          dsimp only at hev
                          simp only [unliftFp16Tensor_lift, htwUnlNone, Bool.false_eq_true, ↓reduceIte] at hev
                          have hEvQ : evalCoreConvQuantVal kh kw sh sw pads groups act txVal twVal none outTy =
                              (evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights none actDesc
                                (tensorValToTensorLogical inDims txVal htxLog)).map
                                fun outT => [liftFp16Tensor (tensorToTensorValLogical outTy.shape.toList outDims hOutLog outT)] := by
                            unfold evalCoreConvQuantVal
                            have hPairTx : (!convShapePairOk txVal.shape outTy.shape.toList kh kw 1 1 pads 1) = false := by
                              rw [htxSh]; exact hPairOk
                            simp only [hDtF, hGrp1, hShEq1, hSwEq1, bne_self_eq_false, hKwKh, hPairTx,
                              Bool.or_false, Bool.false_eq_true, ↓reduceIte]
                            split
                            · rename_i inD2 outD2 actD2 hxD2 hoD2 hAct2
                              rcases Option.some.inj (htxLog.symm.trans hxD2) with rfl
                              rcases Option.some.inj (hOutLog.symm.trans hoD2) with rfl
                              rcases Option.some.inj (hActExt.symm.trans hAct2) with rfl
                              simp only [hGeom, htwSh, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.map_none]
                              rw [evalCoreConvQuantOutTensor_eq_evalNeConvQuantTensor
                                ⟨hcoW, hciW, hkhW, hkwW⟩ hQWV htwSh htwData rfl hActSupT]
                            · rename_i hN; exact False.elim (hN inDims outDims actDesc htxLog hOutLog hActExt)
                          rw [hEvQ] at hev
                          cases hET : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights none actDesc
                              (tensorValToTensorLogical inDims txVal htxLog) with
                          | none => simp [hET] at hev
                          | some outT =>
                            simp only [hET, Option.map_some, shapesMatch, liftFp16Tensor, tensorToTensorValLogical,
                              beq_self_eq_true, Bool.and_self, ↓reduceIte, bindOutputs, Option.some.injEq] at hev
                            exact ⟨none, rfl, hCN.symm, hSE.symm, hCE.symm, hAE.symm, hME.symm, hNE.symm, outT, hET, hev.symm⟩
                        | some bId =>
                          rcases hInSplit with ⟨rfl, rfl⟩
                          cases hbLu : lookupCoreConst constEnv bId with
                          | none => simp [hbLu] at hextQ
                          | some bPair =>
                            rcases bPair with ⟨bShape, bWords⟩
                            simp only [hbLu] at hextQ
                            split at hextQ
                            · rename_i hbCond
                              simp only [Option.some.injEq, Prod.mk.injEq] at hextQ
                              rcases hextQ with ⟨hCN, hSE, hCE, hAE, hME, hNE⟩
                              simp only [Bool.and_eq_true, beq_iff_eq] at hbCond
                              rcases hbCond with ⟨hbShEq, hbOk⟩
                              obtain ⟨hbSz, tbVal, htbEnv, htbSh, htbData⟩ := hctyped bId bShape bWords hbLu
                              have htbQ : qEnv bId = some (liftFp16Tensor tbVal) := by
                                unfold unliftFp16Env at htbEnv
                                cases hqb : qEnv bId with
                                | none => simp [hqb] at htbEnv
                                | some qb =>
                                  simp only [hqb, Option.bind_some] at htbEnv
                                  exact congrArg some (liftFp16Tensor_of_unlift htbEnv)
                              have htbSh' : tbVal.shape = [outDims.c] := htbSh.trans hbShEq
                              have hbSz' : bWords.size = outDims.c := by rw [hbSz, hbShEq, shapeProd_1d_eq]
                              have hBWordsEq : (Array.ofFn (n := outDims.c) fun i =>
                                  if hi : i.val < shapeProd tbVal.shape then tbVal.data ⟨i.val, hi⟩ else 0x0000) = bWords := by
                                apply Array.ext
                                · simp [hbSz']
                                · intro i hi1 hi2
                                  simp only [Array.size_ofFn] at hi1
                                  have hiSh : i < shapeProd tbVal.shape := by rw [htbSh', shapeProd_1d_eq]; exact hi1
                                  simp only [Array.getElem_ofFn, hiSh, ↓reduceDIte]
                                  rw [htbData ⟨i, hiSh⟩]
                                  simp [Array.getD, hi2]
                              unfold evalNode at hev
                              simp only [hInList, lookupAll, htxQ, htwEnv, htbQ, hOutList, List.map_cons, List.map_nil, hOp] at hev
                              unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hev
                              dsimp only at hev
                              simp only [unliftFp16Tensor_lift, htwUnlNone, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hev
                              have hEvQ : evalCoreConvQuantVal kh kw sh sw pads groups act txVal twVal (some tbVal) outTy =
                                  (evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights (some bWords) actDesc
                                    (tensorValToTensorLogical inDims txVal htxLog)).map
                                    fun outT => [liftFp16Tensor (tensorToTensorValLogical outTy.shape.toList outDims hOutLog outT)] := by
                                unfold evalCoreConvQuantVal
                                have hPairTx : (!convShapePairOk txVal.shape outTy.shape.toList kh kw 1 1 pads 1) = false := by
                                  rw [htxSh]; exact hPairOk
                                simp only [hDtF, hGrp1, hShEq1, hSwEq1, bne_self_eq_false, hKwKh, hPairTx,
                                  Bool.or_false, Bool.false_eq_true, ↓reduceIte]
                                split
                                · rename_i inD2 outD2 actD2 hxD2 hoD2 hAct2
                                  rcases Option.some.inj (htxLog.symm.trans hxD2) with rfl
                                  rcases Option.some.inj (hOutLog.symm.trans hoD2) with rfl
                                  rcases Option.some.inj (hActExt.symm.trans hAct2) with rfl
                                  have hBShOk : (tbVal.shape == [outDims.c]) = true := beq_iff_eq.mpr htbSh'
                                  simp only [hGeom, htwSh, hBShOk, beq_self_eq_true, Bool.and_self, ↓reduceIte,
                                    Option.map_some]
                                  rw [hBWordsEq]
                                  rw [evalCoreConvQuantOutTensor_eq_evalNeConvQuantTensor
                                    ⟨hcoW, hciW, hkhW, hkwW⟩ hQWV htwSh htwData hbOk hActSupT]
                                · rename_i hN; exact False.elim (hN inDims outDims actDesc htxLog hOutLog hActExt)
                              rw [hEvQ] at hev
                              cases hET : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights (some bWords) actDesc
                                  (tensorValToTensorLogical inDims txVal htxLog) with
                              | none => simp [hET] at hev
                              | some outT =>
                                simp only [hET, Option.map_some, shapesMatch, liftFp16Tensor, tensorToTensorValLogical,
                                  beq_self_eq_true, Bool.and_self, ↓reduceIte, bindOutputs, Option.some.injEq] at hev
                                exact ⟨some bWords, hbOk, hCN.symm, hSE.symm, hCE.symm, hAE.symm, hME.symm, hNE.symm, outT, hET, hev.symm⟩
                            · cases hextQ
                      rcases hBiasAndOut with ⟨bWords?, hbOk, hCN, hSE, hCE, hAE, hME, hNE, outT, hEvalOutT, hQEnv'Eq⟩
                      subst cNodes1 sEnv' constEnv' aEnv' mat' nextSynthId'
                      let tyVal : TensorVal UInt16 := tensorToTensorValLogical outTy.shape.toList outDims hOutLog outT
                      have hUnl' : unliftFp16Env qEnv' = Env.set (unliftFp16Env qEnv) outId tyVal := by
                        rw [hQEnv'Eq]; exact unliftFp16Env_set_lift qEnv outId tyVal
                      have hPresS : ∀ v lsh d, lookupLogicalShape sEnv v = some (lsh, d) →
                          unliftFp16Env qEnv' v = unliftFp16Env qEnv v := by
                        intro v lsh d hlv; rw [hUnl']; unfold Env.set
                        have hne : v ≠ outId := fun hEq => by subst hEq; rw [hfreshS] at hlv; cases hlv
                        simp [beq_false_of_ne hne]
                      have hPresC : ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
                          unliftFp16Env qEnv' v = unliftFp16Env qEnv v := by
                        intro v sh ws hlv; rw [hUnl']; unfold Env.set
                        have hne : v ≠ outId := fun hEq => by subst hEq; rw [hfreshC] at hlv; cases hlv
                        simp [beq_false_of_ne hne]
                      have hPresShape : ∀ v lsh d, lookupLogicalShape sEnv v = some (lsh, d) →
                          lookupLogicalShape ((outId, outTy.shape.toList, outDims) :: sEnv) v = some (lsh, d) := by
                        intro v lsh d hlv; unfold lookupLogicalShape
                        have hne : outId ≠ v := fun hEq => by subst hEq; rw [hfreshS] at hlv; cases hlv
                        simp [beq_false_of_ne hne, hlv]
                      have hShapeLt' : ∀ p ∈ (outId, outTy.shape.toList, outDims) :: sEnv, p.1 < synthBase := by
                        intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                        · exact hOutLt
                        · exact hShapeLt p hm'
                      have hall' : ∀ p ∈ (outId, outTy.shape.toList, outDims) :: sEnv,
                          0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w := by
                        intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                        · exact houtPos
                        · exact hall p hm'
                      have hTyped' : CoreEnvTyped ((outId, outTy.shape.toList, outDims) :: sEnv) (unliftFp16Env qEnv') := by
                        intro v lsh d hlv; unfold lookupLogicalShape at hlv
                        by_cases heq : outId == v
                        · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                          rcases hlv with ⟨rfl, rfl⟩
                          have hvEq : v = outId := (beq_iff_eq.mp heq).symm; subst hvEq
                          exact ⟨tyVal, by rw [hUnl']; simp [Env.set], rfl, hOutLog⟩
                        · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                          rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv
                      have hQTyped' : CoreQuantEnvTyped mat.qEnv qEnv' := by
                        intro v isDeq qSh qW' hlu
                        have hne : v ≠ outId := fun hEq => by subst hEq; rw [hfreshQ] at hlu; cases hlu
                        have hEqV : qEnv' v = qEnv v := by rw [hQEnv'Eq]; unfold Env.set; simp [beq_false_of_ne hne]
                        obtain ⟨co, ci, kh', kw', h1, h2, h3, h4, h5, h6, h7⟩ := hqtyped v isDeq qSh qW' hlu
                        refine ⟨co, ci, kh', kw', h1, h2, h3, h4, h5, h6, ?_⟩
                        cases isDeq with
                        | false => dsimp only at h7 ⊢; rw [hEqV]; exact h7
                        | true =>
                          rcases h7 with ⟨t, ht, hShT, hDataT⟩
                          exact ⟨t, by rw [hEqV]; exact ht, hShT, hDataT⟩
                      have hAgree' : ∀ v < synthBase, Env.set cEnvExt outId tyVal v = unliftFp16Env qEnv' v := by
                        intro v hv; rw [hUnl']; unfold Env.set
                        by_cases hveq : v = outId
                        · subst hveq; simp
                        · simp [beq_false_of_ne hveq, hExtAgree v hv]
                      have hPresSynth : ∀ v, synthBase ≤ v → v < nextSynthId → Env.set cEnvExt outId tyVal v = cEnvExt v := by
                        intro v hlo _; unfold Env.set
                        simp [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo))]
                      have hRxTensorEq : tensorValToTensorLogical inDims rxVal hrxLog =
                          tensorValToTensorLogical inDims txVal htxLog := by
                        funext ch r col; exact hRXPix ch r col
                      have hAlias' : CoreAliasEnvValid ((outId, outTy.shape.toList, outDims) :: sEnv) aEnv (unliftFp16Env qEnv') := by
                        rw [hUnl']
                        exact coreAliasEnvValid_step hAliasValid hfreshS (by intro v lsh d hlv; rw [← hUnl']; exact hPresS v lsh d hlv) hPresShape
                      refine ⟨Env.set cEnvExt outId tyVal, Nat.le_refl _, hShapeLt', hall', hTyped',
                        (fun v sh ws hlv => by rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv),
                        hQTyped', hAlias',
                        coreMatStateValid_mono (Nat.le_refl _) hPresShape (fun _ _ _ h => h) hPresSynth hMatValid,
                        hAgree', hPresS, hPresSynth, hPresShape, fun cn hcn => ?_⟩
                      simp only [List.mem_singleton] at hcn; subst hcn
                      obtain ⟨pRx, hpRx, hRxIdEq⟩ := lookupLogicalShape_mem_id hRXSh
                      have hRxLt : resolveAlias aEnv xId < synthBase := hRxIdEq ▸ hShapeLt pRx hpRx
                      refine ⟨?_, Nat.lt_of_lt_of_le hOutLt hBaseLe,
                        fun _ => by simp [DagAneNode.outId, lookupLogicalShape], fun v hv => ?_⟩
                      · refine ⟨rxVal, tyVal, hrxLog, hOutLog, ?_, ?_, ?_⟩
                        · rw [hAgree' _ hRxLt, hPresS _ rxLog inDims hRXSh]; exact hrxEnv
                        · simp [Env.set]
                        · rw [hRxTensorEq, hEvalOutT]
                          congr 1
                          exact (tensorValToTensorLogical_tensorToTensorValLogical outTy.shape.toList outDims hOutLog outT).symm
                      · simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv
                        exact ⟨Nat.lt_of_lt_of_le hRxLt hBaseLe, fun _ => by rw [hPresShape _ rxLog inDims hRXSh]; rfl⟩
  -- Non-quant, non-dequantize, non-quant-conv: delegate to fp16 `extractCoreDagNode_step`!
  have hNotQConst : ∀ q, nd.op ≠ .const (.quant q) := fun q h => hQConst ⟨q, h⟩
  have hNotDeq : ∀ fmt, nd.op ≠ .dequantize fmt := fun fmt h => hDeq ⟨fmt, h⟩
  have hNotQConv : ∀ kh kw sh sw pads groups hasBias act,
      nd.op = .conv kh kw sh sw pads groups hasBias act →
      ∀ xId wId r, nd.inputs.toList = xId :: wId :: r →
        (lookupCoreConst constEnv wId).isSome = true := by
    intro kh kw sh sw pads groups hasBias act hOp xId wId r hIn
    cases hw : lookupCoreConst constEnv wId with
    | some _ => rfl
    | none => exact absurd ⟨kh, kw, sh, sw, pads, groups, hasBias, act, xId, wId, r, hOp, hIn, hw⟩ hQConv
  have hInsFp16 : ∀ v ∈ nd.inputs.toList, (unliftFp16Env qEnv v).isSome = true := by
    intro v hv
    rcases extractCoreDagNode_inputs_fp16 hNotQConst hNotDeq hNotQConv hext v hv with hS | hC
    · cases hl : lookupLogicalShape sEnv v with
      | none => simp [hl] at hS
      | some p =>
        obtain ⟨tv, htv, _, _⟩ := htyped v p.1 p.2 hl
        simp [htv]
    · cases hl : lookupCoreConst constEnv v with
      | none => simp [hl] at hC
      | some p =>
        obtain ⟨_, tv, htv, _, _⟩ := hctyped v p.1 p.2 hl
        simp [htv]
  have ⟨hevF16, hPresQEnv⟩ := evalNode_quant_to_fp16 hNotQConst hNotDeq hInsFp16 hev
  obtain ⟨cEnvExt', hNextLe, hShapeLt', hall', hTyped', hCTyped', hAlias', hMat', hAgree', hPresS, hPresSyn, hPresShape, hSat⟩ :=
    extractCoreDagNode_step hBaseLe hNdLt hShapeLt hall htyped hctyped hAliasValid hMatValid hExtAgree
      hNotQConst hNotDeq hNotQConv hext hevF16
  have hQEnvEq : mat'.qEnv = mat.qEnv := extractCoreDagNode_qEnv_eq hNotQConst hNotDeq hext
  have hQTyped' : CoreQuantEnvTyped mat'.qEnv qEnv' := by
    rw [hQEnvEq]
    intro v isDeq qSh qW' hlu
    have hNotOut : v ∉ nd.outputIds := by
      simp only [IRNode.outputIds, hOutList, List.map_cons, List.map_nil, List.mem_singleton]
      intro hEq; subst hEq; rw [hfreshQ] at hlu; cases hlu
    have hEqV : qEnv' v = qEnv v := hPresQEnv v hNotOut
    obtain ⟨co, ci, kh', kw', h1, h2, h3, h4, h5, h6, h7⟩ := hqtyped v isDeq qSh qW' hlu
    refine ⟨co, ci, kh', kw', h1, h2, h3, h4, h5, h6, ?_⟩
    cases isDeq with
    | false => dsimp only at h7 ⊢; rw [hEqV]; exact h7
    | true =>
      rcases h7 with ⟨t, ht, hShT, hDataT⟩
      exact ⟨t, by rw [hEqV]; exact ht, hShT, hDataT⟩
  exact ⟨cEnvExt', hNextLe, hShapeLt', hall', hTyped', hCTyped', hQTyped', hAlias', hMat',
    hAgree', hPresS, hPresSyn, hPresShape, hSat⟩

theorem evalCoreNodes_quant_satisfies :
    ∀ {allowLogical : Bool} {synthBase nextSynthId nextSynthIdFinal : ValueId}
      {sEnv sEnvFinal : CoreShapeEnv} {constEnv constEnvFinal : CoreConstEnv}
      {aEnv aEnvFinal : CoreAliasEnv} {mat matFinal : CoreMatState}
      {rawNodes : List (IRNode CoreOp)}
      {cNodes : List DagAneNode} {qEnv qEnvFinal : Env CoreQuantScalar} {cEnvExt : Env UInt16},
      synthBase ≤ nextSynthId →
      (∀ nd ∈ rawNodes, maxGraphNodeValueId nd < synthBase) →
      (∀ p ∈ sEnv, p.1 < synthBase) →
      (∀ p ∈ sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) →
      CoreEnvTyped sEnv (unliftFp16Env qEnv) →
      CoreConstEnvTyped constEnv (unliftFp16Env qEnv) →
      CoreQuantEnvTyped mat.qEnv qEnv →
      CoreAliasEnvValid sEnv aEnv (unliftFp16Env qEnv) →
      CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat →
      (∀ v < synthBase, cEnvExt v = unliftFp16Env qEnv v) →
      extractCoreDagNodes allowLogical sEnv constEnv aEnv mat nextSynthId rawNodes =
        some (cNodes, sEnvFinal, constEnvFinal, aEnvFinal, matFinal, nextSynthIdFinal) →
      evalNodes coreFp16QuantSem qEnv rawNodes = some qEnvFinal →
      ∃ cEnvExtFinal : Env UInt16,
        nextSynthId ≤ nextSynthIdFinal ∧
        (∀ p ∈ sEnvFinal, p.1 < synthBase) ∧
        CoreEnvTyped sEnvFinal (unliftFp16Env qEnvFinal) ∧
        CoreAliasEnvValid sEnvFinal aEnvFinal (unliftFp16Env qEnvFinal) ∧
        (∀ v < synthBase, cEnvExtFinal v = unliftFp16Env qEnvFinal v) ∧
        (∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
          unliftFp16Env qEnvFinal v = unliftFp16Env qEnv v) ∧
        (∀ v, synthBase ≤ v → v < nextSynthId → cEnvExtFinal v = cEnvExt v) ∧
        (∀ cn ∈ cNodes, CoreNodeSatisfied cEnvExtFinal cn ∧ cn.outId < nextSynthIdFinal ∧
          ∀ v ∈ cn.inIds, v < nextSynthIdFinal)
  | _, _, _, _, _, _, _, _, _, _, _, _, [], _, _, _, cEnvExt, _, _, hShapeLt, _, htyped, _, _, hAliasValid, _, hExtAgree, hext, hev => by
    cases hext; cases hev
    exact ⟨cEnvExt, Nat.le_refl _, hShapeLt, htyped, hAliasValid, hExtAgree, (fun _ _ _ _ => rfl), (fun _ _ _ => rfl),
      (fun _ hm => by cases hm)⟩
  | allowLogical, synthBase, nextSynthId, nextSynthIdFinal, sEnv, sEnvFinal, constEnv, constEnvFinal, aEnv, aEnvFinal, mat, matFinal,
    nd :: rest, cNodes, qEnv, qEnvFinal, cEnvExt, hBaseLe, hNdsLt, hShapeLt, hall, htyped, hctyped, hqtyped, hAliasValid, hMatValid, hExtAgree, hext, hev => by
    unfold extractCoreDagNodes at hext
    cases h1 : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId nd with
    | none => simp [h1] at hext
    | some sext1 =>
      rcases sext1 with ⟨cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId'⟩
      simp only [h1] at hext
      cases h2 : extractCoreDagNodes allowLogical sEnv' constEnv' aEnv' mat' nextSynthId' rest with
      | none => simp [h2] at hext
      | some sext2 =>
        rcases sext2 with ⟨cRest, sEnvF, constEnvF, aEnvF, matF, nextSynthF⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hext
        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        unfold evalNodes at hev
        cases hev1 : evalNode coreFp16QuantSem qEnv nd with
        | none => simp [hev1] at hev
        | some qEnv' =>
          simp only [hev1] at hev
          obtain ⟨cEnvExt', hNextLe1, hShapeLt', hall', htyped', hctyped', hqtyped', hAliasValid', hMatValid', hAgree', hPresS1, hPresSynth1,
            hPresShape1, hSat1⟩ :=
            extractCoreDagNode_quant_step hBaseLe (hNdsLt nd (List.mem_cons_self ..)) hShapeLt hall htyped hctyped hqtyped
              hAliasValid hMatValid hExtAgree h1 hev1
          obtain ⟨cEnvExtFinal, hNextLe2, hShapeLtF, htypedF, hAliasF, hAgreeFinal, hPresS2, hPresSynth2, hSatRest⟩ :=
            evalCoreNodes_quant_satisfies (Nat.le_trans hBaseLe hNextLe1)
              (fun m hm => hNdsLt m (List.mem_cons_of_mem _ hm))
              hShapeLt' hall' htyped' hctyped' hqtyped' hAliasValid' hMatValid' hAgree' h2 hev
          have hPresAll : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
              unliftFp16Env qEnvFinal v = unliftFp16Env qEnv v := fun v logSh d hlv =>
            (hPresS2 v logSh d (hPresShape1 v logSh d hlv)).trans (hPresS1 v logSh d hlv)
          have hPresSynthAll : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExtFinal v = cEnvExt v := fun v hlo hhi =>
            (hPresSynth2 v hlo (Nat.lt_of_lt_of_le hhi hNextLe1)).trans (hPresSynth1 v hlo hhi)
          refine ⟨cEnvExtFinal, Nat.le_trans hNextLe1 hNextLe2, hShapeLtF, htypedF, hAliasF, hAgreeFinal, hPresAll, hPresSynthAll, ?_⟩
          intro cn0 hm
          rcases List.mem_append.mp hm with hm1 | hm2
          · obtain ⟨hsat0, houtLt, houtShape, hinProps⟩ := hSat1 cn0 hm1
            have hAgreeVal : ∀ v, v < nextSynthId' → (v < synthBase → (lookupLogicalShape sEnv' v).isSome = true) →
                cEnvExtFinal v = cEnvExt' v := by
              intro v hvLt hvSh
              by_cases hlt : v < synthBase
              · rw [hAgreeFinal v hlt, hAgree' v hlt]
                have hs := hvSh hlt
                cases hlv : lookupLogicalShape sEnv' v with
                | none => simp [hlv] at hs
                | some entry => exact hPresS2 v entry.1 entry.2 hlv
              · exact hPresSynth2 v (Nat.le_of_not_lt hlt) hvLt
            exact ⟨coreNodeSatisfied_of_agree hsat0
                (hAgreeVal cn0.outId houtLt houtShape)
                (fun v hv => let ⟨h1, h2⟩ := hinProps v hv; hAgreeVal v h1 h2),
              Nat.lt_of_lt_of_le houtLt hNextLe2,
              fun v hv => Nat.lt_of_lt_of_le (hinProps v hv).1 hNextLe2⟩
          · exact hSatRest cn0 hm2


end Vane.Proofs.V2
