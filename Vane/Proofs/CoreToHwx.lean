module

public import Vane.Spec.FrozenCoreToHwx
public import Vane.Proofs.CoreToHwx.Common
public import Vane.Proofs.CoreToHwx.Extract
public import Vane.Proofs.CoreToHwx.Validate
import Vane.Proofs.CoreIR
import Vane.Proofs.BackendDag
import Vane.Proofs.ViewSimplify

public section

/-!
# Target 4 Soundness Proof — End-to-End CoreIR → LayoutSelect → compileAneProgram → HWX

Proves:
1. `coreFp16Sem_viewLaw : CoreViewLawful coreFp16Sem` and the extension bridge theorem
   `evalGraphOutputs_coreFp16Sem_implies_evalCoreFp16Outputs` (in `CoreToHwx.Common`,
   publicly re-exported here).
2. `validateCoreToAne_sound` & `lowerCoreToAne_sound : Vane.Spec.S_lowerCoreToAne`.
3. `e2e_core_to_hwx_sound : Vane.Spec.S_e2e_core_to_hwx` and `s_e2e_core_to_hwx_unfolded`
   (composing `evalGraph_dce`, `evalGraph_viewSimplify`,
   `lowerCoreToAne_sound`, and `backend_dag_sound`).

Zero proofs of `Vane.Backend.LayoutSelect.lowerCoreToAneRaw` body; zero float reasoning.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.ValidateCoreToAne
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs

private theorem relMatchesCore_init_aux :
    ∀ {n : Nat} (fA fC : Fin n → DagAneInput)
      (xs : (i : Fin n) → Tensor UInt16 (fA i).dims)
      (cEnvFinal : Env UInt16),
      (List.ofFn fun i : Fin n => (fA i).id).Nodup →
      (∀ i : Fin n,
        ∃ (cVal : TensorVal UInt16) (hsh : logicalToDims? cVal.shape = some (fA i).dims),
          cEnvFinal (fC i).id = some cVal ∧
          ∀ ch r col, xs i ch r col = tensorValToTensorLogical (fA i).dims cVal hsh ch r col) →
      RelMatchesCore
        (List.ofFn fun i : Fin n => ((fA i).id, (fC i).id))
        (List.ofFn fun i : Fin n => ((fA i).id, (⟨(fA i).dims, xs i⟩ : DagVal)))
        cEnvFinal
  | 0, _, _, _, _, _, _ => by
    intro aVid cVid hRel; simp [List.ofFn, isRelated] at hRel
  | k + 1, fA, fC, xs, cEnvFinal, hNd, hAll => by
    rw [List.ofFn_succ, List.nodup_cons] at hNd
    intro aVid cVid hRel d t hlv
    rw [isRelated_iff, List.ofFn_succ, List.mem_cons] at hRel
    rw [List.ofFn_succ, lookupDagVal] at hlv
    by_cases heq : (fA 0).id == aVid
    · have hAEq : aVid = (fA 0).id := (beq_iff_eq.mp heq).symm
      subst hAEq
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv
      cases hlv
      rcases hRel with hHead | hTail
      · injection hHead with _ hCEq
        subst hCEq
        exact hAll 0
      · exfalso
        rw [List.mem_ofFn] at hTail
        rcases hTail with ⟨j, hj⟩
        injection hj with hIdEq _
        apply hNd.1
        rw [List.mem_ofFn]
        exact ⟨j, hIdEq⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
      rcases hRel with hHead | hTail
      · injection hHead with hIdEq _
        simp [hIdEq] at heq
      · exact relMatchesCore_init_aux (fun i => fA i.succ) (fun i => fC i.succ)
          (fun i => xs i.succ) cEnvFinal hNd.2 (fun i => hAll i.succ)
          aVid cVid (isRelated_iff.mpr hTail) d t hlv

private theorem coreInputSurfacesLogicalList_ofFn :
    ∀ {n : Nat} (fC : Fin n → DagAneInput) (fSh : Fin n → List Nat)
      (fS : Fin n → Machine.Surface UInt16) (env : Env UInt16),
      (∀ i : Fin n, coreInputSurfaceLogical? (fC i) (fSh i) env = some (fS i)) →
      coreInputSurfacesLogicalList (List.ofFn fC) (List.ofFn fSh) env = some (List.ofFn fS)
  | 0, _, _, _, _, _ => by simp [List.ofFn, coreInputSurfacesLogicalList]
  | k + 1, fC, fSh, fS, env, hAll => by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, coreInputSurfacesLogicalList, hAll 0,
      coreInputSurfacesLogicalList_ofFn (fun i => fC i.succ) (fun i => fSh i.succ)
        (fun i => fS i.succ) env (fun i => hAll i.succ)]

private theorem lookupShape_dagInputShapeEnv_of_nodup :
    ∀ {inps : List DagAneInput}, (inps.map (·.id)).Nodup →
      ∀ (i : Nat) (hi : i < inps.length),
        lookupShape (dagInputShapeEnv inps) inps[i].id = some inps[i].dims
  | [], _, _, hi => by cases hi
  | inp :: rest, hnd, i, hi => by
    rw [List.map_cons, List.nodup_cons] at hnd
    cases i with
    | zero => simp [dagInputShapeEnv, lookupShape]
    | succ k =>
      have hk : k < rest.length := Nat.lt_of_succ_lt_succ hi
      have hne : (inp.id == rest[k].id) = false := by
        cases hb : (inp.id == rest[k].id)
        · rfl
        · exfalso; apply hnd.1
          have heq : inp.id = rest[k].id := beq_iff_eq.mp hb
          rw [heq]; exact List.mem_map.mpr ⟨rest[k], List.getElem_mem hk, rfl⟩
      simp only [dagInputShapeEnv, lookupShape, List.getElem_cons_succ, hne, Bool.false_eq_true, ↓reduceIte]
      exact lookupShape_dagInputShapeEnv_of_nodup hnd.2 k hk

private theorem lookupLogicalShape_dagInputLogicalShapeEnv_of_nodup :
    ∀ {inps : List DagAneInput} {shs : List (List Nat)},
      shs.length = inps.length →
      (inps.map (·.id)).Nodup →
      ∀ (i : Nat) (hi : i < inps.length) (hs : i < shs.length),
        lookupLogicalShape (dagInputLogicalShapeEnv inps shs) inps[i].id = some (shs[i], inps[i].dims)
  | [], [], _, _, _, hi, _ => by cases hi
  | [], _ :: _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _, _, _ => by simp at hlen
  | inp :: restIn, sh :: restSh, hlen, hnd, i, hi, hs => by
    rw [List.map_cons, List.nodup_cons] at hnd
    cases i with
    | zero => simp [dagInputLogicalShapeEnv, lookupLogicalShape]
    | succ k =>
      have hk : k < restIn.length := Nat.lt_of_succ_lt_succ hi
      have hsk : k < restSh.length := Nat.lt_of_succ_lt_succ hs
      have hne : (inp.id == restIn[k].id) = false := by
        cases hb : (inp.id == restIn[k].id)
        · rfl
        · exfalso; apply hnd.1
          have heq : inp.id = restIn[k].id := beq_iff_eq.mp hb
          rw [heq]; exact List.mem_map.mpr ⟨restIn[k], List.getElem_mem hk, rfl⟩
      simp only [dagInputLogicalShapeEnv, lookupLogicalShape, List.getElem_cons_succ, hne, Bool.false_eq_true, ↓reduceIte]
      exact lookupLogicalShape_dagInputLogicalShapeEnv_of_nodup (by simp at hlen; omega) hnd.2 k hk hsk

private theorem checkOutputsRelated_props {rel : List (ValueId × ValueId)} :
    ∀ {oi : Nat} {as cs : List DagAneOutput},
      checkOutputsRelated rel oi as cs = .ok () →
      as.length = cs.length ∧
      ∀ (k : Nat) (hk1 : k < as.length) (hk2 : k < cs.length),
        isRelated rel as[k].id cs[k].id = true ∧ as[k].dims = cs[k].dims
  | _, [], [], _ => ⟨rfl, fun _ hk1 _ => by cases hk1⟩
  | _, [], _ :: _, h => by cases h
  | _, _ :: _, [], h => by cases h
  | oi, a :: as, c :: cs, h => by
    unfold checkOutputsRelated at h
    split at h
    · cases h
    · rename_i hNotRel
      split at h
      · cases h
      · rename_i hNotDimNe
        have hRel : isRelated rel a.id c.id = true := by
          cases hr : isRelated rel a.id c.id with
          | true => rfl
          | false => simp [hr] at hNotRel
        have hDim : a.dims = c.dims := tensorDims_eq_of_not_bne_c2a hNotDimNe
        have ⟨hlen, hrest⟩ := checkOutputsRelated_props h
        refine ⟨by simp [hlen], fun k hk1 hk2 => ?_⟩
        cases k with
        | zero => exact ⟨hRel, hDim⟩
        | succ k' => exact hrest k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

private theorem lookupAll_props {α : Type} {env : Env α} :
    ∀ {vs : List ValueId} {vals : List (TensorVal α)},
      lookupAll env vs = some vals →
      vals.length = vs.length ∧
      ∀ (k : Nat) (hk1 : k < vals.length) (hk2 : k < vs.length),
        env vs[k] = some vals[k]
  | [], vals, h => by cases h; exact ⟨rfl, fun _ hk1 _ => by cases hk1⟩
  | v :: vs, vals, h => by
    unfold lookupAll at h
    cases hv : env v with
    | none => simp [hv] at h
    | some tv =>
      cases hr : lookupAll env vs with
      | none => simp [hv, hr] at h
      | some rest =>
        simp only [hv, hr, Option.some.injEq] at h
        subst h
        have ⟨hlen, hrest⟩ := lookupAll_props hr
        refine ⟨by simp [hlen], fun k hk1 hk2 => ?_⟩
        cases k with
        | zero => exact hv
        | succ k' => exact hrest k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

private theorem extractDagOutputs_ids :
    ∀ {env0 envFinal : List (ValueId × TensorDims)} {raw : List ValueId} {outs : List DagAneOutput},
      extractDagOutputs env0 envFinal raw = some outs →
      outs.length = raw.length ∧
      ∀ (k : Nat) (hk1 : k < outs.length) (hk2 : k < raw.length),
        outs[k].id = raw[k] ∧ lookupShape envFinal raw[k] = some outs[k].dims
  | _, _, [], outs, h => by cases h; exact ⟨rfl, fun _ hk1 _ => by cases hk1⟩
  | env0, envFinal, id :: rest, outs, h => by
    unfold extractDagOutputs at h
    split at h
    · cases h
    · cases ho : lookupShape envFinal id with
      | none => simp [ho] at h
      | some d =>
        cases hr : extractDagOutputs env0 envFinal rest with
        | none => simp [ho, hr] at h
        | some outs' =>
          simp only [ho, hr, Option.some.injEq] at h
          subst h
          have ⟨hlen, hrest⟩ := extractDagOutputs_ids hr
          refine ⟨by simp [hlen], fun k hk1 hk2 => ?_⟩
          cases k with
          | zero => exact ⟨rfl, ho⟩
          | succ k' => exact hrest k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

private theorem initMultiDagEnv_shapesMatch_c2a (desc : MultiDagAneDesc) (xs : desc.Inputs) :
    EnvShapesMatch (dagInputShapeEnv desc.inputs.toList) (initMultiDagEnv desc xs) := by
  have hAux : ∀ {n : Nat} (f : Fin n → DagAneInput)
      (g : (i : Fin n) → Tensor UInt16 (f i).dims) (v : ValueId) (d : TensorDims),
      lookupShape (dagInputShapeEnv (List.ofFn f)) v = some d →
      ∃ t : Tensor UInt16 d,
        lookupDagVal (List.ofFn fun i : Fin n => ((f i).id, (⟨(f i).dims, g i⟩ : DagVal))) v =
          some ⟨d, t⟩ := by
    intro n; induction n with
    | zero => intro _ _ _ _ hl; simp [List.ofFn, dagInputShapeEnv, lookupShape] at hl
    | succ k ih =>
      intro f g v d hl
      rw [List.ofFn_succ, dagInputShapeEnv, lookupShape] at hl
      rw [List.ofFn_succ, lookupDagVal]
      by_cases hEq : (f 0).id == v
      · simp only [hEq, ↓reduceIte, Option.some.injEq] at hl ⊢
        subst hl; exact ⟨g 0, rfl⟩
      · simp only [hEq, Bool.false_eq_true, ↓reduceIte] at hl ⊢
        exact ih (fun i => f i.succ) (fun i => g i.succ) v d hl
  intro v d hl
  have hToList : desc.inputs.toList = List.ofFn (fun i : Fin desc.inputs.size => desc.inputs[i]) := by
    apply List.ext_getElem <;> simp
  rw [hToList] at hl
  exact hAux (fun i => desc.inputs[i]) xs v d hl

private theorem validateCoreToAne_multi_inputs_aux
    {inps : List DagAneInput} {shs : List (List Nat)} {adesc : MultiDagAneDesc} {cdesc : MultiCoreDagDesc}
    {env cEnvFinal : Env UInt16} {rel0 : List (ValueId × ValueId)}
    (hCdescInps : cdesc.inputs.toList = inps)
    (hCdescShs : cdesc.inputShapes.toList = shs)
    (hShLen : shs.length = inps.length)
    (hShLog : ∀ (i : Nat) (hi : i < inps.length) (hs : i < shs.length), logicalToDims? shs[i] = some inps[i].dims)
    (hInNodup : (inps.map (·.id)).Nodup)
    (hInTyped : CoreEnvTyped (dagInputLogicalShapeEnv inps shs) env)
    (hPres0 : ∀ v logSh d, lookupLogicalShape (dagInputLogicalShapeEnv inps shs) v = some (logSh, d) → cEnvFinal v = env v)
    (hAInNd : (adesc.inputs.toList.map (·.id)).Nodup)
    (hMatchIn : matchInputs adesc.inputs.toList cdesc.inputs.toList = .ok rel0) :
    ∃ (xs : adesc.Inputs),
      (coreInputSurfacesLogicalList cdesc.inputs.toList cdesc.inputShapes.toList env).map List.toArray =
        some (adesc.inputSurfaces xs) ∧
      RelDomainIn (dagInputShapeEnv adesc.inputs.toList) rel0 ∧
      RelMatchesCore rel0 (initMultiDagEnv adesc xs) cEnvFinal ∧
      (EnvNonNaN env → ∀ (ii : Fin adesc.inputs.size)
        (ch : Fin adesc.inputs[ii].dims.c) (r : Fin adesc.inputs[ii].dims.h)
        (col : Fin adesc.inputs[ii].dims.w), isF16NaN (xs ii ch r col) = false) ∧
      (EnvNeNorm env → ∀ (ii : Fin adesc.inputs.size)
        (ch : Fin adesc.inputs[ii].dims.c) (r : Fin adesc.inputs[ii].dims.h)
        (col : Fin adesc.inputs[ii].dims.w), neNorm (xs ii ch r col) = xs ii ch r col) := by
  have ⟨hInLen, hInDims, hm0Zip⟩ := matchInputs_props hMatchIn
  have hInSz : adesc.inputs.size = cdesc.inputs.size := by
    simpa [Array.length_toList] using hInLen
  have hShSz : cdesc.inputShapes.size = cdesc.inputs.size := by
    rw [← Array.length_toList, hCdescShs, hShLen, ← hCdescInps, Array.length_toList]
  have hInDimsFin : ∀ i : Fin adesc.inputs.size,
      adesc.inputs[i].dims = (cdesc.inputs[i.val]'(by omega)).dims := fun i =>
    hInDims i.val (by simp) (by simp [← hInSz])
  let xs0 : adesc.Inputs := fun i =>
    let cInp := cdesc.inputs[i.val]'(by omega)
    match env cInp.id with
    | some t =>
      if hsh : logicalToDims? t.shape = some adesc.inputs[i].dims then
        tensorValToTensorLogical adesc.inputs[i].dims t hsh
      else fun _ _ _ => 0
    | none => fun _ _ _ => 0
  have hEachIn : ∀ i : Fin adesc.inputs.size,
      ∃ (cVal : TensorVal UInt16)
        (hsh : logicalToDims? cVal.shape = some adesc.inputs[i].dims),
        env (cdesc.inputs[i.val]'(by omega)).id = some cVal ∧
        cEnvFinal (cdesc.inputs[i.val]'(by omega)).id = some cVal ∧
        xs0 i = tensorValToTensorLogical adesc.inputs[i].dims cVal hsh ∧
        coreInputSurfaceLogical? (cdesc.inputs[i.val]'(by omega)) (cdesc.inputShapes[i.val]'(by omega)) env =
          some (surfaceOf adesc.inputs[i].dims (xs0 i)) := by
    intro i
    have hcLt : i.val < inps.length := by rw [← hCdescInps]; simp [← hInSz]
    have hsLt : i.val < shs.length := by omega
    have hInpEq : cdesc.inputs[i.val]'(by omega) = inps[i.val] := by
      rw [← Array.getElem_toList]; simp [hCdescInps]
    have hShEq : cdesc.inputShapes[i.val]'(by omega) = shs[i.val] := by
      rw [← Array.getElem_toList]; simp [hCdescShs]
    have hluS : lookupLogicalShape (dagInputLogicalShapeEnv inps shs) inps[i.val].id =
        some (shs[i.val], inps[i.val].dims) :=
      lookupLogicalShape_dagInputLogicalShapeEnv_of_nodup hShLen hInNodup i.val hcLt hsLt
    obtain ⟨cVal, hcEnv, hcSh, hcLog⟩ := hInTyped inps[i.val].id shs[i.val] inps[i.val].dims hluS
    have hPresI : cEnvFinal inps[i.val].id = some cVal := by
      rw [hPres0 _ _ _ hluS]; exact hcEnv
    have hDimEqI : inps[i.val].dims = adesc.inputs[i].dims := by
      rw [← hInpEq]; exact (hInDimsFin i).symm
    have hcLogA : logicalToDims? cVal.shape = some adesc.inputs[i].dims := by
      rw [← hDimEqI]; exact hcLog
    have hxsEq : xs0 i = tensorValToTensorLogical adesc.inputs[i].dims cVal hcLogA := by
      dsimp only [xs0]; rw [hInpEq, hcEnv]; simp only [hcLogA, ↓reduceDIte]
    have hSurfEq : coreInputSurfaceLogical? (cdesc.inputs[i.val]'(by omega)) (cdesc.inputShapes[i.val]'(by omega)) env =
        some (surfaceOf adesc.inputs[i].dims (xs0 i)) := by
      rw [hInpEq, hShEq]; unfold coreInputSurfaceLogical?; rw [hcEnv]; dsimp only
      have hLogI : logicalToDims? shs[i.val] = some inps[i.val].dims := hShLog i.val hcLt hsLt
      rw [dite_eq_left_of_eq_true (eq_true hcSh), dite_eq_left_of_eq_true (eq_true hLogI), hxsEq]
      exact congrArg some (surfaceOf_tensorValToTensorLogical_eq hDimEqI cVal (hcSh ▸ hLogI) hcLogA)
    exact ⟨cVal, hcLogA, hInpEq ▸ hcEnv, hInpEq ▸ hPresI, hxsEq, hSurfEq⟩
  have hrel0OfFn : rel0 = List.ofFn fun i : Fin adesc.inputs.size =>
      (adesc.inputs[i].id, (cdesc.inputs[i.val]'(by omega)).id) := by
    rw [hm0Zip]
    apply List.ext_getElem
    · simp [hInSz]
    · intro j hj1 hj2
      simp only [List.getElem_map, List.getElem_zip, Array.getElem_toList,
        List.getElem_ofFn, Fin.getElem_fin]
  have hAInNdOfFn : (List.ofFn fun i : Fin adesc.inputs.size => adesc.inputs[i].id).Nodup := by
    have hEqList : (List.ofFn fun i : Fin adesc.inputs.size => adesc.inputs[i].id) =
        adesc.inputs.toList.map (·.id) := by
      apply List.ext_getElem <;> simp
    rw [hEqList]; exact hAInNd
  have hRel0 : RelMatchesCore rel0 (initMultiDagEnv adesc xs0) cEnvFinal := by
    rw [hrel0OfFn]; unfold initMultiDagEnv
    exact relMatchesCore_init_aux
      (fun i : Fin adesc.inputs.size => adesc.inputs[i])
      (fun i : Fin adesc.inputs.size => cdesc.inputs[i.val]'(by omega))
      xs0 cEnvFinal hAInNdOfFn
      (fun i => by
        obtain ⟨cVal, hsh, _, hFinal, hxsEq, _⟩ := hEachIn i
        exact ⟨cVal, hsh, hFinal, fun ch r col => by rw [hxsEq]⟩)
  have hDom0 : RelDomainIn (dagInputShapeEnv adesc.inputs.toList) rel0 := by
    rw [hrel0OfFn]; intro p hp; rw [List.mem_ofFn] at hp; rcases hp with ⟨i, rfl⟩
    have hlu := lookupShape_dagInputShapeEnv_of_nodup hAInNd i.val (by simp)
    simp only [Array.getElem_toList] at hlu; simp [hlu]
  have hSurfsList : coreInputSurfacesLogicalList cdesc.inputs.toList cdesc.inputShapes.toList env =
      some (List.ofFn fun i : Fin adesc.inputs.size =>
        surfaceOf adesc.inputs[i].dims (xs0 i)) := by
    have hListEq : cdesc.inputs.toList =
        List.ofFn (fun i : Fin adesc.inputs.size => cdesc.inputs[i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [hInSz]
      · intro j hj1 hj2; simp
    have hShListEq : cdesc.inputShapes.toList =
        List.ofFn (fun i : Fin adesc.inputs.size => cdesc.inputShapes[i.val]'(by omega)) := by
      apply List.ext_getElem
      · simp [hShSz, hInSz]
      · intro j hj1 hj2; simp
    rw [hListEq, hShListEq]
    exact coreInputSurfacesLogicalList_ofFn
      (fun i : Fin adesc.inputs.size => cdesc.inputs[i.val]'(by omega))
      (fun i : Fin adesc.inputs.size => cdesc.inputShapes[i.val]'(by omega))
      (fun i : Fin adesc.inputs.size => surfaceOf adesc.inputs[i].dims (xs0 i))
      env (fun i => by obtain ⟨_, _, _, _, _, hSurf⟩ := hEachIn i; exact hSurf)
  have hSurfsEq : (coreInputSurfacesLogicalList cdesc.inputs.toList cdesc.inputShapes.toList env).map List.toArray =
      some (adesc.inputSurfaces xs0) := by
    rw [hSurfsList]
    simp only [Option.map_some, Option.some.injEq, MultiDagAneDesc.inputSurfaces]
    apply Array.ext <;> simp
  refine ⟨xs0, hSurfsEq, hDom0, hRel0,
    fun hNonNaN ii ch r col => ?_,
    fun hNeNorm ii ch r col => ?_⟩
  · obtain ⟨cVal, hsh, hcEnv, _, hxsEq, _⟩ := hEachIn ii
    rw [hxsEq]
    exact hNonNaN _ cVal hcEnv _
  · obtain ⟨cVal, hsh, hcEnv, _, hxsEq, _⟩ := hEachIn ii
    rw [hxsEq]
    exact hNeNorm _ cVal hcEnv _

private theorem buildMatmulSliceNodes_synOk (curA curB : ValueId) (heads totalM k n : Nat) (scaleBits : UInt16) :
    ∀ (si rem : Nat) (nextId : ValueId),
      let res := buildMatmulSliceNodes curA curB heads totalM k n scaleBits si rem nextId
      (∀ cn ∈ res.1, ∃ a b o h m kk nn m0 tm sc, cn = .neMatmul a b o h m kk nn m0 tm sc) ∧
      (∀ v ∈ res.2.1, ∃ a b h m kk nn m0 tm sc, DagAneNode.neMatmul a b v h m kk nn m0 tm sc ∈ res.1)
  | _, 0, _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | si, rem + 1, nextId => by
    have ⟨hRestNodes, hRestIds⟩ := buildMatmulSliceNodes_synOk curA curB heads totalM k n scaleBits (si + 1) rem (nextId + 1)
    unfold buildMatmulSliceNodes
    dsimp only
    refine ⟨fun cn hcn => ?_, fun v hv => ?_⟩
    · rcases List.mem_cons.mp hcn with rfl | hrest
      · exact ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩
      · exact hRestNodes cn hrest
    · rcases List.mem_cons.mp hv with rfl | hrest
      · exact ⟨_, _, _, _, _, _, _, _, _, List.mem_cons_self ..⟩
      · obtain ⟨a, b, h, m, kk, nn, m0, tm, sc, hm⟩ := hRestIds v hrest
        exact ⟨a, b, h, m, kk, nn, m0, tm, sc, List.mem_cons_of_mem _ hm⟩

private def CoreNodeSynOk (allNodes : List DagAneNode) : DagAneNode → Prop
  | .unary _ _ _ op => op.Valid
  | .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ act _ _ _ => act.Valid
  | .neConvQuant _ _ _ _ _ _ _ _ _ _ act => act.Valid
  | .matmulJoin inIds _ _ _ _ _ =>
    ∀ v ∈ inIds, ∃ a b h m k n m0 tm sc, DagAneNode.neMatmul a b v h m k n m0 tm sc ∈ allNodes
  | _ => True

private theorem coreNodeSynOk_mono {l1 l2 : List DagAneNode} (hSub : ∀ x ∈ l1, x ∈ l2)
    {cn : DagAneNode} (h : CoreNodeSynOk l1 cn) : CoreNodeSynOk l2 cn := by
  cases cn with
  | matmulJoin inIds _ _ _ _ _ =>
    intro v hv
    obtain ⟨a, b, hh, m, k, n, m0, tm, sc, hm⟩ := h v hv
    exact ⟨a, b, hh, m, k, n, m0, tm, sc, hSub _ hm⟩
  | _ => exact h

private theorem buildMaterializeConstDagNodes_synOk (ancVid : ValueId) (cDims : TensorDims)
    (words : Array UInt16) (nextSynthId : ValueId) :
    ∀ cn ∈ (buildMaterializeConstDagNodes ancVid cDims words nextSynthId).1,
      CoreNodeSynOk (buildMaterializeConstDagNodes ancVid cDims words nextSynthId).1 cn := by
  intro cn hcn
  unfold buildMaterializeConstDagNodes at hcn
  dsimp only at hcn
  split at hcn
  · simp only [List.mem_singleton] at hcn; subst hcn; trivial
  · split at hcn
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
      rcases hcn with rfl | rfl <;> trivial
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hcn
      rcases hcn with (((rfl | h1) | rfl) | h2)
      · trivial
      · split at h1 <;> simp at h1; subst h1; trivial
      · trivial
      · split at h2 <;> simp at h2; subst h2; trivial

private theorem buildWideConstChunks_synOk (ancVid : ValueId) (cDims : TensorDims) (words : Array UInt16) :
    ∀ (ci rem : Nat) (nextId : ValueId) (allNodes : List DagAneNode),
      ∀ cn ∈ (buildWideConstChunks ancVid cDims words ci rem nextId).1, CoreNodeSynOk allNodes cn
  | _, 0, _, _, _, h => by cases h
  | ci, rem + 1, nextId, allNodes, cn, h => by
    unfold buildWideConstChunks at h
    dsimp only at h
    rcases List.mem_append.mp h with h1 | h2
    · have hc := buildMaterializeConstDagNodes_synOk ancVid { cDims with w := min 128 (cDims.w - ci * 128) }
        (extractConstWChunk cDims words (ci * 128) (min 128 (cDims.w - ci * 128))) nextId cn h1
      cases cn with
      | matmulJoin _ _ _ _ _ _ =>
        unfold buildMaterializeConstDagNodes at h1; dsimp only at h1
        split at h1
        · simp at h1
        · split at h1
          · simp at h1
          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1
            rcases h1 with (((h1 | h1) | h1) | h1)
            · cases h1
            · split at h1 <;> simp at h1
            · cases h1
            · split at h1 <;> simp at h1
      | _ => exact hc
    · exact buildWideConstChunks_synOk ancVid cDims words (ci + 1) rem _ allNodes cn h2

private theorem extractCoreConstBinary_synOk
    {bop : ElemBinaryOp} {outId xId cId : ValueId} {outLog xLog : List Nat} {outDims xDims : TensorDims}
    {cSh : List Nat} {cWords : Array UInt16} {constOnLeft : Bool}
    {mat mat' : CoreMatState} {nextSynthId nextSynthId' : ValueId} {nds : List DagAneNode}
    (h : extractCoreConstBinary? bop outId outLog outDims xId xLog xDims cId cSh cWords constOnLeft mat nextSynthId =
      some (nds, mat', nextSynthId')) :
    ∀ cn ∈ nds, CoreNodeSynOk nds cn := by
  unfold extractCoreConstBinary? at h
  by_cases hLenBad : (max xLog.length cSh.length != outLog.length) = true
  · rw [ite_eq_left_of_eq_true (h := eq_true hLenBad)] at h; cases h
  · rw [ite_eq_right_of_eq_false (h := eq_false hLenBad)] at h
    by_cases hXBad : (!(xDims == { c := 1, h := 1, w := 1 } || xLog.length == outLog.length)) = true
    · rw [ite_eq_left_of_eq_true (h := eq_true hXBad)] at h; cases h
    · rw [ite_eq_right_of_eq_false (h := eq_false hXBad)] at h
      cases hax : alignToLogical? xLog outLog with
      | none => simp [hax] at h
      | some xAlDims =>
        cases hac : alignToLogical? cSh outLog with
        | none => simp [hax, hac] at h
        | some cDims =>
          simp only [hax, hac] at h
          by_cases hXAl : (xAlDims != xDims) = true
          · rw [ite_eq_left_of_eq_true (h := eq_true hXAl)] at h; cases h
          · rw [ite_eq_right_of_eq_false (h := eq_false hXAl)] at h
            by_cases hBad : (cWords.size != cDims.c * (cDims.h * cDims.w) ||
                !bcastCompatible (if constOnLeft then cDims else xDims) (if constOnLeft then xDims else cDims) outDims) = true
            · rw [ite_eq_left_of_eq_true (h := eq_true hBad)] at h; cases h
            · rw [ite_eq_right_of_eq_false (h := eq_false hBad)] at h
              cases hu : (if (outDims == xDims && (bop == .add || bop == .sub || bop == .mul || bop == .div)) = true then
                  uniformFiniteF16? cWords else none) with
              | some scBits =>
                simp only [hu] at h
                cases bop with
                | add | mul =>
                  dsimp only at h
                  split at h
                  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
                    intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; rfl
                  · cases h
                | sub =>
                  dsimp only at h
                  cases constOnLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
                  · split at h
                    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
                      intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; rfl
                    · cases h
                  · split at h
                    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
                      intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; rfl
                    · cases h
                | div =>
                  dsimp only at h
                  cases hInv : extractNeActOp? (.lut .inverse) with
                  | none => simp [hInv] at h
                  | some invAct =>
                    simp only [hInv] at h
                    cases constOnLeft <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                    · split at h
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
                        intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; rfl
                      · cases h
                    · split at h
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _, _⟩
                        intro cn hcn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
                        rcases hcn with rfl | rfl
                        · exact extractNeActOp?_valid hInv
                        · rfl
                      · cases h
                | max | min => dsimp only at h; cases h
              | none =>
                simp only [hu] at h
                by_cases hRt : (!q15BiasRoundtripOk cWords) = true
                · rw [ite_eq_left_of_eq_true (h := eq_true hRt)] at h; cases h
                · rw [ite_eq_right_of_eq_false (h := eq_false hRt)] at h
                  have hChunkOk : ∀ (ancVid : ValueId) (nid0 : ValueId) (allN : List DagAneNode) (cn : DagAneNode),
                      cn ∈ (buildMaterializeConst4DDagNodes ancVid cDims cWords nid0).1 → CoreNodeSynOk allN cn := by
                    intro ancVid nid0 allN cn hChunk
                    unfold buildMaterializeConst4DDagNodes at hChunk
                    split at hChunk
                    · have hc := buildMaterializeConstDagNodes_synOk ancVid cDims cWords nid0 cn hChunk
                      cases cn with
                      | matmulJoin _ _ _ _ _ _ =>
                        unfold buildMaterializeConstDagNodes at hChunk; dsimp only at hChunk
                        split at hChunk
                        · simp at hChunk
                        · split at hChunk
                          · simp at hChunk
                          · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hChunk
                            rcases hChunk with (((hChunk | hChunk) | hChunk) | hChunk)
                            · cases hChunk
                            · split at hChunk <;> simp at hChunk
                            · cases hChunk
                            · split at hChunk <;> simp at hChunk
                      | _ => exact hc
                    · rcases List.mem_append.mp hChunk with hW | hCat
                      · exact buildWideConstChunks_synOk ancVid cDims cWords 0 _ _ allN cn hW
                      · simp only [List.mem_singleton] at hCat; subst hCat; trivial
                  cases hbin : coreBinaryToPeBinOp? bop with
                  | some peBin =>
                    simp only [hbin] at h
                    cases hlm : lookupMatConst mat.matCache cId cDims with
                    | some existingVid =>
                      simp only [hlm, List.nil_append] at h
                      cases constOnLeft <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h <;>
                        (rcases h with ⟨rfl, _, _⟩; intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial)
                    | none =>
                      simp only [hlm] at h
                      cases hAncOpt : mat.anchor? with
                      | some av =>
                        simp only [hAncOpt, List.nil_append] at h
                        cases constOnLeft <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h <;>
                          (rcases h with ⟨rfl, _, _⟩; intro cn hcn; rcases List.mem_append.mp hcn with hm | hb;
                           · exact hChunkOk av nextSynthId _ cn hm;
                           · simp only [List.mem_singleton] at hb; subst hb; trivial)
                      | none =>
                        simp only [hAncOpt, List.singleton_append] at h
                        cases constOnLeft <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h <;>
                          (rcases h with ⟨rfl, _, _⟩; intro cn hcn; rcases List.mem_append.mp hcn with hm | hb;
                           · rcases List.mem_cons.mp hm with rfl | hcm; trivial; exact hChunkOk nextSynthId (nextSynthId + 1) _ cn hcm;
                           · simp only [List.mem_singleton] at hb; subst hb; trivial)
                  | none =>
                    simp only [hbin] at h
                    cases hInv : extractNeActOp? (.lut .inverse) with
                    | none => simp [hInv] at h
                    | some invAct =>
                      simp only [hInv] at h
                      cases hlm : lookupMatConst mat.matCache cId cDims with
                      | some existingVid =>
                        simp only [hlm, List.nil_append] at h
                        cases constOnLeft <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h <;>
                          (rcases h with ⟨rfl, _, _⟩; intro cn hcn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn;
                           rcases hcn with rfl | rfl; exact extractNeActOp?_valid hInv; trivial)
                      | none =>
                        simp only [hlm] at h
                        cases hAncOpt : mat.anchor? with
                        | some av =>
                          simp only [hAncOpt, List.nil_append] at h
                          cases constOnLeft <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h <;>
                            (rcases h with ⟨rfl, _, _⟩; intro cn hcn; rcases List.mem_append.mp hcn with hm | hb;
                             · exact hChunkOk av nextSynthId _ cn hm;
                             · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb;
                               rcases hb with rfl | rfl; exact extractNeActOp?_valid hInv; trivial)
                        | none =>
                          simp only [hAncOpt, List.singleton_append] at h
                          cases constOnLeft <;> simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h <;>
                            (rcases h with ⟨rfl, _, _⟩; intro cn hcn; rcases List.mem_append.mp hcn with hm | hb;
                             · rcases List.mem_cons.mp hm with rfl | hcm; trivial; exact hChunkOk nextSynthId (nextSynthId + 1) _ cn hcm;
                             · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb;
                               rcases hb with rfl | rfl; exact extractNeActOp?_valid hInv; trivial)

private theorem buildCoreMatmulDagNodes_synOk
    (aId bId outId : ValueId) (aDims bDims outDims : TensorDims)
    (is4D trA trB : Bool) (heads m k n : Nat) (scaleBits : UInt16) (nextSynthId : ValueId) :
    ∀ cn ∈ (buildCoreMatmulDagNodes aId bId outId aDims bDims outDims is4D trA trB heads m k n scaleBits nextSynthId).1,
      CoreNodeSynOk (buildCoreMatmulDagNodes aId bId outId aDims bDims outDims is4D trA trB heads m k n scaleBits nextSynthId).1 cn := by
  intro cn hcn
  unfold buildCoreMatmulDagNodes at hcn ⊢
  dsimp only at hcn ⊢
  simp only [List.mem_append] at hcn
  rcases hcn with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · by_cases hb : (is4D && (if trA then k else m) != 1) = true
    · rw [ite_eq_left_of_eq_true (h := eq_true hb)] at h1; simp only [List.mem_singleton] at h1; subst h1; trivial
    · rw [ite_eq_right_of_eq_false (h := eq_false hb)] at h1; cases h1
  · by_cases hb : (is4D && (if trB then n else k) != 1) = true
    · rw [ite_eq_left_of_eq_true (h := eq_true hb)] at h2; simp only [List.mem_singleton] at h2; subst h2; trivial
    · rw [ite_eq_right_of_eq_false (h := eq_false hb)] at h2; cases h2
  · cases trA
    · simp only [Bool.false_eq_true, ↓reduceIte] at h3; cases h3
    · simp only [↓reduceIte, List.mem_singleton] at h3; subst h3; trivial
  · cases trB
    · simp only [Bool.false_eq_true, ↓reduceIte] at h4; cases h4
    · simp only [↓reduceIte, List.mem_singleton] at h4; subst h4; trivial
  · by_cases hm16 : m ≤ 16
    · simp only [hm16, ↓reduceIte, List.mem_singleton] at h5; subst h5; trivial
    · simp only [hm16, ↓reduceIte, List.mem_append, List.mem_singleton] at h5
      rcases h5 with hSl | rfl
      · obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ :=
          (buildMatmulSliceNodes_synOk _ _ heads m k n scaleBits 0 (Vane.Tiling.ceilDiv m 16) _).1 cn hSl
        trivial
      · intro v hv
        obtain ⟨a, b, hh, mm, kk, nn, m0, tm, sc, hmem⟩ :=
          (buildMatmulSliceNodes_synOk _ _ heads m k n scaleBits 0 (Vane.Tiling.ceilDiv m 16) _).2 v hv
        refine ⟨a, b, hh, mm, kk, nn, m0, tm, sc, ?_⟩
        simp only [List.mem_append, hm16, ↓reduceIte]
        exact Or.inl (Or.inr (Or.inl hmem))
  · by_cases hb : (is4D && m != 1) = true
    · rw [ite_eq_left_of_eq_true (h := eq_true hb)] at h6; simp only [List.mem_singleton] at h6; subst h6; trivial
    · rw [ite_eq_right_of_eq_false (h := eq_false hb)] at h6; cases h6

private theorem extractCoreDagNode_synOk
    {allowLogical : Bool} {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv}
    {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState}
    {nextSynthId nextSynthId' : ValueId} {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    (h : extractCoreDagNode allowLogical env cEnv aEnv mat nextSynthId nd =
      some (cNodes1, env', cEnv', aEnv', mat', nextSynthId')) :
    ∀ cn ∈ cNodes1, CoreNodeSynOk cNodes1 cn := by
  unfold extractCoreDagNode at h
  cases hOut : nd.outputs.toList with
  | nil => simp [hOut] at h
  | cons o0 orest =>
    cases orest with
    | cons _ _ => simp [hOut] at h
    | nil =>
      rcases o0 with ⟨outId, outTy⟩
      simp only [hOut] at h
      by_cases hfresh : ((lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
          (lookupCoreQuant mat.qEnv outId).isSome) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hfresh)] at h; cases h
      · rw [ite_eq_right_of_eq_false (h := eq_false hfresh)] at h
        cases hOp : nd.op with
        | const payload =>
          cases payload with
          | quant q =>
            simp only [hOp] at h
            repeat (first | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; intro _ hm; cases hm) | cases h | split at h)
          | fp16 _ | f32 _ =>
            simp only [hOp] at h
            split at h
            · cases h
            · split at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; intro _ hm; cases hm
              · cases h
        | elemUnary uop =>
          simp only [hOp] at h
          split at h
          · cases h
          · cases hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => simp [hd] at h
            | some outDims =>
              simp only [hd] at h
              cases hi : nd.inputs.toList with
              | nil => simp [hi] at h
              | cons inId r =>
                cases r with
                | cons _ _ => simp [hi] at h
                | nil =>
                  simp only [hi] at h
                  cases hl : lookupLogicalShape env inId with
                  | none => simp [hl] at h
                  | some inPair =>
                    rcases inPair with ⟨inLog, inDims⟩
                    simp only [hl] at h
                    split at h
                    · cases h
                    · cases hdu : coreUnaryToDagOp? uop with
                      | some dagOp =>
                        simp only [hdu, Option.some.injEq, Prod.mk.injEq] at h
                        rcases h with ⟨rfl, _⟩
                        intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn
                        exact coreUnaryToDagOp?_valid hdu
                      | none =>
                        simp only [hdu] at h
                        cases uop with
                        | log =>
                          cases hLog2 : extractNeActOp? (.lut .log2) with
                          | none => simp [hLog2] at h
                          | some log2Act =>
                            simp only [hLog2, Option.some.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, _⟩
                            intro cn hcn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
                            rcases hcn with rfl | rfl
                            · exact extractNeActOp?_valid hLog2
                            · rfl
                        | softplus =>
                          cases hExp : extractNeActOp? (.lut .exp) with
                          | none => simp [hExp] at h
                          | some expAct =>
                            cases hLog2 : extractNeActOp? (.lut .log2) with
                            | none => simp [hExp, hLog2] at h
                            | some log2Act =>
                              simp only [hExp, hLog2, Option.some.injEq, Prod.mk.injEq] at h
                              rcases h with ⟨rfl, _⟩
                              intro cn hcn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
                              rcases hcn with rfl | rfl | rfl | rfl
                              · exact extractNeActOp?_valid hExp
                              · rfl
                              · exact extractNeActOp?_valid hLog2
                              · rfl
                        | _ => simp at h
        | elemBinary bop =>
          simp only [hOp] at h
          split at h
          · cases h
          · cases hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => simp [hd] at h
            | some outDims =>
              simp only [hd] at h
              cases hi : nd.inputs.toList with
              | nil => simp [hi] at h
              | cons xId r1 =>
                cases r1 with
                | nil => simp [hi] at h
                | cons zId r2 =>
                  cases r2 with
                  | cons _ _ => simp [hi] at h
                  | nil =>
                    simp only [hi] at h
                    cases hx : lookupLogicalShape env xId with
                    | some xPair =>
                      rcases xPair with ⟨xLog, xDims⟩
                      cases hz : lookupLogicalShape env zId with
                      | some zPair =>
                        rcases zPair with ⟨zLog, zDims⟩
                        simp only [hx, hz] at h
                        split at h
                        · cases h
                        · cases hb : coreBinaryToPeBinOp? bop with
                          | some peBin =>
                            simp only [hb, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                            intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial
                          | none =>
                            simp only [hb] at h
                            cases hInv : extractNeActOp? (.lut .inverse) with
                            | none => simp [hInv] at h
                            | some invAct =>
                              simp only [hInv, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                              intro cn hcn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
                              rcases hcn with rfl | rfl
                              · exact extractNeActOp?_valid hInv
                              · trivial
                      | none =>
                        simp only [hx, hz] at h
                        cases hc : lookupCoreConst cEnv zId with
                        | none => simp [hc] at h
                        | some p =>
                          simp only [hc] at h
                          cases hcb : extractCoreConstBinary? bop outId outTy.shape.toList outDims (resolveAlias aEnv xId) xLog xDims zId p.1 p.2 false mat nextSynthId with
                          | none => simp [hcb] at h
                          | some t =>
                            simp only [hcb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, _⟩
                            exact extractCoreConstBinary_synOk hcb
                    | none =>
                      cases hz : lookupLogicalShape env zId with
                      | none => simp [hx, hz] at h
                      | some zPair =>
                        rcases zPair with ⟨zLog, zDims⟩
                        simp only [hx, hz] at h
                        cases hc : lookupCoreConst cEnv xId with
                        | none => simp [hc] at h
                        | some p =>
                          simp only [hc] at h
                          cases hcb : extractCoreConstBinary? bop outId outTy.shape.toList outDims (resolveAlias aEnv zId) zLog zDims xId p.1 p.2 true mat nextSynthId with
                          | none => simp [hcb] at h
                          | some t =>
                            simp only [hcb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                            rcases h with ⟨rfl, _⟩
                            exact extractCoreConstBinary_synOk hcb
        | lut act =>
          simp only [hOp] at h
          split at h
          · cases h
          · cases hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => simp [hd] at h
            | some outDims =>
              simp only [hd] at h
              cases hi : nd.inputs.toList with
              | nil => simp [hi] at h
              | cons inId r =>
                cases r with
                | cons _ _ => simp [hi] at h
                | nil =>
                  simp only [hi] at h
                  cases hl : lookupLogicalShape env inId with
                  | none => simp [hl] at h
                  | some inPair =>
                    rcases inPair with ⟨inLog, inDims⟩
                    cases ha : extractNeActOp? act with
                    | none => simp [hl, ha] at h
                    | some actOp =>
                      simp only [hl, ha] at h
                      split at h
                      · cases h
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                        intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn
                        exact extractNeActOp?_valid ha
        | conv kh kw sh sw pads groups hasBias act =>
          simp only [hOp] at h
          by_cases hDt : (outTy.dtype != .fp16) = true
          · rw [ite_eq_left_of_eq_true (h := eq_true hDt)] at h; cases h
          · rw [ite_eq_right_of_eq_false (h := eq_false hDt)] at h
            cases hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => simp [hd] at h
            | some outDims =>
              simp only [hd] at h
              cases hi : nd.inputs.toList with
              | nil => simp [hi] at h
              | cons xId r1 =>
                cases r1 with
                | nil => simp [hi] at h
                | cons wId r2 =>
                  cases r2 with
                  | nil =>
                    simp only [hi] at h
                    cases hasBias with
                    | true => simp at h
                    | false =>
                      simp only [Bool.not_false, ↓reduceIte] at h
                      cases hl : lookupLogicalShape env xId with
                      | none => simp [hl] at h
                      | some inPair =>
                        rcases inPair with ⟨inLog, inDims⟩
                        cases hcw : lookupCoreConst cEnv wId with
                        | none =>
                          simp only [hl, hcw] at h
                          cases hq : lookupCoreQuant mat.qEnv wId with
                          | none => simp [hq] at h
                          | some qEntry =>
                            rcases qEntry with ⟨isDeq, wShape, qWeights⟩
                            cases isDeq with
                            | false => simp [hq] at h
                            | true =>
                              simp only [hq] at h
                              cases ha : extractConvAct? act with
                              | none => simp [ha] at h
                              | some actDesc =>
                                simp only [ha] at h
                                have hv := extractConvAct?_valid ha
                                repeat (first | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; exact hv) | cases h | split at h)
                        | some wc =>
                          rcases wc with ⟨wShape, wWords⟩
                          simp only [hl, hcw] at h
                          cases ha : extractConvAct? act with
                          | none => simp [ha] at h
                          | some actDesc =>
                            simp only [ha] at h
                            have hv := extractConvAct?_valid ha
                            split at h
                            · cases h
                            · cases hcg : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with
                              | none => simp [hcg] at h
                              | some geom =>
                                rcases geom with ⟨pt, pl, isDw⟩
                                simp only [hcg] at h
                                by_cases hwsh : (wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw]) = true
                                · rw [ite_eq_left_of_eq_true (h := eq_true hwsh)] at h; cases h
                                · rw [ite_eq_right_of_eq_false (h := eq_false hwsh)] at h
                                  split at h
                                  · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                                    intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; exact hv
                                  · cases h
                  | cons bId r3 =>
                    cases r3 with
                    | cons _ _ => simp [hi] at h
                    | nil =>
                      simp only [hi] at h
                      cases hasBias with
                      | false => simp at h
                      | true =>
                        simp only [↓reduceIte] at h
                        cases hl : lookupLogicalShape env xId with
                        | none => simp [hl] at h
                        | some inPair =>
                          rcases inPair with ⟨inLog, inDims⟩
                          cases hcw : lookupCoreConst cEnv wId with
                          | none =>
                            simp only [hl, hcw] at h
                            cases hq : lookupCoreQuant mat.qEnv wId with
                            | none => simp [hq] at h
                            | some qEntry =>
                              rcases qEntry with ⟨isDeq, wShape, qWeights⟩
                              cases isDeq with
                              | false => simp [hq] at h
                              | true =>
                                simp only [hq] at h
                                cases ha : extractConvAct? act with
                                | none => simp [ha] at h
                                | some actDesc =>
                                  simp only [ha] at h
                                  have hv := extractConvAct?_valid ha
                                  repeat (first | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; exact hv) | cases h | split at h)
                          | some wc =>
                            rcases wc with ⟨wShape, wWords⟩
                            simp only [hl, hcw] at h
                            cases ha : extractConvAct? act with
                            | none => simp [ha] at h
                            | some actDesc =>
                              simp only [ha] at h
                              have hv := extractConvAct?_valid ha
                              split at h
                              · cases h
                              · cases hcg : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with
                                | none => simp [hcg] at h
                                | some geom =>
                                  rcases geom with ⟨pt, pl, isDw⟩
                                  simp only [hcg] at h
                                  by_cases hwsh : (wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw]) = true
                                  · rw [ite_eq_left_of_eq_true (h := eq_true hwsh)] at h; cases h
                                  · rw [ite_eq_right_of_eq_false (h := eq_false hwsh)] at h
                                    cases hcb : lookupCoreConst cEnv bId with
                                    | none => simp [hcb] at h
                                    | some bc =>
                                      rcases bc with ⟨bShape, bWords⟩
                                      simp only [hcb] at h
                                      split at h
                                      · cases h
                                      · split at h
                                        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                                          intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; exact hv
                                        · cases h
        | pool kind kh kw sh sw pad excl =>
          simp only [hOp] at h
          by_cases hDt : (outTy.dtype != .fp16) = true
          · rw [ite_eq_left_of_eq_true (h := eq_true hDt)] at h; cases h
          · rw [ite_eq_right_of_eq_false (h := eq_false hDt)] at h
            cases hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => simp [hd] at h
            | some outDims =>
              simp only [hd] at h
              by_cases hOut4 : (outTy.shape.toList.length != 4) = true
              · rw [ite_eq_left_of_eq_true (h := eq_true hOut4)] at h; cases h
              · rw [ite_eq_right_of_eq_false (h := eq_false hOut4)] at h
                cases hi : nd.inputs.toList with
                | nil => simp [hi] at h
                | cons inId r =>
                  cases r with
                  | cons _ _ => simp [hi] at h
                  | nil =>
                    simp only [hi] at h
                    cases hl : lookupLogicalShape env inId with
                    | none => simp [hl] at h
                    | some inPair =>
                      rcases inPair with ⟨inLog, inDims⟩
                      simp only [hl] at h
                      by_cases hIn4 : (inLog.length != 4) = true
                      · rw [ite_eq_left_of_eq_true (h := eq_true hIn4)] at h; cases h
                      · rw [ite_eq_right_of_eq_false (h := eq_false hIn4)] at h
                        cases hpb : Vane.Pool.resolvePoolBackend {
                            target := .h16, op := kind, dims := inDims,
                            kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl } with
                        | error _ => simp [hpb] at h
                        | ok tup =>
                          rcases tup with ⟨backend, gh, gw⟩
                          simp only [hpb] at h
                          by_cases hDimOk : (outDims.c == inDims.c && outDims.h == gh.out && outDims.w == gw.out) = true
                          · rw [ite_eq_left_of_eq_true (h := eq_true hDimOk)] at h
                            cases backend with
                            | pePool =>
                              dsimp only at h
                              split at h
                              · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                                intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial
                              · cases h
                            | nePool =>
                              cases kind <;> dsimp only at h
                              · split at h
                                · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                                  intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial
                                · cases h
                              · split at h
                                · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                                  intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial
                                · cases h
                            | peReduceGlobal =>
                              dsimp only at h
                              split at h
                              · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                                intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial
                              · cases h
                          · rw [ite_eq_right_of_eq_false (h := eq_false hDimOk)] at h; cases h
        | reduce op axes keepDims eps =>
          simp only [hOp] at h
          by_cases hBadDt : (outTy.dtype != .fp16) = true
          · rw [ite_eq_left_of_eq_true (h := eq_true hBadDt)] at h; cases h
          · rw [ite_eq_right_of_eq_false (h := eq_false hBadDt)] at h
            cases hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => simp [hd] at h
            | some outDims =>
              simp only [hd] at h
              by_cases hKeep : (!keepDims) = true
              · rw [ite_eq_left_of_eq_true (h := eq_true hKeep)] at h; cases h
              · rw [ite_eq_right_of_eq_false (h := eq_false hKeep)] at h
                cases hi : nd.inputs.toList with
                | nil => simp [hi] at h
                | cons inId r =>
                  cases r with
                  | cons _ _ => simp [hi] at h
                  | nil =>
                    simp only [hi] at h
                    cases hl : lookupLogicalShape env inId with
                    | none => simp [hl] at h
                    | some inPair =>
                      rcases inPair with ⟨inLog, inDims⟩
                      simp only [hl] at h
                      cases hax : parseCoreReduceAxesLogical? inLog.length axes with
                      | none => simp [hax] at h
                      | some triple =>
                        rcases triple with ⟨rc, rh, rw_⟩
                        simp only [hax] at h
                        by_cases hExpBad : (expectedReduceLogicalShape? inLog rc rh rw_ != some outTy.shape.toList) = true
                        · rw [ite_eq_left_of_eq_true (h := eq_true hExpBad)] at h; cases h
                        · rw [ite_eq_right_of_eq_false (h := eq_false hExpBad)] at h
                          by_cases hOutBad : (outDims.c != (if rc then 1 else inDims.c) ||
                              outDims.h != (if rh then 1 else inDims.h) ||
                              outDims.w != (if rw_ then 1 else inDims.w)) = true
                          · rw [ite_eq_left_of_eq_true (h := eq_true hOutBad)] at h; cases h
                          · rw [ite_eq_right_of_eq_false (h := eq_false hOutBad)] at h
                            by_cases hPe : (rw_ || inDims.w == 1) = true
                            · rw [ite_eq_left_of_eq_true (h := eq_true hPe)] at h
                              split at h
                              · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                                intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial
                              · cases h
                            · rw [ite_eq_right_of_eq_false (h := eq_false hPe)] at h
                              by_cases hNeC : (rc && !rh && !rw_ && inDims.w > 1) = true
                              · rw [ite_eq_left_of_eq_true (h := eq_true hNeC)] at h
                                by_cases hSup : op.isNeChannelSupported = true
                                · rw [ite_eq_left_of_eq_true (h := eq_true hSup)] at h
                                  cases op with
                                  | max | min | sum =>
                                    dsimp only at h
                                    split at h
                                    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                                      intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial
                                    · cases h
                                  | mean =>
                                    dsimp only at h
                                    by_cases hm : inDims.c ≤ 16384
                                    · simp only [hm, ↓reduceIte] at h
                                      split at h
                                      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                                        intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial
                                      · cases h
                                    · simp only [hm, ↓reduceIte] at h; cases h
                                  | _ => simp at h
                                · rw [ite_eq_right_of_eq_false (h := eq_false hSup)] at h
                                  by_cases hCLim : inDims.c ≤ 65535
                                  · simp only [hCLim, ↓reduceIte] at h
                                    cases op with
                                    | rsqrtMeanSquare | rsqrtSumSquare =>
                                      dsimp only at h
                                      split at h
                                      · cases h
                                      · cases hAct : extractNeActOp? (.lut (.rsqrt 0.0)) with
                                        | none => simp [hAct] at h
                                        | some actOp =>
                                          simp only [hAct] at h
                                          split at h
                                          · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                                            intro cn hcn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
                                            rcases hcn with rfl | rfl | rfl
                                            · trivial
                                            · trivial
                                            · exact extractNeActOp?_valid hAct
                                          · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                                            intro cn hcn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
                                            rcases hcn with rfl | rfl | rfl | rfl
                                            · trivial
                                            · trivial
                                            · rfl
                                            · exact extractNeActOp?_valid hAct
                                    | sumSquare =>
                                      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                                      intro cn hcn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
                                      rcases hcn with rfl | rfl <;> trivial
                                    | l2 =>
                                      cases hAct : extractNeActOp? (.lut .sqrt) with
                                      | none => simp [hAct] at h
                                      | some actOp =>
                                        simp only [hAct, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                                        intro cn hcn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
                                        rcases hcn with rfl | rfl | rfl
                                        · trivial
                                        · trivial
                                        · exact extractNeActOp?_valid hAct
                                    | invSum =>
                                      cases hAct : extractNeActOp? (.lut .inverse) with
                                      | none => simp [hAct] at h
                                      | some actOp =>
                                        simp only [hAct, Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                                        intro cn hcn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
                                        rcases hcn with rfl | rfl
                                        · trivial
                                        · exact extractNeActOp?_valid hAct
                                    | _ => simp at h
                                  · simp only [hCLim, ↓reduceIte] at h; cases h
                              · rw [ite_eq_right_of_eq_false (h := eq_false hNeC)] at h; cases h
        | slice beg en st =>
          simp only [hOp] at h
          by_cases hDt : (outTy.dtype != .fp16) = true
          · rw [ite_eq_left_of_eq_true (h := eq_true hDt)] at h; cases h
          · rw [ite_eq_right_of_eq_false (h := eq_false hDt)] at h
            cases hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => simp [hd] at h
            | some outDims =>
              simp only [hd] at h
              cases hi : nd.inputs.toList with
              | nil => simp [hi] at h
              | cons inId r =>
                cases r with
                | cons _ _ => simp [hi] at h
                | nil =>
                  simp only [hi] at h
                  cases hl : lookupLogicalShape env inId with
                  | none => simp [hl] at h
                  | some inPair =>
                    rcases inPair with ⟨inLog, inDims⟩
                    simp only [hl] at h
                    split at h
                    · split at h
                      · split at h
                        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                          intro _ hm; cases hm
                        · by_cases hOutC1 : (outDims.c == 1) = true <;>
                          by_cases hOutH1 : (outDims.h == 1) = true <;>
                          simp only [hOutC1, hOutH1, Bool.false_eq_true, ↓reduceIte] at h <;>
                          (split at h <;>
                            (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩;
                             intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial))
                      · cases h
                    · split at h
                      · split at h
                        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                          intro _ hm; cases hm
                        · split at h
                          · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                            intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial
                          · split at h
                            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                              intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial
                            · cases h
                      · cases h
                    · split at h
                      · split at h
                        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                          intro _ hm; cases hm
                        · split at h <;> (split at h <;>
                            (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩;
                             intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial))
                      · cases h
                    · cases h
        | concat axis =>
          simp only [hOp] at h
          by_cases hDt : (outTy.dtype != .fp16) = true
          · rw [ite_eq_left_of_eq_true (h := eq_true hDt)] at h; cases h
          · rw [ite_eq_right_of_eq_false (h := eq_false hDt)] at h
            cases hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => simp [hd] at h
            | some outDims =>
              simp only [hd] at h
              by_cases hSz2 : nd.inputs.size < 2
              · simp only [hSz2, ↓reduceIte] at h; cases h
              · simp only [hSz2, ↓reduceIte] at h
                cases hll : lookupLogicalShapeList env nd.inputs.toList with
                | none => simp [hll] at h
                | some inPairs =>
                  simp only [hll] at h
                  split at h
                  · split at h
                    · cases h
                    · split at h
                      · split at h
                        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                          intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial
                        · cases h
                      · split at h
                        · split at h <;> split at h <;>
                            first
                            | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩;
                               intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial)
                            | cases h
                        · cases h
                  · split at h
                    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                      intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial
                    · cases h
                  · split at h
                    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                      intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial
                    · cases h
                  · cases h
        | reshape targetShape =>
          simp only [hOp] at h
          split at h
          · cases h
          · cases hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => simp [hd] at h
            | some outDims =>
              simp only [hd] at h
              cases hi : nd.inputs.toList with
              | nil => simp [hi] at h
              | cons inId r =>
                cases r with
                | cons _ _ => simp [hi] at h
                | nil =>
                  simp only [hi] at h
                  cases hl : lookupLogicalShape env inId with
                  | none => simp [hl] at h
                  | some inPair =>
                    rcases inPair with ⟨inLog, inDims⟩
                    simp only [hl] at h
                    split at h
                    · split at h
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                        intro _ hm; cases hm
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                        intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial
                    · cases h
        | transpose perm =>
          simp only [hOp] at h
          split at h
          · cases h
          · cases hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => simp [hd] at h
            | some outDims =>
              simp only [hd] at h
              cases hi : nd.inputs.toList with
              | nil => simp [hi] at h
              | cons inId r =>
                cases r with
                | cons _ _ => simp [hi] at h
                | nil =>
                  simp only [hi] at h
                  cases hl : lookupLogicalShape env inId with
                  | none => simp [hl] at h
                  | some inPair =>
                    rcases inPair with ⟨inLog, inDims⟩
                    simp only [hl] at h
                    split at h
                    · split at h
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                        intro _ hm; cases hm
                      · cases h
                    · split at h
                      · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                        intro _ hm; cases hm
                      · split at h
                        · split at h
                          · split at h
                            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                              intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial
                            · cases h
                          · split at h
                            · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                              intro cn hcn; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
                              rcases hcn with rfl | rfl | rfl <;> trivial
                            · cases h
                        · cases h
                    · split at h
                      · split at h
                        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                          intro _ hm; cases hm
                        · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
                          intro cn hcn; simp only [List.mem_singleton] at hcn; subst hcn; trivial
                      · cases h
                    · cases h
        | matmul trA trB scaleBits =>
          simp only [hOp] at h
          split at h
          · cases h
          · cases hd : (if allowLogical = true then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => simp [hd] at h
            | some outDims =>
              simp only [hd] at h
              cases hi : nd.inputs.toList with
              | nil => simp [hi] at h
              | cons aId r1 =>
                cases r1 with
                | nil => simp [hi] at h
                | cons bId r2 =>
                  cases r2 with
                  | cons _ _ => simp [hi] at h
                  | nil =>
                    simp only [hi] at h
                    cases hla : lookupLogicalShape env aId with
                    | none => simp [hla] at h
                    | some aPair =>
                      rcases aPair with ⟨aLog, aDims⟩
                      cases hlb : lookupLogicalShape env bId with
                      | none => simp [hla, hlb] at h
                      | some bPair =>
                        rcases bPair with ⟨bLog, bDims⟩
                        simp only [hla, hlb] at h
                        cases hm : parseCoreMatmulModeLogical? trA trB scaleBits aLog bLog outTy.shape.toList aDims bDims outDims with
                        | none => simp [hm] at h
                        | some tup =>
                          rcases tup with ⟨is4D, heads, m, k, n⟩
                          simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
                          rcases h with ⟨hEq, _⟩
                          subst hEq
                          exact buildCoreMatmulDagNodes_synOk
                            (resolveAlias aEnv aId) (resolveAlias aEnv bId) outId aDims bDims outDims
                            is4D trA trB heads m k n scaleBits nextSynthId
        | dequantize _ =>
          simp only [hOp] at h
          repeat (first | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩; intro _ hm; cases hm) | cases h | split at h)

private theorem extractCoreDagNodes_synOk :
    ∀ {allowLogical : Bool} {env envFinal : CoreShapeEnv} {cEnv cEnvFinal : CoreConstEnv}
      {aEnv aEnvFinal : CoreAliasEnv} {mat matFinal : CoreMatState}
      {nextSynthId nextSynthIdFinal : ValueId} {rawNodes : List (IRNode CoreOp)}
      {cNodes : List DagAneNode},
      extractCoreDagNodes allowLogical env cEnv aEnv mat nextSynthId rawNodes =
        some (cNodes, envFinal, cEnvFinal, aEnvFinal, matFinal, nextSynthIdFinal) →
      ∀ cn ∈ cNodes, CoreNodeSynOk cNodes cn
  | _, _, _, _, _, _, _, _, _, _, _, [], _, h => by cases h; intro _ hm; cases hm
  | allowLogical, env, envFinal, cEnv, cEnvFinal, aEnv, aEnvFinal, mat, matFinal, nextSynthId, nextSynthIdFinal,
    nd :: rest, cNodes, h => by
    unfold extractCoreDagNodes at h
    cases h1 : extractCoreDagNode allowLogical env cEnv aEnv mat nextSynthId nd with
    | none => simp [h1] at h
    | some s1 =>
      rcases s1 with ⟨c1, e1, ce1, ae1, m1, n1⟩
      simp only [h1] at h
      cases h2 : extractCoreDagNodes allowLogical e1 ce1 ae1 m1 n1 rest with
      | none => simp [h2] at h
      | some s2 =>
        rcases s2 with ⟨c2, eF, ceF, aeF, mF, nF⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hOk1 := extractCoreDagNode_synOk h1
        have hOk2 := extractCoreDagNodes_synOk h2
        intro cn hcn
        rcases List.mem_append.mp hcn with h1m | h2m
        · exact coreNodeSynOk_mono (fun _ hx => List.mem_append_left _ hx) (hOk1 cn h1m)
        · exact coreNodeSynOk_mono (fun _ hx => List.mem_append_right _ hx) (hOk2 cn h2m)

private theorem tensorValNormed_of_logical {d : TensorDims} {t : TensorVal UInt16}
    (hsh : logicalToDims? t.shape = some d)
    (hPix : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
      neNorm (tensorValToTensorLogical d t hsh ch r col) = tensorValToTensorLogical d t hsh ch r col) :
    ∀ idx : Fin (shapeProd t.shape), neNorm (t.data idx) = t.data idx := by
  intro idx
  have hIdxLt : idx.val < d.c * (d.h * d.w) :=
    Nat.lt_of_lt_of_eq idx.isLt (shapeProd_of_logicalToDims hsh)
  have ⟨hCPos, hHPos, hWPos⟩ := logicalToDims_pos hsh
  have hHwPos : 0 < d.h * d.w := Nat.mul_pos hHPos hWPos
  let ch : Fin d.c := ⟨idx.val / (d.h * d.w), Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let r : Fin d.h := ⟨(idx.val % (d.h * d.w)) / d.w,
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Nat.mod_lt _ hHwPos) (Nat.mul_comm d.h d.w))⟩
  let col : Fin d.w := ⟨(idx.val % (d.h * d.w)) % d.w, Nat.mod_lt _ hWPos⟩
  have hRecomb : flatIdx4D d ch.val r.val col.val = idx.val :=
    flatIdx4D_recomb d ⟨hCPos, hHPos, hWPos⟩ hIdxLt
  have hP := hPix ch r col
  dsimp only [tensorValToTensorLogical] at hP
  have hFinEq : (⟨flatIdx4D d ch.val r.val col.val, flatIdx4D_lt_of_logicalToDims hsh ch r col⟩ : Fin (shapeProd t.shape)) = idx :=
    Fin.ext hRecomb
  rw [hFinEq] at hP
  exact hP

private theorem neNorm_evalConcatPixel {hOut wOut : Nat} :
    ∀ {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      (∀ elem ∈ ts, ∀ ch r col, neNorm (elem.2 ch r col) = elem.2 ch r col) →
      ∀ ch (r : Fin hOut) (col : Fin wOut),
        neNorm (evalConcatPixel hOut wOut ts ch r col) = evalConcatPixel hOut wOut ts ch r col
  | [], _, _, _, _ => by unfold evalConcatPixel; decide
  | ⟨d0, t0⟩ :: rest, hAll, ch, r, col => by
    unfold evalConcatPixel
    split
    · exact hAll ⟨d0, t0⟩ (List.mem_cons_self ..) _ _ _
    · exact neNorm_evalConcatPixel (fun e he => hAll e (List.mem_cons_of_mem _ he)) _ _ _

private theorem neNorm_evalHwConcatPixel {axis : Nat} {outDims : TensorDims} :
    ∀ {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      (∀ elem ∈ ts, ∀ ch r col, neNorm (elem.2 ch r col) = elem.2 ch r col) →
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) (coord : Nat),
        neNorm (evalHwConcatPixel axis outDims ts ch r col coord) = evalHwConcatPixel axis outDims ts ch r col coord
  | [], _, _, _, _, _ => by unfold evalHwConcatPixel; decide
  | ⟨d0, t0⟩ :: rest, hAll, ch, r, col, coord => by
    unfold evalHwConcatPixel
    split
    · split
      · exact hAll ⟨d0, t0⟩ (List.mem_cons_self ..) _ _ _
      · exact neNorm_evalHwConcatPixel (fun e he => hAll e (List.mem_cons_of_mem _ he)) ch r col _
    · split
      · exact hAll ⟨d0, t0⟩ (List.mem_cons_self ..) _ _ _
      · exact neNorm_evalHwConcatPixel (fun e he => hAll e (List.mem_cons_of_mem _ he)) ch r col _

private theorem neNorm_evalMatmulJoinPixel {heads n : Nat} :
    ∀ {ts : List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n })},
      (∀ elem ∈ ts, ∀ ch r col, neNorm (elem.2 ch r col) = elem.2 ch r col) →
      ∀ bi row (ni : Fin n),
        neNorm (evalMatmulJoinPixel heads n ts bi row ni) = evalMatmulJoinPixel heads n ts bi row ni
  | [], _, _, _, _ => by unfold evalMatmulJoinPixel; decide
  | ⟨m0, t0⟩ :: rest, hAll, bi, row, ni => by
    unfold evalMatmulJoinPixel
    split
    · exact hAll ⟨m0, t0⟩ (List.mem_cons_self ..) _ _ _
    · exact neNorm_evalMatmulJoinPixel (fun e he => hAll e (List.mem_cons_of_mem _ he)) bi _ ni

private theorem coreConcatInputs_normed {cEnv : Env UInt16} :
    ∀ {vs : List ValueId} {ds : List TensorDims} {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      CoreConcatInputs cEnv vs ds ts →
      (∀ v ∈ vs, ∀ t, cEnv v = some t → ∀ idx, neNorm (t.data idx) = t.data idx) →
      ∀ elem ∈ ts, ∀ ch r col, neNorm (elem.2 ch r col) = elem.2 ch r col
  | [], [], [], _, _, _, h => by cases h
  | v :: vs, d :: ds, ⟨d', t⟩ :: ts, ⟨_, ⟨tVal, hsh, hEnv, hEq⟩, hRest⟩, hNorm, elem, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · intro ch r col
      dsimp only
      rw [hEq ch r col]
      exact hNorm v (List.mem_cons_self ..) tVal hEnv _
    · exact coreConcatInputs_normed hRest (fun w hw => hNorm w (List.mem_cons_of_mem _ hw)) elem hmem'
  | [], _ :: _, _, h, _, _, _ | [], [], _ :: _, h, _, _, _
  | _ :: _, [], _, h, _, _, _ | _ :: _, _ :: _, [], h, _, _, _ => False.elim h

private theorem coreMatmulJoinInputs_normed {cEnv : Env UInt16} {heads n : Nat} :
    ∀ {vs : List ValueId} {ms : List Nat}
      {ts : List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n })},
      CoreMatmulJoinInputs cEnv heads n vs ms ts →
      (∀ v ∈ vs, ∀ t, cEnv v = some t → ∀ idx, neNorm (t.data idx) = t.data idx) →
      ∀ elem ∈ ts, ∀ ch r col, neNorm (elem.2 ch r col) = elem.2 ch r col
  | [], [], [], _, _, _, h => by cases h
  | v :: vs, mi :: ms, ⟨mi', t⟩ :: ts, ⟨_, ⟨tVal, hsh, hEnv, hEq⟩, hRest⟩, hNorm, elem, hmem => by
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · intro ch r col
      dsimp only
      rw [hEq ch r col]
      exact hNorm v (List.mem_cons_self ..) tVal hEnv _
    · exact coreMatmulJoinInputs_normed hRest (fun w hw => hNorm w (List.mem_cons_of_mem _ hw)) elem hmem'
  | [], _ :: _, _, h, _, _, _ | [], [], _ :: _, h, _, _, _
  | _ :: _, [], _, h, _, _, _ | _ :: _, _ :: _, [], h, _, _, _ => False.elim h

private theorem coreNodes_normed_of_dagNodesNormOk
    {cEnvExt : Env UInt16} {allNodes : List DagAneNode}
    (hAllSat : ∀ cn ∈ allNodes, CoreNodeSatisfied cEnvExt cn)
    (hAllSyn : ∀ cn ∈ allNodes, CoreNodeSynOk allNodes cn) :
    ∀ {normed : List ValueId} {rest : List DagAneNode},
      dagNodesNormOk normed rest = true →
      (∀ cn ∈ rest, cn ∈ allNodes) →
      (∀ v ∈ normed, ∀ t, cEnvExt v = some t → ∀ idx, neNorm (t.data idx) = t.data idx) →
      ∀ cn ∈ rest,
        match cn with
        | .transpose _ outId _ _ perm =>
          perm ≠ #[0, 1, 2, 3] → ∀ t, cEnvExt outId = some t → ∀ idx, neNorm (t.data idx) = t.data idx
        | _ => True
  | _, [], _, _, _ => fun _ h => by cases h
  | normed, nd :: rest, hNormOk, hSub, hNormed => by
    have hMemNd : nd ∈ allNodes := hSub nd (List.mem_cons_self ..)
    have hSubRest : ∀ cn ∈ rest, cn ∈ allNodes := fun cn hcn => hSub cn (List.mem_cons_of_mem _ hcn)
    have hSatNd := hAllSat nd hMemNd
    have hSynNd := hAllSyn nd hMemNd
    have hExtend : ∀ (outId : ValueId)
        (hOutN : ∀ t, cEnvExt outId = some t → ∀ idx, neNorm (t.data idx) = t.data idx),
        ∀ v ∈ outId :: normed, ∀ t, cEnvExt v = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
      intro outId hOutN v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact hOutN
      · exact hNormed v hv'
    cases nd with
    | unary cIn cOut dims op =>
      unfold dagNodesNormOk at hNormOk
      have hOutN : ∀ t, cEnvExt cOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
        intro t ht
        rcases hSatNd with ⟨txVal, tyVal, hx, hy, _, hTy, hPix⟩
        have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
        exact tensorValNormed_of_logical hy fun ch r col => by rw [hPix ch r col]; exact neNorm_evalDagUnaryOp hSynNd _
      have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk hSubRest (hExtend cOut hOutN)
      intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
      · trivial
      · exact ih cn hrest
    | binary cX cZ cOut xD zD outD peBin rev =>
      unfold dagNodesNormOk at hNormOk
      have hOutN : ∀ t, cEnvExt cOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
        intro t ht
        rcases hSatNd with ⟨_, txVal, tzVal, tyVal, hx, hz, hy, hbx, hbz, _, _, hTy, hPix⟩
        have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
        exact tensorValNormed_of_logical hy fun ch r col => by rw [hPix ch r col]; exact neNorm_peF16Binary _ _ _
      have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk hSubRest (hExtend cOut hOutN)
      intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
      · trivial
      · exact ih cn hrest
    | neConv cIn cOut inD outD kh kw sy sx pt pl isDw weights bias? act hx' vy' ep' =>
      unfold dagNodesNormOk at hNormOk
      have hOutN : ∀ t, cEnvExt cOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
        intro t ht
        rcases hx' with _ | _ | _ <;> rcases vy' with _ | _ | _ <;> rcases ep' with _ | _
        all_goals try exact False.elim hSatNd
        rcases hSatNd with ⟨effBias?, _, txVal, tyVal, hx, hy, _, hTy, hPix⟩
        have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
        exact tensorValNormed_of_logical hy fun ch r col => by
          rw [hPix ch r col]; exact neNorm_convActDesc hSynNd (neNorm_q15ToFp16 _)
      have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk hSubRest (hExtend cOut hOutN)
      intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
      · trivial
      · exact ih cn hrest
    | neConvQuant cIn cOut inD outD kh kw pt pl qWeights bias? act =>
      unfold dagNodesNormOk at hNormOk
      have hOutN : ∀ t, cEnvExt cOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
        intro t ht
        rcases hSatNd with ⟨txVal, tyVal, hx, hy, _, hTy, hEvQ⟩
        have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
        exact tensorValNormed_of_logical hy fun ch r col =>
          neNorm_evalNeConvQuantTensor hSynNd hEvQ ch r col
      have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk hSubRest (hExtend cOut hOutN)
      intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
      · trivial
      · exact ih cn hrest
    | pePool cIn cOut inD outD kh kw sy sx pt pl kind =>
      unfold dagNodesNormOk at hNormOk
      have hOutN : ∀ t, cEnvExt cOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
        intro t ht
        rcases hSatNd with ⟨txVal, tyVal, hx, hy, _, hTy, hPix⟩
        have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
        exact tensorValNormed_of_logical hy fun ch r col => by rw [hPix ch r col]; exact neNorm_evalPePoolPixel ..
      have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk hSubRest (hExtend cOut hOutN)
      intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
      · trivial
      · exact ih cn hrest
    | nePool cIn cOut inD outD kh kw sy sx pt pl kind =>
      unfold dagNodesNormOk at hNormOk
      have hOutN : ∀ t, cEnvExt cOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
        intro t ht
        rcases hSatNd with ⟨txVal, tyVal, hx, hy, _, hTy, hPix⟩
        have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
        exact tensorValNormed_of_logical hy fun ch r col => by rw [hPix ch r col]; exact neNorm_evalNePoolPixel ..
      have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk hSubRest (hExtend cOut hOutN)
      intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
      · trivial
      · exact ih cn hrest
    | peReduce cIn cOut inD outD rc rh kind =>
      unfold dagNodesNormOk at hNormOk
      have hOutN : ∀ t, cEnvExt cOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
        intro t ht
        rcases hSatNd with ⟨txVal, tyVal, hx, hy, _, hTy, hPix⟩
        have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
        exact tensorValNormed_of_logical hy fun ch r col => by rw [hPix ch r col]; exact neNorm_evalPeReduceCell ..
      have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk hSubRest (hExtend cOut hOutN)
      intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
      · trivial
      · exact ih cn hrest
    | neChannelReduce cIn cOut inD outD kind =>
      unfold dagNodesNormOk at hNormOk
      have hOutN : ∀ t, cEnvExt cOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
        intro t ht
        rcases hSatNd with ⟨txVal, tyVal, hx, hy, _, hTy, hPix⟩
        have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
        exact tensorValNormed_of_logical hy fun ch r col => by rw [hPix ch r col]; exact neNorm_evalNeChannelReducePixel ..
      have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk hSubRest (hExtend cOut hOutN)
      intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
      · trivial
      · exact ih cn hrest
    | cSlice cIn cOut inD outD cStart =>
      unfold dagNodesNormOk at hNormOk
      dsimp only at hNormOk
      have hNormed' : ∀ v ∈ (if normed.contains cIn then cOut :: normed else normed),
          ∀ t, cEnvExt v = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
        by_cases hc : normed.contains cIn = true
        · simp only [hc, ↓reduceIte]
          apply hExtend cOut
          intro t ht
          rcases hSatNd with ⟨_, _, _, txVal, tyVal, hx, hy, hTx, hTy, hPix⟩
          have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
          have hInMem : cIn ∈ normed := List.contains_iff_mem.mp hc
          exact tensorValNormed_of_logical hy fun ch r col => by
            rw [hPix ch r col]; exact hNormed cIn hInMem txVal hTx _
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hNormed
      have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk hSubRest hNormed'
      intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
      · trivial
      · exact ih cn hrest
    | cConcat cInIds cOut cInD outD =>
      unfold dagNodesNormOk at hNormOk
      dsimp only at hNormOk
      have hNormed' : ∀ v ∈ (if cInIds.all (normed.contains ·) then cOut :: normed else normed),
          ∀ t, cEnvExt v = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
        by_cases hc : cInIds.all (normed.contains ·) = true
        · simp only [hc, ↓reduceIte]
          apply hExtend cOut
          intro t ht
          rcases hSatNd with ⟨tyVal, hy, ts, hTy, hCci, hPix⟩
          have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
          have hInN : ∀ v ∈ cInIds, ∀ tv, cEnvExt v = some tv → ∀ idx, neNorm (tv.data idx) = tv.data idx := fun v hv =>
            hNormed v (List.contains_iff_mem.mp (List.all_eq_true.mp hc v hv))
          exact tensorValNormed_of_logical hy fun ch r col => by
            rw [hPix ch r col]; exact neNorm_evalConcatPixel (coreConcatInputs_normed hCci hInN) _ _ _
        · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hNormed
      have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk hSubRest hNormed'
      intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
      · trivial
      · exact ih cn hrest
    | slice4D cIn cOut inD outD c0 h0 w0 cStep hStep =>
      unfold dagNodesNormOk at hNormOk
      simp only [Bool.and_eq_true] at hNormOk
      have hInMem : cIn ∈ normed := List.contains_iff_mem.mp hNormOk.1
      have hOutN : ∀ t, cEnvExt cOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
        intro t ht
        rcases hSatNd with ⟨_, _, _, txVal, tyVal, hx, hy, hTx, hTy, hPix⟩
        have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
        exact tensorValNormed_of_logical hy fun ch r col => by
          rw [hPix ch r col]; exact hNormed cIn hInMem txVal hTx _
      have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk.2 hSubRest (hExtend cOut hOutN)
      intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
      · trivial
      · exact ih cn hrest
    | hwConcat cInIds cOut cInD outD axis =>
      unfold dagNodesNormOk at hNormOk
      simp only [Bool.and_eq_true] at hNormOk
      have hInN : ∀ v ∈ cInIds, ∀ tv, cEnvExt v = some tv → ∀ idx, neNorm (tv.data idx) = tv.data idx := fun v hv =>
        hNormed v (List.contains_iff_mem.mp (List.all_eq_true.mp hNormOk.1 v hv))
      have hOutN : ∀ t, cEnvExt cOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
        intro t ht
        rcases hSatNd with ⟨tyVal, hy, ts, hTy, hCci, hPix⟩
        have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
        exact tensorValNormed_of_logical hy fun ch r col => by
          rw [hPix ch r col]; exact neNorm_evalHwConcatPixel (coreConcatInputs_normed hCci hInN) _ _ _ _
      have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk.2 hSubRest (hExtend cOut hOutN)
      intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
      · trivial
      · exact ih cn hrest
    | reshape cIn cOut inD outD applyNorm =>
      cases applyNorm with
      | true =>
        unfold dagNodesNormOk at hNormOk
        have hOutN : ∀ t, cEnvExt cOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
          intro t ht
          rcases hSatNd with ⟨_, _, txVal, tyVal, hx, hy, _, hTy, hPix⟩
          have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
          exact tensorValNormed_of_logical hy fun ch r col => by
            have hP := hPix ch r col
            simp only [↓reduceIte] at hP
            rw [hP]; exact neNorm_neNorm _
        have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk hSubRest (hExtend cOut hOutN)
        intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
        · trivial
        · exact ih cn hrest
      | false =>
        unfold dagNodesNormOk at hNormOk
        by_cases hId : (inD == outD) = true
        · simp only [hId, ↓reduceIte] at hNormOk
          have hNormed' : ∀ v ∈ (if normed.contains cIn then cOut :: normed else normed),
              ∀ t, cEnvExt v = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
            by_cases hc : normed.contains cIn = true
            · simp only [hc, ↓reduceIte]
              apply hExtend cOut
              intro t ht
              rcases hSatNd with ⟨_, _, txVal, tyVal, hx, hy, hTx, hTy, hPix⟩
              have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
              have hInMem : cIn ∈ normed := List.contains_iff_mem.mp hc
              exact tensorValNormed_of_logical hy fun ch r col => by
                have hP := hPix ch r col; simp only [Bool.false_eq_true, ↓reduceIte] at hP
                rw [hP]; exact hNormed cIn hInMem txVal hTx _
            · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hNormed
          have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk hSubRest hNormed'
          intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
          · trivial
          · exact ih cn hrest
        · simp only [hId, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hNormOk
          have hInMem : cIn ∈ normed := List.contains_iff_mem.mp hNormOk.1
          have hOutN : ∀ t, cEnvExt cOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
            intro t ht
            rcases hSatNd with ⟨_, _, txVal, tyVal, hx, hy, hTx, hTy, hPix⟩
            have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
            exact tensorValNormed_of_logical hy fun ch r col => by
              have hP := hPix ch r col; simp only [Bool.false_eq_true, ↓reduceIte] at hP
              rw [hP]; exact hNormed cIn hInMem txVal hTx _
          have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk.2 hSubRest (hExtend cOut hOutN)
          intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
          · trivial
          · exact ih cn hrest
    | transpose cIn cOut inD outD perm =>
      unfold dagNodesNormOk at hNormOk
      by_cases hId : (perm == #[0, 1, 2, 3]) = true
      · simp only [hId, ↓reduceIte] at hNormOk
        have hPermEq : perm = #[0, 1, 2, 3] := beq_iff_eq.mp hId
        have hNormed' : ∀ v ∈ (if normed.contains cIn then cOut :: normed else normed),
            ∀ t, cEnvExt v = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
          by_cases hc : normed.contains cIn = true
          · simp only [hc, ↓reduceIte]
            apply hExtend cOut
            intro t ht
            rcases hSatNd with ⟨txVal, tyVal, hx, hy, hTx, hTy, hPix⟩
            have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
            have hInMem : cIn ∈ normed := List.contains_iff_mem.mp hc
            exact tensorValNormed_of_logical hy fun ch r col => by
              rw [hPix ch r col]
              split
              · exact hNormed cIn hInMem txVal hTx _
              · rfl
          · simp only [hc, Bool.false_eq_true, ↓reduceIte]; exact hNormed
        have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk hSubRest hNormed'
        intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
        · intro hne; exact absurd hPermEq hne
        · exact ih cn hrest
      · simp only [hId, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hNormOk
        have hInMem : cIn ∈ normed := List.contains_iff_mem.mp hNormOk.1
        have hOutN : ∀ t, cEnvExt cOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
          intro t ht
          rcases hSatNd with ⟨txVal, tyVal, hx, hy, hTx, hTy, hPix⟩
          have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
          exact tensorValNormed_of_logical hy fun ch r col => by
            rw [hPix ch r col]
            split
            · exact hNormed cIn hInMem txVal hTx _
            · rfl
        have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk.2 hSubRest (hExtend cOut hOutN)
        intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
        · intro _; exact hOutN
        · exact ih cn hrest
    | matmulTr cIn cOut heads rows cols =>
      unfold dagNodesNormOk at hNormOk
      have hOutN : ∀ t, cEnvExt cOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
        intro t ht
        rcases hSatNd with ⟨_, txVal, tyVal, hx, hy, _, hTy, hPix⟩
        have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
        exact @tensorValNormed_of_logical { c := heads * cols, h := 1, w := rows } t hy fun ch r col => by
          rw [hPix ch r col]; exact neNorm_neNorm _
      have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk hSubRest (hExtend cOut hOutN)
      intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
      · trivial
      · exact ih cn hrest
    | neMatmul cA cB cOut heads m k n m0 totalM scaleBits =>
      unfold dagNodesNormOk at hNormOk
      have hOutN : ∀ t, cEnvExt cOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
        intro t ht
        rcases hSatNd with ⟨_, taVal, tbVal, tyVal, ha, hb, hy, _, _, hTy, hPix⟩
        have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
        exact @tensorValNormed_of_logical { c := heads * m, h := 1, w := n } t hy fun ch r col => by
          rw [hPix ch r col]; exact neNorm_evalNeMatmulCell ..
      have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk hSubRest (hExtend cOut hOutN)
      intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
      · trivial
      · exact ih cn hrest
    | matmulJoin cIns cOut heads totalM n sliceMs =>
      unfold dagNodesNormOk at hNormOk
      have hInN : ∀ v ∈ cIns, ∀ tv, cEnvExt v = some tv → ∀ idx, neNorm (tv.data idx) = tv.data idx := by
        intro v hv tv htv
        obtain ⟨a, b, hh, mm, kk, nn, m0, tm, sc, hmem⟩ := hSynNd v hv
        rcases hAllSat _ hmem with ⟨_, taVal, tbVal, tyVal, ha, hb, hy, _, _, hTy, hPix⟩
        have hEq := Option.some.inj (htv.symm.trans hTy); subst hEq
        exact @tensorValNormed_of_logical { c := hh * mm, h := 1, w := nn } tv hy fun ch r col => by
          rw [hPix ch r col]; exact neNorm_evalNeMatmulCell ..
      have hOutN : ∀ t, cEnvExt cOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
        intro t ht
        rcases hSatNd with ⟨_, tyVal, hy, ts, hTy, hCmi, hPix⟩
        have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
        exact @tensorValNormed_of_logical { c := heads * totalM, h := 1, w := n } t hy fun ch r col => by
          rw [hPix ch r col]; exact neNorm_evalMatmulJoinPixel (coreMatmulJoinInputs_normed hCmi hInN) _ _ _
      have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk hSubRest (hExtend cOut hOutN)
      intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
      · trivial
      · exact ih cn hrest
    | constAnchor cIn cOut inD =>
      unfold dagNodesNormOk at hNormOk
      have hOutN : ∀ t, cEnvExt cOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
        intro t ht
        rcases hSatNd with ⟨_, _, _, txVal, tyVal, hx, hy, _, hTy, hPix⟩
        have hEq := Option.some.inj (ht.symm.trans hTy); subst hEq
        exact @tensorValNormed_of_logical { c := 1, h := 1, w := 1 } t hy fun ch r col => by
          rw [hPix ch r col]; exact neNorm_neNorm _
      have ih := coreNodes_normed_of_dagNodesNormOk hAllSat hAllSyn hNormOk hSubRest (hExtend cOut hOutN)
      intro cn hcn; rcases List.mem_cons.mp hcn with rfl | hrest
      · trivial
      · exact ih cn hrest

private theorem dagNodesNormOk_of_dagNormFreeAux_append
    {outIds : List ValueId} {tail : List DagAneNode} :
    ∀ {normed : List ValueId} {nodes : List DagAneNode},
      dagNormFreeAux normed outIds (nodes ++ tail) = true →
      dagNodesNormOk normed nodes = true
  | _, [], _ => rfl
  | normed, nd :: rest, h => by
    simp only [List.cons_append] at h
    cases nd with
    | reshape inId outId inD outD applyNorm =>
      cases applyNorm with
      | true =>
        unfold dagNormFreeAux at h; unfold dagNodesNormOk
        exact dagNodesNormOk_of_dagNormFreeAux_append h
      | false =>
        unfold dagNormFreeAux at h; unfold dagNodesNormOk
        by_cases hId : (inD == outD) = true
        · simp only [hId, ↓reduceIte] at h ⊢
          exact dagNodesNormOk_of_dagNormFreeAux_append h
        · simp only [hId, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, dagNodesNormOk_of_dagNormFreeAux_append h.2⟩
    | transpose inId outId inD outD perm =>
      unfold dagNormFreeAux at h; unfold dagNodesNormOk
      by_cases hId : (perm == #[0, 1, 2, 3]) = true
      · simp only [hId, ↓reduceIte] at h ⊢
        exact dagNodesNormOk_of_dagNormFreeAux_append h
      · simp only [hId, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h ⊢
        exact ⟨h.1, dagNodesNormOk_of_dagNormFreeAux_append h.2⟩
    | cSlice inId outId inD outD cStart =>
      unfold dagNormFreeAux at h; unfold dagNodesNormOk
      simp only [Bool.and_eq_true] at h
      simp only [h.1, ↓reduceIte]
      exact dagNodesNormOk_of_dagNormFreeAux_append h.2
    | cConcat inIds outId inD outD =>
      unfold dagNormFreeAux at h; unfold dagNodesNormOk
      simp only [Bool.and_eq_true] at h
      simp only [h.1, ↓reduceIte]
      exact dagNodesNormOk_of_dagNormFreeAux_append h.2
    | slice4D inId outId inD outD c0 h0 w0 cS hS =>
      unfold dagNormFreeAux at h; unfold dagNodesNormOk
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, dagNodesNormOk_of_dagNormFreeAux_append h.2⟩
    | hwConcat inIds outId inD outD ax =>
      unfold dagNormFreeAux at h; unfold dagNodesNormOk
      simp only [Bool.and_eq_true] at h ⊢
      exact ⟨h.1, dagNodesNormOk_of_dagNormFreeAux_append h.2⟩
    | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | neConvQuant _ _ _ _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _
    | nePool _ _ _ _ _ _ _ _ _ _ _ | peReduce _ _ _ _ _ _ _
    | neChannelReduce _ _ _ _ _ | matmulTr _ _ _ _ _ | neMatmul _ _ _ _ _ _ _ _ _ _
    | matmulJoin _ _ _ _ _ _ | constAnchor _ _ _ =>
      unfold dagNormFreeAux at h; unfold dagNodesNormOk
      exact dagNodesNormOk_of_dagNormFreeAux_append h

private theorem dagNodesNormOk_of_dagNodesAllCovered :
    ∀ {normed : List ValueId} {nodes : List DagAneNode},
      dagNodesAllCovered normed nodes = true →
      dagNodesNormOk normed nodes = true
  | _, [], _ => rfl
  | normed, nd :: rest, h => by
    unfold dagNodesAllCovered at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨hIn, hRest⟩
    have ih := dagNodesNormOk_of_dagNodesAllCovered hRest
    cases nd with
    | reshape inId outId inD outD applyNorm =>
      cases applyNorm with
      | true => unfold dagNodesNormOk; exact ih
      | false =>
        simp only [DagAneNode.inIds, List.all_cons, List.all_nil, Bool.and_true] at hIn
        unfold dagNodesNormOk
        by_cases hId : (inD == outD) = true
        · simp only [hId, hIn, ↓reduceIte]; exact ih
        · simp only [hId, Bool.false_eq_true, ↓reduceIte, hIn, Bool.true_and]; exact ih
    | transpose inId outId inD outD perm =>
      simp only [DagAneNode.inIds, List.all_cons, List.all_nil, Bool.and_true] at hIn
      unfold dagNodesNormOk
      by_cases hId : (perm == #[0, 1, 2, 3]) = true
      · simp only [hId, hIn, ↓reduceIte]; exact ih
      · simp only [hId, Bool.false_eq_true, ↓reduceIte, hIn, Bool.true_and]; exact ih
    | cSlice inId outId inD outD cStart =>
      simp only [DagAneNode.inIds, List.all_cons, List.all_nil, Bool.and_true] at hIn
      unfold dagNodesNormOk; simp only [hIn, ↓reduceIte]; exact ih
    | cConcat inIds outId inD outD =>
      simp only [DagAneNode.inIds] at hIn
      unfold dagNodesNormOk; simp only [hIn, ↓reduceIte]; exact ih
    | slice4D inId outId inD outD c0 h0 w0 cS hS =>
      simp only [DagAneNode.inIds, List.all_cons, List.all_nil, Bool.and_true] at hIn
      unfold dagNodesNormOk; simp only [hIn, Bool.true_and]; exact ih
    | hwConcat inIds outId inD outD ax =>
      simp only [DagAneNode.inIds] at hIn
      unfold dagNodesNormOk; simp only [hIn, Bool.true_and]; exact ih
    | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | neConvQuant _ _ _ _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _
    | nePool _ _ _ _ _ _ _ _ _ _ _ | peReduce _ _ _ _ _ _ _
    | neChannelReduce _ _ _ _ _ | matmulTr _ _ _ _ _ | neMatmul _ _ _ _ _ _ _ _ _ _
    | matmulJoin _ _ _ _ _ _ | constAnchor _ _ _ =>
      unfold dagNodesNormOk; exact ih

private theorem isOversizedTranspose_ne_id {inDims : TensorDims} {perm : Array Nat}
    (h : isOversizedTranspose inDims perm = true) : perm ≠ #[0, 1, 2, 3] := by
  intro heq; subst heq
  unfold isOversizedTranspose at h
  cases hp : planTransposeViewCopy { n := 1, c := inDims.c, h := inDims.h, w := inDims.w } #[0, 1, 2, 3] with
  | none => simp [hp] at h
  | some p =>
    rcases p with ⟨y, cp⟩
    simp only [hp] at h
    unfold planTransposeViewCopy at hp
    by_cases hc1 : ({ n := 1, c := inDims.c, h := inDims.h, w := inDims.w : Vane.View.Shape4D }.n != 1 ||
        inDims.c == 0 || inDims.h == 0 || inDims.w == 0 ||
        inDims.c > Vane.Binary.maxU32Nat || inDims.h > 65535 || inDims.w > 65535 ||
        (#[0, 1, 2, 3] : Array Nat).size != 4 || (#[0, 1, 2, 3] : Array Nat)[0]! != 0 ||
        !isValidPerm #[0, 1, 2, 3]) = true
    · rw [ite_eq_left_of_eq_true (h := eq_true hc1)] at hp; cases hp
    · rw [ite_eq_right_of_eq_false (h := eq_false hc1)] at hp
      dsimp only at hp
      let xSh : Vane.View.Shape4D := { n := 1, c := inDims.c, h := inDims.h, w := inDims.w }
      let y0 : Vane.View.Shape4D := {
        n := 1
        c := xSh.toArray[(#[0, 1, 2, 3] : Array Nat)[1]!]!
        h := xSh.toArray[(#[0, 1, 2, 3] : Array Nat)[2]!]!
        w := xSh.toArray[(#[0, 1, 2, 3] : Array Nat)[3]!]!
      }
      by_cases hc2 : (y0.c == 0 || y0.h == 0 || y0.w == 0 ||
          y0.c > Vane.Binary.maxU32Nat || y0.h > 65535 || y0.w > 65535) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hc2)] at hp; cases hp
      · rw [ite_eq_right_of_eq_false (h := eq_false hc2)] at hp
        have hp3 : (((#[0, 1, 2, 3] : Array Nat)[3]! == 3) || (inDims.w == 1 && y0.w == 1)) = true := by
          have h3 : ((#[0, 1, 2, 3] : Array Nat)[3]! == 3) = true := rfl
          rw [h3]; rfl
        rw [ite_eq_left_of_eq_true (h := eq_true hp3)] at hp
        simp only [Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨_, rfl⟩
        simp at h

private theorem resolveCoreOutputs_satisfies
    {synthBase : ValueId} {env0 sEnvFinal : CoreShapeEnv}
    {aEnv : CoreAliasEnv} {cNodes : List DagAneNode} {cEnvFinal : Env UInt16}
    (hShapeLt : ∀ p ∈ sEnvFinal, p.1 < synthBase)
    (hTyped : CoreEnvTyped sEnvFinal cEnvFinal)
    (hAlias : CoreAliasEnvValid sEnvFinal aEnv cEnvFinal)
    (hOversizedN : ∀ rOut, rOut < synthBase → isOversizedTransposeProducer cNodes rOut = true →
      ∀ t, cEnvFinal rOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx) :
    ∀ {nextId nextIdFinal : ValueId} {rawOuts : List ValueId}
      {copyNodes : List DagAneNode} {outs : List DagAneOutput} {cEnvExt : Env UInt16},
      synthBase ≤ nextId →
      (∀ v < synthBase, cEnvExt v = cEnvFinal v) →
      resolveCoreOutputs env0 sEnvFinal aEnv cNodes nextId rawOuts = some (copyNodes, outs, nextIdFinal) →
      ∃ cEnvExtOut : Env UInt16,
        nextId ≤ nextIdFinal ∧
        (∀ v < nextId, cEnvExtOut v = cEnvExt v) ∧
        (∀ cn ∈ copyNodes, CoreNodeSatisfied cEnvExtOut cn) ∧
        outs.length = rawOuts.length ∧
        ∀ (k : Nat) (hk1 : k < outs.length) (hk2 : k < rawOuts.length),
          ∃ (cOutVal yVal : TensorVal UInt16)
            (hOutLog : logicalToDims? cOutVal.shape = some outs[k].dims)
            (hyLog : logicalToDims? yVal.shape = some outs[k].dims),
            cEnvExtOut outs[k].id = some cOutVal ∧
            cEnvFinal rawOuts[k] = some yVal ∧
            ∀ (ch : Fin outs[k].dims.c) (r : Fin outs[k].dims.h) (col : Fin outs[k].dims.w),
              tensorValToTensorLogical outs[k].dims cOutVal hOutLog ch r col =
                tensorValToTensorLogical outs[k].dims yVal hyLog ch r col
  | nextId, nextIdFinal, [], copyNodes, outs, cEnvExt, _, _, hRes => by
    cases hRes
    exact ⟨cEnvExt, Nat.le_refl _, fun _ _ => rfl, fun _ hm => (by cases hm), rfl, fun _ hk1 _ => (by cases hk1)⟩
  | nextId, nextIdFinal, outId :: rest, copyNodes, outs, cEnvExt, hBaseLe, hExtAgree, hRes => by
    unfold resolveCoreOutputs at hRes
    cases hLu : lookupLogicalShape sEnvFinal outId with
    | none => simp [hLu] at hRes
    | some entry =>
      rcases entry with ⟨outLog, d⟩
      simp only [hLu] at hRes
      split at hRes
      · cases hRes
      · obtain ⟨rLogSh, hRSh, hRFn⟩ := hAlias.2 outId outLog d hLu
        obtain ⟨tVal, hOutEnv, _, hOutLog⟩ := hTyped outId outLog d hLu
        obtain ⟨rxVal, hrxLog, hrxEnv, hRPix⟩ := hRFn tVal hOutLog hOutEnv
        have hRLt : resolveAlias aEnv outId < synthBase := by
          obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hRSh
          rw [← hpid]; exact hShapeLt p hp
        by_cases hNeed : isOversizedTransposeProducer cNodes (resolveAlias aEnv outId) = true
        · simp only [hNeed, ↓reduceIte] at hRes
          cases hRest : resolveCoreOutputs env0 sEnvFinal aEnv cNodes (nextId + 1) rest with
          | none => simp [hRest] at hRes
          | some triple =>
            rcases triple with ⟨copyRest, outsRest, nidF⟩
            simp only [hRest, Option.some.injEq, Prod.mk.injEq] at hRes
            rcases hRes with ⟨rfl, rfl, rfl⟩
            let cEnvExt1 := Env.set cEnvExt nextId rxVal
            have hAgree1 : ∀ v < synthBase, cEnvExt1 v = cEnvFinal v := fun v hv => by
              dsimp only [cEnvExt1]; unfold Env.set
              rw [beq_false_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le hv hBaseLe))]
              exact hExtAgree v hv
            obtain ⟨cEnvExtOut, hLeRest, hPresRest, hSatRest, hLenRest, hEachRest⟩ :=
              resolveCoreOutputs_satisfies hShapeLt hTyped hAlias hOversizedN
                (Nat.le_trans hBaseLe (Nat.le_succ _)) hAgree1 hRest
            have hPres0 : ∀ v < nextId, cEnvExtOut v = cEnvExt v := fun v hv => by
              rw [hPresRest v (Nat.lt_succ_of_lt hv)]
              dsimp only [cEnvExt1]; unfold Env.set
              simp [beq_false_of_ne (Nat.ne_of_lt hv)]
            have hNextVal : cEnvExtOut nextId = some rxVal := by
              rw [hPresRest nextId (Nat.lt_succ_self _)]
              simp [cEnvExt1, Env.set]
            have hROutExt : cEnvExtOut (resolveAlias aEnv outId) = some rxVal := by
              rw [hPres0 _ (Nat.lt_of_lt_of_le hRLt hBaseLe), hExtAgree _ hRLt, hrxEnv]
            refine ⟨cEnvExtOut, Nat.le_trans (Nat.le_succ _) hLeRest, hPres0, ?_, by simp [hLenRest], ?_⟩
            · intro cn hcn
              rcases List.mem_cons.mp hcn with rfl | hcn'
              · refine ⟨rxVal, rxVal, hrxLog, hrxLog, hROutExt, hNextVal, fun ch r col => ?_⟩
                change tensorValToTensorLogical d rxVal hrxLog ch r col =
                  neNorm (tensorValToTensorLogical d rxVal hrxLog ch r col)
                exact (hOversizedN _ hRLt hNeed rxVal hrxEnv _).symm
              · exact hSatRest cn hcn'
            · intro k hk1 hk2
              cases k with
              | zero => exact ⟨rxVal, tVal, hrxLog, hOutLog, hNextVal, hOutEnv, hRPix⟩
              | succ k' => exact hEachRest k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)
        · simp only [hNeed, Bool.false_eq_true, ↓reduceIte] at hRes
          cases hRest : resolveCoreOutputs env0 sEnvFinal aEnv cNodes nextId rest with
          | none => simp [hRest] at hRes
          | some triple =>
            rcases triple with ⟨copyRest, outsRest, nidF⟩
            simp only [hRest, Option.some.injEq, Prod.mk.injEq] at hRes
            rcases hRes with ⟨rfl, rfl, rfl⟩
            obtain ⟨cEnvExtOut, hLeRest, hPresRest, hSatRest, hLenRest, hEachRest⟩ :=
              resolveCoreOutputs_satisfies hShapeLt hTyped hAlias hOversizedN hBaseLe hExtAgree hRest
            refine ⟨cEnvExtOut, hLeRest, hPresRest, hSatRest, by simp [hLenRest], ?_⟩
            intro k hk1 hk2
            cases k with
            | zero =>
              dsimp only [List.getElem_cons_zero]
              have hROutExt : cEnvExtOut (resolveAlias aEnv outId) = some rxVal := by
                rw [hPresRest _ (Nat.lt_of_lt_of_le hRLt hBaseLe), hExtAgree _ hRLt, hrxEnv]
              exact ⟨rxVal, tVal, hrxLog, hOutLog, hROutExt, hOutEnv, hRPix⟩
            | succ k' => exact hEachRest k' (Nat.lt_of_succ_lt_succ hk1) (Nat.lt_of_succ_lt_succ hk2)

private theorem tensorValToTensorLogical_dim_eq {d1 d2 : TensorDims} (hD : d1 = d2)
    (v : TensorVal UInt16) (h1 : logicalToDims? v.shape = some d1) (h2 : logicalToDims? v.shape = some d2)
    (ch : Fin d2.c) (r : Fin d2.h) (col : Fin d2.w) :
    tensorValToTensorLogical d1 v h1 ⟨ch.val, hD ▸ ch.isLt⟩ ⟨r.val, hD ▸ r.isLt⟩ ⟨col.val, hD ▸ col.isLt⟩ =
      tensorValToTensorLogical d2 v h2 ch r col := by
  subst hD; rfl

private theorem inputShapesMatch_lift (env : Env UInt16) :
    ∀ ins, inputShapesMatch (liftFp16Env env) ins = inputShapesMatch env ins
  | [] => rfl
  | (v, _, _) :: rest => by
    unfold inputShapesMatch
    cases hv : env v with
    | none => simp [liftFp16Env, hv]
    | some t =>
      simp only [liftFp16Env, hv, Option.map_some, liftFp16Tensor]
      rw [inputShapesMatch_lift env rest]

private theorem lookupAll_unlift_eq {qEnv : Env CoreQuantScalar} :
    ∀ {vs : List ValueId} {qVals : List (TensorVal CoreQuantScalar)} {ys : List (TensorVal UInt16)},
      lookupAll qEnv vs = some qVals →
      unliftFp16Tensors? qVals = some ys →
      lookupAll (unliftFp16Env qEnv) vs = some ys
  | [], [], [], _, _ => rfl
  | v :: vs, qv :: qvs, y :: ys, hlu, hunl => by
    unfold lookupAll at hlu ⊢
    unfold unliftFp16Tensors? at hunl
    cases hqv : qEnv v with
    | none => simp [hqv] at hlu
    | some tv =>
      cases hlr : lookupAll qEnv vs with
      | none => simp [hqv, hlr] at hlu
      | some rest =>
        simp only [hqv, hlr, Option.some.injEq, List.cons.injEq] at hlu
        rcases hlu with ⟨rfl, rfl⟩
        cases hu : unliftFp16Tensor? tv with
        | none => simp [hu] at hunl
        | some u =>
          cases hur : unliftFp16Tensors? rest with
          | none => simp [hu, hur] at hunl
          | some us =>
            simp only [hu, hur, Option.some.injEq, List.cons.injEq] at hunl
            rcases hunl with ⟨rfl, rfl⟩
            simp [unliftFp16Env, hqv, hu, lookupAll_unlift_eq hlr hur]
  | [], _ :: _, _, h, _ => by simp [lookupAll] at h
  | v :: vs, [], _, h, _ => by
    unfold lookupAll at h
    cases h1 : qEnv v <;> cases h2 : lookupAll qEnv vs <;> simp [h1, h2] at h
  | _, [], _ :: _, _, h => by simp [unliftFp16Tensors?] at h
  | _, t :: ts, [], _, h => by
    unfold unliftFp16Tensors? at h
    cases h1 : unliftFp16Tensor? t <;> cases h2 : unliftFp16Tensors? ts <;> simp [h1, h2] at h

theorem evalCoreFp16Outputs_dce (g : SSAGraph CoreOp) (hwf : WellFormed g)
    (env : Env UInt16) (ys : List (TensorVal UInt16))
    (h : evalCoreFp16Outputs g env = some ys) :
    evalCoreFp16Outputs (dce g) env = some ys := by
  unfold evalCoreFp16Outputs at h ⊢
  cases hev : evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) with
  | none => simp [hev] at h
  | some qOuts =>
    simp only [hev, Option.bind_some] at h
    rw [evalGraph_dce coreFp16QuantSem g hwf (liftFp16Env env) qOuts hev]
    exact h

theorem evalCoreFp16Outputs_viewSimplify (g : SSAGraph CoreOp) (hwf : WellFormed g)
    (fuel : Nat) (env : Env UInt16) (ys : List (TensorVal UInt16))
    (h : evalCoreFp16Outputs g env = some ys) :
    evalCoreFp16Outputs (viewSimplify g fuel) env = some ys := by
  unfold evalCoreFp16Outputs at h ⊢
  cases hev : evalGraphOutputs coreFp16QuantSem g (liftFp16Env env) with
  | none => simp [hev] at h
  | some qOuts =>
    simp only [hev, Option.bind_some] at h
    have hvs := evalGraph_viewSimplify coreFp16QuantSem coreFp16QuantSem_viewLaw fuel
    rw [hvs.2 g hwf (liftFp16Env env) qOuts hev]
    exact h

private theorem validateCoreToAne_multi_sound_desc
    (g : SSAGraph CoreOp) (aneProg : AneProgram)
    (cdesc : MultiCoreDagDesc) (adesc : MultiDagAneDesc)
    (hExtCore : extractMultiCoreDag? g = some cdesc)
    (hExtAne : extractMultiDagAne? aneProg = some adesc)
    (hVal : validateCoreToAne g aneProg = .ok ()) :
    ∃ (hOutSz : adesc.outputs.size = cdesc.outputs.size)
      (hDims : ∀ oi : Fin cdesc.outputs.size,
        (adesc.outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims = cdesc.outputs[oi].dims)
      (_hNormImpl : adesc.needsInputNeNorm = true → cdesc.needsInputNeNorm = true),
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        (cdesc.needsInputNeNorm = true → EnvNeNorm env) →
        evalCoreFp16Outputs g env = some ysCore →
        ∃ (xs : adesc.Inputs)
          (hLen : ysCore.length = cdesc.outputs.size),
          (coreInputSurfacesLogicalList cdesc.inputs.toList cdesc.inputShapes.toList env).map List.toArray =
            some (adesc.inputSurfaces xs) ∧
          (EnvNonNaN env →
            ∀ (ii : Fin adesc.inputs.size)
              (ch : Fin adesc.inputs[ii].dims.c)
              (r : Fin adesc.inputs[ii].dims.h)
              (col : Fin adesc.inputs[ii].dims.w),
              isF16NaN (xs ii ch r col) = false) ∧
          (EnvNeNorm env →
            ∀ (ii : Fin adesc.inputs.size)
              (ch : Fin adesc.inputs[ii].dims.c)
              (r : Fin adesc.inputs[ii].dims.h)
              (col : Fin adesc.inputs[ii].dims.w),
              neNorm (xs ii ch r col) = xs ii ch r col) ∧
          ∀ (oi : Fin cdesc.outputs.size),
            let outSpec := cdesc.outputs[oi]
            let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
            ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
              ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                adesc.eval (extractMultiDagAne_valid hExtAne) xs
                  ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
                  ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
                  ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
                  ⟨col.val, (hDims oi).symm ▸ col.isLt⟩ =
                  yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                    flatIdx4D_lt_of_logicalToDims hsh ch r col⟩ := by
  unfold validateCoreToAne at hVal
  rw [hExtCore, hExtAne] at hVal
  dsimp only at hVal
  have hNormImpl : adesc.needsInputNeNorm = true → cdesc.needsInputNeNorm = true := by
    intro hA
    cases hC : cdesc.needsInputNeNorm with
    | true => rfl
    | false =>
      simp only [hC, hA, Bool.not_false, Bool.true_and, ↓reduceIte] at hVal
      cases hVal
  have hNormGuardFalse : (!cdesc.needsInputNeNorm && adesc.needsInputNeNorm) = false := by
    cases hC : cdesc.needsInputNeNorm <;> cases hA : adesc.needsInputNeNorm
    · rfl
    · exact absurd (hNormImpl hA) (by rw [hC]; decide)
    · rfl
    · rfl
  simp only [hNormGuardFalse, Bool.false_eq_true, ↓reduceIte] at hVal
  obtain ⟨rel0, hMatchIn, hRest1⟩ := except_bind_ok_c2a hVal
  obtain ⟨relFinal, hValNodes, hOutCheck⟩ := except_bind_ok_c2a hRest1
  have ⟨hOutLenList, hOutEach⟩ := checkOutputsRelated_props hOutCheck
  have hOutSz : adesc.outputs.size = cdesc.outputs.size := by
    simpa [Array.length_toList] using hOutLenList
  have hDims : ∀ oi : Fin cdesc.outputs.size,
      (adesc.outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims = cdesc.outputs[oi].dims := fun oi => by
    exact (hOutEach oi.val (by simp [hOutSz]) (by simp)).2
  refine ⟨hOutSz, hDims, hNormImpl, ?_⟩
  intro env ysCore hEnvNeNormCond hEvalOut
  have hExtCore' := hExtCore
  unfold extractMultiCoreDag? at hExtCore'
  split at hExtCore'
  · cases hExtCore'
  · cases hInExt : extractDagInputsLogical g.inputs.toList with
    | none => simp [hInExt] at hExtCore'
    | some inPair =>
      rcases inPair with ⟨inps, shs⟩
      cases inps with
      | nil => simp [hInExt] at hExtCore'
      | cons in0 restInps =>
        cases shs with
        | nil => simp [hInExt] at hExtCore'
        | cons sh0 restShs =>
          rw [hInExt] at hExtCore'; dsimp only at hExtCore'
          let inpsL := in0 :: restInps
          let shsL := sh0 :: restShs
          cases hNdExt : extractCoreDagNodes true (dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs)) [] []
              { in0Id := in0.id, in0Dims := in0.dims } (maxGraphValueId g + 1) g.nodes.toList with
          | none => rw [hNdExt] at hExtCore'; cases hExtCore'
          | some sext =>
            rcases sext with ⟨cNodes, sEnvFinal, constEnvFinal, aliasFinal, matFinal, nextSynthFinal⟩
            rw [hNdExt] at hExtCore'; dsimp only at hExtCore'
            split at hExtCore'
            · cases hExtCore'
            · rename_i hNonEmptyCov
              simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false] at hNonEmptyCov
              have hCovC : dagNodesAllCovered (inpsL.map (·.id)) cNodes = true := hNonEmptyCov.2
              cases hOutsExt : resolveCoreOutputs (dagInputLogicalShapeEnv (in0 :: restInps) (sh0 :: restShs)) sEnvFinal aliasFinal cNodes nextSynthFinal g.outputs.toList with
              | none => rw [hOutsExt] at hExtCore'; cases hExtCore'
              | some outTriple =>
                rcases outTriple with ⟨copyNodes, cOuts, nextSynthOut⟩
                rw [hOutsExt] at hExtCore'; simp only [Option.some.injEq] at hExtCore'
                have hCdescEq : cdesc = {
                    inputs := inpsL.toArray, inputShapes := shsL.toArray,
                    nodes := (cNodes ++ copyNodes).toArray, outputs := cOuts.toArray } :=
                  hExtCore'.symm
                have hCdescInps : cdesc.inputs.toList = inpsL := by rw [hCdescEq]
                have hCdescShs : cdesc.inputShapes.toList = shsL := by rw [hCdescEq]
                have hCdescNodes : cdesc.nodes.toList = cNodes ++ copyNodes := by rw [hCdescEq]
                have hCdescOuts : cdesc.outputs.toList = cOuts := by rw [hCdescEq]
                unfold evalCoreFp16Outputs evalGraphOutputs evalGraph at hEvalOut
                rw [inputShapesMatch_lift] at hEvalOut
                cases hInMatch : inputShapesMatch env g.inputs.toList with
                | false => simp [hInMatch] at hEvalOut
                | true =>
                  simp only [hInMatch, ↓reduceIte] at hEvalOut
                  cases hEvNodes : evalNodes coreFp16QuantSem (liftFp16Env env) g.nodes.toList with
                  | none => simp [hEvNodes] at hEvalOut
                  | some qEnvFinal =>
                    simp only [hEvNodes] at hEvalOut
                    cases hLuQ : lookupAll qEnvFinal g.outputs.toList with
                    | none => simp [hLuQ] at hEvalOut
                    | some qOuts =>
                      simp only [hLuQ, Option.bind_some] at hEvalOut
                      let cEnvFinal := unliftFp16Env qEnvFinal
                      have hLuF : lookupAll cEnvFinal g.outputs.toList = some ysCore :=
                        lookupAll_unlift_eq hLuQ hEvalOut
                      have ⟨hYsLen, hYsEach⟩ := lookupAll_props hLuF
                      have ⟨_, hShLen, hInNodup, hShLog, hEnvOk, hRawMem, hInTyped⟩ :=
                        extractDagInputsLogical_props hInExt
                      have hUnlLift : unliftFp16Env (liftFp16Env env) = env := unliftFp16Env_lift env
                      have hCEmpty : CoreConstEnvTyped [] (unliftFp16Env (liftFp16Env env)) := fun _ _ _ hl => by cases hl
                      have hMat0Valid : CoreMatStateValid (maxGraphValueId g + 1) (maxGraphValueId g + 1)
                          (dagInputLogicalShapeEnv inpsL shsL) [] env { in0Id := in0.id, in0Dims := in0.dims } := by
                        refine ⟨⟨sh0, by simp [inpsL, shsL, dagInputLogicalShapeEnv, lookupLogicalShape]⟩, ?_, ?_⟩
                        · intro _ h; cases h
                        · intro _ _ _ h; simp [lookupMatConst] at h
                      have hInShapeLt : ∀ p ∈ dagInputLogicalShapeEnv inpsL shsL, p.1 < maxGraphValueId g + 1 := by
                        intro p hm
                        obtain ⟨nm, ty, hraw⟩ := hRawMem p hm
                        exact Nat.lt_succ_of_le (maxGraphValueId_ge_input hraw)
                      have hInPos : ∀ p ∈ dagInputLogicalShapeEnv inpsL shsL, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w :=
                        fun p hm => logicalToDims_pos (hEnvOk p hm)
                      obtain ⟨cEnvExtFinal, hSynthLe, hShapeLtF, hTypedF, hAliasF, hExtAgreeFinal, hPres0, _, hSatCore⟩ :=
                        evalCoreNodes_quant_satisfies
                          (Nat.le_refl _) (fun nd hnd => Nat.lt_succ_of_le (maxGraphValueId_ge_node hnd))
                          hInShapeLt hInPos (by rw [hUnlLift]; exact hInTyped hInMatch) hCEmpty
                          (coreQuantEnvTyped_nil _)
                          (by rw [hUnlLift]; exact coreAliasEnvValid_nil _ _) hMat0Valid
                          (fun _ _ => by rw [hUnlLift]) hNdExt hEvNodes
                      rw [hUnlLift] at hPres0
                      have hSynOkCore := extractCoreDagNodes_synOk hNdExt
                      have hTrNormed : ∀ cn ∈ cNodes,
                          match cn with
                          | .transpose _ outId _ _ perm =>
                            perm ≠ #[0, 1, 2, 3] → ∀ t, cEnvExtFinal outId = some t → ∀ idx, neNorm (t.data idx) = t.data idx
                          | _ => True := by
                        cases hNeed : cdesc.needsInputNeNorm with
                        | false =>
                          have hFree : dagNormFreeAux [] (cOuts.map (·.id)) (cNodes ++ copyNodes) = true := by
                            unfold MultiCoreDagDesc.needsInputNeNorm dagNeedsInputNeNorm at hNeed
                            rw [hCdescNodes, hCdescOuts] at hNeed
                            cases hf : dagNormFreeAux [] (cOuts.map (·.id)) (cNodes ++ copyNodes) with
                            | true => rfl
                            | false => simp [hf] at hNeed
                          exact coreNodes_normed_of_dagNodesNormOk
                            (fun cn hcn => (hSatCore cn hcn).1) hSynOkCore
                            (dagNodesNormOk_of_dagNormFreeAux_append hFree)
                            (fun _ h => h) (fun _ h => by cases h)
                        | true =>
                          have hEnvN : EnvNeNorm env := hEnvNeNormCond hNeed
                          have hInNormed : ∀ v ∈ inpsL.map (·.id),
                              ∀ t, cEnvExtFinal v = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
                            intro v hv t ht
                            obtain ⟨inp, hInpMem, rfl⟩ := List.mem_map.mp hv
                            obtain ⟨idxI, hIdxLt, hEqInp⟩ := List.mem_iff_getElem.mp hInpMem
                            have hluS := lookupLogicalShape_dagInputLogicalShapeEnv_of_nodup hShLen hInNodup idxI hIdxLt (hShLen ▸ hIdxLt)
                            rw [hEqInp] at hluS
                            obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hluS
                            have hvLt : inp.id < maxGraphValueId g + 1 := hpid ▸ hInShapeLt p hp
                            rw [hExtAgreeFinal inp.id hvLt, hPres0 inp.id _ _ hluS] at ht
                            exact hEnvN inp.id t ht
                          exact coreNodes_normed_of_dagNodesNormOk
                            (fun cn hcn => (hSatCore cn hcn).1) hSynOkCore
                            (dagNodesNormOk_of_dagNodesAllCovered hCovC)
                            (fun _ h => h) hInNormed
                      have hOversizedN : ∀ rOut, rOut < maxGraphValueId g + 1 →
                          isOversizedTransposeProducer cNodes rOut = true →
                          ∀ t, cEnvFinal rOut = some t → ∀ idx, neNorm (t.data idx) = t.data idx := by
                        intro rOut hRLt hOv t ht
                        unfold isOversizedTransposeProducer at hOv
                        rw [List.any_eq_true] at hOv
                        rcases hOv with ⟨cn, hcnMem, hcnPred⟩
                        cases cn with
                        | transpose cIn trOut inD trOutD perm =>
                          simp only [Bool.and_eq_true, beq_iff_eq] at hcnPred
                          rcases hcnPred with ⟨rfl, hOvTr⟩
                          exact hTrNormed (.transpose cIn trOut inD trOutD perm) hcnMem
                            (isOversizedTranspose_ne_id hOvTr) t (by rw [hExtAgreeFinal trOut hRLt]; exact ht)
                        | _ => simp at hcnPred
                      obtain ⟨cEnvExtOut, _, hPresExtOut, hSatCopy, hOutsLen, hOutsValEq⟩ :=
                        resolveCoreOutputs_satisfies hShapeLtF hTypedF hAliasF hOversizedN hSynthLe hExtAgreeFinal hOutsExt
                      have hLen : ysCore.length = cdesc.outputs.size := by
                        rw [← Array.length_toList, hCdescOuts, hOutsLen, hYsLen]
                      have hSatAll : ∀ cn ∈ cNodes ++ copyNodes, CoreNodeSatisfied cEnvExtOut cn := by
                        intro cn hcn
                        rcases List.mem_append.mp hcn with hm1 | hm2
                        · obtain ⟨hsat, houtLt, hinLt⟩ := hSatCore cn hm1
                          exact coreNodeSatisfied_of_agree hsat (hPresExtOut cn.outId houtLt)
                            (fun v hv => hPresExtOut v (hinLt v hv))
                        · exact hSatCopy cn hm2
                      have hPres0Ext : ∀ v logSh d, lookupLogicalShape (dagInputLogicalShapeEnv inpsL shsL) v = some (logSh, d) →
                          cEnvExtOut v = env v := by
                        intro v logSh d hlv
                        obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hlv
                        have hvLt : v < maxGraphValueId g + 1 := hpid ▸ hInShapeLt p hp
                        rw [hPresExtOut v (Nat.lt_of_lt_of_le hvLt hSynthLe), hExtAgreeFinal v hvLt]
                        exact hPres0 v logSh d hlv
                      have hAdescValid : adesc.Valid := extractMultiDagAne_valid hExtAne
                      rcases hAdescValid with ⟨_, _, _, _, hAInNd, _, sEnvAne, hNodesV, hOutsAne⟩
                      obtain ⟨xs, hSurfsEq, hDom0, hRel0, hNonNaNxs, hNeNormXs⟩ :=
                        validateCoreToAne_multi_inputs_aux hCdescInps hCdescShs hShLen hShLog hInNodup
                          (hInTyped hInMatch) hPres0Ext hAInNd hMatchIn
                      obtain ⟨vEnvFinal, hEvDag, hShapesOut⟩ :=
                        evalDagNodes_valid (initMultiDagEnv_shapesMatch_c2a adesc xs) hNodesV
                      have ⟨hDom0', hRel0'⟩ := closeIdentitySlices_sound
                        (fun cn hm => hSatAll cn (hCdescNodes ▸ hm)) hDom0 hRel0
                      have hRelFinal : RelMatchesCore relFinal vEnvFinal cEnvExtOut :=
                        validateDagNodes_sound
                          (fun cn hm => hSatAll cn (hCdescNodes ▸ hm))
                          hNodesV hDom0' hRel0' hValNodes hEvDag
                      refine ⟨xs, hLen, hSurfsEq, hNonNaNxs, hNeNormXs, ?_⟩
                      · intro oi
                        let oiA : Fin adesc.outputs.size := ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
                        have hOutMemA : adesc.outputs[oiA] ∈ adesc.outputs.toList :=
                          Array.getElem_mem_toList oiA.isLt
                        have hOutShapeA := (hOutsAne _ hOutMemA).2
                        obtain ⟨tOut, htOut⟩ := hShapesOut _ _ hOutShapeA
                        have hOutRelI : isRelated relFinal adesc.outputs[oiA].id cdesc.outputs[oi].id = true :=
                          (hOutEach oi.val (by simp [hOutSz]) (by simp)).1
                        obtain ⟨cOutVal, hOutLogA, hOutEnvExt, hOutEq⟩ :=
                          hRelFinal _ _ hOutRelI _ tOut htOut
                        have hOutSpecEq : cOuts[oi.val]'(by rw [← hCdescOuts]; simp) = cdesc.outputs[oi] := by
                          simp only [Fin.getElem_fin, ← Array.getElem_toList, hCdescOuts]
                        obtain ⟨cOutVal2, yVal2, hOutLog2, hyLog2, hExt2, hFin2, hPix2⟩ :=
                          hOutsValEq oi.val (by rw [← hCdescOuts]; simp)
                            (by rw [← hOutsLen, ← hCdescOuts]; simp)
                        generalize hCoEq : cOuts[oi.val]'(by rw [← hCdescOuts]; simp) = cO at hOutSpecEq hOutLog2 hyLog2 hExt2 hPix2
                        subst hOutSpecEq
                        have hYLookupI : cEnvFinal (g.outputs.toList[oi.val]'(by rw [← hOutsLen, ← hCdescOuts]; simp)) =
                            some (ysCore[oi.val]'(hLen.symm ▸ oi.isLt)) :=
                          hYsEach oi.val (hLen.symm ▸ oi.isLt) (by rw [← hOutsLen, ← hCdescOuts]; simp)
                        have hCOutEq : cOutVal2 = cOutVal := Option.some.inj (hExt2.symm.trans hOutEnvExt)
                        have hYEq : yVal2 = ysCore[oi.val]'(hLen.symm ▸ oi.isLt) :=
                          Option.some.inj (hFin2.symm.trans hYLookupI)
                        subst hCOutEq
                        have hyLogCore : logicalToDims? (ysCore[oi.val]'(hLen.symm ▸ oi.isLt)).shape = some cdesc.outputs[oi].dims := by
                          rw [← hYEq]; exact hyLog2
                        have hEvalTensor : adesc.evalTensor xs oiA = some tOut := by
                          unfold MultiDagAneDesc.evalTensor
                          rw [hEvDag]; dsimp only; rw [htOut]; simp
                        have hEvalGet : adesc.eval (extractMultiDagAne_valid hExtAne) xs oiA = tOut := by
                          unfold MultiDagAneDesc.eval; simp [hEvalTensor]
                        refine ⟨hyLogCore, fun ch r col => ?_⟩
                        dsimp only [oiA] at hEvalGet
                        rw [hEvalGet, hOutEq]
                        have hStep := hPix2 ch r col
                        have hSameC := tensorValToTensorLogical_dim_eq (hDims oi) cOutVal2 hOutLogA hOutLog2 ch r col
                        exact hSameC.trans (hStep.trans (by cases hYEq; rfl))

/-- Multi-output soundness theorem for the Option A `CoreOp` → `AneProgram` translation validator
    (`validateCoreToAne`), supporting `outputs.size ≥ 1` and native 2D/3D/4D logical shapes,
    preserving `EnvNonNaN` on inputs. -/
theorem validateCoreToAne_multi_sound
    (g : SSAGraph CoreOp) (aneProg : AneProgram)
    (hCore : MultiCoreDagGraph g)
    (hVal : validateCoreToAne g aneProg = .ok ()) :
    ∃ (hDag : MultiDagAneProgram aneProg)
      (hOutSz : (multiDagAneDesc aneProg hDag).outputs.size = (multiCoreDagOuts g hCore).size)
      (hDims : ∀ oi : Fin (multiCoreDagOuts g hCore).size,
        ((multiDagAneDesc aneProg hDag).outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims =
          (multiCoreDagOuts g hCore)[oi].dims)
      (_hNormImpl : (multiDagAneDesc aneProg hDag).needsInputNeNorm = true →
        (multiCoreDagDesc g hCore).needsInputNeNorm = true),
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        ((multiCoreDagDesc g hCore).needsInputNeNorm = true → EnvNeNorm env) →
        evalCoreFp16Outputs g env = some ysCore →
        ∃ (xs : (multiDagAneDesc aneProg hDag).Inputs)
          (hLen : ysCore.length = (multiCoreDagOuts g hCore).size),
          multiCoreInputSurfaces g hCore env = some ((multiDagAneDesc aneProg hDag).inputSurfaces xs) ∧
          (EnvNonNaN env →
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).inputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.w),
              isF16NaN (xs ii ch r col) = false) ∧
          (EnvNeNorm env →
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).inputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.w),
              neNorm (xs ii ch r col) = xs ii ch r col) ∧
          ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
            let outSpec := (multiCoreDagOuts g hCore)[oi]
            let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
            ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
              ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                (multiDagAneDesc aneProg hDag).eval (multiDagAneDesc_valid aneProg hDag) xs
                  ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
                  ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
                  ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
                  ⟨col.val, (hDims oi).symm ▸ col.isLt⟩ =
                  yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                    flatIdx4D_lt_of_logicalToDims hsh ch r col⟩ := by
  have hExtCore : extractMultiCoreDag? g = some (multiCoreDagDesc g hCore) := (Option.some_get hCore).symm
  have hVal' := hVal
  unfold validateCoreToAne at hVal'
  rw [hExtCore] at hVal'
  dsimp only at hVal'
  cases hExtAne : extractMultiDagAne? aneProg with
  | none => simp [hExtAne] at hVal'
  | some adesc =>
    have hDag : MultiDagAneProgram aneProg := by simp [MultiDagAneProgram, hExtAne]
    have hExtAne' : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hDag) :=
      (Option.some_get hDag).symm
    obtain ⟨hOutSz, hDims, hNormImpl, hRun⟩ :=
      validateCoreToAne_multi_sound_desc g aneProg (multiCoreDagDesc g hCore)
        (multiDagAneDesc aneProg hDag) hExtCore hExtAne' hVal
    exact ⟨hDag, hOutSz, hDims, hNormImpl, hRun⟩

private theorem extractCoreDagNode_false_to_true
    {env : CoreShapeEnv} {cEnv : CoreConstEnv} {aEnv : CoreAliasEnv}
    {mat : CoreMatState} {nextSynthId : ValueId} {nd : IRNode CoreOp} {res}
    (h : extractCoreDagNode false env cEnv aEnv mat nextSynthId nd = some res) :
    extractCoreDagNode true env cEnv aEnv mat nextSynthId nd = some res := by
  unfold extractCoreDagNode at h ⊢
  cases hOut : nd.outputs.toList with
  | nil => simp [hOut] at h
  | cons o0 orest =>
    cases orest with
    | cons _ _ => simp [hOut] at h
    | nil =>
      rcases o0 with ⟨outId, outTy⟩
      simp only [hOut] at h ⊢
      by_cases hfresh : ((lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
          (lookupCoreQuant mat.qEnv outId).isSome) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hfresh)] at h; cases h
      · rw [ite_eq_right_of_eq_false (h := eq_false hfresh)] at h ⊢
        cases hOp : nd.op with
        | const payload => cases payload <;> (simp only [hOp] at h ⊢; exact h)
        | dequantize _ => simp only [hOp] at h ⊢; exact h
        | elemUnary _ | elemBinary _ | lut _ | conv _ _ _ _ _ _ _ _ | pool _ _ _ _ _ _ _
        | reduce _ _ _ _ | slice _ _ _ | concat _ | reshape _ | transpose _ | matmul _ _ _ =>
          simp only [hOp, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hDt : (outTy.dtype != .fp16) = true
          · rw [ite_eq_left_of_eq_true (h := eq_true hDt)] at h; cases h
          · rw [ite_eq_right_of_eq_false (h := eq_false hDt)] at h ⊢
            cases hd : parseDims4D? outTy.shape with
            | none => simp [hd] at h
            | some outDims =>
              have ⟨hsh, hpos⟩ := parseDims4D_props hd
              have hlog : logicalToDims? outTy.shape.toList = some outDims := by
                rw [hsh]; exact logicalToDims_of_4D hpos
              simp only [hd] at h
              simp only [hlog]
              exact h

private theorem extractCoreDagNodes_false_to_true :
    ∀ {env : CoreShapeEnv} {cEnv : CoreConstEnv} {aEnv : CoreAliasEnv}
      {mat : CoreMatState} {nextSynthId : ValueId} {nds : List (IRNode CoreOp)} {res},
      extractCoreDagNodes false env cEnv aEnv mat nextSynthId nds = some res →
      extractCoreDagNodes true env cEnv aEnv mat nextSynthId nds = some res
  | _, _, _, _, _, [], _, h => h
  | env, cEnv, aEnv, mat, nextSynthId, nd :: rest, res, h => by
    unfold extractCoreDagNodes at h ⊢
    cases h1 : extractCoreDagNode false env cEnv aEnv mat nextSynthId nd with
    | none => simp [h1] at h
    | some s1 =>
      rcases s1 with ⟨c1, e1, ce1, ae1, m1, n1⟩
      simp only [h1] at h
      rw [extractCoreDagNode_false_to_true h1]
      dsimp only
      cases h2 : extractCoreDagNodes false e1 ce1 ae1 m1 n1 rest with
      | none => simp [h2] at h
      | some s2 =>
        rcases s2 with ⟨c2, eF, ceF, aeF, mF, nF⟩
        simp only [h2] at h
        rw [extractCoreDagNodes_false_to_true h2]
        exact h

private theorem extractCoreDagNode_false_all4d
    {env env' : CoreShapeEnv} {cEnv cEnv' : CoreConstEnv} {aEnv aEnv' : CoreAliasEnv}
    {mat mat' : CoreMatState} {nextSynthId nextSynthId' : ValueId} {nd : IRNode CoreOp} {cNodes1 : List DagAneNode}
    (hAll : ∀ p ∈ env, p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w])
    (h : extractCoreDagNode false env cEnv aEnv mat nextSynthId nd =
      some (cNodes1, env', cEnv', aEnv', mat', nextSynthId')) :
    ∀ p ∈ env', p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w] := by
  unfold extractCoreDagNode at h
  cases hOut : nd.outputs.toList with
  | nil => simp [hOut] at h
  | cons o0 orest =>
    cases orest with
    | cons _ _ => simp [hOut] at h
    | nil =>
      rcases o0 with ⟨outId, outTy⟩
      simp only [hOut] at h
      by_cases hfresh : ((lookupLogicalShape env outId).isSome || (lookupCoreConst cEnv outId).isSome ||
          (lookupCoreQuant mat.qEnv outId).isSome) = true
      · rw [ite_eq_left_of_eq_true (h := eq_true hfresh)] at h; cases h
      · rw [ite_eq_right_of_eq_false (h := eq_false hfresh)] at h
        cases hOp : nd.op with
        | const payload =>
          cases payload with
          | quant q =>
            simp only [hOp] at h
            repeat (first | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, _⟩; exact hAll) | cases h | split at h)
          | fp16 _ | f32 _ =>
            simp only [hOp] at h
            split at h
            · cases h
            · split at h
              · simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, _⟩; exact hAll
              · cases h
        | dequantize _ =>
          simp only [hOp] at h
          repeat (first | (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, _⟩; exact hAll) | cases h | split at h)
        | reduce op axes keepDims eps =>
          simp only [hOp, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hDt : (outTy.dtype != .fp16) = true
          · rw [ite_eq_left_of_eq_true (h := eq_true hDt)] at h; cases h
          · rw [ite_eq_right_of_eq_false (h := eq_false hDt)] at h
            cases hd : parseDims4D? outTy.shape with
            | none => simp [hd] at h
            | some outDims =>
              simp only [hd] at h
              have ⟨hsh, _⟩ := parseDims4D_props hd
              have hCons : ∀ p ∈ (outId, outTy.shape.toList, outDims) :: env, p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w] := by
                intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · exact hsh
                · exact hAll p hp'
              have hFinish : ∀ {ns ce ae m nid},
                  some (ns, (outId, outTy.shape.toList, outDims) :: env, ce, ae, m, nid) =
                    some (cNodes1, env', cEnv', aEnv', mat', nextSynthId') →
                  ∀ p ∈ env', p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w] := fun hEq => by
                simp only [Option.some.injEq, Prod.mk.injEq] at hEq
                rcases hEq with ⟨_, rfl, _⟩; exact hCons
              cases keepDims with
              | false => simp at h
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                cases hIn : nd.inputs.toList with
                | nil => simp [hIn] at h
                | cons inId rIn =>
                  cases rIn with
                  | cons _ _ => simp [hIn] at h
                  | nil =>
                    simp only [hIn] at h
                    cases hLu : lookupLogicalShape env inId with
                    | none => simp [hLu] at h
                    | some inP =>
                      rcases inP with ⟨inLog, inDims⟩
                      simp only [hLu] at h
                      cases hAx : parseCoreReduceAxesLogical? inLog.length axes with
                      | none => simp [hAx] at h
                      | some axT =>
                        rcases axT with ⟨rc, rh, rw⟩
                        simp only [hAx] at h
                        by_cases h1 : (expectedReduceLogicalShape? inLog rc rh rw != some outTy.shape.toList) = true
                        · simp [h1] at h
                        · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
                          by_cases h2 : (outDims.c != (if rc then 1 else inDims.c) || outDims.h != (if rh then 1 else inDims.h) || outDims.w != (if rw then 1 else inDims.w)) = true
                          · simp [h2] at h
                          · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
                            by_cases h3 : (rw || inDims.w == 1) = true
                            · simp only [h3, ↓reduceIte] at h
                              split at h
                              · exact hFinish h
                              · cases h
                            · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h
                              by_cases h4 : (rc && !rh && !rw && decide (inDims.w > 1)) = true
                              · simp only [h4, ↓reduceIte] at h
                                by_cases h5 : op.isNeChannelSupported = true
                                · simp only [h5, ↓reduceIte] at h
                                  cases op <;> (repeat (first | exact hFinish h | cases h | split at h))
                                · simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
                                  by_cases h6 : inDims.c ≤ 65535
                                  · simp only [h6, ↓reduceIte] at h
                                    cases op <;> (repeat (first | exact hFinish h | cases h | split at h))
                                  · simp [h6] at h
                              · simp [h4] at h
        | elemUnary _ | elemBinary _ | lut _ | conv _ _ _ _ _ _ _ _ | pool _ _ _ _ _ _ _
        | slice _ _ _ | concat _ | reshape _ | transpose _ | matmul _ _ _ =>
          simp only [hOp, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hDt : (outTy.dtype != .fp16) = true
          · rw [ite_eq_left_of_eq_true (h := eq_true hDt)] at h; cases h
          · rw [ite_eq_right_of_eq_false (h := eq_false hDt)] at h
            cases hd : parseDims4D? outTy.shape with
            | none => simp [hd] at h
            | some outDims =>
              simp only [hd] at h
              have ⟨hsh, _⟩ := parseDims4D_props hd
              have hCons : ∀ p ∈ (outId, outTy.shape.toList, outDims) :: env, p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w] := by
                intro p hp; rcases List.mem_cons.mp hp with rfl | hp'
                · exact hsh
                · exact hAll p hp'
              have hFinish : ∀ {ns ce ae m nid},
                  some (ns, (outId, outTy.shape.toList, outDims) :: env, ce, ae, m, nid) =
                    some (cNodes1, env', cEnv', aEnv', mat', nextSynthId') →
                  ∀ p ∈ env', p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w] := fun hEq => by
                simp only [Option.some.injEq, Prod.mk.injEq] at hEq
                rcases hEq with ⟨_, rfl, _⟩; exact hCons
              have hFinishMap : ∀ {opt : Option (List DagAneNode × CoreMatState × ValueId)},
                  opt.map (fun (ns, m, nid) => (ns, (outId, outTy.shape.toList, outDims) :: env, cEnv, aEnv, m, nid)) =
                    some (cNodes1, env', cEnv', aEnv', mat', nextSynthId') →
                  ∀ p ∈ env', p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w] := fun {opt} hEq => by
                cases opt with
                | none => simp at hEq
                | some t => simp only [Option.map_some] at hEq; exact hFinish hEq
              first
              | exact hFinish h
              | (repeat (first | exact hFinish h | exact hFinishMap h | cases h | split at h))

private theorem extractCoreDagNodes_false_all4d :
    ∀ {env envFinal : CoreShapeEnv} {cEnv cEnvFinal : CoreConstEnv}
      {aEnv aEnvFinal : CoreAliasEnv} {mat matFinal : CoreMatState}
      {nextSynthId nextSynthIdFinal : ValueId} {nds : List (IRNode CoreOp)} {cNodes : List DagAneNode},
      (∀ p ∈ env, p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w]) →
      extractCoreDagNodes false env cEnv aEnv mat nextSynthId nds =
        some (cNodes, envFinal, cEnvFinal, aEnvFinal, matFinal, nextSynthIdFinal) →
      ∀ p ∈ envFinal, p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w]
  | _, _, _, _, _, _, _, _, _, _, [], _, hAll, h => by cases h; exact hAll
  | env, envFinal, cEnv, cEnvFinal, aEnv, aEnvFinal, mat, matFinal, nextSynthId, nextSynthIdFinal,
    nd :: rest, cNodes, hAll, h => by
    unfold extractCoreDagNodes at h
    cases h1 : extractCoreDagNode false env cEnv aEnv mat nextSynthId nd with
    | none => simp [h1] at h
    | some s1 =>
      rcases s1 with ⟨c1, e1, ce1, ae1, m1, n1⟩
      simp only [h1] at h
      cases h2 : extractCoreDagNodes false e1 ce1 ae1 m1 n1 rest with
      | none => simp [h2] at h
      | some s2 =>
        rcases s2 with ⟨c2, eF, ceF, aeF, mF, nF⟩
        simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact extractCoreDagNodes_false_all4d (extractCoreDagNode_false_all4d hAll h1) h2

theorem extractCoreDag_out_shape_4d {g : SSAGraph CoreOp} {cdesc : CoreDagDesc}
    {env : Env UInt16} {yCore : TensorVal UInt16}
    (hExt : extractCoreDag? g = some cdesc)
    (hEval : evalCoreFp16Outputs g env = some [yCore]) :
    yCore.shape = [1, cdesc.outDims.c, cdesc.outDims.h, cdesc.outDims.w] := by
  unfold extractCoreDag? at hExt
  split at hExt
  · cases hExt
  · cases hOuts : g.outputs.toList with
    | nil => simp [hOuts] at hExt
    | cons outId orest =>
      cases orest with
      | cons _ _ => simp [hOuts] at hExt
      | nil =>
        simp only [hOuts] at hExt
        cases hIn : extractDagInputs g.inputs.toList with
        | none => simp [hIn] at hExt
        | some inps =>
          cases inps with
          | nil => simp [hIn] at hExt
          | cons in0 restInps =>
            rw [hIn] at hExt; dsimp only at hExt
            let inpsL := in0 :: restInps
            let inShapes := inpsL.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]
            cases hNd : extractCoreDagNodes false (dagInputLogicalShapeEnv inpsL inShapes) [] []
                { in0Id := in0.id, in0Dims := in0.dims } (maxGraphValueId g + 1) g.nodes.toList with
            | none =>
              have hNd' : extractCoreDagNodes false (dagInputLogicalShapeEnv (in0 :: restInps)
                  ((in0 :: restInps).map fun i => [1, i.dims.c, i.dims.h, i.dims.w])) [] []
                  { in0Id := in0.id, in0Dims := in0.dims } (maxGraphValueId g + 1) g.nodes.toList = none := hNd
              rw [hNd'] at hExt; cases hExt
            | some sext =>
              rcases sext with ⟨cNodes, envFinal, cEnvFinal, aliasFinal, matFinal, nextSynthFinal⟩
              have hNd' : extractCoreDagNodes false (dagInputLogicalShapeEnv (in0 :: restInps)
                  ((in0 :: restInps).map fun i => [1, i.dims.c, i.dims.h, i.dims.w])) [] []
                  { in0Id := in0.id, in0Dims := in0.dims } (maxGraphValueId g + 1) g.nodes.toList =
                  some (cNodes, envFinal, cEnvFinal, aliasFinal, matFinal, nextSynthFinal) := hNd
              rw [hNd'] at hExt; dsimp only at hExt
              split at hExt
              · cases hExt
              · cases hRes : resolveCoreOutputs (dagInputLogicalShapeEnv inpsL inShapes) envFinal aliasFinal cNodes nextSynthFinal [outId] with
                | none =>
                  have hRes' : resolveCoreOutputs (dagInputLogicalShapeEnv (in0 :: restInps)
                      ((in0 :: restInps).map fun i => [1, i.dims.c, i.dims.h, i.dims.w]))
                      envFinal aliasFinal cNodes nextSynthFinal [outId] = none := hRes
                  rw [hRes'] at hExt; cases hExt
                | some triple =>
                  rcases triple with ⟨copyNodes, outs, nidF⟩
                  have hRes' : resolveCoreOutputs (dagInputLogicalShapeEnv (in0 :: restInps)
                      ((in0 :: restInps).map fun i => [1, i.dims.c, i.dims.h, i.dims.w]))
                      envFinal aliasFinal cNodes nextSynthFinal [outId] = some (copyNodes, outs, nidF) := hRes
                  rw [hRes'] at hExt
                  cases outs with
                  | nil => simp at hExt
                  | cons outSpec orest2 =>
                    cases orest2 with
                    | cons _ _ => simp at hExt
                    | nil =>
                      dsimp only at hExt
                      have hExtEq : CoreDagDesc.mk (in0 :: restInps).toArray (cNodes ++ copyNodes).toArray
                          outSpec.id outSpec.dims = cdesc := by
                        split at hExt
                        · cases hExt
                        · exact Option.some.inj hExt
                      subst hExtEq
                      unfold evalCoreFp16Outputs evalGraphOutputs evalGraph at hEval
                      rw [inputShapesMatch_lift] at hEval
                      cases hInMatch : inputShapesMatch env g.inputs.toList with
                      | false => simp [hInMatch] at hEval
                      | true =>
                        simp only [hInMatch, ↓reduceIte] at hEval
                        cases hEvNodes : evalNodes coreFp16QuantSem (liftFp16Env env) g.nodes.toList with
                        | none => simp [hEvNodes] at hEval
                        | some qEnvF =>
                          simp only [hEvNodes, hOuts, lookupAll] at hEval
                          cases hqOut : qEnvF outId with
                          | none => simp [hqOut] at hEval
                          | some qv =>
                            simp only [hqOut, Option.bind_some, unliftFp16Tensors?] at hEval
                            cases huOut : unliftFp16Tensor? qv with
                            | none => simp [huOut] at hEval
                            | some yv =>
                              simp only [huOut, Option.some.injEq, List.cons.injEq, and_true] at hEval
                              subst hEval
                              have hcOut : unliftFp16Env qEnvF outId = some yv := by
                                unfold unliftFp16Env; rw [hqOut]; exact huOut
                              have hInLog := extractDagInputs_to_logical hIn
                              have ⟨_, _, _, _, hEnvOk, hRawMem, hInTyped⟩ := extractDagInputsLogical_props hInLog
                              have hUnlLift : unliftFp16Env (liftFp16Env env) = env := unliftFp16Env_lift env
                              have hInit4d : ∀ p ∈ dagInputLogicalShapeEnv inpsL inShapes,
                                  p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w] := by
                                have hAux : ∀ (xs : List DagAneInput),
                                    ∀ p ∈ dagInputLogicalShapeEnv xs (xs.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]),
                                      p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w] := by
                                  intro xs; induction xs with
                                  | nil => intro _ hm; cases hm
                                  | cons x xs ih =>
                                    intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                                    · rfl
                                    · exact ih p hm'
                                exact hAux inpsL
                              have hAll4dF := extractCoreDagNodes_false_all4d hInit4d hNd
                              have hInShapeLt : ∀ p ∈ dagInputLogicalShapeEnv inpsL inShapes, p.1 < maxGraphValueId g + 1 := by
                                intro p hm; obtain ⟨nm, ty, hraw⟩ := hRawMem p hm
                                exact Nat.lt_succ_of_le (maxGraphValueId_ge_input hraw)
                              have hMat0Valid : CoreMatStateValid (maxGraphValueId g + 1) (maxGraphValueId g + 1)
                                  (dagInputLogicalShapeEnv inpsL inShapes) [] env { in0Id := in0.id, in0Dims := in0.dims } := by
                                refine ⟨⟨[1, in0.dims.c, in0.dims.h, in0.dims.w],
                                  by simp [inpsL, inShapes, dagInputLogicalShapeEnv, lookupLogicalShape]⟩,
                                  (fun _ h => by cases h), (fun _ _ _ h => by simp [lookupMatConst] at h)⟩
                              obtain ⟨_, _, _, hTypedF, _⟩ := evalCoreNodes_quant_satisfies
                                (Nat.le_refl _) (fun nd hnd => Nat.lt_succ_of_le (maxGraphValueId_ge_node hnd))
                                hInShapeLt (fun p hm => logicalToDims_pos (hEnvOk p hm))
                                (by rw [hUnlLift]; exact hInTyped hInMatch) (fun _ _ _ hl => by cases hl)
                                (coreQuantEnvTyped_nil _)
                                (by rw [hUnlLift]; exact coreAliasEnvValid_nil _ _) hMat0Valid
                                (fun _ _ => by rw [hUnlLift]) hNd hEvNodes
                              unfold resolveCoreOutputs at hRes
                              cases hLu : lookupLogicalShape envFinal outId with
                              | none => simp [hLu] at hRes
                              | some entry =>
                                rcases entry with ⟨outLog, d⟩
                                simp only [hLu] at hRes
                                split at hRes
                                · cases hRes
                                · simp only [resolveCoreOutputs] at hRes
                                  have hdEq : outSpec.dims = d := by
                                    split at hRes
                                    · simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hRes
                                      rcases hRes with ⟨_, ⟨rfl, _⟩, _⟩; rfl
                                    · simp only [Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hRes
                                      rcases hRes with ⟨_, ⟨rfl, _⟩, _⟩; rfl
                                  obtain ⟨tF, htEnv, htSh, _⟩ := hTypedF outId outLog d hLu
                                  have hyEq : yv = tF := Option.some.inj (hcOut.symm.trans htEnv)
                                  subst hyEq
                                  have hLog4d : ∀ {e : CoreShapeEnv} {v l d'},
                                      (∀ p ∈ e, p.2.1 = [1, p.2.2.c, p.2.2.h, p.2.2.w]) →
                                      lookupLogicalShape e v = some (l, d') →
                                      l = [1, d'.c, d'.h, d'.w] := by
                                    intro e; induction e with
                                    | nil => intro _ _ _ _ hl; cases hl
                                    | cons p rest ih =>
                                      intro v l d' hall hl; unfold lookupLogicalShape at hl
                                      split at hl
                                      · cases hl; exact hall p (List.mem_cons_self ..)
                                      · exact ih (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hl
                                  rw [hdEq, htSh]
                                  exact hLog4d hAll4dF hLu

theorem coreInputSurfacesLogicalList_4d :
    ∀ (inps : List DagAneInput) (env : Env UInt16),
      (∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) →
      coreInputSurfacesLogicalList inps (inps.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]) env =
        coreInputSurfacesList inps env
  | [], _, _ => rfl
  | inp :: rest, env, hPos => by
    have h0 := hPos inp (List.mem_cons_self ..)
    have hRest := coreInputSurfacesLogicalList_4d rest env (fun q hq => hPos q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, coreInputSurfacesLogicalList, coreInputSurfacesList, hRest]
    have h1 : coreInputSurfaceLogical? inp [1, inp.dims.c, inp.dims.h, inp.dims.w] env =
        coreInputSurface? inp env := by
      unfold coreInputSurfaceLogical? coreInputSurface?
      cases env inp.id with
      | none => rfl
      | some t =>
        dsimp only
        by_cases hsh : t.shape = [1, inp.dims.c, inp.dims.h, inp.dims.w]
        · have hlog : logicalToDims? [1, inp.dims.c, inp.dims.h, inp.dims.w] = some inp.dims :=
            logicalToDims_of_4D h0
          simp only [hsh, hlog, ↓reduceDIte]
          congr 1
        · simp only [hsh, ↓reduceDIte]
    rw [h1]

theorem extractCoreDag_inputs_pos {g : SSAGraph CoreOp} {cdesc : CoreDagDesc}
    (h : extractCoreDag? g = some cdesc) :
    ∀ inp ∈ cdesc.inputs.toList, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w := by
  unfold extractCoreDag? at h
  split at h
  · cases h
  · cases hOuts : g.outputs.toList with
    | nil => simp [hOuts] at h
    | cons outId rest =>
      cases rest with
      | cons _ _ => simp [hOuts] at h
      | nil =>
        simp only [hOuts] at h
        cases hi : extractDagInputs g.inputs.toList with
        | none => simp [hi] at h
        | some inps =>
          cases inps with
          | nil => simp [hi] at h
          | cons in0 restInps =>
            rw [hi] at h; dsimp only at h
            cases hn : extractCoreDagNodes false
                (dagInputLogicalShapeEnv (in0 :: restInps) ((in0 :: restInps).map fun i => [1, i.dims.c, i.dims.h, i.dims.w]))
                [] [] { in0Id := in0.id, in0Dims := in0.dims } (maxGraphValueId g + 1) g.nodes.toList with
            | none => rw [hn] at h; cases h
            | some sext =>
              rcases sext with ⟨cNodes, envFinal, cEnvFinal, aliasFinal, matFinal, nextSynthF⟩
              rw [hn] at h; dsimp only at h
              split at h
              · cases h
              · cases hRes : resolveCoreOutputs
                    (dagInputLogicalShapeEnv (in0 :: restInps) ((in0 :: restInps).map fun i => [1, i.dims.c, i.dims.h, i.dims.w]))
                    envFinal aliasFinal cNodes nextSynthF [outId] with
                | none => rw [hRes] at h; cases h
                | some triple =>
                  rcases triple with ⟨copyNodes, outs, nidF⟩
                  rw [hRes] at h
                  cases outs with
                  | nil => simp at h
                  | cons outSpec orest =>
                    cases orest with
                    | cons _ _ => simp at h
                    | nil =>
                      dsimp only at h
                      split at h
                      · cases h
                      · simp only [Option.some.injEq] at h
                        subst h
                        exact (extractDagInputs_props_c2a hi).2.2.1

theorem extractCoreDag_to_multi {g : SSAGraph CoreOp} {cdesc : CoreDagDesc}
    (h : extractCoreDag? g = some cdesc) :
    extractMultiCoreDag? g = some {
      inputs := cdesc.inputs
      inputShapes := cdesc.inputs.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]
      nodes := cdesc.nodes
      outputs := #[{ id := cdesc.outId, dims := cdesc.outDims }]
    } ∧
    ({ inputs := cdesc.inputs
       inputShapes := cdesc.inputs.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]
       nodes := cdesc.nodes
       outputs := #[{ id := cdesc.outId, dims := cdesc.outDims }] } : MultiCoreDagDesc).needsInputNeNorm = false := by
  unfold extractCoreDag? at h
  unfold extractMultiCoreDag?
  split at h
  · cases h
  · rename_i hsz
    cases hOuts : g.outputs.toList with
    | nil => simp [hOuts] at h
    | cons outId rest =>
      cases rest with
      | cons _ _ => simp [hOuts] at h
      | nil =>
        have hOutSz1 : g.outputs.size = 1 := by rw [← Array.length_toList, hOuts]; rfl
        have hSzMulti : (g.nodes.size < 1 || g.inputs.size < 1 || g.inputs.size > 3 || g.outputs.size < 1) = false := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsz
          simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
          exact ⟨⟨⟨hsz.1.1, hsz.1.2⟩, hsz.2⟩, by omega⟩
        simp only [hSzMulti, Bool.false_eq_true, ↓reduceIte]
        simp only [hOuts] at h ⊢
        cases hi : extractDagInputs g.inputs.toList with
        | none => simp [hi] at h
        | some inps =>
          cases inps with
          | nil => simp [hi] at h
          | cons in0 restInps =>
            rw [hi] at h; dsimp only at h
            rw [List.map_cons] at h
            rw [extractDagInputs_to_logical hi, List.map_cons]
            dsimp only
            cases hn : extractCoreDagNodes false
                (dagInputLogicalShapeEnv (in0 :: restInps) ([1, in0.dims.c, in0.dims.h, in0.dims.w] :: restInps.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]))
                [] [] { in0Id := in0.id, in0Dims := in0.dims } (maxGraphValueId g + 1) g.nodes.toList with
            | none => rw [hn] at h; cases h
            | some sext =>
              rcases sext with ⟨cNodes, envFinal, cEnvFinal, aliasFinal, matFinal, nextSynthF⟩
              rw [hn] at h; dsimp only at h
              rw [extractCoreDagNodes_false_to_true hn]
              dsimp only
              split at h
              · cases h
              · rename_i hne
                simp only [hne, Bool.false_eq_true, ↓reduceIte]
                cases hRes : resolveCoreOutputs
                    (dagInputLogicalShapeEnv (in0 :: restInps) ([1, in0.dims.c, in0.dims.h, in0.dims.w] :: restInps.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]))
                    envFinal aliasFinal cNodes nextSynthF [outId] with
                | none => rw [hRes] at h; cases h
                | some triple =>
                  rcases triple with ⟨copyNodes, outs, nidF⟩
                  rw [hRes] at h; dsimp only at h ⊢
                  cases outs with
                  | nil => cases h
                  | cons outSpec orest =>
                    cases orest with
                    | cons _ _ => cases h
                    | nil =>
                      dsimp only at h
                      split at h
                      · cases h
                      · rename_i hNotNeed
                        have hNeedF : dagNeedsInputNeNorm (cNodes ++ copyNodes) [outSpec.id] = false := by
                          cases hb : dagNeedsInputNeNorm (cNodes ++ copyNodes) [outSpec.id] with
                          | false => rfl
                          | true => exact absurd hb hNotNeed
                        simp only [Option.some.injEq] at h
                        subst h
                        refine ⟨?_, ?_⟩
                        · apply congrArg some
                          congr 1
                          exact Array.toList_inj.mp (by simp)
                        · simpa [MultiCoreDagDesc.needsInputNeNorm] using hNeedF

private theorem extractMultiDagAne_to_single {ane : AneProgram} {adesc : MultiDagAneDesc}
    (h : extractMultiDagAne? ane = some adesc)
    (hNoDon : ane.donations.isEmpty = true)
    (hSz1 : adesc.outputs.size = 1)
    (hNoNorm : adesc.needsInputNeNorm = false) :
    extractDagAne? ane = some {
      inputs := adesc.inputs
      nodes := adesc.nodes
      outId := (adesc.outputs[0]'(by omega)).id
      outDims := (adesc.outputs[0]'(by omega)).dims
    } := by
  unfold extractMultiDagAne? at h
  unfold extractDagAne?
  simp only [hNoDon, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split at h
  · cases h
  · rename_i hsz
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsz
    have hSzSingle : (ane.graph.nodes.size < 1 || ane.graph.inputs.size < 1 || ane.graph.inputs.size > 3) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact ⟨⟨hsz.1.1.1, hsz.1.1.2⟩, hsz.1.2⟩
    simp only [hSzSingle, Bool.false_eq_true, ↓reduceIte]
    cases hi : extractDagInputs ane.graph.inputs.toList with
    | none => simp [hi] at h
    | some inps =>
      simp only [hi] at h
      cases hn : extractDagNodes (dagInputShapeEnv inps) ane.graph.nodes.toList with
      | none => simp [hn] at h
      | some pair =>
        rcases pair with ⟨dNodes, envFinal⟩
        simp only [hn] at h
        cases ho : extractDagOutputs (dagInputShapeEnv inps) envFinal ane.graph.outputs.toList with
        | none => simp [ho] at h
        | some outs =>
          simp only [ho, Option.some.injEq] at h
          subst h
          have hOutsLen1 : outs.length = 1 := by simpa using hSz1
          have ⟨hRawLen, _⟩ := extractDagOutputs_ids ho
          have hRawLen1 : ane.graph.outputs.toList.length = 1 := by omega
          cases hRaw : ane.graph.outputs.toList with
          | nil => simp [hRaw] at hRawLen1
          | cons outId rest =>
            cases rest with
            | cons _ _ => simp [hRaw] at hRawLen1
            | nil =>
              rw [hRaw] at ho
              unfold extractDagOutputs at ho
              split at ho
              · cases ho
              · rename_i hNotIn0
                cases hLu : lookupShape envFinal outId with
                | none => simp [hLu] at ho
                | some outDims =>
                  simp only [hLu, extractDagOutputs, Option.some.injEq] at ho
                  subst ho
                  have hNeedF : dagNeedsInputNeNorm dNodes [outId] = false := by
                    simpa [MultiDagAneDesc.needsInputNeNorm] using hNoNorm
                  simp [hn, hNeedF, hNotIn0, hLu]

private theorem surfaceOf_eq_cast {d1 d2 : TensorDims} (h : d1 = d2) (t : Tensor UInt16 d1) :
    surfaceOf d2 (h ▸ t) = surfaceOf d1 t := by
  cases h; rfl

private theorem sigma_mk_cast {d1 d2 : TensorDims} (h : d1 = d2) (t : Tensor UInt16 d1) :
    (⟨d2, h ▸ t⟩ : DagVal) = ⟨d1, t⟩ := by
  cases h; rfl

private theorem tensor_cast_apply {d1 d2 : TensorDims} (h : d1 = d2) (t : Tensor UInt16 d1)
    (ch : Fin d2.c) (r : Fin d2.h) (col : Fin d2.w) :
    (h ▸ t) ch r col = t ⟨ch.val, h ▸ ch.isLt⟩ ⟨r.val, h ▸ r.isLt⟩ ⟨col.val, h ▸ col.isLt⟩ := by
  cases h; rfl

/-- Reusable soundness theorem for the Option A `CoreOp` → `AneProgram` translation validator. -/
theorem validateCoreToAne_sound
    (g : SSAGraph CoreOp) (aneProg : AneProgram)
    (hCore : CoreDagGraph g)
    (hVal : validateCoreToAne g aneProg = .ok ())
    (hNoDon : aneProg.donations.isEmpty = true) :
    ∃ (hDag : DagAneProgram aneProg)
      (hDim : dagAneOutDims aneProg hDag = coreDagOutDims g hCore),
      ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
        evalCoreFp16Outputs g env = some [yCore] →
        ∃ (xs : DagAneInputs aneProg hDag)
          (hsh : yCore.shape = [1, (coreDagOutDims g hCore).c, (coreDagOutDims g hCore).h, (coreDagOutDims g hCore).w]),
          coreInputSurfaces g hCore env = some (dagAneInputSurfaces aneProg hDag xs) ∧
          ∀ (ch : Fin (dagAneOutDims aneProg hDag).c)
            (r : Fin (dagAneOutDims aneProg hDag).h)
            (col : Fin (dagAneOutDims aneProg hDag).w),
            dagAneSem aneProg hDag xs ch r col =
              yCore.data ⟨flatIdx4D (coreDagOutDims g hCore) ch.val r.val col.val,
                hsh ▸ hDim ▸ flatIdx4D_lt (dagAneOutDims aneProg hDag) ch r col⟩ := by
  have hExtCore : extractCoreDag? g = some (coreDagDesc g hCore) := (Option.some_get hCore).symm
  obtain ⟨hExtMultiCore, hNoNormCore⟩ := extractCoreDag_to_multi hExtCore
  have hMultiCore : MultiCoreDagGraph g := by simp [MultiCoreDagGraph, hExtMultiCore]
  obtain ⟨hMultiDag, hOutSz, hDims, hNormImpl, hRun⟩ := validateCoreToAne_multi_sound g aneProg hMultiCore hVal
  have hMultiCoreDesc : multiCoreDagDesc g hMultiCore = {
      inputs := (coreDagDesc g hCore).inputs
      inputShapes := (coreDagDesc g hCore).inputs.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]
      nodes := (coreDagDesc g hCore).nodes
      outputs := #[{ id := (coreDagDesc g hCore).outId, dims := (coreDagDesc g hCore).outDims }]
    } := by
    unfold multiCoreDagDesc; simp [hExtMultiCore]
  have hNoNormMC : (multiCoreDagDesc g hMultiCore).needsInputNeNorm = false := by
    rw [hMultiCoreDesc]; exact hNoNormCore
  have hNoNormMA : (multiDagAneDesc aneProg hMultiDag).needsInputNeNorm = false := by
    cases hb : (multiDagAneDesc aneProg hMultiDag).needsInputNeNorm with
    | false => rfl
    | true => exact absurd (hNoNormMC.symm.trans (hNormImpl hb)) (by decide)
  have hOutSz1 : (multiDagAneDesc aneProg hMultiDag).outputs.size = 1 := by
    rw [hOutSz]; simp [multiCoreDagOuts, hMultiCoreDesc]
  have hExtMultiAne : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hMultiDag) :=
    (Option.some_get hMultiDag).symm
  have hExtSingleAne := extractMultiDagAne_to_single hExtMultiAne hNoDon hOutSz1 hNoNormMA
  have hDag : DagAneProgram aneProg := by simp [DagAneProgram, hExtSingleAne]
  have hSingleAneDesc : dagAneDesc aneProg hDag = {
      inputs := (multiDagAneDesc aneProg hMultiDag).inputs
      nodes := (multiDagAneDesc aneProg hMultiDag).nodes
      outId := ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(by omega)).id
      outDims := ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(by omega)).dims
    } := by
    unfold dagAneDesc; simp [hExtSingleAne]
  have h0Lt : 0 < (multiCoreDagOuts g hMultiCore).size := by
    simp [multiCoreDagOuts, hMultiCoreDesc]
  have hDim : dagAneOutDims aneProg hDag = coreDagOutDims g hCore := by
    unfold dagAneOutDims coreDagOutDims
    rw [hSingleAneDesc]
    have hD0 := hDims ⟨0, h0Lt⟩
    simpa [multiCoreDagOuts, hMultiCoreDesc] using hD0
  refine ⟨hDag, hDim, ?_⟩
  intro env yCore hEval
  obtain ⟨xsM, hLen, hSurfs, _, _, hOutAll⟩ :=
    hRun env [yCore] (fun hT => absurd (hNoNormMC.symm.trans hT) (by decide)) hEval
  have hInEq : (dagAneDesc aneProg hDag).inputs = (multiDagAneDesc aneProg hMultiDag).inputs := by
    rw [hSingleAneDesc]
  have hInSzEq : (dagAneDesc aneProg hDag).inputs.size = (multiDagAneDesc aneProg hMultiDag).inputs.size :=
    congrArg Array.size hInEq
  have hInElemEq : ∀ (j : Nat) (hj1 : j < (dagAneDesc aneProg hDag).inputs.size)
      (hj2 : j < (multiDagAneDesc aneProg hMultiDag).inputs.size),
      (multiDagAneDesc aneProg hMultiDag).inputs[j]'hj2 = (dagAneDesc aneProg hDag).inputs[j]'hj1 := by
    intro j hj1 hj2
    have hL : (multiDagAneDesc aneProg hMultiDag).inputs.toList = (dagAneDesc aneProg hDag).inputs.toList :=
      congrArg Array.toList hInEq.symm
    have hG := congrArg (fun l : List DagAneInput => l[j]?) hL
    simp only [Array.getElem?_toList, getElem?_pos, hj1, hj2, Option.some.injEq] at hG
    exact hG
  let xs : DagAneInputs aneProg hDag := fun i =>
    (congrArg DagAneInput.dims (hInElemEq i.val i.isLt (hInSzEq ▸ i.isLt))) ▸ xsM ⟨i.val, hInSzEq ▸ i.isLt⟩
  have hSurfsEq : coreInputSurfaces g hCore env = some (dagAneInputSurfaces aneProg hDag xs) := by
    have hMC : multiCoreInputSurfaces g hMultiCore env = coreInputSurfaces g hCore env := by
      unfold multiCoreInputSurfaces coreInputSurfaces; rw [hMultiCoreDesc]
      dsimp only; rw [Array.toList_map]
      rw [coreInputSurfacesLogicalList_4d _ env (extractCoreDag_inputs_pos hExtCore)]
    rw [← hMC, hSurfs]
    congr 1
    unfold dagAneInputSurfaces DagAneDesc.inputSurfaces MultiDagAneDesc.inputSurfaces
    apply Array.ext
    · simp [hInSzEq]
    · intro j hj1 hj2
      simp only [Array.getElem_ofFn, xs]
      exact (surfaceOf_eq_cast _ _).symm
  obtain ⟨_, hElem0⟩ := hOutAll ⟨0, h0Lt⟩
  have hOutSpec0 : (multiCoreDagOuts g hMultiCore)[0]'h0Lt =
      { id := (coreDagDesc g hCore).outId, dims := (coreDagDesc g hCore).outDims } := by
    simp [multiCoreDagOuts, hMultiCoreDesc]
  have hsh : yCore.shape =
      [1, (coreDagOutDims g hCore).c, (coreDagOutDims g hCore).h, (coreDagOutDims g hCore).w] :=
    extractCoreDag_out_shape_4d hExtCore hEval
  refine ⟨xs, hsh, hSurfsEq, ?_⟩
  intro ch r col
  have hE := hElem0 ⟨ch.val, by simpa [hOutSpec0, coreDagOutDims, hDim] using ch.isLt⟩
    ⟨r.val, by simpa [hOutSpec0, coreDagOutDims, hDim] using r.isLt⟩
    ⟨col.val, by simpa [hOutSpec0, coreDagOutDims, hDim] using col.isLt⟩
  have hInitEq : initDagEnv (dagAneDesc aneProg hDag) xs =
      initMultiDagEnv (multiDagAneDesc aneProg hMultiDag) xsM := by
    unfold initDagEnv initMultiDagEnv
    apply List.ext_getElem
    · simp [hInSzEq]
    · intro j hj1 hj2
      simp only [List.getElem_ofFn, xs]
      exact Prod.ext (congrArg DagAneInput.id (hInElemEq j _ _)).symm (sigma_mk_cast _ _)
  have hNodesEq : (dagAneDesc aneProg hDag).nodes = (multiDagAneDesc aneProg hMultiDag).nodes := by
    rw [hSingleAneDesc]
  have hIdEq : (dagAneDesc aneProg hDag).outId =
      ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(by omega)).id := by
    rw [hSingleAneDesc]
  have hDEq : (dagAneDesc aneProg hDag).outDims =
      ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(by omega)).dims := by
    rw [hSingleAneDesc]
  have hSemEq : dagAneSem aneProg hDag xs ch r col =
      (multiDagAneDesc aneProg hMultiDag).eval (multiDagAneDesc_valid aneProg hMultiDag) xsM
        ⟨0, hOutSz.symm ▸ h0Lt⟩
        ⟨ch.val, hDEq ▸ ch.isLt⟩
        ⟨r.val, hDEq ▸ r.isLt⟩
        ⟨col.val, hDEq ▸ col.isLt⟩ := by
    unfold dagAneSem DagAneDesc.eval MultiDagAneDesc.eval
    obtain ⟨t1, hEv1⟩ := Option.isSome_iff_exists.mp
      ((dagAneDesc aneProg hDag).evalTensor_isSome (dagAneDesc_valid aneProg hDag) xs)
    have hEv2 : (multiDagAneDesc aneProg hMultiDag).evalTensor xsM ⟨0, hOutSz.symm ▸ h0Lt⟩ =
        some (hDEq ▸ t1) := by
      unfold DagAneDesc.evalTensor at hEv1
      unfold MultiDagAneDesc.evalTensor
      rw [← hInitEq, ← hNodesEq]
      cases hRunN : evalDagNodes (initDagEnv (dagAneDesc aneProg hDag) xs)
          (dagAneDesc aneProg hDag).nodes.toList with
      | none => simp [hRunN] at hEv1
      | some envF =>
        simp only [hRunN, Fin.getElem_fin] at hEv1 ⊢
        rw [← hIdEq]
        cases hLu : lookupDagVal envF (dagAneDesc aneProg hDag).outId with
        | none => simp [hLu] at hEv1
        | some dv =>
          rcases dv with ⟨d, t⟩
          simp only [hLu] at hEv1 ⊢
          split at hEv1
          · rename_i hd1
            cases hEv1
            have hd2 : d = ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(hOutSz.symm ▸ h0Lt)).dims :=
              hd1.trans hDEq
            rw [dite_eq_left_of_eq_true (eq_true hd2)]
            have hCast : ∀ {d1 d2 d3 : TensorDims} (h1 : d1 = d2) (h2 : d2 = d3) (tv : Tensor UInt16 d1),
                (h1.trans h2) ▸ tv = h2 ▸ (h1 ▸ tv) := by
              intro _ _ _ h1 h2 tv; subst h1; subst h2; rfl
            exact congrArg some (hCast hd1 hDEq t)
          · cases hEv1
    have hGet1 : ((dagAneDesc aneProg hDag).evalTensor xs).get
        ((dagAneDesc aneProg hDag).evalTensor_isSome (dagAneDesc_valid aneProg hDag) xs) = t1 := by
      simp [hEv1]
    have hGet2 : ((multiDagAneDesc aneProg hMultiDag).evalTensor xsM ⟨0, hOutSz.symm ▸ h0Lt⟩).get
        ((multiDagAneDesc aneProg hMultiDag).evalTensor_isSome (multiDagAneDesc_valid aneProg hMultiDag)
          xsM ⟨0, hOutSz.symm ▸ h0Lt⟩) = hDEq ▸ t1 := by
      simp [hEv2]
    change (((dagAneDesc aneProg hDag).evalTensor xs).get _ ch r col) =
      (((multiDagAneDesc aneProg hMultiDag).evalTensor xsM ⟨0, hOutSz.symm ▸ h0Lt⟩).get _
        ⟨ch.val, hDEq ▸ ch.isLt⟩ ⟨r.val, hDEq ▸ r.isLt⟩ ⟨col.val, hDEq ▸ col.isLt⟩)
    rw [hGet1, hGet2, tensor_cast_apply hDEq t1]
    rfl
  rw [hSemEq, hE]
  congr 1
  apply Fin.ext
  simp [flatIdx4D, hOutSpec0, coreDagOutDims]

-- ============================================================================
-- 5. `lowerCoreToAne` Gate & End-to-End `S_e2e_core_to_hwx`
-- ============================================================================

/-- Every `.ok prog` returned by `lowerCoreToAne g opts` has passed `validateCoreToAne g prog`. -/
theorem lowerCoreToAne_validated (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (prog : AneProgram) (h : lowerCoreToAne g opts = .ok prog) :
    validateCoreToAne g prog = .ok () := by
  unfold lowerCoreToAne at h
  obtain ⟨p, _, hFin⟩ := except_bind_ok_c2a h
  unfold finalizeLowerCoreToAne at hFin
  obtain ⟨_, hVal, hPure⟩ := except_bind_ok_c2a hFin
  cases hPure
  exact hVal

/-- Fail-closed gate: whenever `lowerCoreToAne g opts = .ok prog`,
    `g` is guaranteed to lie inside the modelled `MultiCoreDagGraph` subset. -/
theorem lowerCoreToAne_strict_multiCoreDag (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (prog : AneProgram)
    (h : lowerCoreToAne g opts = .ok prog) :
    MultiCoreDagGraph g := by
  have hVal := lowerCoreToAne_validated g opts prog h
  unfold validateCoreToAne at hVal
  unfold MultiCoreDagGraph
  cases hext : extractMultiCoreDag? g with
  | none => simp [hext] at hVal
  | some _ => rfl

/-- Multi-output soundness of `Vane.Backend.LayoutSelect.lowerCoreToAne`. -/
theorem lowerCoreToAne_multi_sound (g : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (aneProg : AneProgram) (hCore : MultiCoreDagGraph g)
    (hLower : lowerCoreToAne g opts = .ok aneProg) :
    ∃ (hDag : MultiDagAneProgram aneProg)
      (hOutSz : (multiDagAneDesc aneProg hDag).outputs.size = (multiCoreDagOuts g hCore).size)
      (hDims : ∀ oi : Fin (multiCoreDagOuts g hCore).size,
        ((multiDagAneDesc aneProg hDag).outputs[oi.val]'(hOutSz.symm ▸ oi.isLt)).dims =
          (multiCoreDagOuts g hCore)[oi].dims)
      (_hNormImpl : (multiDagAneDesc aneProg hDag).needsInputNeNorm = true →
        (multiCoreDagDesc g hCore).needsInputNeNorm = true),
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        ((multiCoreDagDesc g hCore).needsInputNeNorm = true → EnvNeNorm env) →
        evalCoreFp16Outputs g env = some ysCore →
        ∃ (xs : (multiDagAneDesc aneProg hDag).Inputs)
          (hLen : ysCore.length = (multiCoreDagOuts g hCore).size),
          multiCoreInputSurfaces g hCore env = some ((multiDagAneDesc aneProg hDag).inputSurfaces xs) ∧
          (EnvNonNaN env →
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).inputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.w),
              isF16NaN (xs ii ch r col) = false) ∧
          (EnvNeNorm env →
            ∀ (ii : Fin (multiDagAneDesc aneProg hDag).inputs.size)
              (ch : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.c)
              (r : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.h)
              (col : Fin (multiDagAneDesc aneProg hDag).inputs[ii].dims.w),
              neNorm (xs ii ch r col) = xs ii ch r col) ∧
          ∀ (oi : Fin (multiCoreDagOuts g hCore).size),
            let outSpec := (multiCoreDagOuts g hCore)[oi]
            let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
            ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
              ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                (multiDagAneDesc aneProg hDag).eval (multiDagAneDesc_valid aneProg hDag) xs
                  ⟨oi.val, hOutSz.symm ▸ oi.isLt⟩
                  ⟨ch.val, (hDims oi).symm ▸ ch.isLt⟩
                  ⟨r.val, (hDims oi).symm ▸ r.isLt⟩
                  ⟨col.val, (hDims oi).symm ▸ col.isLt⟩ =
                  yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                    flatIdx4D_lt_of_logicalToDims hsh ch r col⟩ :=
  validateCoreToAne_multi_sound g aneProg hCore (lowerCoreToAne_validated g opts aneProg hLower)

/-- Single-stage soundness of `Vane.Backend.LayoutSelect.lowerCoreToAne`. -/
theorem lowerCoreToAne_sound : Vane.Spec.S_lowerCoreToAne := by
  intro g opts aneProg hCore hLower hNoDon
  exact validateCoreToAne_sound g aneProg hCore (lowerCoreToAne_validated g opts aneProg hLower) hNoDon

private theorem e2e_core_to_hwx_donated_aux
    (g2 : SSAGraph CoreOp) (opts : LayoutSelectOptions)
    (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram)
    (hCore : CoreDagGraph g2)
    (hLower : lowerCoreToAne g2 opts = .ok aneProg)
    (hComp : compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm))
    (hTot : cm.verifySummary.total = aneProg.graph.nodes.size)
    (_hDon : aneProg.donations.isEmpty = false)
    (env : Env UInt16) (yCore : TensorVal UInt16)
    (hev2 : evalCoreFp16Outputs g2 env = some [yCore]) :
    ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
      coreInputSurfaces g2 hCore env = some inSurfs ∧
      Machine.runProgram cm.hwx cm.info inSurfs = .ok #[yHwx] ∧
      ∃ (hsh : yCore.shape = [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w]),
        ∀ (ch : Fin (coreDagOutDims g2 hCore).c)
          (r : Fin (coreDagOutDims g2 hCore).h)
          (col : Fin (coreDagOutDims g2 hCore).w),
          elem (coreDagOutDims g2 hCore) yHwx ch r col =
            some (yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
              hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩) := by
  have hExtCore : extractCoreDag? g2 = some (coreDagDesc g2 hCore) := (Option.some_get hCore).symm
  obtain ⟨hExtMultiCore, hNoNormCore⟩ := extractCoreDag_to_multi hExtCore
  have hMultiCore : MultiCoreDagGraph g2 := by simp [MultiCoreDagGraph, hExtMultiCore]
  have hMultiCoreDesc : multiCoreDagDesc g2 hMultiCore = {
      inputs := (coreDagDesc g2 hCore).inputs
      inputShapes := (coreDagDesc g2 hCore).inputs.map fun i => [1, i.dims.c, i.dims.h, i.dims.w]
      nodes := (coreDagDesc g2 hCore).nodes
      outputs := #[{ id := (coreDagDesc g2 hCore).outId, dims := (coreDagDesc g2 hCore).outDims }]
    } := by
    unfold multiCoreDagDesc; simp [hExtMultiCore]
  have hNoNormMC : (multiCoreDagDesc g2 hMultiCore).needsInputNeNorm = false := by
    rw [hMultiCoreDesc]; exact hNoNormCore
  obtain ⟨hMultiDag, hOutSz, hDims, hNormImpl, hLow⟩ := lowerCoreToAne_multi_sound g2 opts aneProg hMultiCore hLower
  obtain ⟨xs, _, hSurfs, _, _, hOutAll⟩ :=
    hLow env [yCore] (fun hT => absurd (hNoNormMC.symm.trans hT) (by decide)) hev2
  have hExtMultiAne : extractMultiDagAne? aneProg = some (multiDagAneDesc aneProg hMultiDag) :=
    (Option.some_get hMultiDag).symm
  have hVal := compileAneProgram_multi_dag_validated aneProg stripMode allowW aneOut cm hComp hTot
  obtain ⟨yHwx, hRun, hHwxEq⟩ :=
    validateMultiDagHwx_sound aneProg cm.hwx cm.info true (multiDagAneDesc aneProg hMultiDag) hExtMultiAne hVal xs
      (fun hT => absurd (hNoNormMC.symm.trans (hNormImpl hT)) (by decide))
  have h0Lt : 0 < (multiCoreDagOuts g2 hMultiCore).size := by
    simp [multiCoreDagOuts, hMultiCoreDesc]
  have hOutSpec0 : (multiCoreDagOuts g2 hMultiCore)[0]'h0Lt =
      { id := (coreDagDesc g2 hCore).outId, dims := (coreDagDesc g2 hCore).outDims } := by
    simp [multiCoreDagOuts, hMultiCoreDesc]
  have hDim0 : ((multiDagAneDesc aneProg hMultiDag).outputs[0]'(hOutSz.symm ▸ h0Lt)).dims =
      coreDagOutDims g2 hCore := by
    have hD0 := hDims ⟨0, h0Lt⟩
    simpa [coreDagOutDims, hOutSpec0] using hD0
  have hMC : multiCoreInputSurfaces g2 hMultiCore env = coreInputSurfaces g2 hCore env := by
    unfold multiCoreInputSurfaces coreInputSurfaces; rw [hMultiCoreDesc]
    dsimp only; rw [Array.toList_map]
    rw [coreInputSurfacesLogicalList_4d _ env (extractCoreDag_inputs_pos hExtCore)]
  rw [hMC] at hSurfs
  obtain ⟨_, hElem0⟩ := hOutAll ⟨0, h0Lt⟩
  have hsh : yCore.shape =
      [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w] :=
    extractCoreDag_out_shape_4d hExtCore hev2
  refine ⟨(multiDagAneDesc aneProg hMultiDag).inputSurfaces xs, yHwx, hSurfs, hRun, hsh, ?_⟩
  intro ch r col
  let oiA : Fin (multiDagAneDesc aneProg hMultiDag).outputs.size := ⟨0, hOutSz.symm ▸ h0Lt⟩
  have hDimOi : (multiDagAneDesc aneProg hMultiDag).outputs[oiA].dims = coreDagOutDims g2 hCore := by
    simpa [oiA] using hDim0
  have h1 := hHwxEq oiA ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩
    ⟨r.val, by rw [hDimOi]; exact r.isLt⟩ ⟨col.val, by rw [hDimOi]; exact col.isLt⟩
  rw [packedOutOffset_zero, elemAt_zero_eq_elem] at h1
  have h2 := hElem0 ⟨ch.val, by simpa [hOutSpec0, coreDagOutDims] using ch.isLt⟩
    ⟨r.val, by simpa [hOutSpec0, coreDagOutDims] using r.isLt⟩
    ⟨col.val, by simpa [hOutSpec0, coreDagOutDims] using col.isLt⟩
  have hEvalEq : (multiDagAneDesc aneProg hMultiDag).eval (extractMultiDagAne_valid hExtMultiAne) xs oiA
      ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩ ⟨r.val, by rw [hDimOi]; exact r.isLt⟩
      ⟨col.val, by rw [hDimOi]; exact col.isLt⟩ =
      yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
        hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩ := by
    have h2' : (multiDagAneDesc aneProg hMultiDag).eval (extractMultiDagAne_valid hExtMultiAne) xs oiA
        ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩ ⟨r.val, by rw [hDimOi]; exact r.isLt⟩
        ⟨col.val, by rw [hDimOi]; exact col.isLt⟩ =
        yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
          hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩ := by
      simpa [oiA, hOutSpec0, coreDagOutDims] using h2
    exact h2'
  rw [hEvalEq] at h1
  have hElemEq : elem (coreDagOutDims g2 hCore) yHwx ch r col =
      elem (multiDagAneDesc aneProg hMultiDag).outputs[oiA].dims yHwx
        ⟨ch.val, by rw [hDimOi]; exact ch.isLt⟩ ⟨r.val, by rw [hDimOi]; exact r.isLt⟩
        ⟨col.val, by rw [hDimOi]; exact col.isLt⟩ := by
    unfold elem; dsimp only [oiA]
    let cv := ch.val; let rv := r.val; let colv := col.val
    change yHwx.getD (surfOffset (coreDagOutDims g2 hCore) cv rv colv / 2) none =
      yHwx.getD (surfOffset (multiDagAneDesc aneProg hMultiDag).outputs[oiA].dims cv rv colv / 2) none
    rw [hDimOi]
  rw [hElemEq, h1]

/-- Unbroken end-to-end compilation soundness from `WellFormed` L1b `SSAGraph CoreOp`,
    through `dce → viewSimplify → lowerCoreToAne → compileAneProgram`,
    to decoded ANE `.hwx` execution under `Vane.Spec.Machine.runProgram`. -/
theorem e2e_core_to_hwx_sound : Vane.Spec.S_e2e_core_to_hwx := by
  intro g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 g2 hCore hLower hComp hTot env yCore hEval0
  let g_dce := dce g0
  have hwf_dce : WellFormed g_dce := wellFormed_dce g0 hwf0
  have hev_dce : evalCoreFp16Outputs g_dce env = some [yCore] :=
    evalCoreFp16Outputs_dce g0 hwf0 env [yCore] hEval0
  have hev2 : evalCoreFp16Outputs g2 env = some [yCore] :=
    evalCoreFp16Outputs_viewSimplify g_dce hwf_dce fuel env [yCore] hev_dce
  cases hDon : aneProg.donations.isEmpty with
  | true =>
    obtain ⟨hDag, hDim, hLow⟩ := lowerCoreToAne_sound g2 opts aneProg hCore hLower hDon
    obtain ⟨xs, hsh, hSurfs, hDagEq⟩ := hLow env yCore hev2
    obtain ⟨yHwx, hRun, hHwxEq⟩ := backend_dag_sound aneProg stripMode allowW aneOut cm hComp hTot hDag xs
    refine ⟨dagAneInputSurfaces aneProg hDag xs, yHwx, hSurfs, hRun, hsh, ?_⟩
    intro ch r col
    have h1 := hHwxEq ⟨ch.val, hDim.symm ▸ ch.isLt⟩ ⟨r.val, hDim.symm ▸ r.isLt⟩
      ⟨col.val, hDim.symm ▸ col.isLt⟩
    have h2 := hDagEq ⟨ch.val, hDim.symm ▸ ch.isLt⟩ ⟨r.val, hDim.symm ▸ r.isLt⟩
      ⟨col.val, hDim.symm ▸ col.isLt⟩
    rw [h2] at h1
    have hElemEq : elem (coreDagOutDims g2 hCore) yHwx ch r col =
        elem (dagAneOutDims aneProg hDag) yHwx ⟨ch.val, hDim.symm ▸ ch.isLt⟩
          ⟨r.val, hDim.symm ▸ r.isLt⟩ ⟨col.val, hDim.symm ▸ col.isLt⟩ := by
      unfold elem; dsimp only; rw [hDim]
    rw [hElemEq, h1]
  | false =>
    exact e2e_core_to_hwx_donated_aux g2 opts stripMode allowW aneProg aneOut cm
      hCore hLower hComp hTot hDon env yCore hev2

/-- Unfolded form of `e2e_core_to_hwx_sound` (registered in `Test/Audit.lean`). -/
theorem s_e2e_core_to_hwx_unfolded :
    ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g0 →
      let g2 := viewSimplify (dce g0) fuel
      (hCore : CoreDagGraph g2) →
      lowerCoreToAne g2 opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
      cm.verifySummary.total = aneProg.graph.nodes.size →
      ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
        evalCoreFp16Outputs g0 env = some [yCore] →
        ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
          coreInputSurfaces g2 hCore env = some inSurfs ∧
          Machine.runProgram cm.hwx cm.info inSurfs = .ok #[yHwx] ∧
          ∃ (hsh : yCore.shape = [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w]),
            ∀ (ch : Fin (coreDagOutDims g2 hCore).c)
              (r : Fin (coreDagOutDims g2 hCore).h)
              (col : Fin (coreDagOutDims g2 hCore).w),
              elem (coreDagOutDims g2 hCore) yHwx ch r col =
                some (yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
                  hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩) :=
  e2e_core_to_hwx_sound

end Vane.Proofs
