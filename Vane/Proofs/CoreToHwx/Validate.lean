module

public import Vane.Proofs.CoreToHwx.Common
import all Vane.Pe
import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.BackendNeAct
import Vane.Proofs.ProofHelpers

public section

/-!
# CoreIR ↔ `DagAneNode` Translation Validation Soundness (`validateDagNodes_sound`)

Proves identity-slice closure (`closeIdentitySlices_sound`) and step-by-step relational
soundness (`validateDagNodes_sound`) between CoreIR and `DagAneNode`s.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs
open Vane.Proofs.ProofHelpers

-- ============================================================================
-- 4. Option A Validator Soundness (`validateCoreToAne_sound`)
-- ============================================================================

theorem isRelated_iff {rel : List (ValueId × ValueId)} {a c : ValueId} :
    isRelated rel a c = true ↔ (a, c) ∈ rel := by
  simp only [isRelated, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨_, _⟩, hm, rfl, rfl⟩ => hm, fun hm => ⟨(a, c), hm, rfl, rfl⟩⟩

@[expose] def RelMatchesCore (rel : List (ValueId × ValueId)) (vEnv : DagEnv) (cEnvFinal : Env UInt16) :
    Prop :=
  ∀ aVid cVid, isRelated rel aVid cVid = true →
    ∀ d t, lookupDagVal vEnv aVid = some ⟨d, t⟩ →
      ∃ (cVal : TensorVal UInt16) (hsh : logicalToDims? cVal.shape = some d),
        cEnvFinal cVid = some cVal ∧
        ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
          t ch r col = tensorValToTensorLogical d cVal hsh ch r col

@[expose] def RelDomainIn (sEnv : List (ValueId × TensorDims)) (rel : List (ValueId × ValueId)) :
    Prop :=
  ∀ p ∈ rel, (lookupShape sEnv p.1).isSome = true

theorem matchInputs_props :
    ∀ {aInps cInps : List DagAneInput} {m0 : List (ValueId × ValueId)},
      matchInputs aInps cInps = .ok m0 →
      aInps.length = cInps.length ∧
      (∀ (i : Nat) (hi : i < aInps.length) (hc : i < cInps.length),
        aInps[i].dims = cInps[i].dims) ∧
      m0 = (aInps.zip cInps).map (fun p => (p.1.id, p.2.id))
  | [], [], m0, h => by cases h; exact ⟨rfl, (fun _ hi _ => by cases hi), rfl⟩
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [matchInputs] at h
  | a :: as, c :: cs, m0, h => by
    unfold matchInputs at h
    split at h; · cases h
    rename_i hdim
    have hdimEq : a.dims = c.dims := tensorDims_eq_of_not_bne_c2a hdim
    obtain ⟨mRest, hmRest, hOk⟩ := except_bind_ok h; cases hOk
    have ⟨hlen, hdims, hzip⟩ := matchInputs_props hmRest
    refine ⟨by simp [hlen], fun i hi hc => ?_, by simp [hzip]⟩
    cases i with
    | zero => exact hdimEq
    | succ k => exact hdims k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hc)

theorem surfaceOf_tensorValToTensor_eq {d1 d2 : TensorDims} (hd : d1 = d2)
    (t : TensorVal UInt16) (h1 : t.shape = [1, d1.c, d1.h, d1.w])
    (h2 : t.shape = [1, d2.c, d2.h, d2.w]) :
    surfaceOf d1 (tensorValToTensor d1 t h1) = surfaceOf d2 (tensorValToTensor d2 t h2) := by
  subst hd; rfl

theorem surfaceOf_tensorValToTensorLogical_eq {d1 d2 : TensorDims} (hd : d1 = d2)
    (t : TensorVal UInt16) (h1 : logicalToDims? t.shape = some d1)
    (h2 : logicalToDims? t.shape = some d2) :
    surfaceOf d1 (tensorValToTensorLogical d1 t h1) = surfaceOf d2 (tensorValToTensorLogical d2 t h2) := by
  subst hd; rfl

-- ============================================================================
-- 4a. Private BEq Lawfulness Instances
-- ============================================================================

private instance : LawfulBEq TensorDims where
  eq_of_beq := tensorDims_eq_of_beq
  rfl {a} := by cases a; change (_ == _ && (_ == _ && _ == _)) = true; simp

private instance : LawfulBEq PeBinOp where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h
  rfl {a} := by cases a <;> rfl

private instance : LawfulBEq PePoolKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h | exact congrArg _ (beq_iff_eq.mp h)
  rfl {a} := by cases a with | max => rfl | avg x => exact beq_self_eq_true x

private instance : LawfulBEq NePoolKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h | exact congrArg _ (beq_iff_eq.mp h)
  rfl {a} := by cases a with | max => rfl | avg x => exact beq_self_eq_true x

private instance : LawfulBEq NeChannelReduceKind where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h | exact congrArg _ (beq_iff_eq.mp h)
  rfl {a} := by cases a with | sum x => exact beq_self_eq_true x | _ => rfl

private instance : LawfulBEq PeReduceKind where
  eq_of_beq {a b} h := by
    cases a; cases b
    change (_ == _ && (_ == _ && (_ == _ && (_ == _ && _ == _)))) = true at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
  rfl {a} := by cases a; change (_ == _ && (_ == _ && (_ == _ && (_ == _ && _ == _)))) = true; simp

private instance : LawfulBEq NeActOpDesc where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl | cases h | exact congrArg _ (beq_iff_eq.mp h)
      | (change (_ == _ && _ == _) = true at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
         rcases h with ⟨rfl, rfl⟩; rfl)
      | (change (_ == _ && (_ == _ && _ == _)) = true at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
         rcases h with ⟨rfl, rfl, rfl⟩; rfl)
  rfl {a} := by
    cases a with
    | clip x y => exact show (x == x && y == y) = true by simp
    | threshold x | thresholdedRelu x | clampMax x | clampMin x => exact beq_self_eq_true x
    | generalLut t p s => exact show (t == t && (p == p && s == s)) = true by simp
    | _ => rfl

private instance : LawfulBEq DagNodeOp where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | rfl | cases h | exact congrArg _ (beq_iff_eq.mp h)
      | (change (_ == _ && (_ == _ && _ == _)) = true at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
         rcases h with ⟨rfl, rfl, rfl⟩; rfl)
  rfl {a} := by
    cases a with
    | peChain x y z => exact show (x == x && (y == y && z == z)) = true by simp
    | neAct x => exact beq_self_eq_true x
    | _ => rfl

private instance : LawfulBEq ConvActDesc where
  eq_of_beq {a b} h := by cases a <;> cases b <;> first | rfl | cases h | exact congrArg _ (beq_iff_eq.mp h)
  rfl {a} := by cases a with | lut x => exact beq_self_eq_true x | _ => rfl

private instance : LawfulBEq QuantConvWeights where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first
      | cases h
      | (change (_ == _ && (_ == _ && _ == _)) = true at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
         rcases h with ⟨rfl, rfl, rfl⟩; rfl)
      | (change (_ == _ && (_ == _ && (_ == _ && (_ == _ && (_ == _ && _ == _))))) = true at h
         simp only [Bool.and_eq_true, beq_iff_eq] at h; rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl)
  rfl {a} := by
    cases a with
    | pal x y z => exact show (x == x && (y == y && z == z)) = true by simp
    | int a b c d e f => exact show (a == a && (b == b && (c == c && (d == d && (e == e && f == f))))) = true by simp

-- ============================================================================
-- 4b. Identity-Slice Closure & Relation-Step Helpers
-- ============================================================================

private theorem closeIdentitySlices_ite
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv} {cEnvFinal : Env UInt16}
    {rel : List (ValueId × ValueId)} {cIn cOut : ValueId} {c : Bool}
    (hDom : RelDomainIn sEnv rel) (hRel : RelMatchesCore rel vEnv cEnvFinal)
    (hTrue : c = true →
      ∃ (d : TensorDims) (txVal tyVal : TensorVal UInt16)
        (hxSh : logicalToDims? txVal.shape = some d)
        (hySh : logicalToDims? tyVal.shape = some d),
        cEnvFinal cIn = some txVal ∧ cEnvFinal cOut = some tyVal ∧
        ∀ ch r col,
          tensorValToTensorLogical d txVal hxSh ch r col =
            tensorValToTensorLogical d tyVal hySh ch r col) :
    let rel' := if c then (rel.filter (fun p => p.2 == cIn)).map (fun p => (p.1, cOut)) ++ rel else rel
    RelDomainIn sEnv rel' ∧ RelMatchesCore rel' vEnv cEnvFinal := by
  cases c with
  | false => exact ⟨hDom, hRel⟩
  | true =>
    obtain ⟨d, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hPixEq⟩ := hTrue rfl
    refine ⟨fun p hp => ?_, fun aVid cVid hIsRel d' t hlv => ?_⟩
    · rcases List.mem_append.mp hp with hpNew | hpOld
      · obtain ⟨q, hqMem, _, rfl⟩ := mem_map_filter_iff.mp hpNew; exact hDom q hqMem
      · exact hDom p hpOld
    · rw [isRelated_iff] at hIsRel
      rcases List.mem_append.mp hIsRel with hNew | hOld
      · obtain ⟨⟨qa, qc⟩, hqMem, hqEq, hPair⟩ := mem_map_filter_iff.mp hNew
        injection hPair with hA hC; subst hA; subst hC
        obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ :=
          hRel qa cIn (isRelated_iff.mpr (beq_iff_eq.mp hqEq ▸ hqMem)) d' t hlv
        cases some_eq_of_eq_some hInEnv hTxEnv; cases some_eq_of_eq_some hInSh hxSh
        exact ⟨tyVal, hySh, hTyEnv, fun ch r col => (hInEq ch r col).trans (hPixEq ch r col)⟩
      · exact hRel aVid cVid (isRelated_iff.mpr hOld) d' t hlv

theorem closeIdentitySlices_sound
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv} {cEnvFinal : Env UInt16} :
    ∀ {cnodes : List DagAneNode} {rel : List (ValueId × ValueId)},
      (∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn) →
      RelDomainIn sEnv rel →
      RelMatchesCore rel vEnv cEnvFinal →
      RelDomainIn sEnv (closeIdentitySlices cnodes rel) ∧
      RelMatchesCore (closeIdentitySlices cnodes rel) vEnv cEnvFinal
  | [], rel, _, hDom, hRel => ⟨hDom, hRel⟩
  | cn :: rest, rel, hSat, hDom, hRel => by
    have hSatRest : ∀ x ∈ rest, CoreNodeSatisfied cEnvFinal x := fun x hx => hSat x (List.mem_cons_of_mem _ hx)
    cases cn with
    | cSlice cIn cOut cInD cOutD cStart =>
      unfold closeIdentitySlices
      have ⟨hDom', hRel'⟩ := closeIdentitySlices_ite (cIn := cIn) (cOut := cOut) (c := cStart == 0 && cOutD == cInD) hDom hRel fun hId => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hId; rcases hId with ⟨rfl, rfl⟩
        rcases hSat _ (List.mem_cons_self ..) with ⟨_, _, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hPix⟩
        exact ⟨cOutD, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, fun ch r col => by
          rw [hPix ch r col]; congr 1; apply Fin.ext; simp⟩
      exact closeIdentitySlices_sound hSatRest hDom' hRel'
    | reshape cIn cOut cInD cOutD applyNorm =>
      cases applyNorm with
      | true => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
      | false =>
        unfold closeIdentitySlices
        have ⟨hDom', hRel'⟩ := closeIdentitySlices_ite (cIn := cIn) (cOut := cOut) (c := cOutD == cInD) hDom hRel fun hId => by
          obtain rfl := beq_iff_eq.mp hId
          rcases hSat _ (List.mem_cons_self ..) with ⟨_, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hPix⟩
          refine ⟨cOutD, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, fun ch r col => ?_⟩
          rw [hPix ch r col]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hremLt : r.val * cOutD.w + col.val < cOutD.h * cOutD.w := mul_add_lt_mul r.isLt col.isLt
          have hflatEq : (ch.val * cOutD.h + r.val) * cOutD.w + col.val =
              ch.val * (cOutD.h * cOutD.w) + (r.val * cOutD.w + col.val) := by
            rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
          dsimp only [tensorValToTensorLogical]; congr 1; apply Fin.ext
          simp only [flatIdx4D, hflatEq, mul_add_div hremLt, mul_add_mod hremLt,
            mul_add_div col.isLt, mul_add_mod col.isLt]
        exact closeIdentitySlices_sound hSatRest hDom' hRel'
    | transpose cIn cOut cInD cOutD perm =>
      unfold closeIdentitySlices
      have ⟨hDom', hRel'⟩ := closeIdentitySlices_ite (cIn := cIn) (cOut := cOut) (c := perm == #[0, 1, 2, 3] && cOutD == cInD) hDom hRel fun hId => by
        simp only [Bool.and_eq_true, beq_iff_eq] at hId; rcases hId with ⟨rfl, rfl⟩
        rcases hSat _ (List.mem_cons_self ..) with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hPix⟩
        exact ⟨cOutD, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, fun ch r col => by
          rw [hPix ch r col]
          have hBnd : ch.val < cOutD.c ∧ r.val < cOutD.h ∧ col.val < cOutD.w := ⟨ch.isLt, r.isLt, col.isLt⟩
          have h1 : transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 1 = ch.val := rfl
          have h2 : transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 2 = r.val := rfl
          have h3 : transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 3 = col.val := rfl
          simp only [h1, h2, h3, hBnd, and_self, ↓reduceDIte]⟩
      exact closeIdentitySlices_sound hSatRest hDom' hRel'
    | _ => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel

section StepHelpers
variable {cnodes : List DagAneNode} {rel : List (ValueId × ValueId)}
  {vEnv vEnv' : DagEnv} {cEnvFinal : Env UInt16}
  {aIn aX aZ aOut : ValueId} {dIn dX dZ dOut : TensorDims}
  {pred : DagAneNode → Bool} {errMsg : String} {cOutIds : List ValueId}

private theorem relMatchesCore_lookup_eq (hRel : RelMatchesCore rel vEnv cEnvFinal)
    {cIn : ValueId} {tIn : Tensor UInt16 dIn}
    {txVal : TensorVal UInt16} {hxSh : logicalToDims? txVal.shape = some dIn}
    (hInRel : isRelated rel aIn cIn = true) (hluV : lookupDagVal vEnv aIn = some ⟨dIn, tIn⟩)
    (hTxEnv : cEnvFinal cIn = some txVal) :
    ∀ ch r col, tIn ch r col = tensorValToTensorLogical dIn txVal hxSh ch r col := by
  obtain ⟨_, _, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
  cases some_eq_of_eq_some hInEnv hTxEnv; exact hInEq

private theorem relMatchesCore_lookup_funext (hRel : RelMatchesCore rel vEnv cEnvFinal)
    {cIn : ValueId} {tIn : Tensor UInt16 dIn}
    {txVal : TensorVal UInt16} {hxSh : logicalToDims? txVal.shape = some dIn}
    (hInRel : isRelated rel aIn cIn = true) (hluV : lookupDagVal vEnv aIn = some ⟨dIn, tIn⟩)
    (hTxEnv : cEnvFinal cIn = some txVal) :
    tIn = tensorValToTensorLogical dIn txVal hxSh :=
  funext fun ch => funext fun r => funext fun col =>
    relMatchesCore_lookup_eq hRel hInRel hluV hTxEnv ch r col

private theorem relMatchesCore_step {tOut : Tensor UInt16 dOut}
    (hRel : RelMatchesCore rel vEnv cEnvFinal)
    (hNotInRel : ∀ cVid, (aOut, cVid) ∉ rel)
    (hFind : (let ids := (cnodes.filter pred).map DagAneNode.outId
              if ids.isEmpty then Except.error errMsg else Except.ok ids) = .ok cOutIds)
    (hMatch : ∀ cn ∈ cnodes, pred cn = true →
      ∃ (cVal : TensorVal UInt16) (hsh : logicalToDims? cVal.shape = some dOut),
        cEnvFinal cn.outId = some cVal ∧
        ∀ ch r col, tOut ch r col = tensorValToTensorLogical dOut cVal hsh ch r col) :
    RelMatchesCore ((cOutIds.map fun cOut => (aOut, cOut)) ++ rel)
      ((aOut, ⟨dOut, tOut⟩) :: vEnv) cEnvFinal := by
  have ⟨_, hIds⟩ := except_ite_err_ok hFind; subst hIds
  intro aVid cVid hIsRel d t hlv
  rw [isRelated_iff] at hIsRel; unfold lookupDagVal at hlv
  by_cases heq : aOut == aVid
  · obtain rfl := (beq_iff_eq.mp heq).symm
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv; cases hlv
    rcases List.mem_append.mp hIsRel with hNew | hOld
    · obtain ⟨cn, hcnMem, hcnPred, hPair⟩ := mem_map_map_filter_iff.mp hNew
      injection hPair with _ hCOutEq; subst hCOutEq
      exact hMatch cn hcnMem hcnPred
    · exact absurd hOld (hNotInRel cVid)
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
    rcases List.mem_append.mp hIsRel with hNew | hOld
    · obtain ⟨_, _, _, hPair⟩ := mem_map_map_filter_iff.mp hNew
      injection hPair with hAOutEq _; subst hAOutEq; simp at heq
    · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv

private theorem relMatchesCore_step_1in {tIn : Tensor UInt16 dIn} {tOut : Tensor UInt16 dOut}
    (hSat : ∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn)
    (hRel : RelMatchesCore rel vEnv cEnvFinal)
    (hNotInRel : ∀ cVid, (aOut, cVid) ∉ rel)
    (hFind : (let ids := (cnodes.filter pred).map DagAneNode.outId
              if ids.isEmpty then Except.error errMsg else Except.ok ids) = .ok cOutIds)
    (hluV : lookupDagVal vEnv aIn = some ⟨dIn, tIn⟩)
    (hMatch : ∀ cn, pred cn = true → CoreNodeSatisfied cEnvFinal cn →
      ∃ (cIn : ValueId) (txVal tyVal : TensorVal UInt16)
        (hxSh : logicalToDims? txVal.shape = some dIn)
        (hySh : logicalToDims? tyVal.shape = some dOut),
        isRelated rel aIn cIn = true ∧ cEnvFinal cIn = some txVal ∧ cEnvFinal cn.outId = some tyVal ∧
        (tIn = tensorValToTensorLogical dIn txVal hxSh →
         ∀ ch r col, tOut ch r col = tensorValToTensorLogical dOut tyVal hySh ch r col)) :
    RelMatchesCore ((cOutIds.map fun cOut => (aOut, cOut)) ++ rel)
      ((aOut, ⟨dOut, tOut⟩) :: vEnv) cEnvFinal := by
  refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
  obtain ⟨cIn, txVal, tyVal, hxSh, hySh, hInRel, hTxEnv, hTyEnv, hPix⟩ := hMatch cn hcnPred (hSat cn hcnMem)
  exact ⟨tyVal, hySh, hTyEnv, hPix (relMatchesCore_lookup_funext hRel (hxSh := hxSh) hInRel hluV hTxEnv)⟩

private theorem relMatchesCore_step_unary
    {f : (d : TensorDims) → Tensor UInt16 d → d = dIn → Tensor UInt16 dOut}
    (hSat : ∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn)
    (hRel : RelMatchesCore rel vEnv cEnvFinal)
    (hNotInRel : ∀ cVid, (aOut, cVid) ∉ rel)
    (hFind : (let ids := (cnodes.filter pred).map DagAneNode.outId
              if ids.isEmpty then Except.error errMsg else Except.ok ids) = .ok cOutIds)
    (hEv : (match lookupDagVal vEnv aIn with
            | some ⟨d, t⟩ => if h : d = dIn then some ((aOut, ⟨dOut, f d t h⟩) :: vEnv) else none
            | none => none) = some vEnv')
    (hMatch : ∀ cn, pred cn = true → CoreNodeSatisfied cEnvFinal cn →
      ∃ (cIn : ValueId) (txVal tyVal : TensorVal UInt16)
        (hxSh : logicalToDims? txVal.shape = some dIn)
        (hySh : logicalToDims? tyVal.shape = some dOut),
        isRelated rel aIn cIn = true ∧ cEnvFinal cIn = some txVal ∧ cEnvFinal cn.outId = some tyVal ∧
        ∀ ch r col,
          f dIn (tensorValToTensorLogical dIn txVal hxSh) rfl ch r col =
            tensorValToTensorLogical dOut tyVal hySh ch r col) :
    RelMatchesCore ((cOutIds.map fun cOut => (aOut, cOut)) ++ rel) vEnv' cEnvFinal := by
  rcases hluV : lookupDagVal vEnv aIn with _ | ⟨d, t⟩; · simp [hluV] at hEv
  simp only [hluV] at hEv; obtain ⟨rfl, hEv⟩ := option_dite_some hEv; cases hEv
  refine relMatchesCore_step_1in hSat hRel hNotInRel hFind hluV fun cn hcnPred hCnSat => ?_
  obtain ⟨cIn, txVal, tyVal, hxSh, hySh, hInRel, hTxEnv, hTyEnv, hPix⟩ := hMatch cn hcnPred hCnSat
  exact ⟨cIn, txVal, tyVal, hxSh, hySh, hInRel, hTxEnv, hTyEnv, fun htEq ch r col => htEq ▸ hPix ch r col⟩

private theorem relMatchesCore_step_unary_cond
    {P : Prop} [Decidable P]
    {f : (d : TensorDims) → Tensor UInt16 d → d = dIn ∧ P → Tensor UInt16 dOut}
    (hSat : ∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn)
    (hRel : RelMatchesCore rel vEnv cEnvFinal)
    (hNotInRel : ∀ cVid, (aOut, cVid) ∉ rel)
    (hFind : (let ids := (cnodes.filter pred).map DagAneNode.outId
              if ids.isEmpty then Except.error errMsg else Except.ok ids) = .ok cOutIds)
    (hEv : (match lookupDagVal vEnv aIn with
            | some ⟨d, t⟩ => if h : d = dIn ∧ P then some ((aOut, ⟨dOut, f d t h⟩) :: vEnv) else none
            | none => none) = some vEnv')
    (hMatch : ∀ (hP : P) cn, pred cn = true → CoreNodeSatisfied cEnvFinal cn →
      ∃ (cIn : ValueId) (txVal tyVal : TensorVal UInt16)
        (hxSh : logicalToDims? txVal.shape = some dIn)
        (hySh : logicalToDims? tyVal.shape = some dOut),
        isRelated rel aIn cIn = true ∧ cEnvFinal cIn = some txVal ∧ cEnvFinal cn.outId = some tyVal ∧
        ∀ ch r col,
          f dIn (tensorValToTensorLogical dIn txVal hxSh) ⟨rfl, hP⟩ ch r col =
            tensorValToTensorLogical dOut tyVal hySh ch r col) :
    RelMatchesCore ((cOutIds.map fun cOut => (aOut, cOut)) ++ rel) vEnv' cEnvFinal := by
  rcases hluV : lookupDagVal vEnv aIn with _ | ⟨d, t⟩; · simp [hluV] at hEv
  simp only [hluV] at hEv; obtain ⟨⟨rfl, hP⟩, hEv⟩ := option_dite_some hEv; cases hEv
  refine relMatchesCore_step_1in hSat hRel hNotInRel hFind hluV fun cn hcnPred hCnSat => ?_
  obtain ⟨cIn, txVal, tyVal, hxSh, hySh, hInRel, hTxEnv, hTyEnv, hPix⟩ := hMatch hP cn hcnPred hCnSat
  exact ⟨cIn, txVal, tyVal, hxSh, hySh, hInRel, hTxEnv, hTyEnv, fun htEq ch r col => htEq ▸ hPix ch r col⟩

private theorem relMatchesCore_step_binary
    {tx : Tensor UInt16 dX} {tz : Tensor UInt16 dZ} {tOut : Tensor UInt16 dOut}
    (hSat : ∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn)
    (hRel : RelMatchesCore rel vEnv cEnvFinal)
    (hNotInRel : ∀ cVid, (aOut, cVid) ∉ rel)
    (hFind : (let ids := (cnodes.filter pred).map DagAneNode.outId
              if ids.isEmpty then Except.error errMsg else Except.ok ids) = .ok cOutIds)
    (hluX : lookupDagVal vEnv aX = some ⟨dX, tx⟩)
    (hluZ : lookupDagVal vEnv aZ = some ⟨dZ, tz⟩)
    (hMatch : ∀ cn, pred cn = true → CoreNodeSatisfied cEnvFinal cn →
      ∃ (cX cZ : ValueId) (txVal tzVal tyVal : TensorVal UInt16)
        (hxSh : logicalToDims? txVal.shape = some dX)
        (hzSh : logicalToDims? tzVal.shape = some dZ)
        (hySh : logicalToDims? tyVal.shape = some dOut),
        isRelated rel aX cX = true ∧ isRelated rel aZ cZ = true ∧
        cEnvFinal cX = some txVal ∧ cEnvFinal cZ = some tzVal ∧ cEnvFinal cn.outId = some tyVal ∧
        (tx = tensorValToTensorLogical dX txVal hxSh →
         tz = tensorValToTensorLogical dZ tzVal hzSh →
         ∀ ch r col, tOut ch r col = tensorValToTensorLogical dOut tyVal hySh ch r col)) :
    RelMatchesCore ((cOutIds.map fun cOut => (aOut, cOut)) ++ rel)
      ((aOut, ⟨dOut, tOut⟩) :: vEnv) cEnvFinal := by
  refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
  obtain ⟨cX, cZ, txVal, tzVal, tyVal, hxSh, hzSh, hySh, hXRel, hZRel, hTxEnv, hTzEnv, hTyEnv, hPix⟩ :=
    hMatch cn hcnPred (hSat cn hcnMem)
  exact ⟨tyVal, hySh, hTyEnv, hPix
    (relMatchesCore_lookup_funext hRel (hxSh := hxSh) hXRel hluX hTxEnv)
    (relMatchesCore_lookup_funext hRel (hxSh := hzSh) hZRel hluZ hTzEnv)⟩

private theorem relMatchesCore_step_opt {opt : Option (List ((d : TensorDims) × Tensor UInt16 d))}
    {f : List ((d : TensorDims) × Tensor UInt16 d) → Tensor UInt16 dOut}
    (hSat : ∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn)
    (hRel : RelMatchesCore rel vEnv cEnvFinal)
    (hNotInRel : ∀ cVid, (aOut, cVid) ∉ rel)
    (hFind : (let ids := (cnodes.filter pred).map DagAneNode.outId
              if ids.isEmpty then Except.error errMsg else Except.ok ids) = .ok cOutIds)
    (hEv : (match opt with | some x => some ((aOut, ⟨dOut, f x⟩) :: vEnv) | none => none) = some vEnv')
    (hMatch : ∀ x, opt = some x → ∀ cn, pred cn = true → CoreNodeSatisfied cEnvFinal cn →
      ∃ (cVal : TensorVal UInt16) (hsh : logicalToDims? cVal.shape = some dOut),
        cEnvFinal cn.outId = some cVal ∧
        ∀ ch r col, f x ch r col = tensorValToTensorLogical dOut cVal hsh ch r col) :
    RelMatchesCore ((cOutIds.map fun cOut => (aOut, cOut)) ++ rel) vEnv' cEnvFinal := by
  rcases hOpt : opt with _ | x; · simp [hOpt] at hEv
  simp only [hOpt, Option.some.injEq] at hEv; subst hEv
  exact relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred =>
    hMatch x hOpt cn hcnPred (hSat cn hcnMem)

end StepHelpers

private theorem evalConcatPixel_of_allRelated
    {rel : List (ValueId × ValueId)} {vEnv : DagEnv} {cEnvFinal : Env UInt16}
    (hRel : RelMatchesCore rel vEnv cEnvFinal) :
    ∀ {hOut wOut : Nat} {aInIds cInIds : List ValueId} {inDims : List TensorDims}
      {tsA tsC : List ((d : TensorDims) × Tensor UInt16 d)},
      allRelated rel aInIds cInIds = true →
      lookupDagConcatInputs vEnv hOut wOut aInIds inDims = some tsA →
      CoreConcatInputs cEnvFinal cInIds inDims tsC →
      ∀ ch (r : Fin hOut) (col : Fin wOut),
        evalConcatPixel hOut wOut tsA ch r col = evalConcatPixel hOut wOut tsC ch r col
  | _, _, [], [], [], [], [], _, _, _, _, _, _ => rfl
  | hOut, wOut, a :: as, c :: cs, d :: ds, tsA, tsC, hAllR, hLuA, hCci, ch, r, col => by
    simp only [allRelated, Bool.and_eq_true] at hAllR
    unfold lookupDagConcatInputs at hLuA
    rcases hLu0 : lookupDagVal vEnv a with _ | ⟨dA0, tA0⟩; · simp [hLu0] at hLuA
    rcases hLuRest : lookupDagConcatInputs vEnv hOut wOut as ds with _ | tsARest; · simp [hLu0, hLuRest] at hLuA
    simp only [hLu0, hLuRest] at hLuA
    obtain ⟨⟨rfl, hh0, hw0⟩, hLuA⟩ := option_dite_some hLuA; cases hLuA
    cases tsC with
    | nil => exact False.elim hCci
    | cons elemC tsCRest =>
      rcases elemC with ⟨dC0, tC0⟩
      rcases hCci with ⟨rfl, ⟨cVal0, hsh0, hcEnv0, htC0Eq⟩, hCciRest⟩
      have htA0Eq := relMatchesCore_lookup_eq hRel (hxSh := hsh0) hAllR.1 hLu0 hcEnv0
      unfold evalConcatPixel
      by_cases hc : ch < dC0.c ∧ dC0.h = hOut ∧ dC0.w = wOut
      · rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc)]; dsimp only
        rw [htA0Eq ⟨ch, hc.1⟩ ⟨r.val, hc.2.1.symm ▸ r.isLt⟩ ⟨col.val, hc.2.2.symm ▸ col.isLt⟩,
          htC0Eq ⟨ch, hc.1⟩ ⟨r.val, hc.2.1.symm ▸ r.isLt⟩ ⟨col.val, hc.2.2.symm ▸ col.isLt⟩]
      · rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hc)]
        exact evalConcatPixel_of_allRelated hRel hAllR.2 hLuRest hCciRest (ch - dC0.c) r col
  | _, _, [], _ :: _, _, _, _, hAllR, _, _, _, _, _ | _, _, _ :: _, [], _, _, _, hAllR, _, _, _, _, _ => by cases hAllR
  | _, _, _ :: _, _ :: _, [], _, _, _, hLuA, _, _, _, _ | _, _, [], [], _ :: _, _, _, _, hLuA, _, _, _, _
  | _, _, [], [], [], _ :: _, _, _, hLuA, _, _, _, _ => by cases hLuA
  | _, _, [], [], [], [], _ :: _, _, _, hCci, _, _, _ => False.elim hCci

private theorem evalHwConcatPixel_of_allRelated
    {rel : List (ValueId × ValueId)} {vEnv : DagEnv} {cEnvFinal : Env UInt16}
    (hRel : RelMatchesCore rel vEnv cEnvFinal) (aAxis : Nat) (aOutDims : TensorDims) :
    ∀ {isA isC : List ValueId} {ds : List TensorDims}
      {ts1 ts2 : List ((d : TensorDims) × Tensor UInt16 d)},
      allRelated rel isA isC = true →
      lookupDagHwConcatInputs vEnv aAxis aOutDims isA ds = some ts1 →
      CoreConcatInputs cEnvFinal isC ds ts2 →
      ∀ (ch : Fin aOutDims.c) (r : Fin aOutDims.h) (col : Fin aOutDims.w) (coord : Nat),
        evalHwConcatPixel aAxis aOutDims ts1 ch r col coord =
          evalHwConcatPixel aAxis aOutDims ts2 ch r col coord
  | [], [], [], [], [], _, _, _, _, _, _, _ => rfl
  | a :: as, c :: cs, d0 :: ds', ts1, ts2, hAllR, hLu1, hCci, ch, r, col, coord => by
    simp only [allRelated, Bool.and_eq_true] at hAllR
    unfold lookupDagHwConcatInputs at hLu1
    rcases hLu0 : lookupDagVal vEnv a with _ | ⟨dA0, tA0⟩; · simp [hLu0] at hLu1
    rcases hLuR : lookupDagHwConcatInputs vEnv aAxis aOutDims as ds' with _ | ts1R; · simp [hLu0, hLuR] at hLu1
    simp only [hLu0, hLuR] at hLu1
    obtain ⟨⟨rfl, _, _⟩, hEq⟩ := option_dite_some hLu1; dsimp only at hEq; cases hEq
    cases ts2 with
    | nil => exact False.elim hCci
    | cons elem2 ts2R =>
      rcases elem2 with ⟨dC0, tC0⟩
      rcases hCci with ⟨rfl, ⟨cVal0, hsh0, hcEnv0, htC0Eq⟩, hCciR⟩
      have htA0Eq := relMatchesCore_lookup_eq hRel (hxSh := hsh0) hAllR.1 hLu0 hcEnv0
      unfold evalHwConcatPixel
      split
      · split
        · rw [htA0Eq _ _ _, htC0Eq _ _ _]
        · exact evalHwConcatPixel_of_allRelated hRel aAxis aOutDims hAllR.2 hLuR hCciR ch r col (coord - dC0.h)
      · split
        · rw [htA0Eq _ _ _, htC0Eq _ _ _]
        · exact evalHwConcatPixel_of_allRelated hRel aAxis aOutDims hAllR.2 hLuR hCciR ch r col (coord - dC0.w)
  | [], _ :: _, _, _, _, hAllR, _, _, _, _, _, _ | _ :: _, [], _, _, _, hAllR, _, _, _, _, _, _ => by cases hAllR
  | _ :: _, _ :: _, [], _, _, _, hLu1, _, _, _, _, _ | [], [], _ :: _, _, _, _, hLu1, _, _, _, _, _
  | [], [], [], _ :: _, _, _, hLu1, _, _, _, _, _ => by cases hLu1
  | [], [], [], [], _ :: _, _, _, hCci, _, _, _, _ => False.elim hCci

-- ============================================================================
-- 4c. Step-by-Step Relational Soundness (`validateDagNodes_sound`)
-- ============================================================================

private theorem validateDagNode_step
    {cnodes : List DagAneNode} {an : DagAneNode}
    {sEnv : List (ValueId × TensorDims)} {rel : List (ValueId × ValueId)}
    {vEnv vEnv' : DagEnv} {cEnvFinal : Env UInt16} {cOutIds : List ValueId}
    (hSat : ∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn)
    (hndV : DagAneNode.Valid sEnv an)
    (hRel : RelMatchesCore rel vEnv cEnvFinal)
    (hNotInRel : ∀ cVid, (an.outId, cVid) ∉ rel)
    (hFind : findMatchingCoreNodes cnodes an rel = .ok cOutIds)
    (hEv1 : evalDagNode vEnv an = some vEnv') :
    RelMatchesCore ((cOutIds.map fun cOut => (an.outId, cOut)) ++ rel) vEnv' cEnvFinal := by
  cases an with
  | unary _ _ _ _ =>
    refine relMatchesCore_step_unary hSat hRel hNotInRel hFind hEv1 fun cn hcnPred hCnSat => ?_
    clear hSat hndV hRel hNotInRel hFind hEv1 cnodes vEnv vEnv' cOutIds sEnv
    cases cn with
    | unary cIn _ _ _ =>
      simp only [matchesCoreUnary, Bool.and_eq_true, beq_iff_eq] at hcnPred
      rcases hcnPred with ⟨⟨hIn, rfl⟩, rfl⟩
      rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
      exact ⟨cIn, txVal, tyVal, hxSh, hySh, hIn, hTxEnv, hTyEnv, fun ch r col => (hCoreEq ch r col).symm⟩
    | _ => cases hcnPred
  | binary aX aZ _ _ _ _ _ rev =>
    unfold findMatchingCoreNodes at hFind
    cases rev with
    | true => simp at hFind
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hFind; unfold evalDagNode at hEv1
      rcases hluVX : lookupDagVal vEnv aX with _ | ⟨dx, tx⟩; · simp [hluVX] at hEv1
      rcases hluVZ : lookupDagVal vEnv aZ with _ | ⟨dz, tz⟩; · simp [hluVX, hluVZ] at hEv1
      simp only [hluVX, hluVZ] at hEv1
      obtain ⟨⟨rfl, rfl, _⟩, hEv1⟩ := option_dite_some hEv1
      obtain ⟨_, hEv1⟩ := option_dite_some hEv1; cases hEv1; dsimp only
      refine relMatchesCore_step_binary hSat hRel hNotInRel hFind hluVX hluVZ fun cn hcnPred hCnSat => ?_
      clear hSat hndV hRel hNotInRel hFind hluVX hluVZ cnodes cOutIds sEnv
      cases cn with
      | binary cX cZ _ _ _ _ _ _ =>
        simp only [matchesCoreBinary, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcnPred
        rcases hcnPred with ⟨⟨⟨⟨⟨⟨rfl, hX⟩, hZ⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        rcases hCnSat with ⟨_, txVal, tzVal, tyVal, hxSh, hzSh, hySh, _, _, hTxEnv, hTzEnv, hTyEnv, hCoreEq⟩
        exact ⟨cX, cZ, txVal, tzVal, tyVal, hxSh, hzSh, hySh, hX, hZ, hTxEnv, hTzEnv, hTyEnv,
          fun htx htz ch r col => by simp only [Bool.false_eq_true, ↓reduceIte]; rw [htx, htz, hCoreEq ch r col]⟩
      | _ => cases hcnPred
  | neConv aIn _ _ aOutDims _ _ _ _ _ _ _ _ aBias? aAct aHx aVy _ =>
    unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
    rcases hluV : lookupDagVal vEnv aIn with _ | ⟨dIn, tIn⟩; · simp [hluV] at hEv1
    rcases hEff : effectiveConvBias? (aOutDims.c * (aHx * aVy)) aBias? aAct with _ | effBias?; · simp [hluV, hEff] at hEv1
    simp only [hluV, hEff] at hEv1
    obtain ⟨rfl, hEv1⟩ := option_dite_some hEv1; cases hEv1; dsimp only
    refine relMatchesCore_step_1in hSat hRel hNotInRel hFind hluV fun cn hcnPred hCnSat => ?_
    clear hSat hndV hRel hNotInRel hFind hluV cnodes cOutIds sEnv
    cases cn with
    | neConv cIn _ _ _ _ _ _ _ _ _ _ _ _ cAct cHx cVy cEdgePad =>
      simp only [matchesCoreNeConv, Bool.and_eq_true, beq_iff_eq] at hcnPred
      rcases hcnPred with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hIn, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      rcases cHx with _ | _ | _ <;> rcases cVy with _ | _ | _ <;> rcases cEdgePad with _ | _
      all_goals try exact False.elim hCnSat
      rcases hCnSat with ⟨effBias?', hEff', txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
      cases some_eq_of_eq_some hEff' (by simpa using hEff)
      refine ⟨cIn, txVal, tyVal, hxSh, hySh, hIn, hTxEnv, hTyEnv, fun htEq ch r col => ?_⟩
      rw [htEq, hCoreEq ch r col]
      simp only [Nat.zero_add, Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero]
      exact congrArg cAct.eval (evalNeConvPixel_congr rfl (fun _ _ _ _ _ => rfl)
        (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun _ _ _ _ _ _ => rfl)
    | _ => cases hcnPred
  | neConvQuant aIn _ _ aOutDims aKh aKw aPt aPl aQW aBias? aAct =>
    unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
    rcases hluV : lookupDagVal vEnv aIn with _ | ⟨dIn, tIn⟩; · simp [hluV] at hEv1
    simp only [hluV] at hEv1; obtain ⟨rfl, hEv1⟩ := option_dite_some hEv1
    rcases hEvalA : evalNeConvQuantTensor dIn aOutDims aKh aKw aPt aPl aQW aBias? aAct tIn with _ | outTA
    · simp [hEvalA] at hEv1
    simp only [hEvalA, Option.some.injEq] at hEv1; subst hEv1
    refine relMatchesCore_step_1in hSat hRel hNotInRel hFind hluV fun cn hcnPred hCnSat => ?_
    clear hSat hndV hRel hNotInRel hFind hluV cnodes cOutIds sEnv
    cases cn with
    | neConvQuant cIn _ _ _ _ _ _ _ _ _ _ =>
      simp only [matchesCoreNeConvQuant, Bool.and_eq_true, beq_iff_eq] at hcnPred
      rcases hcnPred with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hIn, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEval⟩
      exact ⟨cIn, txVal, tyVal, hxSh, hySh, hIn, hTxEnv, hTyEnv, fun htEq _ _ _ => by
        rw [htEq, hCoreEval] at hEvalA; cases hEvalA; rfl⟩
    | _ => cases hcnPred
  | pePool _ _ _ _ _ _ _ _ _ _ _ =>
    refine relMatchesCore_step_unary hSat hRel hNotInRel hFind hEv1 fun cn hcnPred hCnSat => ?_
    clear hSat hndV hRel hNotInRel hFind hEv1 cnodes vEnv vEnv' cOutIds sEnv
    cases cn with
    | pePool cIn _ _ _ _ _ _ _ _ _ _ =>
      simp only [matchesCorePePool, Bool.and_eq_true, beq_iff_eq] at hcnPred
      rcases hcnPred with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hIn, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
      exact ⟨cIn, txVal, tyVal, hxSh, hySh, hIn, hTxEnv, hTyEnv, fun ch r col => (hCoreEq ch r col).symm⟩
    | _ => cases hcnPred
  | nePool _ _ _ _ _ _ _ _ _ _ _ =>
    refine relMatchesCore_step_unary hSat hRel hNotInRel hFind hEv1 fun cn hcnPred hCnSat => ?_
    clear hSat hndV hRel hNotInRel hFind hEv1 cnodes vEnv vEnv' cOutIds sEnv
    cases cn with
    | nePool cIn _ _ _ _ _ _ _ _ _ _ =>
      simp only [matchesCoreNePool, Bool.and_eq_true, beq_iff_eq] at hcnPred
      rcases hcnPred with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hIn, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
      exact ⟨cIn, txVal, tyVal, hxSh, hySh, hIn, hTxEnv, hTyEnv, fun ch r col => (hCoreEq ch r col).symm⟩
    | _ => cases hcnPred
  | cSlice _ _ _ _ _ =>
    refine relMatchesCore_step_unary_cond hSat hRel hNotInRel hFind hEv1 fun _ cn hcnPred hCnSat => ?_
    clear hSat hndV hRel hNotInRel hFind hEv1 cnodes vEnv vEnv' cOutIds sEnv
    cases cn with
    | cSlice cIn _ _ _ _ =>
      simp only [matchesCoreCSlice, Bool.and_eq_true, beq_iff_eq] at hcnPred
      rcases hcnPred with ⟨⟨⟨hIn, rfl⟩, rfl⟩, rfl⟩
      rcases hCnSat with ⟨_, _, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
      exact ⟨cIn, txVal, tyVal, hxSh, hySh, hIn, hTxEnv, hTyEnv, fun ch r col => (hCoreEq ch r col).symm⟩
    | _ => cases hcnPred
  | cConcat _ _ _ _ =>
    dsimp only [evalDagNode] at hEv1
    refine relMatchesCore_step_opt hSat hRel hNotInRel hFind hEv1 fun _ hluC cn hcnPred hCnSat => ?_
    clear hSat hndV hNotInRel hFind hEv1 cnodes vEnv' cOutIds sEnv
    cases cn with
    | cConcat cInIds _ _ _ =>
      simp only [matchesCoreCConcat, Bool.and_eq_true, beq_iff_eq] at hcnPred
      rcases hcnPred with ⟨⟨hAllR, rfl⟩, rfl⟩
      rcases hCnSat with ⟨tyVal, hySh, tsC, hTyEnv, hCci, hCoreEq⟩
      exact ⟨tyVal, hySh, hTyEnv, fun ch r col => by
        rw [hCoreEq ch r col]; exact evalConcatPixel_of_allRelated hRel hAllR hluC hCci ch.val r col⟩
    | _ => cases hcnPred
  | peReduce _ _ _ _ _ _ _ =>
    refine relMatchesCore_step_unary hSat hRel hNotInRel hFind hEv1 fun cn hcnPred hCnSat => ?_
    clear hSat hndV hRel hNotInRel hFind hEv1 cnodes vEnv vEnv' cOutIds sEnv
    cases cn with
    | peReduce cIn _ _ _ _ _ _ =>
      simp only [matchesCorePeReduce, Bool.and_eq_true, beq_iff_eq] at hcnPred
      rcases hcnPred with ⟨⟨⟨⟨⟨hIn, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
      exact ⟨cIn, txVal, tyVal, hxSh, hySh, hIn, hTxEnv, hTyEnv, fun ch r col => (hCoreEq ch r col).symm⟩
    | _ => cases hcnPred
  | neChannelReduce _ _ _ _ _ =>
    refine relMatchesCore_step_unary hSat hRel hNotInRel hFind hEv1 fun cn hcnPred hCnSat => ?_
    clear hSat hndV hRel hNotInRel hFind hEv1 cnodes vEnv vEnv' cOutIds sEnv
    cases cn with
    | neChannelReduce cIn _ _ _ _ =>
      simp only [matchesCoreNeChannelReduce, Bool.and_eq_true, beq_iff_eq] at hcnPred
      rcases hcnPred with ⟨⟨⟨hIn, rfl⟩, rfl⟩, rfl⟩
      rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
      exact ⟨cIn, txVal, tyVal, hxSh, hySh, hIn, hTxEnv, hTyEnv, fun ch r col => (hCoreEq ch r col).symm⟩
    | _ => cases hcnPred
  | reshape _ _ _ _ _ =>
    refine relMatchesCore_step_unary_cond hSat hRel hNotInRel hFind hEv1 fun _ cn hcnPred hCnSat => ?_
    obtain ⟨cIn, hIn, hCnEq⟩ := matchesCoreReshape_spec hcnPred
    rcases hCnEq ▸ hCnSat with ⟨_, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
    exact ⟨cIn, txVal, tyVal, hxSh, hySh, hIn, hTxEnv, hTyEnv, fun ch r col => (hCoreEq ch r col).symm⟩
  | transpose _ _ aInDims aOutDims aPerm =>
    have hAOutC : aOutDims.c = dimAt aInDims aPerm[1]! := hndV.2.2.2.2.2.2.2.2.2.2.2.1
    have hAOutH : aOutDims.h = dimAt aInDims aPerm[2]! := hndV.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hAOutW : aOutDims.w = dimAt aInDims aPerm[3]! := hndV.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine relMatchesCore_step_unary hSat hRel hNotInRel hFind hEv1 fun cn hcnPred hCnSat => ?_
    obtain ⟨cIn, cPerm, hIn, hPermEqv, hCnEq⟩ := matchesCoreTranspose_spec hcnPred
    rcases hCnEq ▸ hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
    refine ⟨cIn, txVal, tyVal, hxSh, hySh, hIn, hTxEnv, hTyEnv, fun ch r col => ?_⟩
    have ⟨hC1, hC2, hC3⟩ := permsEquivOnDims_transposeReadCoord hPermEqv hAOutC hAOutH hAOutW ch r col
    rw [hCoreEq ch r col]; dsimp only; simp only [hC1, hC2, hC3]
  | matmulTr _ _ _ _ _ =>
    refine relMatchesCore_step_unary_cond hSat hRel hNotInRel hFind hEv1 fun _ cn hcnPred hCnSat => ?_
    obtain ⟨cIn, hIn, hCnEq⟩ := matchesCoreMatmulTr_spec hcnPred
    rcases hCnEq ▸ hCnSat with ⟨_, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
    exact ⟨cIn, txVal, tyVal, hxSh, hySh, hIn, hTxEnv, hTyEnv, fun ch r col => (hCoreEq ch r col).symm⟩
  | neMatmul aA aB _ _ _ _ _ _ _ _ =>
    unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
    rcases hluA : lookupDagVal vEnv aA with _ | ⟨da, ta⟩; · simp [hluA] at hEv1
    rcases hluB : lookupDagVal vEnv aB with _ | ⟨db, tb⟩; · simp [hluA, hluB] at hEv1
    simp only [hluA, hluB] at hEv1
    obtain ⟨⟨rfl, rfl, _, _, _⟩, hEv1⟩ := option_dite_some hEv1; cases hEv1; dsimp only
    refine relMatchesCore_step_binary hSat hRel hNotInRel hFind hluA hluB fun cn hcnPred hCnSat => ?_
    obtain ⟨cA, cB, hARel, hBRel, hCnEq⟩ := matchesCoreNeMatmul_spec hcnPred
    rcases hCnEq ▸ hCnSat with ⟨_, taVal, tbVal, tyVal, haSh, hbSh, hySh, hAEnv, hBEnv, hTyEnv, hCoreEq⟩
    exact ⟨cA, cB, taVal, tbVal, tyVal, haSh, hbSh, hySh, hARel, hBRel, hAEnv, hBEnv, hTyEnv,
      fun hta htb ch r col => by rw [hta, htb, hCoreEq ch r col]⟩
  | matmulJoin aInIds _ aHeads aTotalM aN aSliceMs =>
    unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
    rcases hluJ : lookupDagMatmulJoinInputs vEnv aHeads aN aInIds aSliceMs with _ | tsA; · simp [hluJ] at hEv1
    simp only [hluJ] at hEv1; obtain ⟨_, hEv1⟩ := option_dite_some hEv1; cases hEv1
    refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
    obtain ⟨cInIds, hAllRel, hCnEq⟩ := matchesCoreMatmulJoin_spec hcnPred
    rcases hCnEq ▸ hSat cn hcnMem with ⟨_, tyVal, hySh, tsC, hTyEnv, hJoinC, hCoreEq⟩
    exact ⟨tyVal, hySh, hTyEnv, fun ch r col => by
      rw [hCoreEq ch r col]
      exact evalMatmulJoinPixel_of_allRelated hRel hAllRel hluJ hJoinC
        (ch.val / aTotalM) (ch.val % aTotalM) col⟩
  | constAnchor _ _ _ =>
    refine relMatchesCore_step_unary_cond hSat hRel hNotInRel hFind hEv1 fun _ cn hcnPred hCnSat => ?_
    clear hSat hndV hRel hNotInRel hFind hEv1 cnodes vEnv vEnv' cOutIds sEnv
    cases cn with
    | constAnchor cIn _ _ =>
      simp only [matchesCoreConstAnchor, Bool.and_eq_true, beq_iff_eq] at hcnPred
      rcases hcnPred with ⟨hIn, rfl⟩
      rcases hCnSat with ⟨_, _, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
      exact ⟨cIn, txVal, tyVal, hxSh, hySh, hIn, hTxEnv, hTyEnv, fun ch r col => (hCoreEq ch r col).symm⟩
    | _ => cases hcnPred
  | slice4D _ _ _ _ _ _ _ _ _ =>
    refine relMatchesCore_step_unary_cond hSat hRel hNotInRel hFind hEv1 fun _ cn hcnPred hCnSat => ?_
    clear hSat hndV hRel hNotInRel hFind hEv1 cnodes vEnv vEnv' cOutIds sEnv
    cases cn with
    | slice4D cIn _ _ _ _ _ _ _ _ =>
      simp only [matchesCoreSlice4D, Bool.and_eq_true, beq_iff_eq] at hcnPred
      rcases hcnPred with ⟨⟨⟨⟨⟨⟨⟨hIn, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
      rcases hCnSat with ⟨_, _, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
      exact ⟨cIn, txVal, tyVal, hxSh, hySh, hIn, hTxEnv, hTyEnv, fun ch r col => (hCoreEq ch r col).symm⟩
    | _ => cases hcnPred
  | hwConcat _ _ _ _ _ =>
    dsimp only [evalDagNode] at hEv1
    refine relMatchesCore_step_opt hSat hRel hNotInRel hFind hEv1 fun _ hluC cn hcnPred hCnSat => ?_
    clear hSat hndV hNotInRel hFind hEv1 cnodes vEnv' cOutIds sEnv
    cases cn with
    | hwConcat cInIds _ _ cOutDims cAxis =>
      simp only [matchesCoreHwConcat, Bool.and_eq_true, beq_iff_eq] at hcnPred
      rcases hcnPred with ⟨⟨⟨hAllRel, rfl⟩, rfl⟩, rfl⟩
      rcases hCnSat with ⟨tyVal, hySh, tsC, hTyEnv, hCci, hCoreEq⟩
      exact ⟨tyVal, hySh, hTyEnv, fun ch r col => by
        rw [hCoreEq ch r col]
        exact evalHwConcatPixel_of_allRelated hRel cAxis cOutDims hAllRel hluC hCci ch r col _⟩
    | _ => cases hcnPred

theorem validateDagNodes_sound :
    ∀ {cnodes : List DagAneNode} {anodes : List DagAneNode}
      {sEnv sEnvOut : List (ValueId × TensorDims)}
      {rel relFinal : List (ValueId × ValueId)} {vEnv vEnvFinal : DagEnv} {cEnvFinal : Env UInt16},
      (∀ cn ∈ cnodes, CoreNodeSatisfied cEnvFinal cn) →
      DagNodesValid sEnv anodes sEnvOut →
      RelDomainIn sEnv rel →
      RelMatchesCore rel vEnv cEnvFinal →
      validateDagNodes cnodes rel anodes = .ok relFinal →
      evalDagNodes vEnv anodes = some vEnvFinal →
      RelMatchesCore relFinal vEnvFinal cEnvFinal
  | _, [], _, _, rel, relFinal, vEnv, vEnvFinal, _, _, _, _, hRel, hVal, hEv => by
    cases hVal; cases hEv; exact hRel
  | cnodes, an :: rest, sEnv, sEnvOut, rel, relFinal, vEnv, vEnvFinal, cEnvFinal,
    hSat, ⟨hndV, hrestV⟩, hDom, hRel, hVal, hEv => by
    unfold validateDagNodes at hVal
    obtain ⟨cOutIds, hFind, hValRest⟩ := except_bind_ok hVal
    unfold evalDagNodes at hEv
    rcases hEv1 : evalDagNode vEnv an with _ | vEnv'; · simp [hEv1] at hEv
    simp only [hEv1] at hEv
    have hFreshOut : lookupShape sEnv an.outId = none := by
      cases an <;> first | exact hndV.2.2.2.1 | exact hndV.2.2.2.2.2.2.2.1
    have hNotInRel : ∀ cVid, (an.outId, cVid) ∉ rel := by
      intro cVid hmem; have hsome := hDom (an.outId, cVid) hmem; simp [hFreshOut] at hsome
    have hDom' : RelDomainIn ((an.outId, an.outDims) :: sEnv)
        ((cOutIds.map fun cOut => (an.outId, cOut)) ++ rel) := by
      intro p hp
      rcases List.mem_append.mp hp with hpNew | hpOld
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpNew; simp [lookupShape]
      · have hne : an.outId ≠ p.1 := fun h => by have := hDom p hpOld; simp [← h, hFreshOut] at this
        simp [lookupShape, beq_false_of_ne hne, hDom p hpOld]
    have hRel' := validateDagNode_step hSat hndV hRel hNotInRel hFind hEv1
    have ⟨hDom'', hRel''⟩ := closeIdentitySlices_sound hSat hDom' hRel'
    exact validateDagNodes_sound hSat hrestV hDom'' hRel'' hValRest hEv

end Vane.Proofs
