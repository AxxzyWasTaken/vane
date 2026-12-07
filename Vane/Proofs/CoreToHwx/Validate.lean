module

public import Vane.Proofs.CoreToHwx.Common
import all Vane.Pe
import Vane.Proofs.BackendDag.Conv
import Vane.Proofs.BackendDag.Pool
import Vane.Proofs.BackendNeAct
import Vane.Proofs.ProofHelpers

public section

/-!
# CoreIR ↔ `DagAneNode` Translation Validation Soundness (`validateDagNodes_sound`)

Proves matcher specs (`matchesCore*_spec`), identity-slice closure (`closeIdentitySlices_sound`),
and step-by-step relational soundness (`validateDagNodes_sound`) between CoreIR and `DagAneNode`s.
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
  unfold isRelated
  rw [List.any_eq_true]
  constructor
  · rintro ⟨⟨a', c'⟩, hmem, hp⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    rcases hp with ⟨rfl, rfl⟩
    exact hmem
  · intro hmem
    exact ⟨(a, c), hmem, by simp⟩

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
  | [], [], m0, h => by
    cases h
    exact ⟨rfl, (fun _ hi _ => by cases hi), rfl⟩
  | [], _ :: _, _, h => by simp [matchInputs] at h
  | _ :: _, [], _, h => by simp [matchInputs] at h
  | a :: as, c :: cs, m0, h => by
    unfold matchInputs at h
    split at h
    · cases h
    · rename_i hdim
      have hdimEq : a.dims = c.dims := tensorDims_eq_of_not_bne_c2a hdim
      obtain ⟨mRest, hmRest, hOk⟩ := except_bind_ok h
      cases hOk
      have ⟨hlen, hdims, hzip⟩ := matchInputs_props hmRest
      refine ⟨by simp [hlen], ?_, by simp [hzip]⟩
      intro i hi hc
      cases i with
      | zero => exact hdimEq
      | succ k => exact hdims k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hc)

-- ============================================================================
-- 4a. BEq Lawfulness & Core-Node Matcher Specifications
-- ============================================================================

private theorem peBinOp_eq_of_beq {a b : PeBinOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem neActOpDesc_eq_of_beq {a b : NeActOpDesc} (h : (a == b) = true) : a = b := by
  cases a with
  | generalLut t1 p1 s1 =>
    cases b with
    | generalLut t2 p2 s2 =>
      change (t1 == t2 && (p1 == p2 && s1 == s2)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    | _ => cases h
  | _ =>
    cases b <;>
      simp only [BEq.beq, instBEqNeActOpDesc.beq] at h <;>
      first
      | rfl
      | cases h
      | (split at h
         · rename_i hct
           first
           | (cases hct; done)
           | (simp only [Bool.and_eq_true, decide_eq_true_eq] at h
              first | (rcases h with ⟨rfl, rfl⟩; rfl) | (subst h; rfl))
         · cases h)

private theorem dagNodeOp_eq_of_beq {a b : DagNodeOp} (h : (a == b) = true) : a = b := by
  cases a with
  | peAbs => cases b <;> first | rfl | cases h
  | peSquare => cases b <;> first | rfl | cases h
  | peChain i1 b1 s1 =>
    cases b with
    | peChain i2 b2 s2 =>
      change (i1 == i2 && (b1 == b2 && s1 == s2)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    | _ => cases h
  | neAct op1 =>
    cases b with
    | neAct op2 => exact congrArg DagNodeOp.neAct (neActOpDesc_eq_of_beq (show (op1 == op2) = true from h))
    | _ => cases h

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

private theorem convActDesc_eq_of_beq {a b : ConvActDesc} (h : (a == b) = true) : a = b := by
  cases a with
  | none => cases b <;> first | rfl | cases h
  | relu => cases b <;> first | rfl | cases h
  | lut op1 =>
    cases b with
    | lut op2 => exact congrArg ConvActDesc.lut (neActOpDesc_eq_of_beq (show (op1 == op2) = true from h))
    | _ => cases h

private theorem pePoolKind_eq_of_beq_c2a {a b : PePoolKind} (h : (a == b) = true) : a = b := by
  cases a with
  | max => cases b <;> first | rfl | cases h
  | avg e1 =>
    cases b with
    | avg e2 => rw [beq_iff_eq.mp (show (e1 == e2) = true from h)]
    | _ => cases h

private theorem nePoolKind_eq_of_beq_c2a {a b : NePoolKind} (h : (a == b) = true) : a = b := by
  cases a with
  | max => cases b <;> first | rfl | cases h
  | avg s1 =>
    cases b with
    | avg s2 => rw [beq_iff_eq.mp (show (s1 == s2) = true from h)]
    | _ => cases h

private theorem peReduceKind_eq_of_beq_c2a {a b : PeReduceKind} (h : (a == b) = true) : a = b := by
  cases a; cases b
  unfold BEq.beq instBEqPeReduceKind instBEqPeReduceKind.beq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem neChannelReduceKind_eq_of_beq_c2a {a b : NeChannelReduceKind} (h : (a == b) = true) : a = b := by
  cases a with
  | max => cases b <;> first | rfl | cases h
  | min => cases b <;> first | rfl | cases h
  | sum s1 =>
    cases b with
    | sum s2 => rw [beq_iff_eq.mp (show (s1 == s2) = true from h)]
    | _ => cases h

private theorem list_tensorDims_eq_of_beq : ∀ {a b : List TensorDims}, (a == b) = true → a = b
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    have h1 : (x == y) = true ∧ (xs == ys) = true := by
      simpa [BEq.beq, List.beq, Bool.and_eq_true] using h
    rw [tensorDims_eq_of_beq h1.1, list_tensorDims_eq_of_beq h1.2]
  | [], _ :: _, h | _ :: _, [], h => by cases h

private theorem quantConvWeights_eq_of_beq {a b : QuantConvWeights} (h : (a == b) = true) : a = b := by
  cases a with
  | pal w1 p1 c1 =>
    cases b with
    | pal w2 p2 c2 =>
      change (w1 == w2 && (p1 == p2 && c1 == c2)) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl, rfl⟩; rfl
    | int _ _ _ _ _ _ => cases h
  | int k1 c1 s1 p1 z1 f1 =>
    cases b with
    | pal _ _ _ => cases h
    | int k2 c2 s2 p2 z2 f2 =>
      change (k1 == k2 && (c1 == c2 && (s1 == s2 && (p1 == p2 && (z1 == z2 && f1 == f2))))) = true at h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

private theorem matchesCoreUnary_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aDims : TensorDims} {aOp : DagNodeOp} {cn : DagAneNode}
    (h : matchesCoreUnary rel aIn aDims aOp cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧ cn = .unary cIn cn.outId aDims aOp := by
  cases cn with
  | unary cIn' _ _ _ =>
    simp only [matchesCoreUnary, Bool.and_eq_true] at h
    rcases h with ⟨⟨hIn, hd⟩, hop⟩
    rw [tensorDims_eq_of_beq hd, dagNodeOp_eq_of_beq hop]
    exact ⟨cIn', hIn, rfl⟩
  | _ => simp [matchesCoreUnary] at h

private theorem matchesCoreBinary_spec {rel : List (ValueId × ValueId)} {aX aZ : ValueId}
    {aXDims aZDims aOutDims : TensorDims} {aOp : PeBinOp} {cn : DagAneNode}
    (h : matchesCoreBinary rel aX aZ aXDims aZDims aOutDims aOp cn = true) :
    ∃ cX cZ, isRelated rel aX cX = true ∧ isRelated rel aZ cZ = true ∧
      cn = .binary cX cZ cn.outId aXDims aZDims aOutDims aOp false := by
  cases cn with
  | binary cX' cZ' _ _ _ _ _ _ =>
    simp only [matchesCoreBinary, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨⟨⟨⟨rfl, hx⟩, hz⟩, hxd⟩, hzd⟩, hod⟩, hop⟩
    rw [tensorDims_eq_of_beq hxd, tensorDims_eq_of_beq hzd, tensorDims_eq_of_beq hod, peBinOp_eq_of_beq hop]
    exact ⟨cX', cZ', hx, hz, rfl⟩
  | _ => simp [matchesCoreBinary] at h

private theorem matchesCoreNeConv_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aKh aKw aSy aSx aPt aPl : Nat} {aIsDw : Bool}
    {aWeights : Array UInt16} {aBias? : Option (Array UInt16)} {aAct : ConvActDesc}
    {aHx aVy : Nat} {aEdgePad : Bool}
    {cn : DagAneNode}
    (h : matchesCoreNeConv rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw
      aWeights aBias? aAct aHx aVy aEdgePad cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .neConv cIn cn.outId aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw
        aWeights aBias? aAct aHx aVy aEdgePad := by
  cases cn with
  | neConv cIn' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    simp only [matchesCoreNeConv, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hInRel, hid⟩, hod⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hact⟩, rfl⟩, rfl⟩, rfl⟩
    rw [tensorDims_eq_of_beq hid, tensorDims_eq_of_beq hod, convActDesc_eq_of_beq hact]
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreNeConv] at h

private theorem matchesCoreNeConvQuant_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aKh aKw aPt aPl : Nat}
    {aQW : QuantConvWeights} {aBias? : Option (Array UInt16)} {aAct : ConvActDesc}
    {cn : DagAneNode}
    (h : matchesCoreNeConvQuant rel aIn aInDims aOutDims aKh aKw aPt aPl aQW aBias? aAct cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .neConvQuant cIn cn.outId aInDims aOutDims aKh aKw aPt aPl aQW aBias? aAct := by
  cases cn with
  | neConvQuant cIn' _ _ _ _ _ _ _ _ _ _ =>
    simp only [matchesCoreNeConvQuant, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hInRel, hid⟩, hod⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hqw⟩, rfl⟩, hact⟩
    rw [tensorDims_eq_of_beq hid, tensorDims_eq_of_beq hod, quantConvWeights_eq_of_beq hqw, convActDesc_eq_of_beq hact]
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreNeConvQuant] at h

private theorem matchesCorePePool_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aKh aKw aSy aSx aPt aPl : Nat} {aKind : PePoolKind}
    {cn : DagAneNode}
    (h : matchesCorePePool rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .pePool cIn cn.outId aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind := by
  cases cn with
  | pePool cIn' _ _ _ _ _ _ _ _ _ _ =>
    simp only [matchesCorePePool, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hInRel, hid⟩, hod⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hk⟩
    rw [tensorDims_eq_of_beq hid, tensorDims_eq_of_beq hod, pePoolKind_eq_of_beq_c2a hk]
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCorePePool] at h

private theorem matchesCoreNePool_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aKh aKw aSy aSx aPt aPl : Nat} {aKind : NePoolKind}
    {cn : DagAneNode}
    (h : matchesCoreNePool rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .nePool cIn cn.outId aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind := by
  cases cn with
  | nePool cIn' _ _ _ _ _ _ _ _ _ _ =>
    simp only [matchesCoreNePool, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hInRel, hid⟩, hod⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hk⟩
    rw [tensorDims_eq_of_beq hid, tensorDims_eq_of_beq hod, nePoolKind_eq_of_beq_c2a hk]
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreNePool] at h

private theorem matchesCoreCSlice_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aCStart : Nat} {cn : DagAneNode}
    (h : matchesCoreCSlice rel aIn aInDims aOutDims aCStart cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .cSlice cIn cn.outId aInDims aOutDims aCStart := by
  cases cn with
  | cSlice cIn' _ _ _ _ =>
    simp only [matchesCoreCSlice, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hInRel, hid⟩, hod⟩, rfl⟩
    rw [tensorDims_eq_of_beq hid, tensorDims_eq_of_beq hod]
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreCSlice] at h

private theorem matchesCoreCConcat_spec {rel : List (ValueId × ValueId)} {aInIds : List ValueId}
    {aInDims : List TensorDims} {aOutDims : TensorDims} {cn : DagAneNode}
    (h : matchesCoreCConcat rel aInIds aInDims aOutDims cn = true) :
    ∃ cInIds, allRelated rel aInIds cInIds = true ∧
      cn = .cConcat cInIds cn.outId aInDims aOutDims := by
  cases cn with
  | cConcat cInIds _ _ _ =>
    simp only [matchesCoreCConcat, Bool.and_eq_true] at h
    rcases h with ⟨⟨hRel, hds⟩, hod⟩
    rw [list_tensorDims_eq_of_beq hds, tensorDims_eq_of_beq hod]
    exact ⟨cInIds, hRel, rfl⟩
  | _ => simp [matchesCoreCConcat] at h

private theorem matchesCorePeReduce_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aRc aRh : Bool} {aKind : PeReduceKind} {cn : DagAneNode}
    (h : matchesCorePeReduce rel aIn aInDims aOutDims aRc aRh aKind cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .peReduce cIn cn.outId aInDims aOutDims aRc aRh aKind := by
  cases cn with
  | peReduce cIn' _ _ _ _ _ _ =>
    simp only [matchesCorePeReduce, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨hInRel, hid⟩, hod⟩, rfl⟩, rfl⟩, hk⟩
    rw [tensorDims_eq_of_beq hid, tensorDims_eq_of_beq hod, peReduceKind_eq_of_beq_c2a hk]
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCorePeReduce] at h

private theorem matchesCoreNeChannelReduce_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aKind : NeChannelReduceKind} {cn : DagAneNode}
    (h : matchesCoreNeChannelReduce rel aIn aInDims aOutDims aKind cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .neChannelReduce cIn cn.outId aInDims aOutDims aKind := by
  cases cn with
  | neChannelReduce cIn' _ _ _ _ =>
    simp only [matchesCoreNeChannelReduce, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hInRel, hid⟩, hod⟩, hk⟩
    rw [tensorDims_eq_of_beq hid, tensorDims_eq_of_beq hod, neChannelReduceKind_eq_of_beq_c2a hk]
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreNeChannelReduce] at h

private theorem matchesCoreConstAnchor_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims : TensorDims} {cn : DagAneNode}
    (h : matchesCoreConstAnchor rel aIn aInDims cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .constAnchor cIn cn.outId aInDims := by
  cases cn with
  | constAnchor cIn' _ _ =>
    simp only [matchesCoreConstAnchor, Bool.and_eq_true] at h
    rw [tensorDims_eq_of_beq h.2]
    exact ⟨cIn', h.1, rfl⟩
  | _ => simp [matchesCoreConstAnchor] at h

private theorem matchesCoreSlice4D_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aC0 aH0 aW0 aCStep aHStep : Nat} {cn : DagAneNode}
    (h : matchesCoreSlice4D rel aIn aInDims aOutDims aC0 aH0 aW0 aCStep aHStep cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .slice4D cIn cn.outId aInDims aOutDims aC0 aH0 aW0 aCStep aHStep := by
  cases cn with
  | slice4D cIn' _ _ _ _ _ _ _ _ =>
    simp only [matchesCoreSlice4D, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨hInRel, hid⟩, hod⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rw [tensorDims_eq_of_beq hid, tensorDims_eq_of_beq hod]
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreSlice4D] at h

private theorem matchesCoreHwConcat_spec {rel : List (ValueId × ValueId)} {aInIds : List ValueId}
    {aInDims : List TensorDims} {aOutDims : TensorDims} {aAxis : Nat} {cn : DagAneNode}
    (h : matchesCoreHwConcat rel aInIds aInDims aOutDims aAxis cn = true) :
    ∃ cInIds, allRelated rel aInIds cInIds = true ∧
      cn = .hwConcat cInIds cn.outId aInDims aOutDims aAxis := by
  cases cn with
  | hwConcat cInIds _ _ _ _ =>
    simp only [matchesCoreHwConcat, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hRel, hds⟩, hod⟩, rfl⟩
    rw [list_tensorDims_eq_of_beq hds, tensorDims_eq_of_beq hod]
    exact ⟨cInIds, hRel, rfl⟩
  | _ => simp [matchesCoreHwConcat] at h

-- ============================================================================
-- 4b. Identity-Slice Closure & Relation-Step Helpers
-- ============================================================================

private theorem closeIdentitySlices_extend
    {sEnv : List (ValueId × TensorDims)} {vEnv : DagEnv} {cEnvFinal : Env UInt16}
    {rel : List (ValueId × ValueId)} {cIn cOut : ValueId} {cInD : TensorDims}
    {txVal tyVal : TensorVal UInt16}
    {hxSh : logicalToDims? txVal.shape = some cInD}
    {hySh : logicalToDims? tyVal.shape = some cInD}
    (hTxEnv : cEnvFinal cIn = some txVal) (hTyEnv : cEnvFinal cOut = some tyVal)
    (hPixEq : ∀ ch r col,
      tensorValToTensorLogical cInD txVal hxSh ch r col =
        tensorValToTensorLogical cInD tyVal hySh ch r col)
    (hDom : RelDomainIn sEnv rel) (hRel : RelMatchesCore rel vEnv cEnvFinal) :
    let rel' := (rel.filter (fun p => p.2 == cIn)).map (fun p => (p.1, cOut)) ++ rel
    RelDomainIn sEnv rel' ∧ RelMatchesCore rel' vEnv cEnvFinal := by
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with hpNew | hpOld
    · obtain ⟨q, hqMem, _, rfl⟩ := mem_map_filter_iff.mp hpNew
      exact hDom q hqMem
    · exact hDom p hpOld
  · intro aVid cVid hIsRel d t hlv
    rw [isRelated_iff] at hIsRel
    rcases List.mem_append.mp hIsRel with hNew | hOld
    · obtain ⟨⟨qa, qc⟩, hqMem, hqEq, hPair⟩ := mem_map_filter_iff.mp hNew
      injection hPair with hA hC; subst hA; subst hC
      have hqCIn : qc = cIn := beq_iff_eq.mp hqEq
      obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ :=
        hRel qa cIn (isRelated_iff.mpr (hqCIn ▸ hqMem)) d t hlv
      cases some_eq_of_eq_some hInEnv hTxEnv
      cases some_eq_of_eq_some hInSh hxSh
      exact ⟨tyVal, hySh, hTyEnv, fun ch r col => (hInEq ch r col).trans (hPixEq ch r col)⟩
    · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv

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
      unfold closeIdentitySlices; dsimp only
      by_cases hId : (cStart == 0 && cOutD == cInD) = true
      · simp only [hId, ↓reduceIte]
        simp only [Bool.and_eq_true] at hId
        have hc0 : cStart = 0 := beq_iff_eq.mp hId.1
        have hdEq : cOutD = cInD := tensorDims_eq_of_beq hId.2
        rcases hSat (.cSlice cIn cOut cInD cOutD cStart) (List.mem_cons_self ..) with
          ⟨_, _, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hPix⟩
        subst hdEq; subst hc0
        have ⟨hDom', hRel'⟩ := closeIdentitySlices_extend (hxSh := hxSh) (hySh := hySh)
          hTxEnv hTyEnv (fun ch r col => by rw [hPix ch r col]; congr 1; apply Fin.ext; simp) hDom hRel
        exact closeIdentitySlices_sound hSatRest hDom' hRel'
      · simp only [hId, Bool.false_eq_true, ↓reduceIte]
        exact closeIdentitySlices_sound hSatRest hDom hRel
    | reshape cIn cOut cInD cOutD applyNorm =>
      cases applyNorm with
      | true => unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel
      | false =>
        unfold closeIdentitySlices; dsimp only
        by_cases hId : (cOutD == cInD) = true
        · simp only [hId, ↓reduceIte]
          have hdEq : cOutD = cInD := tensorDims_eq_of_beq hId
          rcases hSat (.reshape cIn cOut cInD cOutD false) (List.mem_cons_self ..) with
            ⟨hinPos, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hPix⟩
          subst hdEq
          have ⟨hDom', hRel'⟩ := closeIdentitySlices_extend (hxSh := hxSh) (hySh := hySh)
            hTxEnv hTyEnv (fun ch r col => by
              rw [hPix ch r col]
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hhwPos : 0 < cOutD.h * cOutD.w := Nat.mul_pos hinPos.2.1 hinPos.2.2
              have hremLt : r.val * cOutD.w + col.val < cOutD.h * cOutD.w := by
                have h2 : (r.val + 1) * cOutD.w ≤ cOutD.h * cOutD.w := Nat.mul_le_mul_right _ r.isLt
                rw [Nat.add_mul, Nat.one_mul] at h2; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt _) h2
              have hflatEq : (ch.val * cOutD.h + r.val) * cOutD.w + col.val =
                  (r.val * cOutD.w + col.val) + ch.val * (cOutD.h * cOutD.w) := by
                rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm]
              have hDiv1 : ((ch.val * cOutD.h + r.val) * cOutD.w + col.val) / (cOutD.h * cOutD.w) = ch.val := by
                rw [hflatEq, Nat.add_mul_div_right _ _ hhwPos, Nat.div_eq_of_lt hremLt, Nat.zero_add]
              have hMod1 : ((ch.val * cOutD.h + r.val) * cOutD.w + col.val) % (cOutD.h * cOutD.w) = r.val * cOutD.w + col.val := by
                rw [hflatEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremLt]
              have hDiv2 : (r.val * cOutD.w + col.val) / cOutD.w = r.val := by
                rw [Nat.add_comm, Nat.add_mul_div_right _ _ hinPos.2.2, Nat.div_eq_of_lt col.isLt, Nat.zero_add]
              have hMod2 : (r.val * cOutD.w + col.val) % cOutD.w = col.val := by
                rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt col.isLt]
              dsimp only [tensorValToTensorLogical]; congr 1; apply Fin.ext
              simp only [flatIdx4D, hDiv1, hMod1, hDiv2, hMod2]) hDom hRel
          exact closeIdentitySlices_sound hSatRest hDom' hRel'
        · simp only [hId, Bool.false_eq_true, ↓reduceIte]
          exact closeIdentitySlices_sound hSatRest hDom hRel
    | transpose cIn cOut cInD cOutD perm =>
      unfold closeIdentitySlices; dsimp only
      by_cases hId : (perm == #[0, 1, 2, 3] && cOutD == cInD) = true
      · simp only [hId, ↓reduceIte]
        simp only [Bool.and_eq_true] at hId
        have hPermEq : perm = #[0, 1, 2, 3] := beq_iff_eq.mp hId.1
        have hdEq : cOutD = cInD := tensorDims_eq_of_beq hId.2
        rcases hSat (.transpose cIn cOut cInD cOutD perm) (List.mem_cons_self ..) with
          ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hPix⟩
        subst hdEq; subst hPermEq
        have ⟨hDom', hRel'⟩ := closeIdentitySlices_extend (hxSh := hxSh) (hySh := hySh)
          hTxEnv hTyEnv (fun ch r col => by
            rw [hPix ch r col]
            have hBnd : ch.val < cOutD.c ∧ r.val < cOutD.h ∧ col.val < cOutD.w := ⟨ch.isLt, r.isLt, col.isLt⟩
            have h1 : transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 1 = ch.val := rfl
            have h2 : transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 2 = r.val := rfl
            have h3 : transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 3 = col.val := rfl
            simp only [h1, h2, h3, hBnd, and_self, ↓reduceDIte]) hDom hRel
        exact closeIdentitySlices_sound hSatRest hDom' hRel'
      · simp only [hId, Bool.false_eq_true, ↓reduceIte]
        exact closeIdentitySlices_sound hSatRest hDom hRel
    | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _
    | pePool _ _ _ _ _ _ _ _ _ _ _ | nePool _ _ _ _ _ _ _ _ _ _ _ | cConcat _ _ _ _
    | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ | matmulTr _ _ _ _ _
    | neConvQuant _ _ _ _ _ _ _ _ _ _ _ | neMatmul _ _ _ _ _ _ _ _ _ _
    | matmulJoin _ _ _ _ _ _ | constAnchor _ _ _ | slice4D _ _ _ _ _ _ _ _ _
    | hwConcat _ _ _ _ _ =>
      unfold closeIdentitySlices; exact closeIdentitySlices_sound hSatRest hDom hRel

private theorem relMatchesCore_lookup_eq
    {rel : List (ValueId × ValueId)} {vEnv : DagEnv} {cEnvFinal : Env UInt16}
    (hRel : RelMatchesCore rel vEnv cEnvFinal)
    {aIn cIn : ValueId} {dIn : TensorDims} {tIn : Tensor UInt16 dIn}
    {txVal : TensorVal UInt16} {hxSh : logicalToDims? txVal.shape = some dIn}
    (hInRel : isRelated rel aIn cIn = true) (hluV : lookupDagVal vEnv aIn = some ⟨dIn, tIn⟩)
    (hTxEnv : cEnvFinal cIn = some txVal) :
    ∀ ch r col, tIn ch r col = tensorValToTensorLogical dIn txVal hxSh ch r col := by
  obtain ⟨cValIn, _, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
  cases some_eq_of_eq_some hInEnv hTxEnv
  exact hInEq

private theorem relMatchesCore_lookup_funext
    {rel : List (ValueId × ValueId)} {vEnv : DagEnv} {cEnvFinal : Env UInt16}
    (hRel : RelMatchesCore rel vEnv cEnvFinal)
    {aIn cIn : ValueId} {dIn : TensorDims} {tIn : Tensor UInt16 dIn}
    {txVal : TensorVal UInt16} {hxSh : logicalToDims? txVal.shape = some dIn}
    (hInRel : isRelated rel aIn cIn = true) (hluV : lookupDagVal vEnv aIn = some ⟨dIn, tIn⟩)
    (hTxEnv : cEnvFinal cIn = some txVal) :
    tIn = tensorValToTensorLogical dIn txVal hxSh := by
  funext ch r col
  exact relMatchesCore_lookup_eq hRel hInRel hluV hTxEnv ch r col

private theorem relMatchesCore_step
    {cnodes : List DagAneNode} {rel : List (ValueId × ValueId)}
    {vEnv : DagEnv} {cEnvFinal : Env UInt16}
    {aOut : ValueId} {dOut : TensorDims} {tOut : Tensor UInt16 dOut}
    {pred : DagAneNode → Bool} {errMsg : String} {cOutIds : List ValueId}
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
  have ⟨_, hIds⟩ := except_ite_err_ok hFind
  subst hIds
  intro aVid cVid hIsRel d t hlv
  rw [isRelated_iff] at hIsRel
  unfold lookupDagVal at hlv
  by_cases heq : aOut == aVid
  · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm
    subst hAVidEq
    simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv
    cases hlv
    rcases List.mem_append.mp hIsRel with hNew | hOld
    · obtain ⟨cn, hcnMem, hcnPred, hPair⟩ := mem_map_map_filter_iff.mp hNew
      injection hPair with _ hCOutEq
      subst hCOutEq
      exact hMatch cn hcnMem hcnPred
    · exact absurd hOld (hNotInRel cVid)
  · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
    rcases List.mem_append.mp hIsRel with hNew | hOld
    · obtain ⟨_, _, _, hPair⟩ := mem_map_map_filter_iff.mp hNew
      injection hPair with hAOutEq _
      subst hAOutEq; simp at heq
    · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv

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
    rcases hLu0 : lookupDagVal vEnv a with _ | ⟨dA0, tA0⟩
    · simp [hLu0] at hLuA
    rcases hLuRest : lookupDagConcatInputs vEnv hOut wOut as ds with _ | tsARest
    · simp [hLu0, hLuRest] at hLuA
    simp only [hLu0, hLuRest] at hLuA
    obtain ⟨⟨rfl, hh0, hw0⟩, hLuA⟩ := option_dite_some hLuA
    cases hLuA
    cases tsC with
    | nil => exact False.elim hCci
    | cons elemC tsCRest =>
      rcases elemC with ⟨dC0, tC0⟩
      rcases hCci with ⟨rfl, ⟨cVal0, hsh0, hcEnv0, htC0Eq⟩, hCciRest⟩
      have htA0Eq := relMatchesCore_lookup_eq hRel (hxSh := hsh0) hAllR.1 hLu0 hcEnv0
      unfold evalConcatPixel
      by_cases hc : ch < dC0.c ∧ dC0.h = hOut ∧ dC0.w = wOut
      · rw [dite_eq_left_of_eq_true (eq_true hc), dite_eq_left_of_eq_true (eq_true hc)]
        dsimp only
        rw [htA0Eq ⟨ch, hc.1⟩ ⟨r.val, hc.2.1.symm ▸ r.isLt⟩ ⟨col.val, hc.2.2.symm ▸ col.isLt⟩,
          htC0Eq ⟨ch, hc.1⟩ ⟨r.val, hc.2.1.symm ▸ r.isLt⟩ ⟨col.val, hc.2.2.symm ▸ col.isLt⟩]
      · rw [dite_eq_right_of_eq_false (eq_false hc), dite_eq_right_of_eq_false (eq_false hc)]
        exact evalConcatPixel_of_allRelated hRel hAllR.2 hLuRest hCciRest (ch - dC0.c) r col
  | _, _, [], _ :: _, _, _, _, hAllR, _, _, _, _, _ | _, _, _ :: _, [], _, _, _, hAllR, _, _, _, _, _ => by
    cases hAllR
  | _, _, _ :: _, _ :: _, [], _, _, _, hLuA, _, _, _, _ => by cases hLuA
  | _, _, [], [], _ :: _, _, _, _, hLuA, _, _, _, _ => by cases hLuA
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
    rcases hLu0 : lookupDagVal vEnv a with _ | ⟨dA0, tA0⟩
    · simp [hLu0] at hLu1
    rcases hLuR : lookupDagHwConcatInputs vEnv aAxis aOutDims as ds' with _ | ts1R
    · simp [hLu0, hLuR] at hLu1
    simp only [hLu0, hLuR] at hLu1
    obtain ⟨⟨rfl, _, _⟩, hEq⟩ := option_dite_some hLu1
    dsimp only at hEq; cases hEq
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
  | [], _ :: _, _, _, _, hAllR, _, _, _, _, _, _ | _ :: _, [], _, _, _, hAllR, _, _, _, _, _, _ => by
    cases hAllR
  | _ :: _, _ :: _, [], _, _, _, hLu1, _, _, _, _, _ => by cases hLu1
  | [], [], _ :: _, _, _, _, hLu1, _, _, _, _, _ => by cases hLu1
  | [], [], [], _ :: _, _, _, hLu1, _, _, _, _, _ => by cases hLu1
  | [], [], [], [], _ :: _, _, _, hCci, _, _, _, _ => False.elim hCci

-- ============================================================================
-- 4c. Step-by-Step Relational Soundness (`validateDagNodes_sound`)
-- ============================================================================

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
    rcases hEv1 : evalDagNode vEnv an with _ | vEnv'
    · simp [hEv1] at hEv
    simp only [hEv1] at hEv
    have hFreshOut : lookupShape sEnv an.outId = none := by
      cases an with
      | neMatmul _ _ _ _ _ _ _ _ _ _ => exact hndV.2.2.2.2.2.2.2.1
      | unary _ _ _ _ | binary _ _ _ _ _ _ _ _ | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _
      | neConvQuant _ _ _ _ _ _ _ _ _ _ _ | pePool _ _ _ _ _ _ _ _ _ _ _
      | nePool _ _ _ _ _ _ _ _ _ _ _ | cSlice _ _ _ _ _ | cConcat _ _ _ _
      | peReduce _ _ _ _ _ _ _ | neChannelReduce _ _ _ _ _ | reshape _ _ _ _ _
      | transpose _ _ _ _ _ | matmulTr _ _ _ _ _ | matmulJoin _ _ _ _ _ _
      | constAnchor _ _ _ | slice4D _ _ _ _ _ _ _ _ _ | hwConcat _ _ _ _ _ =>
        exact hndV.2.2.2.1
    have hNotInRel : ∀ cVid, (an.outId, cVid) ∉ rel := by
      intro cVid hmem
      have hsome := hDom (an.outId, cVid) hmem
      simp [hFreshOut] at hsome
    have hDom' : RelDomainIn ((an.outId, an.outDims) :: sEnv)
        ((cOutIds.map fun cOut => (an.outId, cOut)) ++ rel) := by
      intro p hp
      rcases List.mem_append.mp hp with hpNew | hpOld
      · rw [List.mem_map] at hpNew; rcases hpNew with ⟨cOut, _, rfl⟩; simp [lookupShape]
      · have hne : (an.outId == p.1) = false := by
          cases hb : (an.outId == p.1)
          · rfl
          · exfalso
            have heq : an.outId = p.1 := beq_iff_eq.mp hb
            have hsome := hDom p hpOld
            rw [← heq, hFreshOut] at hsome; simp at hsome
        unfold lookupShape; simp only [hne, Bool.false_eq_true, ↓reduceIte]; exact hDom p hpOld
    have hRel' : RelMatchesCore ((cOutIds.map fun cOut => (an.outId, cOut)) ++ rel) vEnv' cEnvFinal := by
      cases an with
      | unary aIn aOut aDims aOp =>
        unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
        rcases hluV : lookupDagVal vEnv aIn with _ | ⟨dIn, tIn⟩; · simp [hluV] at hEv1
        simp only [hluV] at hEv1
        obtain ⟨rfl, hEv1⟩ := option_dite_some hEv1; cases hEv1
        refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
        obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreUnary_spec hcnPred
        have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
        rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
        have hInEq := relMatchesCore_lookup_eq hRel (hxSh := hxSh) hInRel hluV hTxEnv
        exact ⟨tyVal, hySh, hTyEnv, fun ch r col => by rw [hCoreEq ch r col, ← hInEq ch r col]⟩
      | binary aX aZ aOut aXDims aZDims aOutDims aOp rev =>
        unfold findMatchingCoreNodes at hFind
        cases rev with
        | true => simp at hFind
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hFind
          unfold evalDagNode at hEv1
          rcases hluVX : lookupDagVal vEnv aX with _ | ⟨dx, tx⟩; · simp [hluVX] at hEv1
          rcases hluVZ : lookupDagVal vEnv aZ with _ | ⟨dz, tz⟩; · simp [hluVX, hluVZ] at hEv1
          simp only [hluVX, hluVZ] at hEv1
          obtain ⟨⟨rfl, rfl, _⟩, hEv1⟩ := option_dite_some hEv1
          obtain ⟨hbA, hEv1⟩ := option_dite_some hEv1; cases hEv1
          refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
          obtain ⟨cX, cZ, hXRel, hZRel, hCnEq⟩ := matchesCoreBinary_spec hcnPred
          have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
          rcases hCnSat with ⟨_, txVal, tzVal, tyVal, hxSh, hzSh, hySh, hbxC, hbzC,
            hTxEnv, hTzEnv, hTyEnv, hCoreEq⟩
          have hXEq := relMatchesCore_lookup_eq hRel (hxSh := hxSh) hXRel hluVX hTxEnv
          have hZEq := relMatchesCore_lookup_eq hRel (hxSh := hzSh) hZRel hluVZ hTzEnv
          refine ⟨tyVal, hySh, hTyEnv, fun ch r col => ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hCoreEq ch r col]
          have hEqX : tx.bget hbA.1 ch r col = (tensorValToTensorLogical dx txVal hxSh).bget hbxC ch r col := by
            unfold Tensor.bget; exact hXEq _ _ _
          have hEqZ : tz.bget hbA.2 ch r col = (tensorValToTensorLogical dz tzVal hzSh).bget hbzC ch r col := by
            unfold Tensor.bget; exact hZEq _ _ _
          rw [hEqX, hEqZ]
      | neConv aIn aOut aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw aWeights aBias? aAct aHx aVy aEdgePad =>
        unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
        rcases hluV : lookupDagVal vEnv aIn with _ | ⟨dIn, tIn⟩; · simp [hluV] at hEv1
        rcases hEff : effectiveConvBias? (aOutDims.c * (aHx * aVy)) aBias? aAct with _ | effBias?; · simp [hluV, hEff] at hEv1
        simp only [hluV, hEff] at hEv1
        obtain ⟨rfl, hEv1⟩ := option_dite_some hEv1; cases hEv1
        refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
        obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreNeConv_spec hcnPred
        have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
        rcases aHx with _ | _ | _ <;> rcases aVy with _ | _ | _ <;> rcases aEdgePad with _ | _
        all_goals try exact False.elim hCnSat
        rcases hCnSat with ⟨effBias?', hEff', txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
        have hEff1 : effectiveConvBias? aOutDims.c aBias? aAct = some effBias? := by
          simpa using hEff
        cases some_eq_of_eq_some hEff' hEff1
        have hInEq := relMatchesCore_lookup_eq hRel (hxSh := hxSh) hInRel hluV hTxEnv
        refine ⟨tyVal, hySh, hTyEnv, fun ch r col => ?_⟩
        rw [hCoreEq ch r col]
        simp only [Nat.zero_add, Nat.div_one, Nat.mod_one, Nat.mul_one, Nat.add_zero]
        exact congrArg aAct.eval (evalNeConvPixel_congr rfl (fun _ _ _ _ _ => rfl)
          (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun ci _ y hy x hx => by
            by_cases hch : (if aIsDw then ch.val else ci) < dIn.c
            · simp only [hch, hy, hx, and_self, ↓reduceDIte]; exact hInEq ⟨_, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩
            · simp [hch])
      | neConvQuant aIn aOut aInDims aOutDims aKh aKw aPt aPl aQW aBias? aAct =>
        unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
        rcases hluV : lookupDagVal vEnv aIn with _ | ⟨dIn, tIn⟩; · simp [hluV] at hEv1
        simp only [hluV] at hEv1
        obtain ⟨rfl, hEv1⟩ := option_dite_some hEv1
        rcases hEvalA : evalNeConvQuantTensor dIn aOutDims aKh aKw aPt aPl aQW aBias? aAct tIn with _ | outTA
        · simp [hEvalA] at hEv1
        simp only [hEvalA, Option.some.injEq] at hEv1; subst hEv1
        refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
        obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreNeConvQuant_spec hcnPred
        have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
        rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEval⟩
        have htEq := relMatchesCore_lookup_funext hRel (hxSh := hxSh) hInRel hluV hTxEnv
        rw [htEq, hCoreEval] at hEvalA; cases hEvalA
        exact ⟨tyVal, hySh, hTyEnv, fun _ _ _ => rfl⟩
      | pePool aIn aOut aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind =>
        unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
        rcases hluV : lookupDagVal vEnv aIn with _ | ⟨dIn, tIn⟩; · simp [hluV] at hEv1
        simp only [hluV] at hEv1
        obtain ⟨rfl, hEv1⟩ := option_dite_some hEv1; cases hEv1
        refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
        obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCorePePool_spec hcnPred
        have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
        rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
        have hInEq := relMatchesCore_lookup_eq hRel (hxSh := hxSh) hInRel hluV hTxEnv
        refine ⟨tyVal, hySh, hTyEnv, fun ch r col => ?_⟩
        rw [hCoreEq ch r col]
        exact evalPePoolPixel_congr (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun y hy x hx => by
          by_cases hch : ch.val < dIn.c
          · simp only [hch, hy, hx, and_self, ↓reduceDIte]; exact hInEq ⟨ch.val, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩
          · simp [hch]
      | nePool aIn aOut aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind =>
        unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
        rcases hluV : lookupDagVal vEnv aIn with _ | ⟨dIn, tIn⟩; · simp [hluV] at hEv1
        simp only [hluV] at hEv1
        obtain ⟨rfl, hEv1⟩ := option_dite_some hEv1; cases hEv1
        refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
        obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreNePool_spec hcnPred
        have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
        rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
        have hInEq := relMatchesCore_lookup_eq hRel (hxSh := hxSh) hInRel hluV hTxEnv
        refine ⟨tyVal, hySh, hTyEnv, fun ch r col => ?_⟩
        rw [hCoreEq ch r col]
        exact evalNePoolPixel_congr (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun y hy x hx => by
          by_cases hch : ch.val < dIn.c
          · simp only [hch, hy, hx, and_self, ↓reduceDIte]; exact hInEq ⟨ch.val, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩
          · simp [hch]
      | cSlice aIn aOut aInDims aOutDims aCStart =>
        unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
        rcases hluV : lookupDagVal vEnv aIn with _ | ⟨dIn, tIn⟩; · simp [hluV] at hEv1
        simp only [hluV] at hEv1
        obtain ⟨⟨rfl, hh, hw, hcb⟩, hEv1⟩ := option_dite_some hEv1; cases hEv1
        refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
        obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreCSlice_spec hcnPred
        have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
        rcases hCnSat with ⟨_, _, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
        have hInEq := relMatchesCore_lookup_eq hRel (hxSh := hxSh) hInRel hluV hTxEnv
        exact ⟨tyVal, hySh, hTyEnv, fun ch r col => by
          rw [hCoreEq ch r col]; exact hInEq ⟨aCStart + ch.val, by omega⟩ ⟨r.val, by omega⟩ ⟨col.val, by omega⟩⟩
      | cConcat aInIds aOut aInDims aOutDims =>
        unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
        rcases hluC : lookupDagConcatInputs vEnv aOutDims.h aOutDims.w aInIds aInDims with _ | tsA
        · simp [hluC] at hEv1
        simp only [hluC, Option.some.injEq] at hEv1; subst hEv1
        refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
        obtain ⟨cInIds, hAllR, hCnEq⟩ := matchesCoreCConcat_spec hcnPred
        have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
        rcases hCnSat with ⟨tyVal, hySh, tsC, hTyEnv, hCci, hCoreEq⟩
        exact ⟨tyVal, hySh, hTyEnv, fun ch r col => by
          rw [hCoreEq ch r col]; exact evalConcatPixel_of_allRelated hRel hAllR hluC hCci ch.val r col⟩
      | peReduce aIn aOut aInDims aOutDims aRc aRh aKind =>
        unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
        rcases hluV : lookupDagVal vEnv aIn with _ | ⟨dIn, tIn⟩; · simp [hluV] at hEv1
        simp only [hluV] at hEv1
        obtain ⟨rfl, hEv1⟩ := option_dite_some hEv1; cases hEv1
        refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
        obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCorePeReduce_spec hcnPred
        have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
        rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
        have htEq := relMatchesCore_lookup_funext hRel (hxSh := hxSh) hInRel hluV hTxEnv
        exact ⟨tyVal, hySh, hTyEnv, fun ch r col => by rw [htEq, hCoreEq ch r col]⟩
      | neChannelReduce aIn aOut aInDims aOutDims aKind =>
        unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
        rcases hluV : lookupDagVal vEnv aIn with _ | ⟨dIn, tIn⟩; · simp [hluV] at hEv1
        simp only [hluV] at hEv1
        obtain ⟨rfl, hEv1⟩ := option_dite_some hEv1; cases hEv1
        refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
        obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreNeChannelReduce_spec hcnPred
        have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
        rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
        have htEq := relMatchesCore_lookup_funext hRel (hxSh := hxSh) hInRel hluV hTxEnv
        exact ⟨tyVal, hySh, hTyEnv, fun ch r col => by rw [htEq, hCoreEq ch r col]⟩
      | reshape aIn aOut aInDims aOutDims aApplyNorm =>
        unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
        rcases hluV : lookupDagVal vEnv aIn with _ | ⟨dIn, tIn⟩; · simp [hluV] at hEv1
        simp only [hluV] at hEv1
        obtain ⟨⟨rfl, hinC, hinH, hinW, hCnt⟩, hEv1⟩ := option_dite_some hEv1; cases hEv1
        refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
        obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreReshape_spec hcnPred
        have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
        rcases hCnSat with ⟨_, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
        have htEq := relMatchesCore_lookup_funext hRel (hxSh := hxSh) hInRel hluV hTxEnv
        exact ⟨tyVal, hySh, hTyEnv, fun ch r col => by rw [htEq, hCoreEq ch r col]⟩
      | transpose aIn aOut aInDims aOutDims aPerm =>
        unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
        rcases hluV : lookupDagVal vEnv aIn with _ | ⟨dIn, tIn⟩; · simp [hluV] at hEv1
        simp only [hluV] at hEv1
        obtain ⟨rfl, hEv1⟩ := option_dite_some hEv1; cases hEv1
        have hAOutC : aOutDims.c = dimAt dIn aPerm[1]! := hndV.2.2.2.2.2.2.2.2.2.2.2.1
        have hAOutH : aOutDims.h = dimAt dIn aPerm[2]! := hndV.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hAOutW : aOutDims.w = dimAt dIn aPerm[3]! := hndV.2.2.2.2.2.2.2.2.2.2.2.2.2
        refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
        obtain ⟨cIn, cPerm, hInRel, hPermEqv, hCnEq⟩ := matchesCoreTranspose_spec hcnPred
        have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
        rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
        have htEq := relMatchesCore_lookup_funext hRel (hxSh := hxSh) hInRel hluV hTxEnv
        refine ⟨tyVal, hySh, hTyEnv, fun ch r col => ?_⟩
        have ⟨hC1, hC2, hC3⟩ := permsEquivOnDims_transposeReadCoord hPermEqv hAOutC hAOutH hAOutW ch r col
        rw [htEq, hCoreEq ch r col]; dsimp only
        by_cases hB1 : transposeReadCoord aPerm ch.val r.val col.val 1 < dIn.c ∧
            transposeReadCoord aPerm ch.val r.val col.val 2 < dIn.h ∧
            transposeReadCoord aPerm ch.val r.val col.val 3 < dIn.w
        · have hB2 : transposeReadCoord cPerm ch.val r.val col.val 1 < dIn.c ∧
              transposeReadCoord cPerm ch.val r.val col.val 2 < dIn.h ∧
              transposeReadCoord cPerm ch.val r.val col.val 3 < dIn.w := by
            rw [← hC1, ← hC2, ← hC3]; exact hB1
          rw [dite_eq_left hB1, dite_eq_left hB2]
          congr 1 <;> (apply Fin.ext; first | exact hC1 | exact hC2 | exact hC3)
        · have hB2 : ¬(transposeReadCoord cPerm ch.val r.val col.val 1 < dIn.c ∧
              transposeReadCoord cPerm ch.val r.val col.val 2 < dIn.h ∧
              transposeReadCoord cPerm ch.val r.val col.val 3 < dIn.w) := by
            intro h; apply hB1; rw [hC1, hC2, hC3]; exact h
          rw [dite_eq_right hB1, dite_eq_right hB2]
      | matmulTr aIn aOut aHeads aRows aCols =>
        unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
        rcases hluV : lookupDagVal vEnv aIn with _ | ⟨dIn, tIn⟩; · simp [hluV] at hEv1
        simp only [hluV] at hEv1
        obtain ⟨⟨rfl, _, _, _⟩, hEv1⟩ := option_dite_some hEv1; cases hEv1
        refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
        obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreMatmulTr_spec hcnPred
        have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
        rcases hCnSat with ⟨_, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
        have htEq := relMatchesCore_lookup_funext hRel (hxSh := hxSh) hInRel hluV hTxEnv
        exact ⟨tyVal, hySh, hTyEnv, fun ch r col => by rw [htEq, hCoreEq ch r col]⟩
      | neMatmul aA aB aOut aHeads aM aK aN aM0 aTotalM aScaleBits =>
        unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
        rcases hluA : lookupDagVal vEnv aA with _ | ⟨da, ta⟩; · simp [hluA] at hEv1
        rcases hluB : lookupDagVal vEnv aB with _ | ⟨db, tb⟩; · simp [hluA, hluB] at hEv1
        simp only [hluA, hluB] at hEv1
        obtain ⟨⟨rfl, rfl, _, _, _⟩, hEv1⟩ := option_dite_some hEv1; cases hEv1
        refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
        obtain ⟨cA, cB, hARel, hBRel, hCnEq⟩ := matchesCoreNeMatmul_spec hcnPred
        have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
        rcases hCnSat with ⟨_, taVal, tbVal, tyVal, haSh, hbSh, hySh, hAEnv, hBEnv, hTyEnv, hCoreEq⟩
        have htaEq := relMatchesCore_lookup_funext hRel (hxSh := haSh) hARel hluA hAEnv
        have htbEq := relMatchesCore_lookup_funext hRel (hxSh := hbSh) hBRel hluB hBEnv
        exact ⟨tyVal, hySh, hTyEnv, fun ch r col => by rw [htaEq, htbEq, hCoreEq ch r col]⟩
      | matmulJoin aInIds aOut aHeads aTotalM aN aSliceMs =>
        unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
        rcases hluJ : lookupDagMatmulJoinInputs vEnv aHeads aN aInIds aSliceMs with _ | tsA
        · simp [hluJ] at hEv1
        simp only [hluJ] at hEv1
        obtain ⟨_, hEv1⟩ := option_dite_some hEv1; cases hEv1
        refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
        obtain ⟨cInIds, hAllRel, hCnEq⟩ := matchesCoreMatmulJoin_spec hcnPred
        have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
        rcases hCnSat with ⟨_, tyVal, hySh, tsC, hTyEnv, hJoinC, hCoreEq⟩
        exact ⟨tyVal, hySh, hTyEnv, fun ch r col => by
          rw [hCoreEq ch r col]
          exact evalMatmulJoinPixel_of_allRelated hRel hAllRel hluJ hJoinC
            (ch.val / aTotalM) (ch.val % aTotalM) col⟩
      | constAnchor aIn aOut aInDims =>
        unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
        rcases hluV : lookupDagVal vEnv aIn with _ | ⟨dIn, tIn⟩; · simp [hluV] at hEv1
        simp only [hluV] at hEv1
        obtain ⟨⟨rfl, hc, hh, hw⟩, hEv1⟩ := option_dite_some hEv1; cases hEv1
        refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
        obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreConstAnchor_spec hcnPred
        have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
        rcases hCnSat with ⟨_, _, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
        have hInEq := relMatchesCore_lookup_eq hRel (hxSh := hxSh) hInRel hluV hTxEnv
        exact ⟨tyVal, hySh, hTyEnv, fun ch r col => by
          rw [hCoreEq ch r col, ← hInEq ⟨0, hc⟩ ⟨0, hh⟩ ⟨0, hw⟩]⟩
      | slice4D aIn aOut aInDims aOutDims aC0 aH0 aW0 aCStep aHStep =>
        unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
        rcases hluV : lookupDagVal vEnv aIn with _ | ⟨dIn, tIn⟩; · simp [hluV] at hEv1
        simp only [hluV] at hEv1
        obtain ⟨⟨rfl, _, _, _⟩, hEv1⟩ := option_dite_some hEv1; cases hEv1
        refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
        obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreSlice4D_spec hcnPred
        have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
        rcases hCnSat with ⟨_, _, _, txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
        have hInEq := relMatchesCore_lookup_eq hRel (hxSh := hxSh) hInRel hluV hTxEnv
        exact ⟨tyVal, hySh, hTyEnv, fun ch r col => by rw [hCoreEq ch r col, ← hInEq _ _ _]⟩
      | hwConcat aInIds aOut aInDims aOutDims aAxis =>
        unfold findMatchingCoreNodes at hFind; unfold evalDagNode at hEv1
        rcases hluC : lookupDagHwConcatInputs vEnv aAxis aOutDims aInIds aInDims with _ | tsA
        · simp [hluC] at hEv1
        simp only [hluC, Option.some.injEq] at hEv1; subst hEv1
        refine relMatchesCore_step hRel hNotInRel hFind fun cn hcnMem hcnPred => ?_
        obtain ⟨cInIds, hAllRel, hCnEq⟩ := matchesCoreHwConcat_spec hcnPred
        have hCnSat := hSat cn hcnMem; rw [hCnEq] at hCnSat
        rcases hCnSat with ⟨tyVal, hySh, tsC, hTyEnv, hCci, hCoreEq⟩
        exact ⟨tyVal, hySh, hTyEnv, fun ch r col => by
          rw [hCoreEq ch r col]
          exact evalHwConcatPixel_of_allRelated hRel aAxis aOutDims hAllRel hluC hCci ch r col _⟩
    have ⟨hDom'', hRel''⟩ := closeIdentitySlices_sound hSat hDom' hRel'
    exact validateDagNodes_sound hSat hrestV hDom'' hRel'' hValRest hEv

end Vane.Proofs
