module

public import Vane.Proofs.CoreToHwx.ConstBinary
import all Vane.Pool
import Vane.Proofs.BackendDag.Conv

public section

/-!
# CoreIR Extraction Soundness (`extractCoreDagNode_step`, `evalCoreNodes_satisfies`)

Proves that extracting `DagAneNode`s from a CoreIR `SSAGraph` preserves exact fp16 semantics
under `coreFp16Sem`.
-/

namespace Vane.Proofs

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

-- ============================================================================
-- 1. Guard, Option, Shape, and Index Helpers
-- ============================================================================

private theorem option_none_ne_some {α : Type} {x : α} (h : (none : Option α) = some x) : False := by
  cases h

private theorem ite_none_eq_some {α : Type} {b : Bool} {x : Option α} {y : α}
    (h : (if b = true then none else x) = some y) : b = false ∧ x = some y := by
  cases b with
  | true => cases h
  | false => exact ⟨rfl, h⟩

private theorem ite_some_none_eq_some {α : Type} {b : Bool} {x : Option α} {y : α}
    (h : (if b = true then x else none) = some y) : b = true ∧ x = some y := by
  cases b with
  | true => exact ⟨rfl, h⟩
  | false => cases h

private theorem ite_prop_some_none {α : Type} {p : Prop} [Decidable p] {x : Option α} {y : α}
    (h : (if p then x else none) = some y) : p ∧ x = some y := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h; exact ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h; cases h

private theorem dite_some_none_eq_some {α : Type} {p : Prop} [Decidable p] {f : p → Option α} {y : α}
    (h : (if hp : p then f hp else none) = some y) : ∃ hp : p, f hp = some y := by
  by_cases hp : p
  · simp only [hp, ↓reduceDIte] at h; exact ⟨hp, h⟩
  · simp only [hp, ↓reduceDIte] at h; cases h

private theorem eq_none_of_isSome_false {α : Type} {o : Option α} (h : o.isSome = false) :
    o = none := by
  cases o with
  | none => rfl
  | some _ => cases h

private theorem eq_true_of_not_eq_false {b : Bool} (h : (!b) = false) : b = true := by
  cases b with
  | true => rfl
  | false => cases h

private theorem dtype_eq_fp16_of_bne_false {dt : DType} (h : (dt != .fp16) = false) :
    dt = .fp16 := by
  cases dt <;> first | rfl | cases h

private theorem bne_fp16_false {dt : DType} (h : dt = .fp16) : (dt != .fp16) = false := by
  rw [h]; rfl

private theorem eq_of_bne_false {α : Type} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a != b) = false) : a = b :=
  Classical.byContradiction fun hne => by
    have ht : (a != b) = true := bne_iff_ne.mpr hne
    rw [ht] at h; cases h

private theorem array_toList_nil_of_isEmpty {α : Type} {a : Array α} (h : a.isEmpty = true) :
    a.toList = [] := by
  rcases a with ⟨l⟩
  cases l with
  | nil => rfl
  | cons _ _ => cases h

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
  have ⟨hp, hEq⟩ := ite_prop_some_none h
  exact ⟨(Option.some.inj hEq).symm, hp⟩

private theorem logicalToDims_3d_inv {h0 m0 k0 : Nat} {d : TensorDims}
    (h : logicalToDims? [h0, m0, k0] = some d) :
    d = { c := h0 * m0, h := 1, w := k0 } ∧ 0 < h0 ∧ 0 < m0 ∧ 0 < k0 := by
  simp only [logicalToDims?] at h
  have ⟨hp, hEq⟩ := ite_some_none_eq_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨(Option.some.inj hEq).symm, hp.1.1, hp.1.2, hp.2⟩

private theorem logicalToDims_4d_inv {c0 h0 w0 : Nat} {d : TensorDims}
    (h : logicalToDims? [1, c0, h0, w0] = some d) :
    d = { c := c0, h := h0, w := w0 } ∧ 0 < c0 ∧ 0 < h0 ∧ 0 < w0 := by
  simp only [logicalToDims?] at h
  have ⟨hp, hEq⟩ := ite_some_none_eq_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
  exact ⟨(Option.some.inj hEq).symm, hp.1.1, hp.1.2, hp.2⟩

private theorem logicalToDims_cases {sh : List Nat} {d : TensorDims}
    (h : logicalToDims? sh = some d) :
    (∃ c, sh = [1, c] ∧ d = { c := c, h := 1, w := 1 } ∧ 0 < c) ∨
    (∃ h0 m0 k0, sh = [h0, m0, k0] ∧ d = { c := h0 * m0, h := 1, w := k0 } ∧ 0 < h0 ∧ 0 < m0 ∧ 0 < k0) ∨
    (∃ c0 h0 w0, sh = [1, c0, h0, w0] ∧ d = { c := c0, h := h0, w := w0 } ∧ 0 < c0 ∧ 0 < h0 ∧ 0 < w0) := by
  rcases sh with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨e, _ | _⟩⟩⟩⟩
  · cases h
  · simp [logicalToDims?] at h
  · rcases a with _ | _ | _
    · simp [logicalToDims?] at h
    · obtain ⟨hd, hb⟩ := logicalToDims_2d_inv h
      exact Or.inl ⟨b, rfl, hd, hb⟩
    · simp [logicalToDims?] at h
  · obtain ⟨hd, ha, hb, hc⟩ := logicalToDims_3d_inv h
    exact Or.inr (Or.inl ⟨a, b, c, rfl, hd, ha, hb, hc⟩)
  · rcases a with _ | _ | _
    · simp [logicalToDims?] at h
    · obtain ⟨hd, hb, hc, he⟩ := logicalToDims_4d_inv h
      exact Or.inr (Or.inr ⟨b, c, e, rfl, hd, hb, hc, he⟩)
    · simp [logicalToDims?] at h
  · simp [logicalToDims?] at h

private theorem logicalToDims_of_len4 {sh : List Nat} {d : TensorDims}
    (hLen : sh.length = 4) (hLog : logicalToDims? sh = some d) :
    sh = [1, d.c, d.h, d.w] := by
  rcases logicalToDims_cases hLog with ⟨c, rfl, _, _⟩ | ⟨h0, m0, k0, rfl, _, _, _, _⟩ | ⟨c0, h0, w0, rfl, hd, _, _, _⟩
  · cases hLen
  · cases hLen
  · rw [hd]

private theorem parseDims4D?_of_len4 {sh : Array Nat} {d : TensorDims}
    (hLen : sh.toList.length = 4) (hLog : logicalToDims? sh.toList = some d) :
    parseDims4D? sh = some d := by
  have h4 := logicalToDims_of_len4 hLen hLog
  have hLog4 : logicalToDims? [1, d.c, d.h, d.w] = some d := h4 ▸ hLog
  unfold parseDims4D?
  rw [h4]
  exact hLog4

private theorem fresh_guard_some {α : Type}
    {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv} {mat : CoreMatState}
    {outId : ValueId} {x : Option α} {res : α}
    (h : (if (lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome ||
             (lookupCoreQuant mat.qEnv outId).isSome then none
          else x) = some res) :
    lookupLogicalShape sEnv outId = none ∧
    lookupCoreConst constEnv outId = none ∧
    lookupCoreQuant mat.qEnv outId = none ∧
    x = some res := by
  have ⟨hf, hx⟩ := ite_none_eq_some h
  simp only [Bool.or_eq_false_iff] at hf
  exact ⟨eq_none_of_isSome_false hf.1.1, eq_none_of_isSome_false hf.1.2, eq_none_of_isSome_false hf.2, hx⟩

private theorem fp16_guard_some {α : Type} {allowLogical : Bool}
    {sEnv : CoreShapeEnv} {constEnv : CoreConstEnv} {mat : CoreMatState}
    {outId : ValueId} {outTy : TensorType}
    {f : TensorDims → Option α} {res : α}
    (h : (if (lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome ||
             (lookupCoreQuant mat.qEnv outId).isSome then none
          else if outTy.dtype != .fp16 then none
          else match (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
            | none => none
            | some outDims => f outDims) = some res) :
    lookupLogicalShape sEnv outId = none ∧
    lookupCoreConst constEnv outId = none ∧
    lookupCoreQuant mat.qEnv outId = none ∧
    outTy.dtype = .fp16 ∧
    ∃ outDims,
      logicalToDims? outTy.shape.toList = some outDims ∧
      (0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w) ∧
      f outDims = some res := by
  have ⟨hfS, hfC, hfQ, h1⟩ := fresh_guard_some h
  have ⟨hdt, h2⟩ := ite_none_eq_some h1
  cases hdims : (if allowLogical then logicalToDims? outTy.shape.toList else parseDims4D? outTy.shape) with
  | none => simp [hdims] at h2
  | some outDims =>
    simp only [hdims] at h2
    have hOutLog := outDims?_to_logicalToDims hdims
    exact ⟨hfS, hfC, hfQ, dtype_eq_fp16_of_bne_false hdt,
      outDims, hOutLog, logicalToDims_pos hOutLog, h2⟩

private theorem match_single_in_some {α : Type} {sEnv : CoreShapeEnv} {ins : List ValueId}
    {f : ValueId → List Nat → TensorDims → Option α} {res : α}
    (h : (match ins with
          | [inId] => match lookupLogicalShape sEnv inId with
            | some (inLog, inDims) => f inId inLog inDims
            | none => none
          | _ => none) = some res) :
    ∃ inId inLog inDims, ins = [inId] ∧ lookupLogicalShape sEnv inId = some (inLog, inDims) ∧
      f inId inLog inDims = some res := by
  rcases ins with _ | ⟨inId, _ | _⟩
  · cases h
  · cases hl : lookupLogicalShape sEnv inId with
    | none => simp [hl] at h
    | some p =>
      rcases p with ⟨inLog, inDims⟩
      simp only [hl] at h
      exact ⟨inId, inLog, inDims, rfl, hl, h⟩
  · cases h

private theorem lookupAll_singleton {α : Type} {env : Env α} {a : ValueId} {va : TensorVal α}
    {vs : List (TensorVal α)} (hlu : lookupAll env [a] = some vs) (ha : env a = some va) :
    vs = [va] := by
  simp only [lookupAll, ha, Option.some.injEq] at hlu
  exact hlu.symm

private theorem lookupAll_pair {α : Type} {env : Env α} {a b : ValueId} {va vb : TensorVal α}
    {vs : List (TensorVal α)} (hlu : lookupAll env [a, b] = some vs)
    (ha : env a = some va) (hb : env b = some vb) :
    vs = [va, vb] := by
  simp only [lookupAll, ha, hb, Option.some.injEq] at hlu
  exact hlu.symm

private theorem lookupAll_triple {α : Type} {env : Env α} {a b c : ValueId} {va vb vc : TensorVal α}
    {vs : List (TensorVal α)} (hlu : lookupAll env [a, b, c] = some vs)
    (ha : env a = some va) (hb : env b = some vb) (hc : env c = some vc) :
    vs = [va, vb, vc] := by
  simp only [lookupAll, ha, hb, hc, Option.some.injEq] at hlu
  exact hlu.symm

private theorem ceilDiv_sub_one_mul_lt {a b s : Nat} (hs : 0 < s) (hab : a < b) :
    (ceilDiv (b - a) s - 1) * s < b - a := by
  unfold ceilDiv
  have hne : (s == 0) = false := beq_false_of_ne (by omega)
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  have hPos : 1 ≤ (b - a + s - 1) / s := (Nat.le_div_iff_mul_le hs).mpr (by omega)
  have hdm := Nat.div_add_mod (b - a + s - 1) s
  rw [Nat.mul_comm s] at hdm
  have hmul : ((b - a + s - 1) / s - 1) * s + s = (b - a + s - 1) / s * s := by
    rw [Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left s hPos)]
  omega

private theorem slice_step_bound_lt {c0 c1 inC outC s : Nat}
    (hs : 1 ≤ s) (hc01 : c0 < c1) (hc1 : c1 ≤ inC) (hout : outC = ceilDiv (c1 - c0) s) :
    c0 + (outC - 1) * (if outC == 1 then 1 else s) < inC := by
  by_cases h1 : outC = 1
  · simp [h1]; omega
  · simp only [beq_false_of_ne h1, Bool.false_eq_true, ↓reduceIte]
    have := ceilDiv_sub_one_mul_lt (a := c0) (b := c1) (s := s) (by omega) hc01
    rw [hout]; omega

private theorem slice_elem_lt {c0 i outC step inC : Nat}
    (hi : i < outC) (hB : c0 + (outC - 1) * step < inC) :
    c0 + i * step < inC := by
  have := Nat.mul_le_mul_right step (show i ≤ outC - 1 by omega)
  omega

private theorem slice_mul_step_eq {i outC s : Nat} (hi : i < outC) :
    i * s = i * (if outC == 1 then 1 else s) := by
  by_cases h1 : outC = 1
  · have hi0 : i = 0 := by omega
    simp [hi0]
  · simp [beq_false_of_ne h1]

private theorem ceilDiv_one_eq {n : Nat} : ceilDiv n 1 = n := by
  unfold ceilDiv
  simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    Nat.add_sub_cancel, Nat.div_one]

private theorem div_mod_add_mul {a b c : Nat} (hc : c < b) :
    (a * b + c) / b = a ∧ (a * b + c) % b = c :=
  ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hc),
          Nat.div_eq_of_lt hc, Nat.zero_add],
   by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]⟩

private theorem bias_ofFn_eq {n : Nat} {tbVal : TensorVal UInt16} {bWords : Array UInt16}
    (htbSh : tbVal.shape = [n]) (hbSz : bWords.size = n)
    (htbData : ∀ i : Fin (shapeProd tbVal.shape), tbVal.data i = bWords.getD i.val 0x0000) :
    (Array.ofFn (n := n) fun i =>
      if hi : i.val < shapeProd tbVal.shape then tbVal.data ⟨i.val, hi⟩ else 0x0000) = bWords := by
  apply Array.ext
  · simp [hbSz]
  · intro i hi1 hi2
    simp only [Array.size_ofFn] at hi1
    have hiSh : i < shapeProd tbVal.shape := by rw [htbSh, shapeProd_1d_eq]; exact hi1
    simp only [Array.getElem_ofFn, hiSh, ↓reduceDIte]
    rw [htbData ⟨i, hiSh⟩]
    simp [Array.getD, hi2]

private theorem conv_pixel_eq {kh kw sh sw pt pl : Nat} {isDw : Bool}
    {inDims outDims : TensorDims} {wWords : Array UInt16} {bWords? : Option (Array UInt16)}
    {actDesc : ConvActDesc} {txVal rxVal twVal : TensorVal UInt16}
    {htxLog : logicalToDims? txVal.shape = some inDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims}
    (htwSh' : twVal.shape = [outDims.c, if isDw then 1 else inDims.c, kh, kw])
    (htwData : ∀ idx : Fin (shapeProd twVal.shape), twVal.data idx = wWords.getD idx.val 0x0000)
    (hRXPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col =
      tensorValToTensorLogical inDims txVal htxLog ch r col)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    actDesc.eval (evalNeConvPixel inDims.h inDims.w (if isDw then 1 else inDims.c) kh kw sh sw pt pl isDw
      (fun ci y x => if hc : ci < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        tensorValToTensorLogical inDims txVal htxLog ⟨ci, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
      (fun oc ci tp => if hi : (oc * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp < shapeProd twVal.shape then
        twVal.data ⟨(oc * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp, hi⟩ else 0x0000)
      (fun oc => match bWords? with | none => 0x0000 | some bs => bs.getD oc 0x0000)
      ch.val r.val col.val) =
    actDesc.eval (evalNeConvPixel inDims.h inDims.w (if isDw then 1 else inDims.c) kh kw sh sw pt pl isDw
      (fun ci y x => if hc : ci < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
        tensorValToTensorLogical inDims rxVal hrxLog ⟨ci, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
      (fun oc ci tp => wWords.getD ((oc * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp) 0x0000)
      (fun oc => match bWords? with | none => 0x0000 | some bs => bs.getD oc 0x0000)
      ch.val r.val col.val) :=
  congrArg actDesc.eval (evalNeConvPixel_congr rfl
    (fun ci hci tp htp _ => by
      have hlt : (ch.val * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp < shapeProd twVal.shape := by
        rw [htwSh']; exact conv_weight_idx_lt ch.isLt hci htp
      simp only [hlt, ↓reduceDIte, htwData])
    (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ _ _ _ _ => by
      split <;> (split; exact (hRXPix _ _ _).symm; rfl)))

private theorem unliftFp16Env_eq_some_inv {qEnv : Env CoreQuantScalar} {v : ValueId} {t : TensorVal UInt16}
    (h : unliftFp16Env qEnv v = some t) :
    qEnv v = some (liftFp16Tensor t) := by
  unfold unliftFp16Env at h
  cases hq : qEnv v with
  | none => simp [hq] at h
  | some qv =>
    simp only [hq, Option.bind_some] at h
    exact congrArg some (liftFp16Tensor_of_unlift h)

-- ============================================================================
-- 2. Shared Step Invariants, Postconditions, and Step-Closing Builders
-- ============================================================================

private def ExtractStepPre
    (synthBase nextSynthId : ValueId)
    (sEnv : CoreShapeEnv) (constEnv : CoreConstEnv) (aEnv : CoreAliasEnv) (mat : CoreMatState)
    (cEnv cEnvExt : Env UInt16) : Prop :=
  synthBase ≤ nextSynthId ∧
  (∀ p ∈ sEnv, p.1 < synthBase) ∧
  (∀ p ∈ sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w) ∧
  CoreEnvTyped sEnv cEnv ∧
  CoreConstEnvTyped constEnv cEnv ∧
  CoreAliasEnvValid sEnv aEnv cEnv ∧
  CoreMatStateValid synthBase nextSynthId sEnv constEnv cEnvExt mat ∧
  (∀ v < synthBase, cEnvExt v = cEnv v)

private def DagNodeOk (synthBase nextSynthId' : ValueId) (sEnv' : CoreShapeEnv)
    (cEnvExt' : Env UInt16) (cn : DagAneNode) : Prop :=
  CoreNodeSatisfied cEnvExt' cn ∧
  cn.outId < nextSynthId' ∧
  (cn.outId < synthBase → (lookupLogicalShape sEnv' cn.outId).isSome = true) ∧
  (∀ v ∈ cn.inIds, v < nextSynthId' ∧ (v < synthBase → (lookupLogicalShape sEnv' v).isSome = true))

private def ExtractStepPostCore
    (synthBase nextSynthId nextSynthId' : ValueId)
    (sEnv sEnv' : CoreShapeEnv) (constEnv' : CoreConstEnv)
    (aEnv' : CoreAliasEnv) (mat' : CoreMatState)
    (cNodes1 : List DagAneNode)
    (cEnv cEnv' cEnvExt : Env UInt16) : Prop :=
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
    (∀ cn ∈ cNodes1, DagNodeOk synthBase nextSynthId' sEnv' cEnvExt' cn)

private def ExtractStepPost
    (synthBase nextSynthId nextSynthId' : ValueId)
    (sEnv sEnv' : CoreShapeEnv) (constEnv' : CoreConstEnv)
    (aEnv' : CoreAliasEnv) (mat mat' : CoreMatState)
    (cNodes1 : List DagAneNode)
    (cEnv cEnv' cEnvExt : Env UInt16) : Prop :=
  mat'.qEnv = mat.qEnv ∧
  ExtractStepPostCore synthBase nextSynthId nextSynthId' sEnv sEnv' constEnv' aEnv' mat' cNodes1 cEnv cEnv' cEnvExt

private def ExtractQuantStepPost
    (synthBase nextSynthId nextSynthId' : ValueId)
    (sEnv sEnv' : CoreShapeEnv) (constEnv' : CoreConstEnv)
    (aEnv' : CoreAliasEnv) (mat' : CoreMatState)
    (cNodes1 : List DagAneNode)
    (qEnv qEnv' : Env CoreQuantScalar) (cEnvExt : Env UInt16) : Prop :=
  CoreQuantEnvTyped mat'.qEnv qEnv' ∧
  ExtractStepPostCore synthBase nextSynthId nextSynthId' sEnv sEnv' constEnv' aEnv' mat' cNodes1
    (unliftFp16Env qEnv) (unliftFp16Env qEnv') cEnvExt

section StepProofs
variable {allowLogical : Bool} {synthBase nextSynthId nextSynthId' : ValueId}
  {sEnv sEnv' : CoreShapeEnv} {constEnv constEnv' : CoreConstEnv}
  {aEnv aEnv' : CoreAliasEnv} {mat mat' : CoreMatState}
  {cNodes1 : List DagAneNode} {cEnv cEnvExt : Env UInt16}
  {name : String} {ins : List ValueId} {outId inId : ValueId} {outTy : TensorType}
  {inVals : List (TensorVal UInt16)} {txVal rxVal tyVal : TensorVal UInt16}
  {outLog rxLog : List Nat} {inDims outDims : TensorDims}
  {qEnv qEnv' : Env CoreQuantScalar}

private theorem evalNode_coreFp16_single_out
    {cEnv cEnv' : Env UInt16} {op : CoreOp}
    (hev : evalNode coreFp16Sem cEnv ⟨name, op, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some cEnv') :
    ∃ inVals tyVal,
      lookupAll cEnv ins = some inVals ∧
      coreFp16Sem.evalOp op inVals [outTy] = some [tyVal] ∧
      tyVal.shape = outTy.shape.toList ∧
      cEnv' = Env.set cEnv outId tyVal := by
  unfold evalNode at hev
  cases hlu : lookupAll cEnv ins with
  | none => simp [hlu] at hev
  | some inVals =>
    simp only [hlu, List.map_cons, List.map_nil] at hev
    cases hopEval : coreFp16Sem.evalOp op inVals [outTy] with
    | none => simp [hopEval] at hev
    | some outVals =>
      simp only [hopEval] at hev
      have ⟨hsm, hbind⟩ := ite_some_none_eq_some hev
      have houtValsLen := coreFp16Sem.evalOp_len op inVals [outTy] outVals hopEval
      rcases outVals with _ | ⟨tyVal, _ | _⟩
      · cases houtValsLen
      · simp only [shapesMatch, Bool.and_true] at hsm
        exact ⟨inVals, tyVal, rfl, hopEval, list_eq_of_beq hsm, (Option.some.inj hbind).symm⟩
      · cases houtValsLen

private theorem envSet_pres_shape {sEnv : CoreShapeEnv} {cEnv : Env UInt16}
    (hfreshS : lookupLogicalShape sEnv outId = none) :
    ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
      Env.set cEnv outId tyVal v = cEnv v := by
  intro v logSh d hlv; unfold Env.set
  have hne : v ≠ outId := fun h => by subst h; rw [hfreshS] at hlv; cases hlv
  simp [beq_false_of_ne hne]

private theorem envSet_pres_const {constEnv : CoreConstEnv} {cEnv : Env UInt16}
    (hfreshC : lookupCoreConst constEnv outId = none) :
    ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
      Env.set cEnv outId tyVal v = cEnv v := by
  intro v sh ws hlv; unfold Env.set
  have hne : v ≠ outId := fun h => by subst h; rw [hfreshC] at hlv; cases hlv
  simp [beq_false_of_ne hne]

private theorem lookupLogicalShape_lt {synthBase : ValueId} {sEnv : CoreShapeEnv}
    (hShapeLt : ∀ p ∈ sEnv, p.1 < synthBase)
    {v : ValueId} {logSh : List Nat} {d : TensorDims}
    (hlv : lookupLogicalShape sEnv v = some (logSh, d)) : v < synthBase := by
  obtain ⟨p, hp, hpid⟩ := lookupLogicalShape_mem_id hlv
  exact hpid ▸ hShapeLt p hp

private theorem lookupLogicalShape_cons_pres {sEnv : CoreShapeEnv}
     {outLog : List Nat} {outDims : TensorDims}
    (hfreshS : lookupLogicalShape sEnv outId = none) :
    ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
      lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d) := by
  intro v logSh d hlv
  have hne : outId ≠ v := fun h => by subst h; rw [hfreshS] at hlv; cases hlv
  unfold lookupLogicalShape; simp [beq_false_of_ne hne, hlv]

private theorem envSet_extAgree {synthBase : ValueId} {cEnv cEnvExt : Env UInt16}
    (hExtAgree : ∀ v < synthBase, cEnvExt v = cEnv v) :
    ∀ v < synthBase, Env.set cEnvExt outId tyVal v = Env.set cEnv outId tyVal v := by
  intro v hv; unfold Env.set
  by_cases heq : v == outId
  · simp [heq]
  · simp [heq, hExtAgree v hv]

private theorem envSet_presSynth {synthBase nextSynthId : ValueId} {cEnvExt : Env UInt16}
    (hOutLt : outId < synthBase) :
    ∀ v, synthBase ≤ v → v < nextSynthId → Env.set cEnvExt outId tyVal v = cEnvExt v := by
  intro v hlo _; unfold Env.set
  simp [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo))]

private theorem resolve_in_val
    {inId : ValueId} {inLog : List Nat} {inDims : TensorDims}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hinSh : lookupLogicalShape sEnv inId = some (inLog, inDims)) :
    ∃ (txVal rxVal : TensorVal UInt16) (rLogSh : List Nat),
      cEnv inId = some txVal ∧
      txVal.shape = inLog ∧
      ∃ (htxLog : logicalToDims? txVal.shape = some inDims)
        (hrxLog : logicalToDims? rxVal.shape = some inDims),
      lookupLogicalShape sEnv (resolveAlias aEnv inId) = some (rLogSh, inDims) ∧
      cEnv (resolveAlias aEnv inId) = some rxVal ∧
      (∀ ch r col,
        tensorValToTensorLogical inDims rxVal hrxLog ch r col =
          tensorValToTensorLogical inDims txVal htxLog ch r col) ∧
      resolveAlias aEnv inId < synthBase := by
  obtain ⟨txVal, htxEnv, htxSh, htxLog⟩ := hPre.2.2.2.1 inId inLog inDims hinSh
  obtain ⟨rLogSh, hRInSh, hRInFn⟩ := hPre.2.2.2.2.2.1.2 inId inLog inDims hinSh
  obtain ⟨rxVal, hrxLog, hrxEnv, hRPix⟩ := hRInFn txVal htxLog htxEnv
  exact ⟨txVal, rxVal, rLogSh, htxEnv, htxSh, htxLog, hrxLog, hRInSh, hrxEnv, hRPix,
    lookupLogicalShape_lt hPre.2.1 hRInSh⟩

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

private theorem coreQuantEnvTyped_of_agree {qEnvM : CoreQuantEnv}
    {qEnv1 qEnv2 : Env CoreQuantScalar}
    (hqtyped : CoreQuantEnvTyped qEnvM qEnv1)
    (hAgree : ∀ v isDeq qSh qW, lookupCoreQuant qEnvM v = some (isDeq, qSh, qW) → qEnv2 v = qEnv1 v) :
    CoreQuantEnvTyped qEnvM qEnv2 := by
  intro v isDeq qSh qW hlu
  have hEqV := hAgree v isDeq qSh qW hlu
  obtain ⟨co, ci, kh', kw', h1, h2, h3, h4, h5, h6, h7⟩ := hqtyped v isDeq qSh qW hlu
  refine ⟨co, ci, kh', kw', h1, h2, h3, h4, h5, h6, ?_⟩
  cases isDeq with
  | false => dsimp only at h7 ⊢; rw [hEqV]; exact h7
  | true =>
    rcases h7 with ⟨t, ht, hShT, hDataT⟩
    exact ⟨t, by rw [hEqV]; exact ht, hShT, hDataT⟩

private theorem forall_mem_singleton {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ x ∈ [a], P x := by
  intro x hx; rw [List.mem_singleton] at hx; subst hx; exact ha

private theorem forall_mem_pair {α : Type} {P : α → Prop} {a b : α}
    (ha : P a) (hb : P b) : ∀ x ∈ [a, b], P x := by
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl; exact ha; exact hb

private theorem forall_mem_triple {α : Type} {P : α → Prop} {a b c : α}
    (ha : P a) (hb : P b) (hc : P c) : ∀ x ∈ [a, b, c], P x := by
  intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl; exact ha; exact hb; exact hc

private theorem extractCoreConst_nonQuant {payload : ConstPayload}
    (hNotQ : ∀ q, payload ≠ .quant q)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .const payload, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    lookupLogicalShape sEnv outId = none ∧ lookupCoreConst constEnv outId = none ∧
    lookupCoreQuant mat.qEnv outId = none ∧ ins = [] ∧ outTy.hasPositiveDims = true ∧
    (match constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
      | some words => some ([], sEnv, (outId, outTy.shape.toList, words) :: constEnv, aEnv, mat, nextSynthId)
      | none => none) = some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId') := by
  have hNonQ :
      (if (lookupLogicalShape sEnv outId).isSome || (lookupCoreConst constEnv outId).isSome ||
          (lookupCoreQuant mat.qEnv outId).isSome then none
       else if !(Array.mk ins).isEmpty || !outTy.hasPositiveDims then none
       else match constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
         | some words => some ([], sEnv, (outId, outTy.shape.toList, words) :: constEnv, aEnv, mat, nextSynthId)
         | none => none) =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId') := by
    cases payload with
    | quant q => exact absurd rfl (hNotQ q)
    | fp16 _ | f32 _ => exact hext
  have ⟨hfS, hfC, hfQ, h1⟩ := fresh_guard_some hNonQ
  have ⟨hCond, h2⟩ := ite_none_eq_some h1
  simp only [Bool.or_eq_false_iff] at hCond
  exact ⟨hfS, hfC, hfQ, array_toList_nil_of_isEmpty (eq_true_of_not_eq_false hCond.1),
    eq_true_of_not_eq_false hCond.2, h2⟩

private theorem finishShapeExtBase
    {cEnv cEnvExt cEnvExt' : Env UInt16}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hQEnvEq : mat'.qEnv = mat.qEnv)
    (hNextLe : nextSynthId ≤ nextSynthId')
    (hAlias' : CoreAliasEnvValid ((outId, outLog, outDims) :: sEnv) aEnv' (Env.set cEnv outId tyVal))
    (hAgree' : ∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v)
    (hPresSyn' : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v)
    (hMat' : CoreMatStateValid synthBase nextSynthId' ((outId, outLog, outDims) :: sEnv) constEnv cEnvExt' mat')
    (hNodesOk : ∀ cn ∈ cNodes1, DagNodeOk synthBase nextSynthId' ((outId, outLog, outDims) :: sEnv) cEnvExt' cn) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv ((outId, outLog, outDims) :: sEnv) constEnv aEnv' mat mat'
      cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  rcases hPre with ⟨_, hShapeLt, hall, htyped, hctyped, _, _, _⟩
  have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := tyVal) hfreshS
  have hPresC := envSet_pres_const (cEnv := cEnv) (tyVal := tyVal) hfreshC
  have hPresShape := lookupLogicalShape_cons_pres (outLog := outLog) (outDims := outDims) hfreshS
  have hShapeLt' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, p.1 < synthBase := fun p hm => by
    rcases List.mem_cons.mp hm with rfl | hm'; exact hOutLt; exact hShapeLt p hm'
  have hall' : ∀ p ∈ (outId, outLog, outDims) :: sEnv, 0 < p.2.2.c ∧ 0 < p.2.2.h ∧ 0 < p.2.2.w := fun p hm => by
    rcases List.mem_cons.mp hm with rfl | hm'; exact houtPos; exact hall p hm'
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
  exact ⟨hQEnvEq, cEnvExt', hNextLe, hShapeLt', hall', hTyped', hCTyped',
    hAlias', hMat', hAgree', hPresS, hPresSyn', hPresShape, hNodesOk⟩

private theorem finishShapeExt
    {cEnv cEnvExt cEnvExt' : Env UInt16}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hQEnvEq : mat'.qEnv = mat.qEnv)
    (hNextLe : nextSynthId ≤ nextSynthId')
    (hAgree' : ∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v)
    (hPresSyn' : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v)
    (hMat' : CoreMatStateValid synthBase nextSynthId' ((outId, outLog, outDims) :: sEnv) constEnv cEnvExt' mat')
    (hNodesOk : ∀ cn ∈ cNodes1, DagNodeOk synthBase nextSynthId' ((outId, outLog, outDims) :: sEnv) cEnvExt' cn) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv ((outId, outLog, outDims) :: sEnv) constEnv aEnv mat mat'
      cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt :=
  finishShapeExtBase hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hQEnvEq hNextLe
    (coreAliasEnvValid_step hPre.2.2.2.2.2.1 hfreshS
      (envSet_pres_shape (cEnv := cEnv) (tyVal := tyVal) hfreshS)
      (lookupLogicalShape_cons_pres (outLog := outLog) (outDims := outDims) hfreshS))
    hAgree' hPresSyn' hMat' hNodesOk

private theorem finishShapeExtSameMat
    {cEnv cEnvExt cEnvExt' : Env UInt16}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hNextLe : nextSynthId ≤ nextSynthId')
    (hAgree' : ∀ v < synthBase, cEnvExt' v = Env.set cEnv outId tyVal v)
    (hPresSyn' : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v)
    (hNodesOk : ∀ cn ∈ cNodes1, DagNodeOk synthBase nextSynthId' ((outId, outLog, outDims) :: sEnv) cEnvExt' cn) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv ((outId, outLog, outDims) :: sEnv) constEnv aEnv mat mat
      cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt :=
  finishShapeExt hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog rfl hNextLe hAgree' hPresSyn'
    (coreMatStateValid_mono hNextLe (lookupLogicalShape_cons_pres hfreshS) (fun _ _ _ h => h) hPresSyn' hPre.2.2.2.2.2.2.1)
    hNodesOk

private theorem finishSingle
    (cn : DagAneNode)
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hCnOut : cn.outId = outId)
    (hSat : CoreNodeSatisfied (Env.set cEnv outId tyVal) cn)
    (hInSome : ∀ v ∈ cn.inIds, (lookupLogicalShape sEnv v).isSome = true) :
    ExtractStepPost synthBase nextSynthId nextSynthId
      sEnv ((outId, outLog, outDims) :: sEnv) constEnv aEnv mat mat
      [cn] cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  have hAgree1 := envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.2.2.2.2.2.2.2
  have hPresSyn1 := envSet_presSynth (nextSynthId := nextSynthId) (cEnvExt := cEnvExt) (tyVal := tyVal) hOutLt
  have hPresShape := lookupLogicalShape_cons_pres (outLog := outLog) (outDims := outDims) hfreshS
  refine finishShapeExtSameMat hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog
    (Nat.le_refl _) hAgree1 hPresSyn1 fun cn0 hmem => ?_
  simp only [List.mem_singleton] at hmem; subst hmem
  refine ⟨coreNodeSatisfied_of_agree hSat (hAgree1 _ (hCnOut ▸ hOutLt)) (fun v hv => by
      have hs := hInSome v hv
      cases hlv : lookupLogicalShape sEnv v with
      | none => simp [hlv] at hs
      | some entry => exact hAgree1 v (lookupLogicalShape_lt hPre.2.1 hlv)),
    Nat.lt_of_lt_of_le (hCnOut ▸ hOutLt) hPre.1,
    fun _ => by rw [hCnOut]; simp [lookupLogicalShape], fun v hv => ?_⟩
  have hs := hInSome v hv
  cases hlv : lookupLogicalShape sEnv v with
  | none => simp [hlv] at hs
  | some entry =>
    exact ⟨Nat.lt_of_lt_of_le (lookupLogicalShape_lt hPre.2.1 hlv) hPre.1,
      fun _ => by rw [hPresShape v entry.1 entry.2 hlv]; rfl⟩

private theorem finishSingle1In
    {inV : ValueId} {inVLog : List Nat} {inVDims : TensorDims}
    (cn : DagAneNode)
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hInSh : lookupLogicalShape sEnv inV = some (inVLog, inVDims))
    (hCnOut : cn.outId = outId)
    (hCnIn : cn.inIds = [inV])
    (hSat : CoreNodeSatisfied (Env.set cEnv outId tyVal) cn) :
    ExtractStepPost synthBase nextSynthId nextSynthId
      sEnv ((outId, outLog, outDims) :: sEnv) constEnv aEnv mat mat
      [cn] cEnv (Env.set cEnv outId tyVal) cEnvExt :=
  finishSingle cn hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hCnOut hSat fun v hv => by
    rw [hCnIn, List.mem_singleton] at hv; subst hv; simp [hInSh]

private theorem finishAlias
    {inLog : List Nat}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hInSh : lookupLogicalShape sEnv inId = some (inLog, outDims))
    (hInEnv : cEnv inId = some txVal)
    (hInLog : logicalToDims? txVal.shape = some outDims)
    (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hPix : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      tensorValToTensorLogical outDims tyVal htyLog ch r col =
        tensorValToTensorLogical outDims txVal hInLog ch r col) :
    ExtractStepPost synthBase nextSynthId nextSynthId
      sEnv ((outId, outLog, outDims) :: sEnv) constEnv
      ((outId, resolveAlias aEnv inId) :: aEnv) mat mat
      [] cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := tyVal) hfreshS
  have hPresShape := lookupLogicalShape_cons_pres (outLog := outLog) (outDims := outDims) hfreshS
  have hPresSyn1 := envSet_presSynth (nextSynthId := nextSynthId) (cEnvExt := cEnvExt) (tyVal := tyVal) hOutLt
  exact finishShapeExtBase hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog rfl (Nat.le_refl _)
    (coreAliasEnvValid_alias hPre.2.2.2.2.2.1 hInSh hInEnv hInLog htyLog hPix hPresS hPresShape)
    (envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.2.2.2.2.2.2.2) hPresSyn1
    (coreMatStateValid_mono (Nat.le_refl _) hPresShape (fun _ _ _ h => h) hPresSyn1 hPre.2.2.2.2.2.2.1)
    (fun _ hm => by cases hm)

private def setSynth (base : Env UInt16) (startId : ValueId) : List (TensorVal UInt16) → Env UInt16
  | [] => base
  | tv :: rest => setSynth (Env.set base startId tv) (startId + 1) rest

private theorem setSynth_lt (base : Env UInt16) :
    ∀ (startId : ValueId) (tvs : List (TensorVal UInt16)) {v : ValueId},
      v < startId → setSynth base startId tvs v = base v
  | _, [], _, _ => rfl
  | startId, tv :: rest, v, hv => by
    simp only [setSynth]
    rw [setSynth_lt (Env.set base startId tv) (startId + 1) rest (Nat.lt_succ_of_lt hv)]
    unfold Env.set
    simp [beq_false_of_ne (Nat.ne_of_lt hv)]

private theorem setSynth_at (base : Env UInt16) :
    ∀ (startId : ValueId) (tvs : List (TensorVal UInt16)) (k : Nat) (hk : k < tvs.length),
      setSynth base startId tvs (startId + k) = some tvs[k]
  | startId, tv :: rest, 0, _ => by
    simp only [setSynth, Nat.add_zero, List.getElem_cons_zero]
    rw [setSynth_lt (Env.set base startId tv) (startId + 1) rest (Nat.lt_succ_self startId)]
    simp [Env.set]
  | startId, tv :: rest, k + 1, hk => by
    simp only [setSynth, List.getElem_cons_succ]
    rw [show startId + (k + 1) = (startId + 1) + k from by rw [Nat.add_assoc, Nat.add_comm 1 k]]
    exact setSynth_at (Env.set base startId tv) (startId + 1) rest k (Nat.lt_of_succ_lt_succ hk)

private theorem setSynth_at0 (base : Env UInt16) (startId : ValueId) (tv0 : TensorVal UInt16)
    (rest : List (TensorVal UInt16)) :
    setSynth base startId (tv0 :: rest) startId = some tv0 := by
  simpa using setSynth_at base startId (tv0 :: rest) 0 (Nat.zero_lt_succ _)

private theorem setSynth_at1 (base : Env UInt16) (startId : ValueId) (tv0 tv1 : TensorVal UInt16)
    (rest : List (TensorVal UInt16)) :
    setSynth base startId (tv0 :: tv1 :: rest) (startId + 1) = some tv1 :=
  setSynth_at base startId (tv0 :: tv1 :: rest) 1 (Nat.succ_lt_succ (Nat.zero_lt_succ _))

private theorem setSynth_at2 (base : Env UInt16) (startId : ValueId) (tv0 tv1 tv2 : TensorVal UInt16)
    (rest : List (TensorVal UInt16)) :
    setSynth base startId (tv0 :: tv1 :: tv2 :: rest) (startId + 2) = some tv2 :=
  setSynth_at base startId (tv0 :: tv1 :: tv2 :: rest) 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.zero_lt_succ _)))

private theorem finishSynthChain
    {n : Nat}
    (tvs : List (TensorVal UInt16))
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (htyLog : logicalToDims? tyVal.shape = some outDims)
    (hNodesOk : ∀ cn ∈ cNodes1,
      DagNodeOk synthBase (nextSynthId + n) ((outId, outLog, outDims) :: sEnv)
        (setSynth (Env.set cEnvExt outId tyVal) nextSynthId tvs) cn) :
    ExtractStepPost synthBase nextSynthId (nextSynthId + n)
      sEnv ((outId, outLog, outDims) :: sEnv) constEnv aEnv mat mat
      cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  have hAgree1 := envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.2.2.2.2.2.2.2
  have hPresSyn1 := envSet_presSynth (nextSynthId := nextSynthId) (cEnvExt := cEnvExt) (tyVal := tyVal) hOutLt
  refine finishShapeExtSameMat hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog
    (Nat.le_add_right _ _)
    (fun v hv => by
      rw [setSynth_lt _ _ _ (Nat.lt_of_lt_of_le hv hPre.1)]
      exact hAgree1 v hv)
    (fun v hlo hhi => by
      rw [setSynth_lt _ _ _ hhi]
      exact hPresSyn1 v hlo hhi)
    hNodesOk

private theorem dagNodeOk_in_to_synth
    {synthBase nextSynthId outId inV : ValueId} {k n : Nat}
     {outLog inLog : List Nat} {outDims inDims : TensorDims}
    {cEnvExt' : Env UInt16} {cn : DagAneNode}
    (hBaseLe : synthBase ≤ nextSynthId)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hInLt : inV < synthBase)
    (hInSh : lookupLogicalShape sEnv inV = some (inLog, inDims))
    (hkn : k < n)
    (hOutId : cn.outId = nextSynthId + k)
    (hInIds : cn.inIds = [inV])
    (hSat : CoreNodeSatisfied cEnvExt' cn) :
    DagNodeOk synthBase (nextSynthId + n) ((outId, outLog, outDims) :: sEnv) cEnvExt' cn :=
  ⟨hSat, hOutId ▸ Nat.add_lt_add_left hkn nextSynthId,
    fun hc => absurd (hOutId ▸ hc) (Nat.not_lt_of_ge (Nat.le_trans hBaseLe (Nat.le_add_right _ _))),
    fun v hv => by
      rw [hInIds, List.mem_singleton] at hv; subst hv
      exact ⟨Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hInLt hBaseLe) (Nat.le_add_right _ _),
        fun _ => by rw [lookupLogicalShape_cons_pres hfreshS _ inLog inDims hInSh]; rfl⟩⟩

private theorem dagNodeOk_synth_to_synth
     {j k n : Nat}
     {cEnvExt' : Env UInt16} {cn : DagAneNode}
    (hBaseLe : synthBase ≤ nextSynthId)
    (hjn : j < n) (hkn : k < n)
    (hOutId : cn.outId = nextSynthId + k)
    (hInIds : cn.inIds = [nextSynthId + j])
    (hSat : CoreNodeSatisfied cEnvExt' cn) :
    DagNodeOk synthBase (nextSynthId + n) sEnv' cEnvExt' cn :=
  ⟨hSat, hOutId ▸ Nat.add_lt_add_left hkn nextSynthId,
    fun hc => absurd (hOutId ▸ hc) (Nat.not_lt_of_ge (Nat.le_trans hBaseLe (Nat.le_add_right _ _))),
    fun v hv => by
      rw [hInIds, List.mem_singleton] at hv; subst hv
      exact ⟨Nat.add_lt_add_left hjn nextSynthId,
        fun hc => absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe (Nat.le_add_right _ _)))⟩⟩

private theorem dagNodeOk_synth_to_out
    {synthBase nextSynthId outId : ValueId} {j n : Nat}
     {outLog : List Nat} {outDims : TensorDims}
    {cEnvExt' : Env UInt16} {cn : DagAneNode}
    (hBaseLe : synthBase ≤ nextSynthId)
    (hOutLt : outId < synthBase)
    (hjn : j < n)
    (hOutId : cn.outId = outId)
    (hInIds : cn.inIds = [nextSynthId + j])
    (hSat : CoreNodeSatisfied cEnvExt' cn) :
    DagNodeOk synthBase (nextSynthId + n) ((outId, outLog, outDims) :: sEnv) cEnvExt' cn :=
  ⟨hSat, hOutId ▸ Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hOutLt hBaseLe) (Nat.le_add_right _ _),
    fun _ => by rw [hOutId]; simp [lookupLogicalShape],
    fun v hv => by
      rw [hInIds, List.mem_singleton] at hv; subst hv
      exact ⟨Nat.add_lt_add_left hjn nextSynthId,
        fun hc => absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe (Nat.le_add_right _ _)))⟩⟩

private theorem unary_in_to_synth_ok
    {inV : ValueId} {n : Nat} {outLog inLog : List Nat} {d outDims : TensorDims}
    {rxVal tv0 : TensorVal UInt16} {rest : List (TensorVal UInt16)} {op : DagNodeOp}
    {hrxLog : logicalToDims? rxVal.shape = some d}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hInLt : inV < synthBase)
    (hInSh : lookupLogicalShape sEnv inV = some (inLog, d))
    (hrxEnv : cEnv inV = some rxVal)
    (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w)
    (hn : 0 < n)
    (htv0 : tv0 = tensorToTensorVal d (fun ch r col => evalDagUnaryOp op (tensorValToTensorLogical d rxVal hrxLog ch r col))) :
    DagNodeOk synthBase (nextSynthId + n) ((outId, outLog, outDims) :: sEnv)
      (setSynth (Env.set cEnvExt outId tyVal) nextSynthId (tv0 :: rest))
      (.unary inV nextSynthId d op) := by
  have hInLt0 := Nat.lt_of_lt_of_le hInLt hPre.1
  have hAgree1 := envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.2.2.2.2.2.2.2
  have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := tyVal) hfreshS
  subst htv0
  exact dagNodeOk_in_to_synth hPre.1 hfreshS hInLt hInSh hn (Nat.add_zero _).symm rfl
    ⟨rxVal, _, hrxLog, logicalToDims_of_4D hPos,
      by rw [setSynth_lt _ _ _ hInLt0, hAgree1 _ hInLt, hPresS _ inLog d hInSh]; exact hrxEnv,
      setSynth_at0 _ _ _ rest, fun ch r col => tensorToTensorVal_data_flatIdx4D d _ ch r col⟩

private theorem unary_synth_to_synth_ok
    {inV : ValueId} {j k n : Nat} {d : TensorDims} {tvs : List (TensorVal UInt16)}
    {tJ : Tensor UInt16 d} {op : DagNodeOp}
    (hBaseLe : synthBase ≤ nextSynthId)
    (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w)
    (hIn : inV = nextSynthId + j) (hjn : j < n) (hkn : k < n)
    (hj : setSynth (Env.set cEnvExt outId tyVal) nextSynthId tvs (nextSynthId + j) = some (tensorToTensorVal d tJ))
    (hk : setSynth (Env.set cEnvExt outId tyVal) nextSynthId tvs (nextSynthId + k) =
      some (tensorToTensorVal d (fun ch r col => evalDagUnaryOp op (tJ ch r col)))) :
    DagNodeOk synthBase (nextSynthId + n) sEnv'
      (setSynth (Env.set cEnvExt outId tyVal) nextSynthId tvs)
      (.unary inV (nextSynthId + k) d op) := by
  subst hIn
  exact dagNodeOk_synth_to_synth hBaseLe hjn hkn rfl rfl
    ⟨_, _, logicalToDims_of_4D hPos, logicalToDims_of_4D hPos, hj, hk, fun ch r col => by
      rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hPos),
          tensorValToTensorLogical_tensorToTensorVal (hPos := hPos)]⟩

private theorem unary_synth_to_out_ok
    {inV : ValueId} {j n : Nat} {outLog : List Nat} {d : TensorDims} {tvs : List (TensorVal UInt16)}
    {tJ : Tensor UInt16 d} {op : DagNodeOp}
    {houtLog : logicalToDims? outLog = some d}
    (hBaseLe : synthBase ≤ nextSynthId)
    (hOutLt : outId < synthBase)
    (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w)
    (hIn : inV = nextSynthId + j) (hjn : j < n)
    (hj : setSynth (Env.set cEnvExt outId tyVal) nextSynthId tvs (nextSynthId + j) = some (tensorToTensorVal d tJ))
    (hTyEq : tyVal = tensorToTensorValLogical outLog d houtLog (fun ch r col => evalDagUnaryOp op (tJ ch r col))) :
    DagNodeOk synthBase (nextSynthId + n) ((outId, outLog, d) :: sEnv)
      (setSynth (Env.set cEnvExt outId tyVal) nextSynthId tvs)
      (.unary inV outId d op) := by
  subst hIn hTyEq
  exact dagNodeOk_synth_to_out hBaseLe hOutLt hjn rfl rfl
    ⟨_, tensorToTensorValLogical outLog d houtLog (fun ch r col => evalDagUnaryOp op (tJ ch r col)),
      logicalToDims_of_4D hPos, houtLog, hj,
      by rw [setSynth_lt _ _ _ (Nat.lt_of_lt_of_le hOutLt hBaseLe)]; simp [Env.set],
      fun ch r col => by
        rw [tensorValToTensorLogical_tensorToTensorValLogical,
            tensorValToTensorLogical_tensorToTensorVal (hPos := hPos)]⟩

private def deqWeightAt (cin kh kw : Nat) (qWeights : QuantConvWeights) (i : Nat) : CoreQuantScalar :=
  match (generalizing := false) qWeights with
  | .pal wWidth pal codes =>
    let code := codes.getD i 0
    .deqPal wWidth code (pal.getD code.toNat 0x0000)
  | .int wKind codes storedScales scalePexp zeroPoints? forcedBiasShift? =>
    let stride := cin * kh * kw
    let oc := if stride == 0 then 0 else i / stride
    let sc := if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00
    let zp? := zeroPoints?.map fun zps => zps.getD oc 0
    .deqInt wKind (codes.getD i 0) zp? sc scalePexp forcedBiasShift?

private theorem finishQuantEnvOnly
     {isDeq : Bool} {qShape : List Nat} {qWeights : QuantConvWeights}
    {qVal : TensorVal CoreQuantScalar}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat (unliftFp16Env qEnv) cEnvExt)
    (hqtyped : CoreQuantEnvTyped mat.qEnv qEnv)
    (hOutLt : outId < synthBase)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (hfreshQ : lookupCoreQuant mat.qEnv outId = none)
    (hEntry : ∃ cout cin kh kw,
      qShape = [cout, cin, kh, kw] ∧
      0 < cout ∧ 0 < cin ∧ 0 < kh ∧ 0 < kw ∧
      qWeights.Valid cout cin (kh * kw) ∧
      (if isDeq then
        ∃ t : TensorVal CoreQuantScalar,
          Env.set qEnv outId qVal outId = some t ∧
          t.shape = [cout, cin, kh, kw] ∧
          (∀ i : Fin (shapeProd t.shape), t.data i = deqWeightAt cin kh kw qWeights i.val)
      else
        Env.set qEnv outId qVal outId = some (quantWeightsToTensorVal cout cin kh kw qWeights))) :
    ExtractQuantStepPost synthBase nextSynthId nextSynthId
      sEnv sEnv constEnv aEnv { mat with qEnv := (outId, isDeq, qShape, qWeights) :: mat.qEnv }
      [] qEnv (Env.set qEnv outId qVal) cEnvExt := by
  rcases hPre with ⟨_, hShapeLt, hall, htyped, hctyped, hAliasValid, hMatValid, hExtAgree⟩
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
    if v == outId then unliftFp16Env (Env.set qEnv outId qVal) outId else cEnvExt v
  have hAgree' : ∀ v < synthBase, cEnvExt' v = unliftFp16Env (Env.set qEnv outId qVal) v := by
    intro v hv; dsimp only [cEnvExt']
    by_cases hveq : v = outId
    · subst hveq; simp
    · simp only [beq_false_of_ne hveq, Bool.false_eq_true, ↓reduceIte]
      rw [hExtAgree v hv, hUnlEq v hveq]
  have hPresSynth : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExt' v = cEnvExt v := by
    intro v hlo _; dsimp only [cEnvExt']
    simp [beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hOutLt hlo))]
  have hQTyped' : CoreQuantEnvTyped ((outId, isDeq, qShape, qWeights) :: mat.qEnv)
      (Env.set qEnv outId qVal) := by
    intro v isDeq' qSh' qW' hlu
    unfold lookupCoreQuant at hlu
    by_cases heq : outId == v
    · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlu
      rcases hlu with ⟨rfl, rfl, rfl⟩
      have hvEq : v = outId := (beq_iff_eq.mp heq).symm; subst hvEq
      exact hEntry
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlu
      exact coreQuantEnvTyped_of_agree hqtyped (fun u _ _ _ hluU =>
        hQEnvEq u (fun hu => by subst hu; rw [hfreshQ] at hluU; cases hluU)) v isDeq' qSh' qW' hlu
  refine ⟨hQTyped', cEnvExt', Nat.le_refl _, hShapeLt, hall,
    (fun v lsh d hlv => by rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv),
    (fun v sh ws hlv => by rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv),
    coreAliasEnvValid_of_agree hAliasValid hPresS,
    coreMatStateValid_mono (Nat.le_refl _) (fun _ _ _ h => h) (fun _ _ _ h => h) hPresSynth hMatValid,
    hAgree', hPresS, hPresSynth, fun _ _ _ h => h, fun _ hm => by cases hm⟩

-- ============================================================================
-- 3. Per-Op fp16 Extraction Step Soundness
-- ============================================================================

private theorem extractCoreConst_step
     {payload : ConstPayload}
    (hNotQ : ∀ q, payload ≠ .quant q)
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hlu : lookupAll cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.const payload) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .const payload, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  have ⟨hfreshS, hfreshC, _, hInNil, hPosDims, h2⟩ := extractCoreConst_nonQuant hNotQ hext
  subst hInNil
  cases hlu
  cases hcw : constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
  | none => simp [hcw] at h2
  | some words =>
    simp only [hcw, Option.some.injEq, Prod.mk.injEq] at h2
    rcases h2 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    change (if !outTy.hasPositiveDims then none
      else match constPayloadToF16Words? payload outTy.dtype (shapeProd outTy.shape.toList) with
        | some ws => some [{ shape := outTy.shape.toList, data := fun idx => ws.getD idx.val 0x0000 }]
        | none => none) = some [tyVal] at hopEval
    simp only [hPosDims, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcw,
      Option.some.injEq, List.cons.injEq, and_true] at hopEval
    have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := tyVal) hfreshS
    have hPresC := envSet_pres_const (cEnv := cEnv) (tyVal := tyVal) hfreshC
    have hAgree1 := envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.2.2.2.2.2.2.2
    have hPresSyn1 := envSet_presSynth (nextSynthId := nextSynthId) (cEnvExt := cEnvExt) (tyVal := tyVal) hOutLt
    rcases hPre with ⟨_, hShapeLt, hall, htyped, hctyped, hAliasValid, hMatValid, _⟩
    have hTyped' : CoreEnvTyped sEnv (Env.set cEnv outId tyVal) := fun v lsh d hlv => by
      rw [hPresS v lsh d hlv]; exact htyped v lsh d hlv
    have hCTyped' : CoreConstEnvTyped ((outId, outTy.shape.toList, words) :: constEnv)
        (Env.set cEnv outId tyVal) := by
      intro v sh ws hlv; unfold lookupCoreConst at hlv
      by_cases heq : outId == v
      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
        rcases hlv with ⟨rfl, rfl⟩
        have hvEq := (beq_iff_eq.mp heq).symm; subst hvEq
        refine ⟨constPayloadToF16Words?_size hcw, tyVal, by simp [Env.set], htyShRaw, fun idx => ?_⟩
        subst hopEval; rfl
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
        rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
    have hPresConst : ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
        lookupCoreConst ((outId, outTy.shape.toList, words) :: constEnv) v = some (sh, ws) := by
      intro v sh ws hlv
      have hne : outId ≠ v := fun h => by subst h; rw [hfreshC] at hlv; cases hlv
      unfold lookupCoreConst; simp [beq_false_of_ne hne, hlv]
    exact ⟨rfl, Env.set cEnvExt outId tyVal, Nat.le_refl _, hShapeLt, hall, hTyped', hCTyped',
      coreAliasEnvValid_const hAliasValid hPresS,
      coreMatStateValid_mono (Nat.le_refl _) (fun _ _ _ h => h) hPresConst hPresSyn1 hMatValid,
      hAgree1, hPresS, hPresSyn1, fun _ _ _ h => h, fun _ hm => by cases hm⟩

private theorem extractCoreElemUnary_step
     {uop : ElemUnaryOp}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hlu : lookupAll cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.elemUnary uop) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .elemUnary uop, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  dsimp only [extractCoreDagNode] at hext
  have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨hfreshS, hfreshC, _, hFp16, outDims, hOutLog, houtPos, hext⟩
  have _hTmp := match_single_in_some hext; clear hext; rcases _hTmp with ⟨inId, inLog, inDims, rfl, hinSh, hext⟩
  have _hTmp := ite_none_eq_some hext; clear hext; rcases _hTmp with ⟨hdeq, hext⟩
  simp only [Bool.or_eq_false_iff] at hdeq
  have hLogEq : inLog = outTy.shape.toList := eq_of_bne_false hdeq.1
  have hdeq' : inDims = outDims := tensorDims_eq_of_not_bne_c2a (by simp [hdeq.2])
  subst hdeq'
  have htyLog : logicalToDims? tyVal.shape = some inDims := htyShRaw ▸ hOutLog
  obtain ⟨txVal, rxVal, rLogSh, htxEnv, htxSh, htxLog, hrxLog, hRInSh, hrxEnv, hRPix, hRInLt⟩ :=
    resolve_in_val hPre hinSh
  have hInEq := lookupAll_singleton hlu htxEnv; subst hInEq
  have hTxShOut : txVal.shape = outTy.shape.toList := htxSh.trans hLogEq
  have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := tyVal) hfreshS
  change evalCoreUnaryVal uop txVal outTy = some [tyVal] at hopEval
  unfold evalCoreUnaryVal at hopEval
  simp only [bne_fp16_false hFp16, Bool.false_eq_true, ↓reduceIte] at hopEval
  split at hopEval
  · cases hopEval
  · rename_i outD' hOut'
    cases Option.some.inj (hOut'.symm.trans hOutLog)
    rw [dite_eq_left_of_eq_true (eq_true hTxShOut)] at hopEval
    cases hdu : coreUnaryToDagOp? uop with
    | some dagOp =>
      simp only [hdu, Option.some.injEq, Prod.mk.injEq] at hext
      rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [hdu, Option.some.injEq, List.cons.injEq, and_true] at hopEval
      exact finishSingle1In (.unary (resolveAlias aEnv inId) outId inDims dagOp)
        hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
        ⟨rxVal, tyVal, hrxLog, htyLog,
          by rw [hPresS _ rLogSh inDims hRInSh]; exact hrxEnv,
          by simp [Env.set], fun ch r col => by
            subst hopEval
            rw [tensorValToTensorLogical_tensorToTensorValLogical, hRPix ch r col]⟩
    | none =>
      simp only [hdu] at hext hopEval
      cases uop with
      | log =>
        cases hLog2 : extractNeActOp? (.lut .log2) with
        | none => simp [hLog2] at hext
        | some log2Act =>
          simp only [hLog2, Option.some.injEq, Prod.mk.injEq] at hext
          rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          simp only [hLog2, Option.some.injEq, List.cons.injEq, and_true] at hopEval
          let t0 : Tensor UInt16 inDims := fun ch r col =>
            evalDagUnaryOp (.neAct log2Act) (tensorValToTensorLogical inDims rxVal hrxLog ch r col)
          have hTyEq : tyVal = tensorToTensorValLogical outTy.shape.toList inDims hOutLog
              (fun ch r col => evalDagUnaryOp (.peChain none none (some f16Ln2)) (t0 ch r col)) :=
            hopEval.symm.trans (congrArg (tensorToTensorValLogical outTy.shape.toList inDims hOutLog)
              (by funext ch r col; dsimp only [t0]; rw [hRPix]))
          refine finishSynthChain (n := 1) [tensorToTensorVal inDims t0]
            hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog fun cn0 hm => ?_
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl
          · exact unary_in_to_synth_ok hPre hfreshS hRInLt hRInSh hrxEnv houtPos (by decide) rfl
          · exact unary_synth_to_out_ok hPre.1 hOutLt houtPos (Nat.add_zero _).symm (by decide)
              (setSynth_at0 _ _ _ []) hTyEq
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
              evalDagUnaryOp (.neAct expAct) (tensorValToTensorLogical inDims rxVal hrxLog ch r col)
            let t1 : Tensor UInt16 inDims := fun ch r col => evalDagUnaryOp (.peChain none (some f16PosOne) none) (t0 ch r col)
            let t2 : Tensor UInt16 inDims := fun ch r col => evalDagUnaryOp (.neAct log2Act) (t1 ch r col)
            have hTyEq : tyVal = tensorToTensorValLogical outTy.shape.toList inDims hOutLog
                (fun ch r col => evalDagUnaryOp (.peChain none none (some f16Ln2)) (t2 ch r col)) :=
              hopEval.symm.trans (congrArg (tensorToTensorValLogical outTy.shape.toList inDims hOutLog)
                (by funext ch r col; dsimp only [t2, t1, t0]; rw [hRPix]))
            refine finishSynthChain (n := 3)
              [tensorToTensorVal inDims t0, tensorToTensorVal inDims t1, tensorToTensorVal inDims t2]
              hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog fun cn0 hm => ?_
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl
            · exact unary_in_to_synth_ok hPre hfreshS hRInLt hRInSh hrxEnv houtPos (by decide) rfl
            · exact unary_synth_to_synth_ok hPre.1 houtPos (Nat.add_zero _).symm (by decide) (by decide)
                (setSynth_at0 _ _ _ _) (setSynth_at1 _ _ _ _ _)
            · exact unary_synth_to_synth_ok hPre.1 houtPos rfl (by decide) (by decide)
                (setSynth_at1 _ _ _ _ _) (setSynth_at2 _ _ _ _ _ [])
            · exact unary_synth_to_out_ok hPre.1 hOutLt houtPos rfl (by decide)
                (setSynth_at2 _ _ _ _ _ []) hTyEq
      | abs | neg | square | scalarAdd _ | scalarSub _ | scalarRSub _ | scalarMul _ | scalarDiv _ | linearAct _ _ =>
        cases hext

private theorem extractCoreLut_step
     {act : NeActSpec}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hlu : lookupAll cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.lut act) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .lut act, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  dsimp only [extractCoreDagNode] at hext
  have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨hfreshS, hfreshC, _, hFp16, outDims, hOutLog, houtPos, hext⟩
  rcases ins with _ | ⟨inId, _ | _⟩
  · cases hext
  · cases hinSh : lookupLogicalShape sEnv inId with
    | none => simp [hinSh] at hext
    | some inEntry =>
      rcases inEntry with ⟨inLog, inDims⟩
      cases hact : extractNeActOp? act with
      | none => simp [hinSh, hact] at hext
      | some actOp =>
        simp only [hinSh, hact] at hext
        have _hTmp := ite_none_eq_some hext; clear hext; rcases _hTmp with ⟨hdeq, hext⟩
        simp only [Bool.or_eq_false_iff] at hdeq
        have hLogEq : inLog = outTy.shape.toList := eq_of_bne_false hdeq.1
        have hdeq' : inDims = outDims := tensorDims_eq_of_not_bne_c2a (by simp [hdeq.2])
        subst hdeq'
        simp only [Option.some.injEq, Prod.mk.injEq] at hext
        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        have htyLog : logicalToDims? tyVal.shape = some inDims := htyShRaw ▸ hOutLog
        obtain ⟨txVal, rxVal, rLogSh, htxEnv, htxSh, _, hrxLog, hRInSh, hrxEnv, hRPix, _⟩ :=
          resolve_in_val hPre hinSh
        have hInEq := lookupAll_singleton hlu htxEnv; subst hInEq
        have hTxShOut : txVal.shape = outTy.shape.toList := htxSh.trans hLogEq
        have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := tyVal) hfreshS
        change (if outTy.dtype != .fp16 then none
          else match extractNeActOp? act, hOut : logicalToDims? outTy.shape.toList with
            | some actOp', some outD =>
              if hsh : txVal.shape = outTy.shape.toList then
                let tx := tensorValToTensorLogical outD txVal (hsh ▸ hOut)
                some [tensorToTensorValLogical outTy.shape.toList outD hOut
                  (fun ch r col => actOp'.eval (tx ch r col))]
              else none
            | _, _ => none) = some [tyVal] at hopEval
        simp only [bne_fp16_false hFp16, Bool.false_eq_true, ↓reduceIte] at hopEval
        split at hopEval
        · rename_i actOp' outD' hAct' hOut'
          cases Option.some.inj (hAct'.symm.trans hact)
          cases Option.some.inj (hOut'.symm.trans hOutLog)
          rw [dite_eq_left_of_eq_true (eq_true hTxShOut)] at hopEval
          simp only [Option.some.injEq, List.cons.injEq, and_true] at hopEval
          exact finishSingle1In (.unary (resolveAlias aEnv inId) outId inDims (.neAct actOp))
            hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
            ⟨rxVal, tyVal, hrxLog, htyLog,
              by rw [hPresS _ rLogSh inDims hRInSh]; exact hrxEnv,
              by simp [Env.set], fun ch r col => by
                subst hopEval
                rw [tensorValToTensorLogical_tensorToTensorValLogical, hRPix ch r col]; rfl⟩
        · rename_i hN; exact False.elim (hN actOp inDims hact hOutLog)
  · cases hext

private theorem extractCoreConstBinary?_qEnv_eq
    {bop : ElemBinaryOp} {outId xId cId : ValueId} {outLog xLog : List Nat}
    {outDims xDims : TensorDims} {cSh : List Nat} {cWords : Array UInt16}
    {constOnLeft : Bool} {nextSynthId nextSynthId' : ValueId}
    {nds : List DagAneNode}
    (h : extractCoreConstBinary? bop outId outLog outDims xId xLog xDims cId cSh cWords
        constOnLeft mat nextSynthId = some (nds, mat', nextSynthId')) :
    mat'.qEnv = mat.qEnv := by
  dsimp only [extractCoreConstBinary?] at h
  have _hTmp := ite_none_eq_some h; clear h; rcases _hTmp with ⟨_, h⟩
  have _hTmp := ite_none_eq_some h; clear h; rcases _hTmp with ⟨_, h⟩
  cases hax : alignToLogical? xLog outLog with
  | none => rw [hax] at h; cases h
  | some xAlDims =>
    cases hac : alignToLogical? cSh outLog with
    | none => rw [hax, hac] at h; cases h
    | some cDims =>
      simp only [hax, hac] at h
      have _hTmp := ite_none_eq_some h; clear h; rcases _hTmp with ⟨_, h⟩
      have _hTmp := ite_none_eq_some h; clear h; rcases _hTmp with ⟨_, h⟩
      cases hu : (if outDims == xDims && (bop == .add || bop == .sub || bop == .mul || bop == .div) then
          uniformFiniteF16? cWords else none) with
      | some scBits =>
        simp only [hu] at h
        cases bop with
        | add | mul => have ⟨_, h⟩ := ite_some_none_eq_some h; cases h; rfl
        | sub => cases constOnLeft <;> (have ⟨_, h⟩ := ite_some_none_eq_some h; cases h; rfl)
        | div =>
          cases hInv : extractNeActOp? (.lut .inverse) with
          | none => simp [hInv] at h
          | some _ =>
            simp only [hInv] at h
            cases constOnLeft <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h <;>
              (have ⟨_, h⟩ := ite_some_none_eq_some h; cases h; rfl)
        | max | min => cases h
      | none =>
        simp only [hu] at h
        have _hTmp := ite_none_eq_some h; clear h; rcases _hTmp with ⟨_, h⟩
        have hMatQ :
            (match lookupMatConst mat.matCache cId cDims with
              | some existingVid => ([], existingVid, mat, nextSynthId)
              | none =>
                let (ancNodes, ancVid, ancOpt, nid0) :=
                  match mat.anchor? with
                  | some av => ([], av, some av, nextSynthId)
                  | none =>
                    let av := nextSynthId
                    ([DagAneNode.constAnchor mat.in0Id av mat.in0Dims], av, some av, nextSynthId + 1)
                let (chunkNodes, mv, nidC) := buildMaterializeConst4DDagNodes ancVid cDims cWords nid0
                (ancNodes ++ chunkNodes, mv,
                  { mat with anchor? := ancOpt, matCache := (cId, cDims, mv) :: mat.matCache }, nidC)).2.2.1.qEnv =
            mat.qEnv := by cases lookupMatConst mat.matCache cId cDims <;> rfl
        cases hbin : coreBinaryToPeBinOp? bop with
        | some _ => simp only [hbin, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact hMatQ
        | none =>
          simp only [hbin] at h
          cases hInv : extractNeActOp? (.lut .inverse) with
          | none => rw [hInv] at h; cases h
          | some _ => simp only [hInv, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.2.1]; exact hMatQ

private theorem alignToLogical_of_bne_false {l outLog : List Nat} {d0 : TensorDims}
    (h : (alignToLogical? l outLog != some d0) = false) :
    alignToLogical? l outLog = some d0 := by
  cases ha : alignToLogical? l outLog with
  | none => rw [ha] at h; cases h
  | some d =>
    rw [ha] at h
    cases hb : (d == d0) with
    | true => rw [tensorDims_eq_of_beq hb]
    | false => simp [bne, hb] at h

private theorem extractCoreElemBinary_const_finish
    {bop : ElemBinaryOp} {outId xId cId : ValueId}
    {xLog cSh : List Nat} {xDims outDims : TensorDims} {cWords : Array UInt16}
    {constOnLeft : Bool}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (hfp16 : outTy.dtype = .fp16)
    (hOutLog : logicalToDims? outTy.shape.toList = some outDims)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hxSh : lookupLogicalShape sEnv xId = some (xLog, xDims))
    (hCLu : lookupCoreConst constEnv cId = some (cSh, cWords))
    (hlu : lookupAll cEnv (if constOnLeft then [cId, xId] else [xId, cId]) = some inVals)
    (hopEval : coreFp16Sem.evalOp (.elemBinary bop) inVals [outTy] = some [tyVal])
    (hext : (extractCoreConstBinary? bop outId outTy.shape.toList outDims
        (resolveAlias aEnv xId) xLog xDims cId cSh cWords constOnLeft mat nextSynthId).map
      (fun (nds, mat1, nid1) => (nds, (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat1, nid1)) =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  simp only [Option.map_eq_some_iff] at hext
  rcases hext with ⟨⟨nodes, mat1, nid1⟩, hCb, hEq⟩
  simp only [Prod.mk.injEq] at hEq
  rcases hEq with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
  have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := tyVal) hfreshS
  have hPresShape := lookupLogicalShape_cons_pres (outLog := outTy.shape.toList) (outDims := outDims) hfreshS
  obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRXSh, hrxEnv, hRXPix, _⟩ :=
    resolve_in_val hPre hxSh
  obtain ⟨_, tcVal, htcEnv, htcSh, htcData⟩ := hPre.2.2.2.2.1 cId cSh cWords hCLu
  have hInEq : inVals = if constOnLeft then [tcVal, txVal] else [txVal, tcVal] := by
    cases constOnLeft
    · exact lookupAll_pair hlu htxEnv htcEnv
    · exact lookupAll_pair hlu htcEnv htxEnv
  subst hInEq
  obtain ⟨cEnvExt', hNextLe, hAgree', hPresSyn', hMatValid', hNodesSat⟩ :=
    extractCoreConstBinary_step (constOnLeft := constOnLeft)
      hPre.1 hOutLt hfreshS hRXSh hCLu hPre.2.1 hPre.2.2.1 hPre.2.2.2.1 houtPos rfl hOutLog hfp16
      hrxEnv hrxLog htxSh htxLog hRXPix htcEnv htcSh htcData htyLog hPre.2.2.2.2.2.2.2 hPresS hPresShape
      hPre.2.2.2.2.2.2.1 hCb (by cases constOnLeft <;> exact hopEval)
  exact finishShapeExt hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog
    (extractCoreConstBinary?_qEnv_eq hCb) hNextLe hAgree' hPresSyn' hMatValid' hNodesSat

private theorem extractCoreElemBinary_step
     {bop : ElemBinaryOp}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hlu : lookupAll cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.elemBinary bop) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .elemBinary bop, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  dsimp only [extractCoreDagNode] at hext
  have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨hfreshS, hfreshC, _, hfp16, outDims, hOutLog, houtPos, hext⟩
  let outLog := outTy.shape.toList
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
  have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := tyVal) hfreshS
  have hAgree1 := envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.2.2.2.2.2.2.2
  have hPresShape := lookupLogicalShape_cons_pres (outLog := outLog) (outDims := outDims) hfreshS
  rcases ins with _ | ⟨xId, _ | ⟨zId, _ | _⟩⟩
  · cases hext
  · cases hext
  · cases hxSh : lookupLogicalShape sEnv xId with
    | some xEntry =>
      rcases xEntry with ⟨xLog, xDims⟩
      cases hzSh : lookupLogicalShape sEnv zId with
      | some zEntry =>
        rcases zEntry with ⟨zLog, zDims⟩
        simp only [hxSh, hzSh] at hext
        obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRXSh, hrxEnv, hRXPix, hXLt⟩ :=
          resolve_in_val hPre hxSh
        obtain ⟨tzVal, rzVal, rzLog, htzEnv, htzSh, htzLog, hrzLog, hRZSh, hrzEnv, hRZPix, hZLt⟩ :=
          resolve_in_val hPre hzSh
        have hInEq := lookupAll_pair hlu htxEnv htzEnv; subst hInEq
        have hxp := logicalToDims_pos htxLog
        have hzp := logicalToDims_pos htzLog
        have hXProd : shapeProd txVal.shape = xDims.c * (xDims.h * xDims.w) := shapeProd_of_logicalToDims htxLog
        have hZProd : shapeProd tzVal.shape = zDims.c * (zDims.h * zDims.w) := shapeProd_of_logicalToDims htzLog
        have _hTmp := ite_none_eq_some hext; clear hext; rcases _hTmp with ⟨hCondF, hext⟩
        simp only [Bool.or_eq_false_iff] at hCondF
        have hMaxLen : max xLog.length zLog.length = outLog.length := eq_of_bne_false hCondF.1.1.1.1.1
        have hAlignX : alignToLogical? xLog outLog = some xDims := alignToLogical_of_bne_false hCondF.1.1.2
        have hAlignZ : alignToLogical? zLog outLog = some zDims := alignToLogical_of_bne_false hCondF.1.2
        have hbc : bcastCompatible xDims zDims outDims = true := eq_true_of_not_eq_false hCondF.2
        have ⟨houtEq, hbx, hbz⟩ := bcastCompatible_props hxp hzp hbc
        have hcond : shapeProd txVal.shape = xDims.c * (xDims.h * xDims.w) ∧
            shapeProd tzVal.shape = zDims.c * (zDims.h * zDims.w) ∧
            outDims = bcastDims xDims zDims := ⟨hXProd, hZProd, houtEq⟩
        have hb : BcastValid xDims outDims ∧ BcastValid zDims outDims := ⟨hbx, hbz⟩
        have hAlignX' : alignToLogical? txVal.shape outTy.shape.toList = some xDims := htxSh.symm ▸ hAlignX
        have hAlignZ' : alignToLogical? tzVal.shape outTy.shape.toList = some zDims := htzSh.symm ▸ hAlignZ
        have hMaxF : (max txVal.shape.length tzVal.shape.length != outTy.shape.toList.length) = false := by
          rw [htxSh, htzSh, hMaxLen]; simp [outLog]
        change evalCoreBinaryVal bop txVal tzVal outTy = some [tyVal] at hopEval
        unfold evalCoreBinaryVal at hopEval
        simp only [bne_fp16_false hfp16, hMaxF, Bool.false_eq_true, ↓reduceIte] at hopEval
        split at hopEval
        · cases hopEval
        · rename_i outD' hOut'
          cases Option.some.inj (hOut'.symm.trans hOutLog)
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
            refine finishSingle (.binary (resolveAlias aEnv xId) (resolveAlias aEnv zId) outId xDims zDims outDims peBin false)
              hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog rfl ?_ ?_
            · refine ⟨rfl, rxVal, rzVal, tyVal, hrxLog, hrzLog, htyLog, hbx, hbz,
                by rw [hPresS _ rxLog xDims hRXSh]; exact hrxEnv,
                by rw [hPresS _ rzLog zDims hRZSh]; exact hrzEnv,
                by simp [Env.set], fun ch r col => by
                  subst hopEval
                  rw [tensorValToTensorLogical_tensorToTensorValLogical, hAlignedXEq, hAlignedZEq]⟩
            · intro v hv
              simp only [DagAneNode.inIds, List.mem_cons, List.not_mem_nil, or_false] at hv
              rcases hv with rfl | rfl <;> simp [hRXSh, hRZSh]
          | none =>
            simp only [hbin] at hext hopEval
            cases hInv : extractNeActOp? (.lut .inverse) with
            | none => simp [hInv] at hext
            | some invAct =>
              simp only [hInv, Option.some.injEq, Prod.mk.injEq] at hext
              rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
              simp only [hInv, Option.some.injEq, List.cons.injEq, and_true] at hopEval
              let tInv : TensorVal UInt16 := tensorToTensorVal zDims
                (fun ch r col => invAct.eval (tensorValToTensorLogical zDims rzVal hrzLog ch r col))
              have hTInvLog : logicalToDims? tInv.shape = some zDims := logicalToDims_of_4D hzp
              have hXLt0 : resolveAlias aEnv xId < nextSynthId := Nat.lt_of_lt_of_le hXLt hPre.1
              have hOutLt0 : outId < nextSynthId := Nat.lt_of_lt_of_le hOutLt hPre.1
              refine finishSynthChain (n := 1) [tInv] hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog fun cn hcn => ?_
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hcn
              rcases hcn with rfl | rfl
              · exact unary_in_to_synth_ok hPre hfreshS hZLt hRZSh hrzEnv hzp (by decide) rfl
              · refine ⟨⟨rfl, rxVal, tInv, tyVal, hrxLog, hTInvLog, htyLog, hbx, hbz,
                    by rw [setSynth_lt _ _ _ hXLt0, hAgree1 _ hXLt, hPresS _ rxLog xDims hRXSh]; exact hrxEnv,
                    setSynth_at0 _ _ tInv [],
                    by rw [setSynth_lt _ _ _ hOutLt0]; simp [Env.set],
                    fun ch r col => by
                      subst hopEval
                      rw [tensorValToTensorLogical_tensorToTensorValLogical, hAlignedXEq, hAlignedZEq]
                      have hInvBget : (tensorValToTensorLogical zDims tInv hTInvLog).bget hbz ch r col =
                          invAct.eval ((tensorValToTensorLogical zDims rzVal hrzLog).bget hbz ch r col) := by
                        unfold Tensor.bget; exact tensorToTensorVal_data_flatIdx4D zDims _ _ _ _
                      rw [hInvBget]; rfl⟩,
                  Nat.lt_succ_of_lt hOutLt0, fun _ => by simp [DagAneNode.outId, lookupLogicalShape], fun v hv => ?_⟩
                simp only [DagAneNode.inIds, List.mem_cons, List.not_mem_nil, or_false] at hv
                rcases hv with rfl | rfl
                · exact ⟨Nat.lt_succ_of_lt hXLt0, fun _ => by rw [hPresShape _ rxLog xDims hRXSh]; rfl⟩
                · exact ⟨Nat.lt_succ_self _, fun hc => absurd hc (Nat.not_lt_of_ge hPre.1)⟩
      | none =>
        simp only [hxSh, hzSh] at hext
        cases hCLu : lookupCoreConst constEnv zId with
        | none => simp [hCLu] at hext
        | some cPair =>
          rcases cPair with ⟨cSh, cWords⟩
          simp only [hCLu] at hext
          exact extractCoreElemBinary_const_finish (constOnLeft := false) hPre hOutLt hfreshS hfreshC
            hfp16 hOutLog houtPos htyShRaw hxSh hCLu hlu hopEval hext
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
          exact extractCoreElemBinary_const_finish (constOnLeft := true) hPre hOutLt hfreshS hfreshC
            hfp16 hOutLog houtPos htyShRaw hzSh hCLu hlu hopEval hext
  · cases hext

private theorem extractCoreConv_finish
    {xId : ValueId} {kh kw sh sw pt pl : Nat} {pads : Array Nat} {groups : Nat} {isDw : Bool}
    {act : Conv.ConvActivation} {actDesc : ConvActDesc}
    {wWords : Array UInt16} {bWords? : Option (Array UInt16)}
    {twVal : TensorVal UInt16} {tbVal? : Option (TensorVal UInt16)}
    {htxLog : logicalToDims? txVal.shape = some inDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (hFp16 : outTy.dtype = .fp16)
    (hOutLog : logicalToDims? outTy.shape.toList = some outDims)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hact : extractConvAct? act = some actDesc)
    (hPairTx : convShapePairOk txVal.shape outTy.shape.toList kh kw sh sw pads groups = true)
    (hGeom : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups = some (pt, pl, isDw))
    (hRXSh : lookupLogicalShape sEnv (resolveAlias aEnv xId) = some (rxLog, inDims))
    (hrxEnv : cEnv (resolveAlias aEnv xId) = some rxVal)
    (hRXPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col =
      tensorValToTensorLogical inDims txVal htxLog ch r col)
    (htwSh' : twVal.shape = [outDims.c, if isDw then 1 else inDims.c, kh, kw])
    (htwData : ∀ idx : Fin (shapeProd twVal.shape), twVal.data idx = wWords.getD idx.val 0x0000)
    (hBRel : match bWords?, tbVal? with
      | none, none => True
      | some bWords, some tbVal => tbVal.shape = [outDims.c] ∧ bWords.size = outDims.c ∧
          ∀ i : Fin (shapeProd tbVal.shape), tbVal.data i = bWords.getD i.val 0x0000
      | _, _ => False)
    (hExtB : (if (effectiveConvBias? outDims.c bWords? actDesc).isSome then
        some ([.neConv (resolveAlias aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords bWords? actDesc],
          (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
      else none) = some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId'))
    (hConvEv : evalCoreConvVal kh kw sh sw pads groups act txVal twVal tbVal? outTy = some [tyVal]) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
  have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := tyVal) hfreshS
  cases hEff : effectiveConvBias? outDims.c bWords? actDesc with
  | none => simp [hEff] at hExtB
  | some effBias? =>
    simp only [hEff, Option.isSome_some, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hExtB
    rcases hExtB with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold evalCoreConvVal at hConvEv
    simp only [bne_fp16_false hFp16, hPairTx, Bool.not_true, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte] at hConvEv
    split at hConvEv
    · rename_i inD' outD' actD' hIn' hOut' hAct'
      cases Option.some.inj (hIn'.symm.trans htxLog)
      cases Option.some.inj (hOut'.symm.trans hOutLog)
      cases Option.some.inj (hAct'.symm.trans hact)
      have hBiasMap : (tbVal?.map fun b => Array.ofFn fun (i : Fin outDims.c) =>
          if hi : i.val < shapeProd b.shape then b.data ⟨i.val, hi⟩ else 0x0000) = bWords? := by
        cases bWords? <;> cases tbVal?
        · rfl
        · exact False.elim hBRel
        · exact False.elim hBRel
        · exact congrArg some (bias_ofFn_eq hBRel.1 hBRel.2.1 hBRel.2.2)
      have hWbOk : coreConvWBShapeOk twVal tbVal? inDims.c outDims.c kh kw isDw = true := by
        cases bWords? <;> cases tbVal?
        · simp [coreConvWBShapeOk, htwSh']
        · exact False.elim hBRel
        · exact False.elim hBRel
        · simp [coreConvWBShapeOk, htwSh', hBRel.1]
      simp only [hGeom, hWbOk, ↓reduceIte, hBiasMap, hEff,
        Option.some.injEq, List.cons.injEq, and_true] at hConvEv
      exact finishSingle1In (.neConv (resolveAlias aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords bWords? actDesc)
        hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRXSh rfl rfl
        ⟨effBias?, hEff, rxVal, tyVal, hrxLog, htyLog,
          by rw [hPresS _ rxLog inDims hRXSh]; exact hrxEnv,
          by simp [Env.set], fun ch r col => by
            subst hConvEv
            rw [tensorValToTensorLogical_tensorToTensorValLogical]
            exact conv_pixel_eq (bWords? := effBias?) htwSh' htwData hRXPix ch r col⟩
    · rename_i hN; exact False.elim (hN inDims outDims actDesc htxLog hOutLog hact)

private theorem extractCoreConv_step
    {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat} {hasBias : Bool} {act : Conv.ConvActivation}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hNotQConv : ∀ xId wId r, ins = xId :: wId :: r → (lookupCoreConst constEnv wId).isSome = true)
    (hlu : lookupAll cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.conv kh kw sh sw pads groups hasBias act) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .conv kh kw sh sw pads groups hasBias act, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  dsimp only [extractCoreDagNode] at hext
  have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨hfreshS, hfreshC, _, hFp16, outDims, hOutLog, houtPos, hext⟩
  rcases ins with _ | ⟨xId, _ | ⟨wId, r2⟩⟩
  · cases hext
  · cases hext
  · have hwIsSome := hNotQConv xId wId r2 rfl
    have hParsed : ∃ bId? : Option ValueId,
        (match bId? with | none => r2 = [] ∧ hasBias = false | some bId => r2 = [bId] ∧ hasBias = true) ∧
        (match lookupLogicalShape sEnv xId with
         | none => none
         | some (inLog, inDims) =>
           match lookupCoreConst constEnv wId with
           | none => none
           | some (wShape, wWords) =>
             match extractConvAct? act with
             | none => none
             | some actDesc =>
               if !convShapePairOk inLog outTy.shape.toList kh kw sh sw pads groups then none
               else match checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with
                 | none => none
                 | some (pt, pl, isDw) =>
                   if wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw] then none
                   else match bId? with
                     | none =>
                       if (effectiveConvBias? outDims.c none actDesc).isSome then
                         some ([.neConv (resolveAlias aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords none actDesc],
                           (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
                       else none
                     | some bId =>
                       match lookupCoreConst constEnv bId with
                       | some (bShape, bWords) =>
                         if bShape != [outDims.c] then none
                         else if (effectiveConvBias? outDims.c (some bWords) actDesc).isSome then
                           some ([.neConv (resolveAlias aEnv xId) outId inDims outDims kh kw sh sw pt pl isDw wWords (some bWords) actDesc],
                             (outId, outTy.shape.toList, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
                         else none
                       | none => none) =
        some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId') := by
      cases hwLu : lookupCoreConst constEnv wId with
      | none => rw [hwLu] at hwIsSome; cases hwIsSome
      | some wPair =>
        rcases r2 with _ | ⟨bId, _ | _⟩
        · cases hasBias with
          | true => cases hext
          | false =>
            simp only [Bool.not_false, ↓reduceIte] at hext
            refine ⟨none, ⟨rfl, rfl⟩, ?_⟩
            cases hx : lookupLogicalShape sEnv xId <;> simp only [hx, hwLu] at hext ⊢ <;> exact hext
        · cases hasBias with
          | false => cases hext
          | true =>
            simp only [↓reduceIte] at hext
            refine ⟨some bId, ⟨rfl, rfl⟩, ?_⟩
            cases hx : lookupLogicalShape sEnv xId <;> simp only [hx, hwLu] at hext ⊢ <;> exact hext
        · cases hext
    clear hext; rcases hParsed with ⟨bId?, hSplit, hextB⟩
    cases hxSh : lookupLogicalShape sEnv xId with
    | none => simp [hxSh] at hextB
    | some inEntry =>
      rcases inEntry with ⟨inLog, inDims⟩
      cases hwLu : lookupCoreConst constEnv wId with
      | none => simp [hxSh, hwLu] at hextB
      | some wPair =>
        rcases wPair with ⟨wShape, wWords⟩
        simp only [hxSh, hwLu] at hextB
        cases hact : extractConvAct? act with
        | none => simp [hact] at hextB
        | some actDesc =>
          simp only [hact] at hextB
          have _hTmp := ite_none_eq_some hextB; clear hextB; rcases _hTmp with ⟨hPairF, hextB⟩
          have hPairOk := eq_true_of_not_eq_false hPairF
          cases hGeom : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with
          | none => simp [hGeom] at hextB
          | some gTriple =>
            rcases gTriple with ⟨pt, pl, isDw⟩
            simp only [hGeom] at hextB
            have _hTmp := ite_none_eq_some hextB; clear hextB; rcases _hTmp with ⟨hwShF, hextB⟩
            have hwShEq : wShape = [outDims.c, if isDw then 1 else inDims.c, kh, kw] := eq_of_bne_false hwShF
            obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRXSh, hrxEnv, hRXPix, _⟩ :=
              resolve_in_val hPre hxSh
            obtain ⟨_, twVal, htwEnv, htwSh, htwData⟩ := hPre.2.2.2.2.1 wId wShape wWords hwLu
            have htwSh' : twVal.shape = [outDims.c, if isDw then 1 else inDims.c, kh, kw] := htwSh.trans hwShEq
            have hPairTx : convShapePairOk txVal.shape outTy.shape.toList kh kw sh sw pads groups = true := htxSh.symm ▸ hPairOk
            cases bId? with
            | none =>
              rcases hSplit with ⟨rfl, rfl⟩
              have hInEq := lookupAll_pair hlu htxEnv htwEnv; subst hInEq
              exact extractCoreConv_finish hPre hOutLt hfreshS hfreshC hFp16 hOutLog houtPos htyShRaw
                hact hPairTx hGeom hRXSh hrxEnv hRXPix htwSh' htwData trivial hextB hopEval
            | some bId =>
              rcases hSplit with ⟨rfl, rfl⟩
              cases hbLu : lookupCoreConst constEnv bId with
              | none => simp [hbLu] at hextB
              | some bPair =>
                rcases bPair with ⟨bShape, bWords⟩
                simp only [hbLu] at hextB
                have _hTmp := ite_none_eq_some hextB; clear hextB; rcases _hTmp with ⟨hbShF, hextB⟩
                have hbShEq : bShape = [outDims.c] := eq_of_bne_false hbShF
                obtain ⟨hbSz, tbVal, htbEnv, htbSh, htbData⟩ := hPre.2.2.2.2.1 bId bShape bWords hbLu
                have hInEq := lookupAll_triple hlu htxEnv htwEnv htbEnv; subst hInEq
                have htbSh' : tbVal.shape = [outDims.c] := htbSh.trans hbShEq
                have hbSz' : bWords.size = outDims.c := by rw [hbSz, hbShEq, shapeProd_1d_eq]
                exact extractCoreConv_finish (bWords? := some bWords) (tbVal? := some tbVal)
                  hPre hOutLt hfreshS hfreshC hFp16 hOutLog houtPos htyShRaw
                  hact hPairTx hGeom hRXSh hrxEnv hRXPix htwSh' htwData ⟨htbSh', hbSz', htbData⟩ hextB hopEval

private theorem extractCorePool_step
    {kind : Pool.PoolKind} {kh kw sh sw : Nat} {pad : Pool.PoolPad} {excl : Bool}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hlu : lookupAll cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.pool kind kh kw sh sw pad excl) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .pool kind kh kw sh sw pad excl, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  dsimp only [extractCoreDagNode] at hext
  have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨hfreshS, hfreshC, _, hFp16, outDims, hOutLog, houtPos, hext⟩
  have _hTmp := ite_none_eq_some hext; clear hext; rcases _hTmp with ⟨hOutLen4F, hext⟩
  have hParseOut4D : parseDims4D? outTy.shape = some outDims :=
    parseDims4D?_of_len4 (eq_of_bne_false hOutLen4F) hOutLog
  have _hTmp := match_single_in_some hext; clear hext; rcases _hTmp with ⟨inId, inLog, inDims, rfl, hinSh, hext⟩
  have _hTmp := ite_none_eq_some hext; clear hext; rcases _hTmp with ⟨hInLen4F, hext⟩
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
  have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := tyVal) hfreshS
  obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRInSh, hrxEnv, hRPix, _⟩ :=
    resolve_in_val hPre hinSh
  have hInEq := lookupAll_singleton hlu htxEnv; subst hInEq
  have hinPos := logicalToDims_pos htxLog
  have htxSh4D : txVal.shape = [1, inDims.c, inDims.h, inDims.w] :=
    logicalToDims_of_len4 (htxSh.symm ▸ eq_of_bne_false hInLen4F) htxLog
  have hpX : parseDims4DList? [1, inDims.c, inDims.h, inDims.w] = some inDims :=
    parseDims4DList_of_pos hinPos
  have hEqT : tensorValToTensorLogical inDims rxVal hrxLog =
      tensorValToTensor inDims txVal htxSh4D := by
    funext c0 r0 col0; exact hRPix c0 r0 col0
  cases hRes : Vane.Pool.resolvePoolBackend
    { target := .h16, op := kind, dims := inDims,
      kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl } with
  | error _ => simp [hRes] at hext
  | ok triple =>
    rcases triple with ⟨backend, gh, gw⟩
    simp only [hRes] at hext
    have _hTmp := ite_some_none_eq_some hext; clear hext; rcases _hTmp with ⟨hOutOk, hext⟩
    change evalCorePoolVal kind kh kw sh sw pad excl txVal outTy = some [tyVal] at hopEval
    simp only [evalCorePoolVal, bne_fp16_false hFp16, Bool.false_eq_true, ↓reduceIte,
      htxSh4D, hpX, hParseOut4D, ↓reduceDIte, hRes, hOutOk] at hopEval
    cases backend <;> dsimp only at hext hopEval
    all_goals
      have _hTmp := ite_some_none_eq_some hext; clear hext; rcases _hTmp with ⟨hOk, hext⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hext
      rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [hOk, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true] at hopEval
      exact finishSingle1In _ hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
        ⟨rxVal, tyVal, hrxLog, htyLog,
          by rw [hPresS _ rxLog inDims hRInSh]; exact hrxEnv,
          by simp [Env.set], fun ch r col => by
            subst hopEval; rw [hEqT]
            exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col⟩

private theorem extractCoreReduce_neChan
    {nKind : NeChannelReduceKind}
    {houtLog : logicalToDims? outLog = some outDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (htyShRaw : tyVal.shape = outLog)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hRInSh : lookupLogicalShape sEnv (resolveAlias aEnv inId) = some (rxLog, inDims))
    (hrxEnv : cEnv (resolveAlias aEnv inId) = some rxVal)
    (hextN : (if inDims.c ≤ 65535 then
        some ([DagAneNode.neChannelReduce (resolveAlias aEnv inId) outId inDims outDims nKind],
          (outId, outLog, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
       else none) = some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId'))
    (hopN : Option.map (fun outT => [tensorToTensorValLogical outLog outDims houtLog outT])
        (if inDims.c ≤ 65535 then
          some (fun _ r col =>
            evalNeChannelReducePixel inDims.c nKind
              (fun ch y x =>
                if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                  tensorValToTensorLogical inDims rxVal hrxLog ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
                else 0x0000)
              r.val col.val)
         else none) = some [tyVal]) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  have _hTmp := ite_prop_some_none hextN; clear hextN; rcases _hTmp with ⟨hcLim, hextN⟩
  simp only [Option.some.injEq, Prod.mk.injEq] at hextN
  rcases hextN with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [hcLim, ↓reduceIte, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopN
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ houtLog
  have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := tyVal) hfreshS
  exact finishSingle1In (.neChannelReduce (resolveAlias aEnv inId) outId inDims outDims nKind)
    hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
    ⟨rxVal, tyVal, hrxLog, htyLog,
      by rw [hPresS _ rxLog inDims hRInSh]; exact hrxEnv,
      by simp [Env.set], fun ch r col => by
        subst hopN
        exact tensorToTensorValLogical_data_flatIdx4D outLog outDims houtLog _ ch r col⟩

private theorem extractCoreReduce_sqAct3
    {houtLog : logicalToDims? outLog = some outDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (htyShRaw : tyVal.shape = outLog)
    (hinPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hRInSh : lookupLogicalShape sEnv (resolveAlias aEnv inId) = some (rxLog, inDims))
    (hrxEnv : cEnv (resolveAlias aEnv inId) = some rxVal)
    (hInLt : resolveAlias aEnv inId < synthBase)
    (rKind : NeChannelReduceKind) (actOp : NeActOpDesc)
    (hTyEq : tyVal = tensorToTensorValLogical outLog outDims houtLog (fun _ r col =>
      evalDagUnaryOp (.neAct actOp)
        (evalNeChannelReducePixel inDims.c rKind
          (fun ch y x =>
            if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
              evalDagUnaryOp .peSquare (tensorValToTensorLogical inDims rxVal hrxLog ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩)
            else 0x0000)
          r.val col.val))) :
    ExtractStepPost synthBase nextSynthId (nextSynthId + 2)
      sEnv ((outId, outLog, outDims) :: sEnv) constEnv aEnv mat mat
      [.unary (resolveAlias aEnv inId) nextSynthId inDims .peSquare,
       .neChannelReduce nextSynthId (nextSynthId + 1) inDims outDims rKind,
       .unary (nextSynthId + 1) outId outDims (.neAct actOp)]
      cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ houtLog
  let tSq : Tensor UInt16 inDims := fun ch r col =>
    evalDagUnaryOp .peSquare (tensorValToTensorLogical inDims rxVal hrxLog ch r col)
  let tRd : Tensor UInt16 outDims := fun _ r col =>
    evalNeChannelReducePixel inDims.c rKind
      (fun ch y x => if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then tSq ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
      r.val col.val
  refine finishSynthChain (n := 2) [tensorToTensorVal inDims tSq, tensorToTensorVal outDims tRd]
    hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog fun cn0 hm => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact unary_in_to_synth_ok hPre hfreshS hInLt hRInSh hrxEnv hinPos (by decide) rfl
  · exact dagNodeOk_synth_to_synth hPre.1 (by decide : 0 < 2) (by decide : 1 < 2) rfl (by simp [DagAneNode.inIds])
      ⟨_, _, logicalToDims_of_4D hinPos, logicalToDims_of_4D houtPos, setSynth_at0 _ _ _ _, setSynth_at1 _ _ _ _ [],
        fun ch r col => by
          rw [tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos)]
          dsimp only [tRd]; congr 1; funext c' y' x'
          split
          · rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hinPos)]
          · rfl⟩
  · exact unary_synth_to_out_ok hPre.1 hOutLt houtPos rfl (by decide) (setSynth_at1 _ _ _ _ []) hTyEq

private theorem extractCoreReduce_sqAddAct4
    {eps : UInt16}
    {houtLog : logicalToDims? outLog = some outDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (htyShRaw : tyVal.shape = outLog)
    (hinPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hRInSh : lookupLogicalShape sEnv (resolveAlias aEnv inId) = some (rxLog, inDims))
    (hrxEnv : cEnv (resolveAlias aEnv inId) = some rxVal)
    (hInLt : resolveAlias aEnv inId < synthBase)
    (rKind : NeChannelReduceKind) (actOp : NeActOpDesc)
    (hTyEq : tyVal = tensorToTensorValLogical outLog outDims houtLog (fun _ r col =>
      evalDagUnaryOp (.neAct actOp)
        (evalDagUnaryOp (.peChain none (some eps) none)
          (evalNeChannelReducePixel inDims.c rKind
            (fun ch y x =>
              if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
                evalDagUnaryOp .peSquare (tensorValToTensorLogical inDims rxVal hrxLog ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩)
              else 0x0000)
            r.val col.val)))) :
    ExtractStepPost synthBase nextSynthId (nextSynthId + 3)
      sEnv ((outId, outLog, outDims) :: sEnv) constEnv aEnv mat mat
      [.unary (resolveAlias aEnv inId) nextSynthId inDims .peSquare,
       .neChannelReduce nextSynthId (nextSynthId + 1) inDims outDims rKind,
       .unary (nextSynthId + 1) (nextSynthId + 2) outDims (.peChain none (some eps) none),
       .unary (nextSynthId + 2) outId outDims (.neAct actOp)]
      cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ houtLog
  let tSq : Tensor UInt16 inDims := fun ch r col =>
    evalDagUnaryOp .peSquare (tensorValToTensorLogical inDims rxVal hrxLog ch r col)
  let tRd : Tensor UInt16 outDims := fun _ r col =>
    evalNeChannelReducePixel inDims.c rKind
      (fun ch y x => if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then tSq ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
      r.val col.val
  let tPre : Tensor UInt16 outDims := fun ch r col =>
    evalDagUnaryOp (.peChain none (some eps) none) (tRd ch r col)
  refine finishSynthChain (n := 3)
    [tensorToTensorVal inDims tSq, tensorToTensorVal outDims tRd, tensorToTensorVal outDims tPre]
    hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog fun cn0 hm => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact unary_in_to_synth_ok hPre hfreshS hInLt hRInSh hrxEnv hinPos (by decide) rfl
  · exact dagNodeOk_synth_to_synth hPre.1 (by decide : 0 < 3) (by decide : 1 < 3) rfl (by simp [DagAneNode.inIds])
      ⟨_, _, logicalToDims_of_4D hinPos, logicalToDims_of_4D houtPos, setSynth_at0 _ _ _ _, setSynth_at1 _ _ _ _ _,
        fun ch r col => by
          rw [tensorValToTensorLogical_tensorToTensorVal (hPos := houtPos)]
          dsimp only [tRd]; congr 1; funext c' y' x'
          split
          · rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hinPos)]
          · rfl⟩
  · exact unary_synth_to_synth_ok hPre.1 houtPos rfl (by decide) (by decide)
      (setSynth_at1 _ _ _ _ _) (setSynth_at2 _ _ _ _ _ [])
  · exact unary_synth_to_out_ok hPre.1 hOutLt houtPos rfl (by decide)
      (setSynth_at2 _ _ _ _ _ []) hTyEq

private theorem extractCoreReduce_neComp
    {op : Pool.ReduceOp} {eps : UInt16}
    {houtLog : logicalToDims? outLog = some outDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (htyShRaw : tyVal.shape = outLog)
    (hinPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hRInSh : lookupLogicalShape sEnv (resolveAlias aEnv inId) = some (rxLog, inDims))
    (hrxEnv : cEnv (resolveAlias aEnv inId) = some rxVal)
    (hInLt : resolveAlias aEnv inId < synthBase)
    (hBadOut : (outDims.c != 1 || outDims.h != inDims.h || outDims.w != inDims.w) = false)
    (hPePath : (false || inDims.w == 1) = false)
    (hNeC : (true && !false && !false && decide (inDims.w > 1)) = true)
    (hcLim : inDims.c ≤ 65535)
    (hext : (match op with
      | .rsqrtMeanSquare | .rsqrtSumSquare =>
        let epsOk : Bool := f16IsFinite eps && !((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0)
        if !epsOk || (op == .rsqrtMeanSquare && inDims.c > 16384) then none
        else match extractNeActOp? (.lut (.rsqrt 0.0)) with
          | none => none
          | some actOp =>
            let rKind : NeChannelReduceKind :=
              if op == .rsqrtMeanSquare then .sum (invF16 inDims.c) else .sum 0x3c00
            if (eps &&& 0x7fff) == 0 then
              some ([.unary (resolveAlias aEnv inId) nextSynthId inDims .peSquare,
                     .neChannelReduce nextSynthId (nextSynthId + 1) inDims outDims rKind,
                     .unary (nextSynthId + 1) outId outDims (.neAct actOp)],
                    (outId, outLog, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId + 2)
            else
              some ([.unary (resolveAlias aEnv inId) nextSynthId inDims .peSquare,
                     .neChannelReduce nextSynthId (nextSynthId + 1) inDims outDims rKind,
                     .unary (nextSynthId + 1) (nextSynthId + 2) outDims (.peChain none (some eps) none),
                     .unary (nextSynthId + 2) outId outDims (.neAct actOp)],
                    (outId, outLog, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId + 3)
      | .sumSquare =>
        some ([.unary (resolveAlias aEnv inId) nextSynthId inDims .peSquare,
               .neChannelReduce nextSynthId outId inDims outDims (.sum 0x3c00)],
              (outId, outLog, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId + 1)
      | .l2 =>
        match extractNeActOp? (.lut .sqrt) with
        | none => none
        | some actOp =>
          some ([.unary (resolveAlias aEnv inId) nextSynthId inDims .peSquare,
                 .neChannelReduce nextSynthId (nextSynthId + 1) inDims outDims (.sum 0x3c00),
                 .unary (nextSynthId + 1) outId outDims (.neAct actOp)],
                (outId, outLog, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId + 2)
      | .invSum =>
        match extractNeActOp? (.lut .inverse) with
        | none => none
        | some actOp =>
          some ([.neChannelReduce (resolveAlias aEnv inId) nextSynthId inDims outDims (.sum 0x3c00),
                 .unary nextSynthId outId outDims (.neAct actOp)],
                (outId, outLog, outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId + 1)
      | _ => none) = some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId'))
    (hSup : op.isNeChannelSupported = false)
    (hopEval : (evalCoreReduceTensor? op true false false eps inDims outDims
      (tensorValToTensorLogical inDims rxVal hrxLog)).map
      (fun outT => [tensorToTensorValLogical outLog outDims houtLog outT]) = some [tyVal]) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  unfold evalCoreReduceTensor? at hopEval
  dsimp only at hopEval
  simp only [hBadOut, hPePath, hNeC, hSup, hcLim, Bool.false_eq_true, ↓reduceIte] at hopEval
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ houtLog
  have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := tyVal) hfreshS
  have hAgree1 := envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.2.2.2.2.2.2.2
  have hRxExt1 : Env.set cEnvExt outId tyVal (resolveAlias aEnv inId) = some rxVal := by
    rw [hAgree1 _ hInLt, hPresS _ rxLog inDims hRInSh]; exact hrxEnv
  have hInLt0 : resolveAlias aEnv inId < nextSynthId := Nat.lt_of_lt_of_le hInLt hPre.1
  have hOutLt0 : outId < nextSynthId := Nat.lt_of_lt_of_le hOutLt hPre.1
  cases op with
  | rsqrtMeanSquare | rsqrtSumSquare =>
    have _hTmp := ite_none_eq_some hext; clear hext; rcases _hTmp with ⟨hBadR, hext⟩
    rw [hBadR] at hopEval; simp only [Bool.false_eq_true, ↓reduceIte] at hopEval
    cases hAct : extractNeActOp? (.lut (.rsqrt 0.0)) with
    | none => simp [hAct] at hext
    | some actOp =>
      simp only [hAct] at hext hopEval
      by_cases hEps0 : ((eps &&& 0x7fff) == 0) = true
      · simp only [hEps0, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        simp only [hEps0, ↓reduceIte, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
        exact extractCoreReduce_sqAct3 hPre hOutLt hfreshS hfreshC htyShRaw hinPos houtPos
          hRInSh hrxEnv hInLt _ actOp hopEval.symm
      · simp only [hEps0, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        simp only [hEps0, Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
        exact extractCoreReduce_sqAddAct4 hPre hOutLt hfreshS hfreshC htyShRaw hinPos houtPos
          hRInSh hrxEnv hInLt _ actOp hopEval.symm
  | sumSquare =>
    simp only [Option.some.injEq, Prod.mk.injEq] at hext
    rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
    let tSq : Tensor UInt16 inDims := fun ch r col =>
      evalDagUnaryOp .peSquare (tensorValToTensorLogical inDims rxVal hrxLog ch r col)
    refine finishSynthChain (n := 1) [tensorToTensorVal inDims tSq]
      hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog fun cn0 hm => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact unary_in_to_synth_ok hPre hfreshS hInLt hRInSh hrxEnv hinPos (by decide) rfl
    · exact dagNodeOk_synth_to_out hPre.1 hOutLt (by decide : 0 < 1) rfl (by simp [DagAneNode.inIds])
        ⟨_, tyVal, logicalToDims_of_4D hinPos, htyLog, setSynth_at0 _ _ _ [],
          by rw [setSynth_lt _ _ _ hOutLt0]; simp [Env.set], fun ch r col => by
            subst hopEval; rw [tensorValToTensorLogical_tensorToTensorValLogical]
            dsimp only; congr 1; funext c' y' x'
            split
            · rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hinPos)]
            · rfl⟩
  | l2 =>
    cases hAct : extractNeActOp? (.lut .sqrt) with
    | none => simp [hAct] at hext
    | some actOp =>
      simp only [hAct, Option.some.injEq, Prod.mk.injEq] at hext
      rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [hAct, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
      exact extractCoreReduce_sqAct3 hPre hOutLt hfreshS hfreshC htyShRaw hinPos houtPos
        hRInSh hrxEnv hInLt (.sum 0x3c00) actOp hopEval.symm
  | invSum =>
    cases hAct : extractNeActOp? (.lut .inverse) with
    | none => simp [hAct] at hext
    | some actOp =>
      simp only [hAct, Option.some.injEq, Prod.mk.injEq] at hext
      rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [hAct, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
      let tRd : Tensor UInt16 outDims := fun _ r col =>
        evalNeChannelReducePixel inDims.c (.sum 0x3c00)
          (fun ch y x => if hc : ch < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            tensorValToTensorLogical inDims rxVal hrxLog ⟨ch, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩ else 0x0000)
          r.val col.val
      refine finishSynthChain (n := 1) [tensorToTensorVal outDims tRd]
        hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog fun cn0 hm => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact dagNodeOk_in_to_synth hPre.1 hfreshS hInLt hRInSh (by decide : 0 < 1) (Nat.add_zero _).symm rfl
          ⟨rxVal, _, hrxLog, logicalToDims_of_4D houtPos, by rw [setSynth_lt _ _ _ hInLt0]; exact hRxExt1,
            setSynth_at0 _ _ _ [], fun ch r col => tensorToTensorVal_data_flatIdx4D outDims tRd ch r col⟩
      · exact unary_synth_to_out_ok hPre.1 hOutLt houtPos (Nat.add_zero _).symm (by decide)
          (setSynth_at0 _ _ _ []) hopEval.symm
  | sum | mean | max | min | l1 => cases hext

private theorem extractCoreReduce_step
    {op : Pool.ReduceOp} {axes : Array Nat} {keepDims : Bool} {eps : UInt16}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hlu : lookupAll cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.reduce op axes keepDims eps) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .reduce op axes keepDims eps, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  dsimp only [extractCoreDagNode] at hext
  have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨hfreshS, hfreshC, _, hFp16, outDims, houtLog, houtPos, hext⟩
  cases keepDims with
  | false => cases hext
  | true =>
    have _hTmp := match_single_in_some hext; clear hext; rcases _hTmp with ⟨inId, inLog, inDims, rfl, hinSh, hext⟩
    cases hAx : parseCoreReduceAxesLogical? inLog.length axes with
    | none => simp [hAx] at hext
    | some axTriple =>
      rcases axTriple with ⟨rc, rh, rw⟩
      simp only [hAx] at hext
      have _hTmp := ite_none_eq_some hext; clear hext; rcases _hTmp with ⟨hExpShF, hext⟩
      have hExpEq : (expectedReduceLogicalShape? inLog rc rh rw == some outTy.shape.toList) = true := by
        cases hb : (expectedReduceLogicalShape? inLog rc rh rw == some outTy.shape.toList) with
        | true => rfl | false => simp [bne, hb] at hExpShF
      let outLog := outTy.shape.toList
      have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ houtLog
      have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := tyVal) hfreshS
      obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRInSh, hrxEnv, hRPix, hInLt⟩ :=
        resolve_in_val hPre hinSh
      have hInEq := lookupAll_singleton hlu htxEnv; subst hInEq
      have hinPos := logicalToDims_pos htxLog
      have hopEval0 : (evalCoreReduceTensor? op rc rh rw eps inDims outDims
          (tensorValToTensorLogical inDims rxVal hrxLog)).map
          (fun outT => [tensorToTensorValLogical outLog outDims houtLog outT]) = some [tyVal] := by
        change evalCoreReduceVal op axes true eps txVal outTy = some [tyVal] at hopEval
        unfold evalCoreReduceVal at hopEval
        simp only [Bool.not_true, bne_fp16_false hFp16, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, htxSh, hAx] at hopEval
        split at hopEval
        · rename_i inD' outD' rc' rh' rw' hIn' hOut' hAx'
          cases Option.some.inj (hIn'.symm.trans htxLog)
          cases Option.some.inj (hOut'.symm.trans houtLog)
          rcases Option.some.inj hAx' with ⟨rfl, rfl, rfl⟩
          simp only [hExpEq, ↓reduceIte] at hopEval
          rwa [show tensorValToTensorLogical inDims txVal hIn' = tensorValToTensorLogical inDims rxVal hrxLog by
            funext ch r col; exact (hRPix ch r col).symm] at hopEval
        · cases hopEval
      have hopEval := hopEval0
      unfold evalCoreReduceTensor? at hopEval
      have _hTmp := ite_none_eq_some hext; clear hext; rcases _hTmp with ⟨hBadOut, hext⟩
      simp only [hBadOut, Bool.false_eq_true, ↓reduceIte] at hopEval
      by_cases hPePath : (rw || inDims.w == 1) = true
      · clear hopEval0; simp only [hPePath, ↓reduceIte] at hext hopEval
        have _hTmp := ite_some_none_eq_some hext; clear hext; rcases _hTmp with ⟨hPeOk, hext⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hext
        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        simp only [hPeOk, ↓reduceIte, Option.map_some, Option.some.injEq, List.cons.injEq, and_true] at hopEval
        exact finishSingle1In _ hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
          ⟨rxVal, tyVal, hrxLog, htyLog,
            by rw [hPresS _ rxLog inDims hRInSh]; exact hrxEnv,
            by simp [Env.set], fun ch r col => by
              subst hopEval
              exact tensorToTensorValLogical_data_flatIdx4D outLog outDims houtLog _ ch r col⟩
      · simp only [hPePath, Bool.false_eq_true, ↓reduceIte] at hext hopEval
        have _hTmp := ite_some_none_eq_some hext; clear hext; rcases _hTmp with ⟨hNeC, hext⟩
        simp only [hNeC, ↓reduceIte] at hopEval
        by_cases hSup : op.isNeChannelSupported = true
        · clear hopEval0; simp only [hSup, ↓reduceIte] at hext hopEval
          cases op with
          | max | min | sum => exact extractCoreReduce_neChan hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv hext hopEval
          | mean =>
            by_cases hcMean : inDims.c ≤ 16384
            · simp only [hcMean, ↓reduceIte] at hext hopEval
              exact extractCoreReduce_neChan hPre hOutLt hfreshS hfreshC htyShRaw houtPos hRInSh hrxEnv hext hopEval
            · simp [hcMean] at hext
          | l1 | sumSquare | l2 | invSum | rsqrtSumSquare | rsqrtMeanSquare => cases hSup
        · clear hopEval; simp only [hSup, Bool.false_eq_true, ↓reduceIte] at hext
          have _hTmp := ite_prop_some_none hext; clear hext; rcases _hTmp with ⟨hcLim, hextC⟩
          have hSupF : op.isNeChannelSupported = false := Bool.eq_false_iff.mpr hSup
          have hPeF : (rw || inDims.w == 1) = false := Bool.eq_false_iff.mpr hPePath
          have hFlags := hNeC
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hFlags
          rcases hFlags with ⟨⟨⟨rfl, rfl⟩, rfl⟩, _⟩
          exact extractCoreReduce_neComp hPre hOutLt hfreshS hfreshC htyShRaw hinPos houtPos
            hRInSh hrxEnv hInLt hBadOut hPeF hNeC hcLim (by cases op <;> exact hextC) hSupF hopEval0

private theorem evalSlice_pixel_eq {beg en st : Array Nat} {inDims outDims : TensorDims}
    {txVal slVal : TensorVal UInt16}
    {htxLog : logicalToDims? txVal.shape = some inDims}
    {htyLog : logicalToDims? slVal.shape = some outDims}
    {outCoords inCoords : List Nat} {ch : Fin outDims.c} {r : Fin outDims.h} {col : Fin outDims.w}
    {inCh : Fin inDims.c} {inR : Fin inDims.h} {inCol : Fin inDims.w}
    (hEvSl : evalSlice beg en st txVal = some slVal)
    (hUnf : unflatten slVal.shape (flatIdx4D outDims ch.val r.val col.val) = outCoords)
    (hInCoords : (List.range txVal.shape.length).map
      (fun i => beg.getD i 0 + outCoords.getD i 0 * st.getD i 0) = inCoords)
    (hFlat : flatIndex txVal.shape inCoords = flatIdx4D inDims inCh.val inR.val inCol.val) :
    tensorValToTensorLogical outDims slVal htyLog ch r col =
      tensorValToTensorLogical inDims txVal htxLog inCh inR inCol := by
  unfold evalSlice at hEvSl
  have _hTmp := ite_some_none_eq_some hEvSl; clear hEvSl; rcases _hTmp with ⟨_, hEvSl⟩
  have _hTmp := dite_some_none_eq_some hEvSl; clear hEvSl; rcases _hTmp with ⟨_, hEvSl⟩
  simp only [Option.some.injEq] at hEvSl
  subst hEvSl
  dsimp only [tensorValToTensorLogical]
  have hFlt : flatIndex txVal.shape inCoords < shapeProd txVal.shape := by
    rw [hFlat]; exact flatIdx4D_lt_of_logicalToDims htxLog inCh inR inCol
  simp only [hUnf, hInCoords, hFlt, ↓reduceDIte]
  congr 1; exact Fin.ext hFlat

private theorem extractCoreSlice_4d
    {slVal : TensorVal UInt16}
    {cI hI wI cO hO wO c0 h0 w0 c1 h1 w1 sC sH : Nat}
    {htxLog : logicalToDims? txVal.shape = some inDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims}
    {htyLog : logicalToDims? slVal.shape = some outDims}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hinSh : lookupLogicalShape sEnv inId = some ([1, cI, hI, wI], inDims))
    (htxEnv : cEnv inId = some txVal)
    (htxSh : txVal.shape = [1, cI, hI, wI])
    (htyShRaw : slVal.shape = [1, cO, hO, wO])
    (hInD4 : inDims = { c := cI, h := hI, w := wI })
    (hOutD4 : outDims = { c := cO, h := hO, w := wO })
    (hRInSh : lookupLogicalShape sEnv (resolveAlias aEnv inId) = some (rxLog, inDims))
    (hrxEnv : cEnv (resolveAlias aEnv inId) = some rxVal)
    (hRPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col =
      tensorValToTensorLogical inDims txVal htxLog ch r col)
    (hEvSl : evalSlice #[0, c0, h0, w0] #[1, c1, h1, w1] #[1, sC, sH, 1] txVal = some slVal)
    (hext : (if sC >= 1 && sH >= 1 && w0 % 32 == 0 &&
        c0 < c1 && c1 <= inDims.c && h0 < h1 && h1 <= inDims.h && w0 < w1 && w1 <= inDims.w &&
        outDims.c == ceilDiv (c1 - c0) sC && outDims.h == ceilDiv (h1 - h0) sH && outDims.w == w1 - w0 then
        if c0 == 0 && h0 == 0 && w0 == 0 &&
           c1 == inDims.c && h1 == inDims.h && w1 == inDims.w && sC == 1 && sH == 1 then
          some ([], (outId, [1, cO, hO, wO], outDims) :: sEnv, constEnv, (outId, resolveAlias aEnv inId) :: aEnv, mat, nextSynthId)
        else
          let cStep := if outDims.c == 1 then 1 else sC
          let hStep := if outDims.h == 1 then 1 else sH
          if h0 == 0 && w0 == 0 && outDims.h == inDims.h && outDims.w == inDims.w && cStep == 1 && hStep == 1 then
            some ([.cSlice (resolveAlias aEnv inId) outId inDims outDims c0],
              (outId, [1, cO, hO, wO], outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
          else
            some ([.slice4D (resolveAlias aEnv inId) outId inDims outDims c0 h0 w0 cStep hStep],
              (outId, [1, cO, hO, wO], outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
      else none) = some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId slVal) cEnvExt := by
  have _hTmp := ite_some_none_eq_some hext; clear hext; rcases _hTmp with ⟨hSlCond, hext⟩
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSlCond
  rcases hSlCond with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hsCGe, hsHGe⟩, _⟩, hc01⟩, hc1Le⟩, hh01⟩, hh1Le⟩, hw01⟩, hw1Le⟩, hoc⟩, hoh⟩, how⟩
  subst hInD4 hOutD4; dsimp only at *
  let cStep := if cO == 1 then 1 else sC
  let hStep := if hO == 1 then 1 else sH
  have hCB : c0 + (cO - 1) * cStep < cI := slice_step_bound_lt hsCGe hc01 hc1Le hoc
  have hHB : h0 + (hO - 1) * hStep < hI := slice_step_bound_lt hsHGe hh01 hh1Le hoh
  have hWB : w0 + wO ≤ wI := by omega
  have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := slVal) hfreshS
  have hPixEq : ∀ (ch : Fin cO) (r : Fin hO) (col : Fin wO),
      tensorValToTensorLogical { c := cO, h := hO, w := wO } slVal htyLog ch r col =
        tensorValToTensorLogical { c := cI, h := hI, w := wI } txVal htxLog
          ⟨c0 + ch.val * cStep, slice_elem_lt ch.isLt hCB⟩
          ⟨h0 + r.val * hStep, slice_elem_lt r.isLt hHB⟩
          ⟨w0 + col.val, by dsimp only; have := col.isLt; omega⟩ := fun ch r col =>
    evalSlice_pixel_eq (outCoords := [0, ch.val, r.val, col.val])
      (inCoords := [0, c0 + ch.val * cStep, h0 + r.val * hStep, w0 + col.val]) hEvSl
      (by rw [htyShRaw]; exact unflatten_flatIdx4D { c := cO, h := hO, w := wO } ch r col)
      (by
        rw [htxSh]
        change [0 + 0 * 1, c0 + ch.val * sC, h0 + r.val * sH, w0 + col.val * 1] = _
        simp only [cStep, hStep, Nat.add_zero, Nat.mul_one,
          slice_mul_step_eq (s := sC) ch.isLt, slice_mul_step_eq (s := sH) r.isLt])
      (by rw [htxSh]; exact flatIndex_4d { c := cI, h := hI, w := wI } _ _ _)
  by_cases hNoOp : (c0 == 0 && h0 == 0 && w0 == 0 && c1 == cI && h1 == hI && w1 == wI && sC == 1 && sH == 1) = true
  · simp only [hNoOp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
    rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hNoOp
    rcases hNoOp with ⟨⟨⟨⟨⟨⟨⟨hc00, hh00⟩, hw00⟩, hc1In⟩, hh1In⟩, hw1In⟩, hsC1⟩, hsH1⟩
    simp only [hc00, hh00, hw00, hc1In, hh1In, hw1In, hsC1, hsH1, Nat.sub_zero, ceilDiv_one_eq] at hoc hoh how
    subst hoc hoh how
    refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hinSh htxEnv htxLog htyLog fun ch r col => ?_
    have hcs1 : cStep = 1 := by simp [cStep, hsC1]
    have hhs1 : hStep = 1 := by simp [hStep, hsH1]
    simpa [hc00, hh00, hw00, hcs1, hhs1] using hPixEq ch r col
  · simp only [hNoOp, Bool.false_eq_true, ↓reduceIte] at hext
    by_cases hIsCSlice : (h0 == 0 && w0 == 0 && hO == hI && wO == wI && cStep == 1 && hStep == 1) = true
    · simp only [show (if (cO == 1) = true then 1 else sC) = cStep from rfl,
        show (if (hO == 1) = true then 1 else sH) = hStep from rfl,
        hIsCSlice, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
      rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hIsCSlice
      rcases hIsCSlice with ⟨⟨⟨⟨⟨hh0Eq, hw0Eq⟩, hohIn⟩, howIn⟩, hcs1⟩, hhs1⟩
      refine finishSingle1In (.cSlice (resolveAlias aEnv inId) outId { c := cI, h := hI, w := wI } { c := cO, h := hO, w := wO } c0)
        hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
        ⟨hohIn, howIn, by dsimp only; rw [hcs1, Nat.mul_one] at hCB; omega,
          rxVal, slVal, hrxLog, htyLog,
          by rw [hPresS _ rxLog _ hRInSh]; exact hrxEnv,
          by simp [Env.set], fun ch r col => ?_⟩
      have hP := hPixEq ch r col; rw [← hRPix] at hP
      simpa [hh0Eq, hw0Eq, hcs1, hhs1] using hP
    · simp only [show (if (cO == 1) = true then 1 else sC) = cStep from rfl,
        show (if (hO == 1) = true then 1 else sH) = hStep from rfl,
        hIsCSlice, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
      rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact finishSingle1In (.slice4D (resolveAlias aEnv inId) outId { c := cI, h := hI, w := wI } { c := cO, h := hO, w := wO } c0 h0 w0 cStep hStep)
        hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
        ⟨hCB, hHB, hWB, rxVal, slVal, hrxLog, htyLog,
          by rw [hPresS _ rxLog _ hRInSh]; exact hrxEnv,
          by simp [Env.set], fun ch r col => by
            have hP := hPixEq ch r col; dsimp only at hP ⊢; rw [hP, hRPix]⟩

private theorem extractCoreSlice_3d
    {slVal : TensorVal UInt16}
    {hIn mIn kIn hOut mOut kOut b0 b1 b2 e0 e1 e2 : Nat}
    {htxLog : logicalToDims? txVal.shape = some inDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims}
    {htyLog : logicalToDims? slVal.shape = some outDims}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hinSh : lookupLogicalShape sEnv inId = some ([hIn, mIn, kIn], inDims))
    (htxEnv : cEnv inId = some txVal)
    (htxSh : txVal.shape = [hIn, mIn, kIn])
    (htyShRaw : slVal.shape = [hOut, mOut, kOut])
    (hInD3 : inDims = { c := hIn * mIn, h := 1, w := kIn })
    (hOutD3 : outDims = { c := hOut * mOut, h := 1, w := kOut })
    (hhInPos : 0 < hIn) (hmInPos : 0 < mIn) (hmOutPos : 0 < mOut)
    (hRInSh : lookupLogicalShape sEnv (resolveAlias aEnv inId) = some (rxLog, inDims))
    (hrxEnv : cEnv (resolveAlias aEnv inId) = some rxVal)
    (hRPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col =
      tensorValToTensorLogical inDims txVal htxLog ch r col)
    (hEvSl : evalSlice #[b0, b1, b2] #[e0, e1, e2] #[1, 1, 1] txVal = some slVal)
    (hext : (if b0 < e0 && e0 <= hIn && b1 < e1 && e1 <= mIn && b2 < e2 && e2 <= kIn &&
        hOut == e0 - b0 && mOut == e1 - b1 && kOut == e2 - b2 then
        if b0 == 0 && b1 == 0 && b2 == 0 && e0 == hIn && e1 == mIn && e2 == kIn then
          some ([], (outId, [hOut, mOut, kOut], outDims) :: sEnv, constEnv, (outId, resolveAlias aEnv inId) :: aEnv, mat, nextSynthId)
        else if b0 == 0 && e0 == hIn && b1 == 0 && e1 == mIn && b2 % 32 == 0 then
          some ([.slice4D (resolveAlias aEnv inId) outId inDims outDims 0 0 b2 1 1],
            (outId, [hOut, mOut, kOut], outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
        else if b1 == 0 && e1 == mIn && b2 == 0 && e2 == kIn then
          some ([.cSlice (resolveAlias aEnv inId) outId inDims outDims (b0 * mIn)],
            (outId, [hOut, mOut, kOut], outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
        else none
      else none) = some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId slVal) cEnvExt := by
  have _hTmp := ite_some_none_eq_some hext; clear hext; rcases _hTmp with ⟨hSlCond, hext⟩
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSlCond
  rcases hSlCond with ⟨⟨⟨⟨⟨⟨⟨⟨hb0e, he0L⟩, hb1e⟩, he1L⟩, hb2e⟩, he2L⟩, hhOEq⟩, hmOEq⟩, hkOEq⟩
  subst hInD3 hOutD3; dsimp only at *
  have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := slVal) hfreshS
  have hInChOf : ∀ ch : Fin (hOut * mOut), (b0 + ch.val / mOut) * mIn + (b1 + ch.val % mOut) < hIn * mIn := by
    intro ch
    have hq : ch.val / mOut < hOut := Nat.div_lt_of_lt_mul (Nat.mul_comm hOut mOut ▸ ch.isLt)
    have hrm : ch.val % mOut < mOut := Nat.mod_lt _ hmOutPos
    have h1 : (b0 + ch.val / mOut) * mIn + (b1 + ch.val % mOut) < (b0 + ch.val / mOut + 1) * mIn := by
      rw [Nat.add_mul (b0 + ch.val / mOut) 1 mIn, Nat.one_mul]; omega
    have h2 : (b0 + ch.val / mOut + 1) * mIn ≤ hIn * mIn := Nat.mul_le_mul_right mIn (by omega)
    omega
  have hPix3 : ∀ (ch : Fin (hOut * mOut)) (r : Fin 1) (col : Fin kOut),
      tensorValToTensorLogical { c := hOut * mOut, h := 1, w := kOut } slVal htyLog ch r col =
        tensorValToTensorLogical { c := hIn * mIn, h := 1, w := kIn } txVal htxLog
          ⟨(b0 + ch.val / mOut) * mIn + (b1 + ch.val % mOut), hInChOf ch⟩
          ⟨0, Nat.zero_lt_one⟩ ⟨b2 + col.val, by dsimp only; have := col.isLt; omega⟩ := fun ch r col =>
    evalSlice_pixel_eq (outCoords := [ch.val / mOut, ch.val % mOut, col.val])
      (inCoords := [b0 + ch.val / mOut, b1 + ch.val % mOut, b2 + col.val]) hEvSl
      (by rw [htyShRaw, Nat.lt_one_iff.mp r.isLt]; exact unflatten_flatIdx4D_3d hOut mOut kOut ch col)
      (by rw [htxSh]; simp [List.range, List.range.loop])
      (by rw [htxSh, flatIndex_3d])
  by_cases hNoOp : (b0 == 0 && b1 == 0 && b2 == 0 && e0 == hIn && e1 == mIn && e2 == kIn) = true
  · simp only [hNoOp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
    rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hNoOp
    rcases hNoOp with ⟨⟨⟨⟨⟨hb00, hb10⟩, hb20⟩, he0In⟩, he1In⟩, he2In⟩
    have hhEq : hOut = hIn := by omega
    have hmEq : mOut = mIn := by omega
    have hkEq : kOut = kIn := by omega
    subst hhEq hmEq hkEq
    refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hinSh htxEnv htxLog htyLog fun ch r col => ?_
    have hRec : ch.val / mOut * mOut + ch.val % mOut = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
    rw [hPix3 ch r col]; congr 1 <;> apply Fin.ext <;> simp [hb00, hb10, hb20, hRec]
  · simp only [hNoOp, Bool.false_eq_true, ↓reduceIte] at hext
    by_cases hWSl : (b0 == 0 && e0 == hIn && b1 == 0 && e1 == mIn && b2 % 32 == 0) = true
    · simp only [hWSl, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
      rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hWSl
      rcases hWSl with ⟨⟨⟨⟨hb00, he0In⟩, hb10⟩, he1In⟩, _⟩
      have hhEq : hOut = hIn := by omega
      have hmEq : mOut = mIn := by omega
      refine finishSingle1In (.slice4D (resolveAlias aEnv inId) outId _ _ 0 0 b2 1 1)
        hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
        ⟨by dsimp only; rw [hhEq, hmEq]; have := Nat.mul_pos hhInPos hmInPos; omega, by dsimp only; omega, by dsimp only; omega,
          rxVal, slVal, hrxLog, htyLog,
          by rw [hPresS _ rxLog _ hRInSh]; exact hrxEnv,
          by simp [Env.set], fun ch r col => ?_⟩
      have hRec : ch.val / mOut * mIn + ch.val % mOut = ch.val := by rw [← hmEq, Nat.mul_comm, Nat.div_add_mod]
      rw [hPix3 ch r col, ← hRPix]; congr 1 <;> apply Fin.ext <;> simp [hb00, hb10, hRec]
    · simp only [hWSl, Bool.false_eq_true, ↓reduceIte] at hext
      have _hTmp := ite_some_none_eq_some hext; clear hext; rcases _hTmp with ⟨hHSl, hext⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hext
      rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hHSl
      rcases hHSl with ⟨⟨⟨hb10, he1In⟩, hb20⟩, he2In⟩
      have hmEq : mOut = mIn := by omega
      refine finishSingle1In (.cSlice (resolveAlias aEnv inId) outId _ _ (b0 * mIn))
        hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
        ⟨rfl, by dsimp only; omega, by dsimp only; rw [hmEq, hhOEq, ← Nat.add_mul]; exact Nat.mul_le_mul_right mIn (by omega),
          rxVal, slVal, hrxLog, htyLog,
          by rw [hPresS _ rxLog _ hRInSh]; exact hrxEnv,
          by simp [Env.set], fun ch r col => ?_⟩
      have hRec : (b0 + ch.val / mOut) * mIn + ch.val % mOut = b0 * mIn + ch.val := by
        rw [Nat.add_mul, Nat.add_assoc, ← hmEq, Nat.mul_comm (ch.val / mOut) mOut, Nat.div_add_mod]
      rw [hPix3 ch r col, ← hRPix]; congr 1 <;> apply Fin.ext <;> simp [hb10, hb20, hRec]

private theorem extractCoreSlice_2d
    {slVal : TensorVal UInt16}
    {cIn cOut c0 c1 sC : Nat}
    {htxLog : logicalToDims? txVal.shape = some inDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims}
    {htyLog : logicalToDims? slVal.shape = some outDims}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hinSh : lookupLogicalShape sEnv inId = some ([1, cIn], inDims))
    (htxEnv : cEnv inId = some txVal)
    (htxSh : txVal.shape = [1, cIn])
    (htyShRaw : slVal.shape = [1, cOut])
    (hInD2 : inDims = { c := cIn, h := 1, w := 1 })
    (hOutD2 : outDims = { c := cOut, h := 1, w := 1 })
    (hRInSh : lookupLogicalShape sEnv (resolveAlias aEnv inId) = some (rxLog, inDims))
    (hrxEnv : cEnv (resolveAlias aEnv inId) = some rxVal)
    (hRPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col =
      tensorValToTensorLogical inDims txVal htxLog ch r col)
    (hEvSl : evalSlice #[0, c0] #[1, c1] #[1, sC] txVal = some slVal)
    (hext : (if sC >= 1 && c0 < c1 && c1 <= cIn && cOut == ceilDiv (c1 - c0) sC then
        if c0 == 0 && c1 == cIn && sC == 1 then
          some ([], (outId, [1, cOut], outDims) :: sEnv, constEnv, (outId, resolveAlias aEnv inId) :: aEnv, mat, nextSynthId)
        else
          let cStep := if cOut == 1 then 1 else sC
          if cStep == 1 then
            some ([.cSlice (resolveAlias aEnv inId) outId inDims outDims c0],
              (outId, [1, cOut], outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
          else
            some ([.slice4D (resolveAlias aEnv inId) outId inDims outDims c0 0 0 cStep 1],
              (outId, [1, cOut], outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
      else none) = some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId slVal) cEnvExt := by
  have _hTmp := ite_some_none_eq_some hext; clear hext; rcases _hTmp with ⟨hSlCond, hext⟩
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hSlCond
  rcases hSlCond with ⟨⟨⟨hsCGe, hc01⟩, hc1Le⟩, hcOEq⟩
  subst hInD2 hOutD2; dsimp only at *
  let cStep := if cOut == 1 then 1 else sC
  have hCB : c0 + (cOut - 1) * cStep < cIn := slice_step_bound_lt hsCGe hc01 hc1Le hcOEq
  have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := slVal) hfreshS
  have hPix2 : ∀ (ch : Fin cOut) (r : Fin 1) (col : Fin 1),
      tensorValToTensorLogical { c := cOut, h := 1, w := 1 } slVal htyLog ch r col =
        tensorValToTensorLogical { c := cIn, h := 1, w := 1 } txVal htxLog
          ⟨c0 + ch.val * cStep, slice_elem_lt ch.isLt hCB⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩ := fun ch r col =>
    evalSlice_pixel_eq (outCoords := [0, ch.val]) (inCoords := [0, c0 + ch.val * cStep]) hEvSl
      (by rw [htyShRaw, Nat.lt_one_iff.mp r.isLt, Nat.lt_one_iff.mp col.isLt]; exact unflatten_flatIdx4D_2d cOut ch)
      (by rw [htxSh]; simp [List.range, List.range.loop, cStep, slice_mul_step_eq (s := sC) ch.isLt])
      (by rw [htxSh, flatIndex_2d])
  by_cases hNoOp : (c0 == 0 && c1 == cIn && sC == 1) = true
  · simp only [hNoOp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
    rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    simp only [Bool.and_eq_true, beq_iff_eq] at hNoOp
    rcases hNoOp with ⟨⟨hc00, hc1In⟩, hsC1⟩
    rw [hc00, hc1In, hsC1, Nat.sub_zero, ceilDiv_one_eq] at hcOEq; subst hcOEq
    refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hinSh htxEnv htxLog htyLog fun ch r col => ?_
    have hcs1 : cStep = 1 := by simp [cStep, hsC1]
    rw [hPix2 ch r col]; congr 1 <;> apply Fin.ext <;> simp [hc00, hcs1]
  · simp only [hNoOp, Bool.false_eq_true, ↓reduceIte] at hext
    by_cases hStep1 : (cStep == 1) = true
    · simp only [show (if (cOut == 1) = true then 1 else sC) = cStep from rfl,
        hStep1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
      rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hcs1 : cStep = 1 := beq_iff_eq.mp hStep1
      refine finishSingle1In (.cSlice (resolveAlias aEnv inId) outId _ _ c0)
        hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
        ⟨rfl, rfl, by dsimp only; rw [hcs1, Nat.mul_one] at hCB; omega,
          rxVal, slVal, hrxLog, htyLog,
          by rw [hPresS _ rxLog _ hRInSh]; exact hrxEnv,
          by simp [Env.set], fun ch r col => ?_⟩
      rw [hPix2 ch r col, ← hRPix]; congr 1 <;> apply Fin.ext <;> simp [hcs1]
    · simp only [show (if (cOut == 1) = true then 1 else sC) = cStep from rfl,
        hStep1, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
      rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      refine finishSingle1In (.slice4D (resolveAlias aEnv inId) outId _ _ c0 0 0 cStep 1)
        hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
        ⟨hCB, by dsimp only; omega, by dsimp only; omega, rxVal, slVal, hrxLog, htyLog,
          by rw [hPresS _ rxLog _ hRInSh]; exact hrxEnv,
          by simp [Env.set], fun ch r col => ?_⟩
      rw [hPix2 ch r col, ← hRPix]; congr 1 <;> apply Fin.ext <;> simp

private theorem extractCoreSlice_step
    {beg en st : Array Nat}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hlu : lookupAll cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.slice beg en st) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .slice beg en st, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  dsimp only [extractCoreDagNode] at hext
  have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨hfreshS, hfreshC, _, _, outDims, houtLog, houtPos, hext⟩
  have _hTmp := match_single_in_some hext; clear hext; rcases _hTmp with ⟨inId, inLog, inDims, rfl, hinSh, hext⟩
  obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRInSh, hrxEnv, hRPix, _⟩ :=
    resolve_in_val hPre hinSh
  have hInEq := lookupAll_singleton hlu htxEnv; subst hInEq
  change (evalSlice beg en st txVal).map (fun r => [r]) = some [tyVal] at hopEval
  simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hopEval
  rcases hopEval with ⟨slVal, hEvSl, rfl⟩
  have htyLog : logicalToDims? slVal.shape = some outDims := htyShRaw ▸ houtLog
  rcases beg with ⟨begL⟩; rcases en with ⟨enL⟩; rcases st with ⟨stL⟩
  rcases outTy with ⟨⟨outShL⟩, outDt⟩
  dsimp only at hext hEvSl htyShRaw houtLog
  rcases logicalToDims_cases (htxSh ▸ htxLog) with
    ⟨cIn, hInEq, hInD2, _⟩ |
    ⟨hIn, mIn, kIn, hInEq, hInD3, hhInPos, hmInPos, _⟩ |
    ⟨cI, hI, wI, hInEq, hInD4, _, _, _⟩
  · subst hInEq
    rcases logicalToDims_cases houtLog with
      ⟨cOut, rfl, hOutD2, _⟩ | ⟨hO, mO, kO, rfl, _, _, _, _⟩ | ⟨cO, hO, wO, rfl, _, _, _, _⟩
    · have hPat : ∃ c0 c1 sC, begL = [0, c0] ∧ enL = [1, c1] ∧ stL = [1, sC] := by
        clear hPre hOutLt hfreshS hfreshC houtPos hinSh htxEnv htxSh htyShRaw hRInSh hrxEnv hRPix
          hEvSl hInD2 hOutD2 htyLog htxLog hrxLog houtLog hlu
        rcases begL with _ | ⟨_ | _, _ | ⟨c0, _ | _⟩⟩ <;> try exact False.elim (option_none_ne_some hext)
        rcases enL with _ | ⟨_ | _ | _, _ | ⟨c1, _ | _⟩⟩ <;> try exact False.elim (option_none_ne_some hext)
        rcases stL with _ | ⟨_ | _ | _, _ | ⟨sC, _ | _⟩⟩ <;> try exact False.elim (option_none_ne_some hext)
        exact ⟨c0, c1, sC, rfl, rfl, rfl⟩
      rcases hPat with ⟨c0, c1, sC, rfl, rfl, rfl⟩
      exact extractCoreSlice_2d (htyLog := htyLog) hPre hOutLt hfreshS hfreshC houtPos hinSh htxEnv htxSh htyShRaw
        hInD2 hOutD2 hRInSh hrxEnv hRPix hEvSl hext
    · rcases hO with _ | _ | _ <;> exact False.elim (option_none_ne_some hext)
    · exact False.elim (option_none_ne_some hext)
  · subst hInEq
    rcases logicalToDims_cases houtLog with
      ⟨cO, rfl, _, _⟩ | ⟨hOut, mOut, kOut, rfl, hOutD3, _, hmOutPos, _⟩ | ⟨cO, hO, wO, rfl, _, _, _, _⟩
    · rcases hIn with _ | _ | _ <;> exact False.elim (option_none_ne_some hext)
    · have hPat : ∃ b0 b1 b2 e0 e1 e2, begL = [b0, b1, b2] ∧ enL = [e0, e1, e2] ∧ stL = [1, 1, 1] := by
        clear hPre hOutLt hfreshS hfreshC houtPos hinSh htxEnv htxSh htyShRaw hRInSh hrxEnv hRPix
          hEvSl hInD3 hOutD3 hhInPos hmInPos hmOutPos htyLog htxLog hrxLog houtLog hlu
        rcases begL with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;>
          try (rcases hIn with _ | _ | _ <;> exact False.elim (option_none_ne_some hext))
        rcases enL with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _ | _⟩⟩⟩ <;>
          try (rcases hIn with _ | _ | _ <;> exact False.elim (option_none_ne_some hext))
        rcases stL with _ | ⟨_ | _ | _, _ | ⟨_ | _ | _, _ | ⟨_ | _ | _, _ | _⟩⟩⟩ <;>
          try (rcases hIn with _ | _ | _ <;> exact False.elim (option_none_ne_some hext))
        exact ⟨b0, b1, b2, e0, e1, e2, rfl, rfl, rfl⟩
      rcases hPat with ⟨b0, b1, b2, e0, e1, e2, rfl, rfl, rfl⟩
      have hext :
        (if b0 < e0 && e0 <= hIn && b1 < e1 && e1 <= mIn && b2 < e2 && e2 <= kIn &&
            hOut == e0 - b0 && mOut == e1 - b1 && kOut == e2 - b2 then
          if b0 == 0 && b1 == 0 && b2 == 0 && e0 == hIn && e1 == mIn && e2 == kIn then
            some ([], (outId, [hOut, mOut, kOut], outDims) :: sEnv, constEnv, (outId, resolveAlias aEnv inId) :: aEnv, mat, nextSynthId)
          else if b0 == 0 && e0 == hIn && b1 == 0 && e1 == mIn && b2 % 32 == 0 then
            some ([DagAneNode.slice4D (resolveAlias aEnv inId) outId inDims outDims 0 0 b2 1 1],
              (outId, [hOut, mOut, kOut], outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
          else if b1 == 0 && e1 == mIn && b2 == 0 && e2 == kIn then
            some ([DagAneNode.cSlice (resolveAlias aEnv inId) outId inDims outDims (b0 * mIn)],
              (outId, [hOut, mOut, kOut], outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
          else none
        else none) =
        some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId') := by
        rcases hIn with _ | _ | _ <;> exact hext
      exact extractCoreSlice_3d (htyLog := htyLog) hPre hOutLt hfreshS hfreshC houtPos hinSh htxEnv htxSh htyShRaw
        hInD3 hOutD3 hhInPos hmInPos hmOutPos hRInSh hrxEnv hRPix hEvSl hext
    · rcases hIn with _ | _ | _ <;> exact False.elim (option_none_ne_some hext)
  · subst hInEq
    rcases logicalToDims_cases houtLog with
      ⟨cO, rfl, _, _⟩ | ⟨hO, mO, kO, rfl, _, _, _, _⟩ | ⟨cO, hO, wO, rfl, hOutD4, _, _, _⟩
    · exact False.elim (option_none_ne_some hext)
    · rcases hO with _ | _ | _ <;> exact False.elim (option_none_ne_some hext)
    · have hPat : ∃ c0 h0 w0 c1 h1 w1 sC sH,
          begL = [0, c0, h0, w0] ∧ enL = [1, c1, h1, w1] ∧ stL = [1, sC, sH, 1] := by
        clear hPre hOutLt hfreshS hfreshC houtPos hinSh htxEnv htxSh htyShRaw hRInSh hrxEnv hRPix
          hEvSl hInD4 hOutD4 htyLog htxLog hrxLog houtLog hlu
        rcases begL with _ | ⟨_ | _, _ | ⟨c0, _ | ⟨h0, _ | ⟨w0, _ | _⟩⟩⟩⟩ <;> try exact False.elim (option_none_ne_some hext)
        rcases enL with _ | ⟨_ | _ | _, _ | ⟨c1, _ | ⟨h1, _ | ⟨w1, _ | _⟩⟩⟩⟩ <;> try exact False.elim (option_none_ne_some hext)
        rcases stL with _ | ⟨_ | _ | _, _ | ⟨sC, _ | ⟨sH, _ | ⟨_ | _ | _, _ | _⟩⟩⟩⟩ <;> try exact False.elim (option_none_ne_some hext)
        exact ⟨c0, h0, w0, c1, h1, w1, sC, sH, rfl, rfl, rfl⟩
      rcases hPat with ⟨c0, h0, w0, c1, h1, w1, sC, sH, rfl, rfl, rfl⟩
      exact extractCoreSlice_4d (htyLog := htyLog) hPre hOutLt hfreshS hfreshC houtPos hinSh htxEnv htxSh htyShRaw
        hInD4 hOutD4 hRInSh hrxEnv hRPix hEvSl hext

private theorem concatValsMatch_logical :
    ∀ {vs : List (TensorVal UInt16)} {es : List (List Nat × TensorDims)}
      {ts' : List ((d : TensorDims) × Tensor UInt16 d)},
      ConcatValsMatch vs es ts' → ∀ p ∈ es, logicalToDims? p.1 = some p.2
  | [], [], [], _, _, hp => by cases hp
  | [], _ :: _, _, hm, _, _ => False.elim hm
  | [], [], _ :: _, hm, _, _ => False.elim hm
  | _ :: _, [], _, hm, _, _ => False.elim hm
  | _ :: _, _ :: _, [], hm, _, _ => False.elim hm
  | _ :: _, ⟨_, _⟩ :: _, ⟨_, _⟩ :: _, ⟨rfl, hvSh, ⟨hvLog, _⟩, hRest⟩, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hp'
    · rw [← hvSh]; exact hvLog
    · exact concatValsMatch_logical hRest p hp'

private theorem evalConcat_pixel_eq {axis : Nat} {v0 : TensorVal UInt16} {vsRest : List (TensorVal UInt16)}
    {catVal srcT : TensorVal UInt16} {outDims : TensorDims}
    {htyLog : logicalToDims? catVal.shape = some outDims}
    {ch : Fin outDims.c} {r : Fin outDims.h} {col : Fin outDims.w}
    (outCoords : List Nat) {inCoords : List Nat} {axVal localAx : Nat}
    (hEvCat : evalConcat axis (v0 :: vsRest) = some catVal)
    (hUnf : unflatten catVal.shape (flatIdx4D outDims ch.val r.val col.val) = outCoords)
    (hv0Len : v0.shape.length = outCoords.length)
    (hAx : outCoords.getD axis 0 = axVal)
    (hCL : concatLookup axis (v0 :: vsRest) axVal = some (srcT, localAx))
    (hFlt : flatIndex srcT.shape inCoords < shapeProd srcT.shape)
    (hInCoords : (List.range outCoords.length).map
      (fun i => if i == axis then localAx else outCoords.getD i 0) = inCoords) :
    tensorValToTensorLogical outDims catVal htyLog ch r col =
      srcT.data ⟨flatIndex srcT.shape inCoords, hFlt⟩ := by
  unfold evalConcat at hEvCat
  have _hTmp := ite_none_eq_some hEvCat; clear hEvCat; rcases _hTmp with ⟨_, hEvCat⟩
  have _hTmp := ite_none_eq_some hEvCat; clear hEvCat; rcases _hTmp with ⟨_, hEvCat⟩
  have _hTmp := dite_some_none_eq_some hEvCat; clear hEvCat; rcases _hTmp with ⟨_, hEvCat⟩
  simp only [Option.some.injEq] at hEvCat
  subst hEvCat
  dsimp only [tensorValToTensorLogical]
  have hMap : (List.range v0.shape.length).map
      (fun i => if i == axis then localAx else outCoords.getD i 0) = inCoords := by
    rw [hv0Len]; exact hInCoords
  simp only [hUnf, hAx, hCL, hMap, hFlt, ↓reduceDIte]

private theorem extractCoreConcat_step
      {axis : Nat}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hlu : lookupAll cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.concat axis) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .concat axis, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  dsimp only [extractCoreDagNode] at hext
  have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨hfreshS, hfreshC, _, _, outDims, houtLog, houtPos, hext⟩
  by_cases hSzLt2 : (Array.mk ins).size < 2
  · simp only [hSzLt2, ↓reduceIte] at hext; cases hext
  · simp only [hSzLt2, ↓reduceIte] at hext
    cases hInDs : lookupLogicalShapeList sEnv ins with
    | none => simp [hInDs] at hext
    | some inPairs =>
      simp only [hInDs] at hext
      let inDims := inPairs.map Prod.snd
      let outLog := outTy.shape.toList
      have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ houtLog
      have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := tyVal) hfreshS
      obtain ⟨_, vals, ts, hLuVals, hCci, hMatch, hLenV, hShV⟩ :=
        lookupLogicalShapeList_base hPre.2.2.2.1 hInDs
      obtain ⟨hCciR, hMemInR⟩ := coreConcatInputs_resolveAlias hPre.2.2.2.2.2.1 hInDs hCci
      have hValsEq : inVals = vals := Option.some.inj (hlu.symm.trans hLuVals)
      subst hValsEq
      change (evalConcat axis inVals).map (fun r => [r]) = some [tyVal] at hopEval
      simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hopEval
      rcases hopEval with ⟨catVal, hEvCat, rfl⟩
      cases hInValsCons : inVals with
      | nil => rw [hInValsCons] at hEvCat; cases hEvCat
      | cons v0 vsRest =>
        rw [hInValsCons] at hEvCat
        have hCciRSet : CoreConcatInputs (Env.set cEnv outId catVal)
            (ins.map (resolveAlias aEnv)) inDims ts :=
          coreConcatInputs_of_agree hCciR fun v hv => by
            have hsome := hMemInR v hv
            cases hlv : lookupLogicalShape sEnv v with
            | none => simp [hlv] at hsome
            | some entry => exact hPresS v entry.1 entry.2 hlv
        have hv0ShOf : ∀ k, (∀ p ∈ inPairs, p.1.length = k) → v0.shape.length = k := fun k hAll => by
          have h0 : 0 < inVals.length := by rw [hInValsCons]; simp
          have h0p : 0 < inPairs.length := hLenV ▸ h0
          have hsh0 := hShV 0 h0 h0p
          simp only [hInValsCons, List.getElem_cons_zero] at hsh0
          rw [hsh0]; exact hAll _ (List.getElem_mem h0p)
        rcases outTy with ⟨⟨outShL⟩, outDt⟩
        dsimp only at hext htyShRaw houtLog
        rcases logicalToDims_cases houtLog with
          ⟨a1, rfl, hOutD2, _⟩ | ⟨a0, a1, a2, rfl, hOutD3, _, _, _⟩ | ⟨a1, a2, a3, rfl, hOutD4, _, _, _⟩
        · have ⟨hCond2, hext⟩ := ite_some_none_eq_some hext
          simp only [Option.some.injEq, Prod.mk.injEq] at hext
          rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hCond2
          rcases hCond2 with ⟨⟨rfl, hAll2⟩, hSum2⟩
          subst hOutD2
          have hv0Len : v0.shape.length = 2 := hv0ShOf 2 hAll2
          refine finishSingle (.cConcat (ins.map (resolveAlias aEnv)) outId inDims _)
            hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog rfl ?_ (fun v hv => hMemInR v hv)
          refine ⟨catVal, htyLog, ts, by simp [Env.set], hCciRSet, fun ch r col => ?_⟩
          have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt)
          have hcolEq : col = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp col.isLt)
          subst hrEq hcolEq
          obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
            concatValsMatch_2d_c hMatch ch.val ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
              (fun p hp => hAll2 p hp) (by rw [show inPairs.map Prod.snd = inDims from rfl, hSum2]; exact ch.isLt)
          rw [evalConcat_pixel_eq [0, ch.val] hEvCat
            (by rw [htyShRaw]; exact unflatten_flatIdx4D_2d a1 ch)
            hv0Len rfl (hInValsCons ▸ hCL) hFlt rfl, hEqPix]
        · have hext3 :
            (if axis == 2 &&
                inPairs.all (fun p => match p.1 with | [hI, mI, _] => hI == a0 && mI == a1 | _ => false) &&
                wConcatPrefixAligned 0 inDims && hwConcatSumAxis 3 inDims == a2 then
              some ([DagAneNode.hwConcat (ins.map (resolveAlias aEnv)) outId inDims outDims 3], (outId, [a0, a1, a2], outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
            else none) = some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId') := by
            rcases a0 with _ | _ | _ <;> exact hext
          clear hext
          have _hTmp := ite_some_none_eq_some hext3; clear hext3; rcases _hTmp with ⟨hCond3, hext⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hext
          rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hCond3
          rcases hCond3 with ⟨⟨⟨rfl, hAll3⟩, _⟩, hSum3⟩
          subst hOutD3
          have hAll3Spec : ∀ p ∈ inPairs, ∃ kI, p.1 = [a0, a1, kI] ∧ p.2 = { c := a0 * a1, h := 1, w := kI } := by
            intro p hp
            have hpm := hAll3 p hp
            have hpl := concatValsMatch_logical hMatch p hp
            rcases hp1 : p.1 with _ | ⟨hI, _ | ⟨mI, _ | ⟨kI, _ | _⟩⟩⟩ <;> try (rw [hp1] at hpm; cases hpm)
            rw [hp1] at hpm; simp only [Bool.and_eq_true, beq_iff_eq] at hpm
            rcases hpm with ⟨rfl, rfl⟩; rw [hp1] at hpl
            exact ⟨kI, rfl, (logicalToDims_3d_inv hpl).1⟩
          have hv0Len : v0.shape.length = 3 := hv0ShOf 3 fun p hp => by
            obtain ⟨kI, hp1, _⟩ := hAll3Spec p hp; rw [hp1]; rfl
          refine finishSingle (.hwConcat (ins.map (resolveAlias aEnv)) outId inDims _ 3)
            hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog rfl ?_ (fun v hv => hMemInR v hv)
          refine ⟨catVal, htyLog, ts, by simp [Env.set], hCciRSet, fun ch r col => ?_⟩
          have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt)
          subst hrEq
          obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
            concatValsMatch_3d_w hMatch a0 a1 a2 ch ⟨0, Nat.zero_lt_one⟩ col col.val
              hAll3Spec (by rw [show inPairs.map Prod.snd = inDims from rfl, hSum3]; exact col.isLt)
          rw [evalConcat_pixel_eq [ch.val / a1, ch.val % a1, col.val] hEvCat
            (by rw [htyShRaw]; exact unflatten_flatIdx4D_3d a0 a1 a2 ch col)
            hv0Len rfl (hInValsCons ▸ hCL) hFlt rfl, hEqPix]
          rfl
        · have htySh4 : catVal.shape = [1, outDims.c, outDims.h, outDims.w] := by rw [htyShRaw, hOutD4]
          have _hTmp := ite_none_eq_some hext; clear hext; rcases _hTmp with ⟨hNot4F, hext4⟩
          have hAll4 : ∀ p ∈ inPairs, p.1.length = 4 := fun p hp =>
            beq_iff_eq.mp (List.all_eq_true.mp (eq_true_of_not_eq_false hNot4F) p hp)
          have hv0Len : v0.shape.length = 4 := hv0ShOf 4 hAll4
          by_cases hAx1 : (axis == 1) = true
          · simp only [hAx1, ↓reduceIte] at hext4
            have hAxEq1 : axis = 1 := beq_iff_eq.mp hAx1; subst hAxEq1
            have _hTmp := ite_some_none_eq_some hext4; clear hext4; rcases _hTmp with ⟨hCatCond, hext4'⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hext4'
            rcases hext4' with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hCatCond
            rcases hCatCond with ⟨hAllHW, hSumC⟩
            refine finishSingle (.cConcat (ins.map (resolveAlias aEnv)) outId inDims outDims)
              hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog rfl ?_ (fun v hv => hMemInR v hv)
            refine ⟨catVal, htyLog, ts, by simp [Env.set], hCciRSet, fun ch r col => ?_⟩
            obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
              concatValsMatch_4d_c hMatch outDims.h outDims.w ch.val r col
                (fun p hp => ⟨hAll4 p hp, hAllHW p.2 (List.mem_map.mpr ⟨p, hp, rfl⟩)⟩)
                (by rw [show inPairs.map Prod.snd = inDims from rfl, hSumC]; exact ch.isLt)
            rw [evalConcat_pixel_eq [0, ch.val, r.val, col.val] hEvCat (by rw [htySh4]; exact unflatten_flatIdx4D outDims ch r col)
              hv0Len rfl (hInValsCons ▸ hCL) hFlt rfl]
            exact hEqPix
          · simp only [hAx1, Bool.false_eq_true, ↓reduceIte] at hext4
            have _hTmp := ite_some_none_eq_some hext4; clear hext4; rcases _hTmp with ⟨hHwAx, hext4'⟩
            simp only [Bool.or_eq_true, beq_iff_eq] at hHwAx
            have _hTmp := ite_some_none_eq_some hext4'; clear hext4'; rcases _hTmp with ⟨hCatCond, hext4''⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at hext4''
            rcases hext4'' with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            simp only [Bool.and_eq_true] at hCatCond
            rcases hCatCond with ⟨hCompat, hSumEq⟩
            simp only [beq_iff_eq] at hSumEq
            have hAllD : ∀ p ∈ inPairs, p.1.length = 4 ∧ p.2.c = outDims.c ∧
                (axis = 2 → p.2.w = outDims.w) ∧ (axis = 3 → p.2.h = outDims.h) := by
              intro p hp
              have hd : p.2 ∈ inDims := List.mem_map.mpr ⟨p, hp, rfl⟩
              rcases hHwAx with h2 | h3
              · simp only [h2, beq_self_eq_true, ↓reduceIte, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at hCompat
                have ⟨hc, hw⟩ := hCompat p.2 hd
                exact ⟨hAll4 p hp, hc, fun _ => hw, fun h => absurd (h2.symm.trans h) (by decide)⟩
              · simp only [h3, show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                  Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hCompat
                have ⟨hc, hh⟩ := hCompat.1 p.2 hd
                exact ⟨hAll4 p hp, hc, fun h => absurd (h3.symm.trans h) (by decide), fun _ => hh⟩
            refine finishSingle (.hwConcat (ins.map (resolveAlias aEnv)) outId inDims outDims axis)
              hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog rfl ?_ (fun v hv => hMemInR v hv)
            refine ⟨catVal, htyLog, ts, by simp [Env.set], hCciRSet, fun ch r col => ?_⟩
            have hCoordLt : (if axis == 2 then r.val else col.val) < hwConcatSumAxis axis (inPairs.map Prod.snd) := by
              rw [show inPairs.map Prod.snd = inDims from rfl, hSumEq]
              rcases hHwAx with rfl | rfl
              · exact r.isLt
              · exact col.isLt
            obtain ⟨srcT, localAx, hFlt, hCL, hEqPix⟩ :=
              concatValsMatch_4d_hw hMatch axis outDims ch r col (if axis == 2 then r.val else col.val) hHwAx hAllD hCoordLt
            rcases hHwAx with rfl | rfl <;>
              (simp only [beq_self_eq_true, show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hFlt hCL hEqPix ⊢
               rw [evalConcat_pixel_eq [0, ch.val, r.val, col.val] hEvCat (by rw [htySh4]; exact unflatten_flatIdx4D outDims ch r col)
                 hv0Len rfl (hInValsCons ▸ hCL) hFlt rfl]
               exact hEqPix)

private theorem extractCoreReshape_step
      {targetShape : Array Nat}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hlu : lookupAll cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.reshape targetShape) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .reshape targetShape, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  dsimp only [extractCoreDagNode] at hext
  have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨hfreshS, hfreshC, _, _, outDims, hOutLog, houtPos, hext⟩
  have _hTmp := match_single_in_some hext; clear hext; rcases _hTmp with ⟨inId, inLog, inDims, rfl, hlsIn, hext⟩
  have _hTmp := ite_some_none_eq_some hext; clear hext; rcases _hTmp with ⟨hCond, hext⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hCond
  have hCntEq : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w := hCond.2
  have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
  have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := tyVal) hfreshS
  obtain ⟨txVal, rxVal, rLogSh, hTxEnv, _, hTxLog, hrxLog, hRInSh, hRxEnv, hRPix, _⟩ :=
    resolve_in_val hPre hlsIn
  have hinPos := logicalToDims_pos hTxLog
  have hInEq := lookupAll_singleton hlu hTxEnv; subst hInEq
  change (evalReshape targetShape txVal).map (fun r => [r]) = some [tyVal] at hopEval
  simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hopEval
  rcases hopEval with ⟨t, hEvalResh, rfl⟩
  have hPix := evalReshape_pixel_eq hinPos hCntEq hTxLog htyLog hEvalResh
  by_cases hNoOp : (outDims == inDims) = true
  · simp only [hNoOp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
    rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hDimEq : outDims = inDims := tensorDims_eq_of_beq hNoOp
    subst hDimEq
    refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hlsIn hTxEnv hTxLog htyLog fun ch r col => ?_
    rw [hPix ch r col]
    have hremLt : r.val * outDims.w + col.val < outDims.h * outDims.w := by
      have h2 : (r.val + 1) * outDims.w ≤ outDims.h * outDims.w := Nat.mul_le_mul_right _ r.isLt
      rw [Nat.add_mul, Nat.one_mul] at h2; exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left col.isLt _) h2
    have hflatEq : (ch.val * outDims.h + r.val) * outDims.w + col.val =
        ch.val * (outDims.h * outDims.w) + (r.val * outDims.w + col.val) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    have ⟨hDiv1, hMod1⟩ := div_mod_add_mul (a := ch.val) hremLt
    have ⟨hDiv2, hMod2⟩ := div_mod_add_mul (a := r.val) col.isLt
    dsimp only [tensorValToTensorLogical]; congr 1; apply Fin.ext
    simp only [flatIdx4D, hflatEq, hDiv1, hMod1, hDiv2, hMod2]
  · simp only [hNoOp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
    rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact finishSingle1In (.reshape (resolveAlias aEnv inId) outId inDims outDims false)
      hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
      ⟨hinPos, hCntEq, rxVal, t, hrxLog, htyLog,
        by rw [hPresS _ rLogSh inDims hRInSh]; exact hRxEnv,
        by simp [Env.set], fun ch r col => by
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hPix ch r col, ← hRPix]⟩

private theorem extractCoreTranspose_3d_swap_multi
    {h0 r0 c0 : Nat}
    {hTxLog : logicalToDims? txVal.shape = some inDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims}
    {htyLog : logicalToDims? tyVal.shape = some outDims}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hH0Pos : 0 < h0) (hR0Pos : 0 < r0) (hC0Pos : 0 < c0)
    (hInDimsEq : inDims = { c := h0 * r0, h := 1, w := c0 })
    (hOutDimsEq : outDims = { c := h0 * c0, h := 1, w := r0 })
    (hx3 : txVal.shape = [h0, r0, c0])
    (hy3 : tyVal.shape = [h0, c0, r0])
    (hRInSh : lookupLogicalShape sEnv (resolveAlias aEnv inId) = some (rxLog, inDims))
    (hRxEnv : cEnv (resolveAlias aEnv inId) = some rxVal)
    (hRPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col =
      tensorValToTensorLogical inDims txVal hTxLog ch r col)
    (hRInLt : resolveAlias aEnv inId < synthBase)
    (hEvalTr : evalTranspose #[0, 2, 1] txVal = some tyVal) :
    ExtractStepPost synthBase nextSynthId (nextSynthId + 2)
      sEnv ((outId, [h0, c0, r0], outDims) :: sEnv) constEnv aEnv mat mat
      [.reshape (resolveAlias aEnv inId) nextSynthId inDims { c := h0, h := r0, w := c0 } false,
       .transpose nextSynthId (nextSynthId + 1) { c := h0, h := r0, w := c0 } { c := h0, h := c0, w := r0 } #[0, 1, 3, 2],
       .reshape (nextSynthId + 1) outId { c := h0, h := c0, w := r0 } outDims false]
      cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  subst hInDimsEq hOutDimsEq; dsimp only at *
  let sh4In : TensorDims := { c := h0, h := r0, w := c0 }
  let sh4Out : TensorDims := { c := h0, h := c0, w := r0 }
  have hPosSh4In : 0 < sh4In.c ∧ 0 < sh4In.h ∧ 0 < sh4In.w := ⟨hH0Pos, hR0Pos, hC0Pos⟩
  have hPosSh4Out : 0 < sh4Out.c ∧ 0 < sh4Out.h ∧ 0 < sh4Out.w := ⟨hH0Pos, hC0Pos, hR0Pos⟩
  let tV1 : Tensor UInt16 sh4In := fun bi ri ci =>
    tensorValToTensorLogical { c := h0 * r0, h := 1, w := c0 } rxVal hrxLog
      ⟨bi.val * r0 + ri.val, by
        dsimp only; have hri : ri.val < r0 := ri.isLt
        have h1 : (bi.val + 1) * r0 ≤ h0 * r0 := Nat.mul_le_mul_right r0 bi.isLt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
      ⟨0, Nat.zero_lt_one⟩ ci
  let tV2 : Tensor UInt16 sh4Out := fun bi ci ri => tV1 bi ri ci
  let tv1 : TensorVal UInt16 := tensorToTensorVal sh4In tV1
  let tv2 : TensorVal UInt16 := tensorToTensorVal sh4Out tV2
  have hTv1Log : logicalToDims? tv1.shape = some sh4In := logicalToDims_of_4D hPosSh4In
  have hTv2Log : logicalToDims? tv2.shape = some sh4Out := logicalToDims_of_4D hPosSh4Out
  have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := tyVal) hfreshS
  have hAgree1 := envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.2.2.2.2.2.2.2
  have hInLt0 : resolveAlias aEnv inId < nextSynthId := Nat.lt_of_lt_of_le hRInLt hPre.1
  have hOutLt0 : outId < nextSynthId := Nat.lt_of_lt_of_le hOutLt hPre.1
  have hRxExt1 : Env.set cEnvExt outId tyVal (resolveAlias aEnv inId) = some rxVal := by
    rw [hAgree1 _ hRInLt, hPresS _ rxLog _ hRInSh]; exact hRxEnv
  refine finishSynthChain (n := 2) [tv1, tv2] hPre hOutLt hfreshS hfreshC hy3 houtPos htyLog fun cn0 hm => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · refine dagNodeOk_in_to_synth hPre.1 hfreshS hRInLt hRInSh (by decide : 0 < 2) (Nat.add_zero _).symm rfl ?_
    refine ⟨logicalToDims_pos hTxLog, by dsimp only [sh4In]; simp [Nat.mul_one],
      rxVal, tv1, hrxLog, hTv1Log,
      by rw [setSynth_lt _ _ _ hInLt0]; exact hRxExt1,
      setSynth_at0 _ _ tv1 [tv2], fun bi ri ci => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hPosSh4In)]
    have ⟨hDiv1, hMod1⟩ := div_mod_add_mul (a := bi.val * r0 + ri.val) ci.isLt
    dsimp only [tV1, tensorValToTensorLogical]; congr 1; apply Fin.ext
    simp only [flatIdx4D, sh4In, Nat.one_mul, hDiv1, hMod1, Nat.div_eq_of_lt ci.isLt, Nat.mod_eq_of_lt ci.isLt]
  · refine dagNodeOk_synth_to_synth hPre.1 (by decide : 0 < 2) (by decide : 1 < 2) rfl (by simp [DagAneNode.inIds]) ?_
    refine ⟨tv1, tv2, hTv1Log, hTv2Log, setSynth_at0 _ _ tv1 [tv2], setSynth_at1 _ _ tv1 tv2 [], fun bi ci ri => ?_⟩
    rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hPosSh4Out),
        tensorValToTensorLogical_tensorToTensorVal (hPos := hPosSh4In)]
    have h1 : transposeReadCoord #[0, 1, 3, 2] bi.val ci.val ri.val 1 = bi.val := rfl
    have h2 : transposeReadCoord #[0, 1, 3, 2] bi.val ci.val ri.val 2 = ri.val := rfl
    have h3 : transposeReadCoord #[0, 1, 3, 2] bi.val ci.val ri.val 3 = ci.val := rfl
    have hBnd : bi.val < h0 ∧ ri.val < r0 ∧ ci.val < c0 := ⟨bi.isLt, ri.isLt, ci.isLt⟩
    simp only [h1, h2, h3, hBnd, and_self, ↓reduceDIte, tV2]
  · refine dagNodeOk_synth_to_out hPre.1 hOutLt (by decide : 1 < 2) rfl rfl ?_
    refine ⟨hPosSh4Out, by dsimp only [sh4Out]; simp [Nat.mul_one],
      tv2, tyVal, hTv2Log, htyLog, setSynth_at1 _ _ tv1 tv2 [],
      by rw [setSynth_lt _ _ _ hOutLt0]; simp [Env.set], fun ch r col => ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [tensorValToTensorLogical_tensorToTensorVal (hPos := hPosSh4Out)]
    have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp r.isLt); subst hrEq
    have hbi : ch.val / c0 < h0 := Nat.div_lt_of_lt_mul (Nat.mul_comm h0 c0 ▸ ch.isLt)
    have hci : ch.val % c0 < c0 := Nat.mod_lt _ hC0Pos
    have hRec : ch.val / c0 * c0 + ch.val % c0 = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
    have hRemLt : ch.val % c0 * r0 + col.val < c0 * r0 := by
      have hcolLt : col.val < r0 := col.isLt
      have h1 : (ch.val % c0 + 1) * r0 ≤ c0 * r0 := Nat.mul_le_mul_right r0 hci
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hFlatEq : (ch.val * 1 + 0) * r0 + col.val = (ch.val / c0) * (c0 * r0) + (ch.val % c0 * r0 + col.val) := by
      conv => lhs; rw [Nat.mul_one, Nat.add_zero, ← hRec, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    have ⟨hDiv1, hMod1⟩ := div_mod_add_mul (a := ch.val / c0) hRemLt
    have ⟨hDiv2, hMod2⟩ := div_mod_add_mul (a := ch.val % c0) col.isLt
    dsimp only [sh4Out, tV2, tV1]
    simp only [hFlatEq, hDiv1, hMod1, hDiv2, hMod2]
    rw [hRPix]
    have hTr := evalTranspose_3d_021_pixel_eq hx3 hy3 hTxLog htyLog hEvalTr ⟨ch.val / c0, hbi⟩ ⟨ch.val % c0, hci⟩ col
    have hChEq : (⟨ch.val / c0 * c0 + ch.val % c0, hRec.symm ▸ ch.isLt⟩ : Fin (h0 * c0)) = ch := Fin.ext hRec
    simpa [hChEq] using hTr

private theorem extractCoreTranspose_step
      {perm : Array Nat}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hlu : lookupAll cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.transpose perm) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .transpose perm, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  dsimp only [extractCoreDagNode] at hext
  have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨hfreshS, hfreshC, _, _, outDims, hOutLog, houtPos, hext⟩
  have _hTmp := match_single_in_some hext; clear hext; rcases _hTmp with ⟨inId, inLog, inDims, rfl, hlsIn, hext⟩
  obtain ⟨txVal, rxVal, rLogSh, hTxEnv, hTxSh, hTxLog, hrxLog, hRInSh, hRxEnv, hRPix, hRInLt⟩ :=
    resolve_in_val hPre hlsIn
  have hInEq := lookupAll_singleton hlu hTxEnv; subst hInEq
  change (evalTranspose perm txVal).map (fun r => [r]) = some [tyVal] at hopEval
  simp only [Option.map_eq_some_iff, List.cons.injEq, and_true] at hopEval
  rcases hopEval with ⟨t, hEvalTr, rfl⟩
  have htyLog : logicalToDims? t.shape = some outDims := htyShRaw ▸ hOutLog
  have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := t) hfreshS
  rcases outTy with ⟨⟨outShL⟩, outDt⟩
  dsimp only at hext htyShRaw hOutLog
  rcases logicalToDims_cases (hTxSh ▸ hTxLog) with
    ⟨cIn, hInEq, hInD2, _⟩ |
    ⟨h0, r0, c0, hInEq, hInD3, hH0Pos, hR0Pos, hC0Pos⟩ |
    ⟨cI, hI, wI, hInEq, hInD4, _, _, _⟩
  · subst hInEq
    rcases logicalToDims_cases hOutLog with
      ⟨cOut, rfl, hOutD2, _⟩ | ⟨hO, rO, cO, rfl, _, _, _, _⟩ | ⟨cO, hO, wO, rfl, _, _, _, _⟩
    · have _hTmp := ite_some_none_eq_some hext; clear hext; rcases _hTmp with ⟨hCond, hext⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at hext
      rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      rcases hCond with ⟨rfl, hLogEq⟩
      injection hLogEq with _ hTail; injection hTail with hCEq _
      subst hCEq
      have hDimEq : outDims = inDims := by rw [hOutD2, hInD2]
      subst hDimEq
      refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hlsIn hTxEnv hTxLog htyLog fun ch r col => ?_
      subst hOutD2
      exact evalTranspose_2d_id_pixel_eq hTxSh htyShRaw hTxLog htyLog hEvalTr ch r col
    · rcases hO with _ | _ | _ <;> exact False.elim (option_none_ne_some hext)
    · exact False.elim (option_none_ne_some hext)
  · subst hInEq
    rcases logicalToDims_cases hOutLog with
      ⟨cO, rfl, _, _⟩ | ⟨hO, rO, cO, rfl, hOutD3, _, _, _⟩ | ⟨cO, hO, wO, rfl, _, _, _, _⟩
    · rcases h0 with _ | _ | _ <;> exact False.elim (option_none_ne_some hext)
    · have hext3 :
        (if perm == #[0, 1, 2] && [h0, r0, c0] == [hO, rO, cO] then
          some ([], (outId, [hO, rO, cO], outDims) :: sEnv, constEnv, (outId, resolveAlias aEnv inId) :: aEnv, mat, nextSynthId)
        else if perm == #[0, 2, 1] && hO == h0 && rO == c0 && cO == r0 then
          if h0 == 1 then
            if (planTransposeViewCopy { n := 1, c := r0, h := 1, w := c0 } #[0, 3, 2, 1]).isSome &&
               !isOversizedTranspose inDims #[0, 3, 2, 1] then
              some ([DagAneNode.transpose (resolveAlias aEnv inId) outId inDims outDims #[0, 3, 2, 1]],
                (outId, [hO, rO, cO], outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId)
            else none
          else
            let sh4In : TensorDims := { c := h0, h := r0, w := c0 }
            let sh4Out : TensorDims := { c := h0, h := c0, w := r0 }
            if (planTransposeViewCopy { n := 1, c := h0, h := r0, w := c0 } #[0, 1, 3, 2]).isSome &&
               !isOversizedTranspose sh4In #[0, 1, 3, 2] then
              let v1 := nextSynthId
              let v2 := nextSynthId + 1
              some ([DagAneNode.reshape (resolveAlias aEnv inId) v1 inDims sh4In false,
                     DagAneNode.transpose v1 v2 sh4In sh4Out #[0, 1, 3, 2],
                     DagAneNode.reshape v2 outId sh4Out outDims false],
                    (outId, [hO, rO, cO], outDims) :: sEnv, constEnv, aEnv, mat, nextSynthId + 2)
            else none
        else none) = some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId') := by
        rcases h0 with _ | _ | _ <;> exact hext
      clear hext
      by_cases hId3 : (perm == #[0, 1, 2] && [h0, r0, c0] == [hO, rO, cO]) = true
      · simp only [hId3, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext3
        rcases hext3 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hId3
        rcases hId3 with ⟨rfl, hLogEq⟩
        injection hLogEq with hH hT1; injection hT1 with hR hT2; injection hT2 with hC _
        subst hH hR hC
        have hDimEq : outDims = inDims := by rw [hOutD3, hInD3]
        subst hDimEq
        refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hlsIn hTxEnv hTxLog htyLog fun ch r col => ?_
        subst hOutD3
        exact evalTranspose_3d_id_pixel_eq hTxSh htyShRaw hTxLog htyLog hEvalTr ch r col
      · simp only [hId3, Bool.false_eq_true, ↓reduceIte] at hext3
        have _hTmp := ite_some_none_eq_some hext3; clear hext3; rcases _hTmp with ⟨hSwap, hextSwap⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hSwap
        rcases hSwap with ⟨⟨⟨rfl, hHEq⟩, hREq⟩, hCEq⟩
        subst hO rO cO
        by_cases hH1 : (h0 == 1) = true
        · simp only [hH1, ↓reduceIte] at hextSwap
          have hH01 : h0 = 1 := beq_iff_eq.mp hH1; subst hH01
          have _hTmp := ite_some_none_eq_some hextSwap; clear hextSwap; rcases _hTmp with ⟨_, hext'⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hext'
          rcases hext' with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          have hInD1 : inDims = { c := r0, h := 1, w := c0 } := by simpa [Nat.one_mul] using hInD3
          have hOutD1 : outDims = { c := c0, h := 1, w := r0 } := by simpa [Nat.one_mul] using hOutD3
          refine finishSingle1In (.transpose (resolveAlias aEnv inId) outId inDims outDims #[0, 3, 2, 1])
            hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
            ⟨rxVal, t, hrxLog, htyLog,
              by rw [hPresS _ rLogSh inDims hRInSh]; exact hRxEnv,
              by simp [Env.set], fun ch r col => ?_⟩
          subst hInD1 hOutD1
          have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
          have h1 : transposeReadCoord #[0, 3, 2, 1] ch.val r.val col.val 1 = col.val := rfl
          have h2 : transposeReadCoord #[0, 3, 2, 1] ch.val r.val col.val 2 = r.val := rfl
          have h3 : transposeReadCoord #[0, 3, 2, 1] ch.val r.val col.val 3 = ch.val := rfl
          have hBnd : col.val < r0 ∧ r.val < 1 ∧ ch.val < c0 := ⟨col.isLt, r.isLt, ch.isLt⟩
          simp only [h1, h2, h3, hBnd, and_self, ↓reduceDIte]
          have hTr := evalTranspose_3d_021_pixel_eq hTxSh htyShRaw
            (by simpa [Nat.one_mul] using hTxLog)
            (by simpa [Nat.one_mul] using htyLog)
            hEvalTr ⟨0, Nat.zero_lt_one⟩ ch col
          simp only [Nat.zero_mul, Nat.zero_add] at hTr
          have hrEq : r = ⟨0, Nat.zero_lt_one⟩ := Fin.ext hr0
          rw [hRPix]; subst hrEq; exact hTr
        · simp only [hH1, Bool.false_eq_true, ↓reduceIte] at hextSwap
          have _hTmp := ite_some_none_eq_some hextSwap; clear hextSwap; rcases _hTmp with ⟨_, hext'⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hext'
          rcases hext' with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          exact extractCoreTranspose_3d_swap_multi (htyLog := htyLog) hPre hOutLt hfreshS hfreshC houtPos
            hH0Pos hR0Pos hC0Pos hInD3 hOutD3 hTxSh htyShRaw hRInSh hRxEnv hRPix hRInLt hEvalTr
    · rcases h0 with _ | _ | _ <;> exact False.elim (option_none_ne_some hext)
  · subst hInEq
    rcases logicalToDims_cases hOutLog with
      ⟨cO, rfl, _, _⟩ | ⟨hO, rO, cO, rfl, _, _, _, _⟩ | ⟨cO, hO, wO, rfl, hOutD4, _, _, _⟩
    · exact False.elim (option_none_ne_some hext)
    · rcases hO with _ | _ | _ <;> exact False.elim (option_none_ne_some hext)
    · have _hTmp := ite_some_none_eq_some hext; clear hext; rcases _hTmp with ⟨hCond, hext⟩
      simp only [Bool.and_eq_true, beq_iff_eq] at hCond
      rcases hCond with ⟨⟨⟨⟨⟨hSz, h0⟩, hV⟩, hOc⟩, hOh⟩, hOw⟩
      have hTxSh4D : txVal.shape = [1, inDims.c, inDims.h, inDims.w] := by rw [hTxSh, hInD4]
      have htySh4D : t.shape = [1, outDims.c, outDims.h, outDims.w] := by rw [htyShRaw, hOutD4]
      have hPix := evalTranspose_pixel_eq hTxSh4D htySh4D hTxLog htyLog hSz h0 hV hOc hOh hOw hEvalTr
      by_cases hNoOp : (perm == #[0, 1, 2, 3]) = true
      · simp only [hNoOp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        have hPermEq : perm = #[0, 1, 2, 3] := beq_iff_eq.mp hNoOp; subst hPermEq
        have hDimEq : outDims = inDims := by
          cases outDims; cases inDims; simp [dimAt] at hOc hOh hOw; simp [hOc, hOh, hOw]
        subst hDimEq
        refine finishAlias hPre hOutLt hfreshS hfreshC htyShRaw houtPos hlsIn hTxEnv hTxLog htyLog fun ch r col => ?_
        rw [hPix ch r col]
        have hBnd : ch.val < outDims.c ∧ r.val < outDims.h ∧ col.val < outDims.w := ⟨ch.isLt, r.isLt, col.isLt⟩
        have h1 : transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 1 = ch.val := rfl
        have h2 : transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 2 = r.val := rfl
        have h3 : transposeReadCoord #[0, 1, 2, 3] ch.val r.val col.val 3 = col.val := rfl
        simp only [h1, h2, h3, hBnd, and_self, ↓reduceDIte]
      · simp only [hNoOp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hext
        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact finishSingle1In (.transpose (resolveAlias aEnv inId) outId inDims outDims perm)
          hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog hRInSh rfl rfl
          ⟨rxVal, t, hrxLog, htyLog,
            by rw [hPresS _ rLogSh inDims hRInSh]; exact hRxEnv,
            by simp [Env.set], fun ch r col => by
              rw [hPix ch r col]; dsimp only; split <;> simp [hRPix]⟩

private theorem extractCoreMatmul_step
    {trA trB : Bool} {scaleBits : UInt16}
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hOutLt : outId < synthBase)
    (hlu : lookupAll cEnv ins = some inVals)
    (hopEval : coreFp16Sem.evalOp (.matmul trA trB scaleBits) inVals [outTy] = some [tyVal])
    (htyShRaw : tyVal.shape = outTy.shape.toList)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .matmul trA trB scaleBits, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv (Env.set cEnv outId tyVal) cEnvExt := by
  dsimp only [extractCoreDagNode] at hext
  have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨hfreshS, hfreshC, _, hFp16, outDims, hOutLog, houtPos, hext⟩
  rcases ins with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩
  · cases hext
  · cases hext
  · cases hlsA : lookupLogicalShape sEnv aId with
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
          let outLog := outTy.shape.toList
          have htyLog : logicalToDims? tyVal.shape = some outDims := htyShRaw ▸ hOutLog
          have hPresS := envSet_pres_shape (cEnv := cEnv) (tyVal := tyVal) hfreshS
          have hAgree1 := envSet_extAgree (outId := outId) (tyVal := tyVal) hPre.2.2.2.2.2.2.2
          have hPresSyn1 := envSet_presSynth (nextSynthId := nextSynthId) (cEnvExt := cEnvExt) (tyVal := tyVal) hOutLt
          obtain ⟨taVal, raVal, raLogSh, hAEnv, hASh, hALog, hRALog, hRASh, hRAEnv, hRAPix, hALt⟩ :=
            resolve_in_val hPre hlsA
          obtain ⟨tbVal, rbVal, rbLogSh, hBEnv, hBSh, hBLog, hRBLog, hRBSh, hRBEnv, hRBPix, hBLt⟩ :=
            resolve_in_val hPre hlsB
          have hInEq := lookupAll_pair hlu hAEnv hBEnv; subst hInEq
          change evalCoreMatmulVal trA trB scaleBits taVal tbVal outTy = some [tyVal] at hopEval
          let envBase := Env.set cEnvExt outId tyVal
          have hAEnvBase : envBase (resolveAlias aEnv aId) = some raVal := by
            dsimp only [envBase]; rw [hAgree1 _ hALt, hPresS _ raLogSh aDims hRASh]; exact hRAEnv
          have hBEnvBase : envBase (resolveAlias aEnv bId) = some rbVal := by
            dsimp only [envBase]; rw [hAgree1 _ hBLt, hPresS _ rbLogSh bDims hRBSh]; exact hRBEnv
          have hOutEnvBase : envBase outId = some tyVal := by simp [envBase, Env.set]
          have hModeOrig : parseCoreMatmulModeLogical? trA trB scaleBits taVal.shape tbVal.shape outTy.shape.toList aDims bDims outDims =
              some (is4D, heads, m, k, n) := by rw [hASh, hBSh]; exact hMode
          obtain ⟨cEnvExt', hNextLe, hPresBase, hMmSat⟩ :=
            buildCoreMatmulDagNodes_sound (logicalToDims_pos hALog) (logicalToDims_pos hBLog)
              hRALog hRBLog hALog hBLog hRAPix hRBPix
              htyLog ⟨hFp16, hOutLog, htyShRaw⟩ hModeOrig hopEval
              hPre.1 hALt hBLt hOutLt hAEnvBase hBEnvBase hOutEnvBase
          have hPresShape := lookupLogicalShape_cons_pres (outLog := outLog) (outDims := outDims) hfreshS
          refine finishShapeExtSameMat (cEnvExt' := cEnvExt') hPre hOutLt hfreshS hfreshC htyShRaw houtPos htyLog
            (hNextEq ▸ hNextLe)
            (fun v hv => by rw [hPresBase v (Nat.lt_of_lt_of_le hv hPre.1)]; exact hAgree1 v hv)
            (fun v hlo hhi => by rw [hPresBase v hhi]; exact hPresSyn1 v hlo hhi)
            fun cn hcn => ?_
          have ⟨hSubSat, hOutLt', hOutBase, hInsProps⟩ := hMmSat cn (hNodesEq ▸ hcn)
          have hCoreSat : CoreNodeSatisfied cEnvExt' cn := by
            cases cn with
            | reshape _ _ _ _ _ | matmulTr _ _ _ _ _ | neMatmul _ _ _ _ _ _ _ _ _ _ | matmulJoin _ _ _ _ _ _ => exact hSubSat
            | _ => exact False.elim hSubSat
          refine ⟨hCoreSat, hNextEq ▸ hOutLt', fun hlt => by
              rw [hOutBase hlt]; simp [lookupLogicalShape],
            fun v hv => let ⟨hvLt, hvBase⟩ := hInsProps v hv
              ⟨hNextEq ▸ hvLt, fun hlt => by
                rcases hvBase hlt with hEqA | hEqB
                · rw [hEqA, hPresShape _ raLogSh aDims hRASh]; rfl
                · rw [hEqB, hPresShape _ rbLogSh bDims hRBSh]; rfl⟩⟩
  · cases hext

private theorem extractCoreDagNode_step
    {nd : IRNode CoreOp}
    {cEnv cEnv' cEnvExt : Env UInt16}
    (hNdLt : maxGraphNodeValueId nd < synthBase)
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat cEnv cEnvExt)
    (hNotQConst : ∀ q, nd.op ≠ .const (.quant q))
    (hNotDeq : ∀ fmt, nd.op ≠ .dequantize fmt)
    (hNotQConv : ∀ kh kw sh sw pads groups hasBias act,
      nd.op = .conv kh kw sh sw pads groups hasBias act →
      ∀ xId wId r, nd.inputs.toList = xId :: wId :: r →
        (lookupCoreConst constEnv wId).isSome = true)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId nd =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId'))
    (hev : evalNode coreFp16Sem cEnv nd = some cEnv') :
    ExtractStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat mat' cNodes1 cEnv cEnv' cEnvExt := by
  rcases nd with ⟨name, op, ⟨ins⟩, ⟨outs⟩⟩
  rcases outs with _ | ⟨⟨outId, outTy⟩, _ | _⟩
  · cases hext
  · have hOutLt : outId < synthBase :=
      Nat.lt_of_le_of_lt (maxGraphNodeValueId_ge_out (List.mem_cons_self ..)) hNdLt
    obtain ⟨inVals, tyVal, hlu, hopEval, htyShRaw, rfl⟩ := evalNode_coreFp16_single_out hev
    cases op with
    | const payload =>
      exact extractCoreConst_step (fun q hq => hNotQConst q (congrArg CoreOp.const hq))
        hPre hOutLt hlu hopEval htyShRaw hext
    | elemUnary uop => exact extractCoreElemUnary_step hPre hOutLt hlu hopEval htyShRaw hext
    | elemBinary bop => exact extractCoreElemBinary_step hPre hOutLt hlu hopEval htyShRaw hext
    | lut act => exact extractCoreLut_step hPre hOutLt hlu hopEval htyShRaw hext
    | conv kh kw sh sw pads groups hasBias act =>
      exact extractCoreConv_step hPre hOutLt (hNotQConv kh kw sh sw pads groups hasBias act rfl)
        hlu hopEval htyShRaw hext
    | pool kind kh kw sh sw pad excl => exact extractCorePool_step hPre hOutLt hlu hopEval htyShRaw hext
    | reduce op axes keepDims eps => exact extractCoreReduce_step hPre hOutLt hlu hopEval htyShRaw hext
    | slice beg en st => exact extractCoreSlice_step hPre hOutLt hlu hopEval htyShRaw hext
    | concat axis => exact extractCoreConcat_step hPre hOutLt hlu hopEval htyShRaw hext
    | reshape targetShape => exact extractCoreReshape_step hPre hOutLt hlu hopEval htyShRaw hext
    | transpose perm => exact extractCoreTranspose_step hPre hOutLt hlu hopEval htyShRaw hext
    | matmul trA trB scaleBits => exact extractCoreMatmul_step hPre hOutLt hlu hopEval htyShRaw hext
    | dequantize fmt => exact absurd rfl (hNotDeq fmt)
  · cases hext

-- ============================================================================
-- 4. Quantized Extraction & Quantized Step Soundness
-- ============================================================================

private theorem lookupLogicalShapeList_mem {sEnv : CoreShapeEnv} :
    ∀ {vs : List ValueId} {pairs : List (List Nat × TensorDims)},
      lookupLogicalShapeList sEnv vs = some pairs →
      ∀ v ∈ vs, (lookupLogicalShape sEnv v).isSome = true
  | [], _, _, _, hv => by cases hv
  | u :: rest, _, h, v, hv => by
    unfold lookupLogicalShapeList at h
    cases hu : lookupLogicalShape sEnv u with
    | none => simp [hu] at h
    | some _ =>
      cases hr : lookupLogicalShapeList sEnv rest with
      | none => simp [hu, hr] at h
      | some _ =>
        rcases List.mem_cons.mp hv with rfl | hv'
        · simp [hu]
        · exact lookupLogicalShapeList_mem hr v hv'

private theorem extractCoreDagNode_inputs_fp16
    {nextSynthId nextSynthId' : ValueId}
     {op : CoreOp}
    (hNotQConst : ∀ q, op ≠ .const (.quant q))
    (hNotDeq : ∀ fmt, op ≠ .dequantize fmt)
    (hNotQConv : ∀ kh kw sh sw pads groups hasBias act,
      op = .conv kh kw sh sw pads groups hasBias act →
      ∀ xId wId r, ins = xId :: wId :: r →
        (lookupCoreConst constEnv wId).isSome = true)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, op, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId')) :
    lookupCoreQuant mat.qEnv outId = none ∧
    ∀ v ∈ ins, (lookupLogicalShape sEnv v).isSome = true ∨ (lookupCoreConst constEnv v).isSome = true := by
  cases op with
  | const payload =>
    have ⟨_, _, hfQ, hNil, _, _⟩ := extractCoreConst_nonQuant (fun q hq => hNotQConst q (congrArg CoreOp.const hq)) hext
    subst hNil; exact ⟨hfQ, fun _ hv => by cases hv⟩
  | dequantize fmt => exact absurd rfl (hNotDeq fmt)
  | elemUnary _ | slice _ _ _ | reshape _ | transpose _ =>
    dsimp only [extractCoreDagNode] at hext
    have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨_, _, hfQ, _, _, _, _, hext⟩
    obtain ⟨_, _, _, rfl, hl, _⟩ := match_single_in_some hext
    exact ⟨hfQ, forall_mem_singleton (Or.inl (by simp [hl]))⟩
  | lut _ =>
    dsimp only [extractCoreDagNode] at hext
    have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨_, _, hfQ, _, _, _, _, hext⟩
    rcases ins with _ | ⟨inId, _ | _⟩
    · cases hext
    · cases hl : lookupLogicalShape sEnv inId with
      | none => simp [hl] at hext
      | some _ => exact ⟨hfQ, forall_mem_singleton (Or.inl (by simp [hl]))⟩
    · cases hext
  | pool _ _ _ _ _ _ _ =>
    dsimp only [extractCoreDagNode] at hext
    have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨_, _, hfQ, _, _, _, _, hext⟩
    have _hTmp := ite_none_eq_some hext; clear hext; rcases _hTmp with ⟨_, hext⟩
    obtain ⟨_, _, _, rfl, hl, _⟩ := match_single_in_some hext
    exact ⟨hfQ, forall_mem_singleton (Or.inl (by simp [hl]))⟩
  | reduce _ _ keepDims _ =>
    dsimp only [extractCoreDagNode] at hext
    have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨_, _, hfQ, _, _, _, _, hext⟩
    cases keepDims with
    | false => cases hext
    | true =>
      obtain ⟨_, _, _, rfl, hl, _⟩ := match_single_in_some hext
      exact ⟨hfQ, forall_mem_singleton (Or.inl (by simp [hl]))⟩
  | concat _ =>
    dsimp only [extractCoreDagNode] at hext
    have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨_, _, hfQ, _, _, _, _, hext⟩
    by_cases hLt : (Array.mk ins).size < 2
    · simp only [hLt, ↓reduceIte] at hext; cases hext
    · simp only [hLt, ↓reduceIte] at hext
      cases hll : lookupLogicalShapeList sEnv ins with
      | none => simp [hll] at hext
      | some _ => exact ⟨hfQ, fun v hv => Or.inl (lookupLogicalShapeList_mem hll v hv)⟩
  | matmul _ _ _ =>
    dsimp only [extractCoreDagNode] at hext
    have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨_, _, hfQ, _, _, _, _, hext⟩
    rcases ins with _ | ⟨aId, _ | ⟨bId, _ | _⟩⟩
    · cases hext
    · cases hext
    · cases ha : lookupLogicalShape sEnv aId with
      | none => simp [ha] at hext
      | some _ =>
        cases hb : lookupLogicalShape sEnv bId with
        | none => simp [ha, hb] at hext
        | some _ => exact ⟨hfQ, forall_mem_pair (Or.inl (by simp [ha])) (Or.inl (by simp [hb]))⟩
    · cases hext
  | elemBinary _ =>
    dsimp only [extractCoreDagNode] at hext
    have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨_, _, hfQ, _, _, _, _, hext⟩
    rcases ins with _ | ⟨xId, _ | ⟨zId, _ | _⟩⟩
    · cases hext
    · cases hext
    · cases hx : lookupLogicalShape sEnv xId with
      | some _ =>
        cases hz : lookupLogicalShape sEnv zId with
        | some _ => exact ⟨hfQ, forall_mem_pair (Or.inl (by simp [hx])) (Or.inl (by simp [hz]))⟩
        | none =>
          simp only [hx, hz] at hext
          cases hcz : lookupCoreConst constEnv zId with
          | none => simp [hcz] at hext
          | some _ => exact ⟨hfQ, forall_mem_pair (Or.inl (by simp [hx])) (Or.inr (by simp [hcz]))⟩
      | none =>
        cases hz : lookupLogicalShape sEnv zId with
        | none => simp [hx, hz] at hext
        | some _ =>
          simp only [hx, hz] at hext
          cases hcx : lookupCoreConst constEnv xId with
          | none => simp [hcx] at hext
          | some _ => exact ⟨hfQ, forall_mem_pair (Or.inr (by simp [hcx])) (Or.inl (by simp [hz]))⟩
    · cases hext
  | conv kh kw sh sw pads groups hasBias act =>
    dsimp only [extractCoreDagNode] at hext
    have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨_, _, hfQ, _, outDims, _, _, hext⟩
    rcases ins with _ | ⟨xId, _ | ⟨wId, r2⟩⟩
    · cases hext
    · cases hext
    · have hw := hNotQConv kh kw sh sw pads groups hasBias act rfl xId wId r2 rfl
      rcases r2 with _ | ⟨bId, _ | _⟩
      · cases hasBias with
        | true => cases hext
        | false =>
          simp only [Bool.not_false, ↓reduceIte] at hext
          cases hx : lookupLogicalShape sEnv xId with
          | none => simp [hx] at hext
          | some _ => exact ⟨hfQ, forall_mem_pair (Or.inl (by simp [hx])) (Or.inr hw)⟩
      · cases hasBias with
        | false => cases hext
        | true =>
          simp only [↓reduceIte] at hext
          cases hx : lookupLogicalShape sEnv xId with
          | none => simp [hx] at hext
          | some inP =>
            rcases inP with ⟨inLog, inDims⟩
            cases hwLu : lookupCoreConst constEnv wId with
            | none => rw [hwLu] at hw; cases hw
            | some _ =>
              simp only [hx, hwLu] at hext
              cases ha : extractConvAct? act with
              | none => simp [ha] at hext
              | some _ =>
                simp only [ha] at hext
                have _hTmp := ite_none_eq_some hext; clear hext; rcases _hTmp with ⟨_, hext⟩
                cases hg : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with
                | none => simp [hg] at hext
                | some _ =>
                  simp only [hg] at hext
                  have _hTmp := ite_none_eq_some hext; clear hext; rcases _hTmp with ⟨_, hext⟩
                  cases hbLu : lookupCoreConst constEnv bId with
                  | none => simp [hbLu] at hext
                  | some _ =>
                    exact ⟨hfQ, forall_mem_triple (Or.inl (by simp [hx])) (Or.inr hw) (Or.inr (by simp [hbLu]))⟩
      · cases hext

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
  have hAllImp : ∀ (a b : Array UInt16) (pred : UInt16 → Bool),
      (a.size = 1 ∨ a.size = biasWords.size) →
      (b.size = 1 ∨ b.size = biasWords.size) →
      (∀ i < biasWords.size,
        (if a.size == 1 then a.getD 0 0x3c00 else a.getD i 0x3c00) =
        (if b.size == 1 then b.getD 0 0x3c00 else b.getD i 0x3c00)) →
      (∀ i (hi : i < a.size), pred a[i] = true) →
      ∀ i (hi : i < b.size), pred b[i] = true := by
    intro a b pred hSa hSb hAB h i hi
    have hiLt : i < biasWords.size := by rcases hSb with h1 | hE <;> omega
    have hElemB : b[i] = (if b.size == 1 then b.getD 0 0x3c00 else b.getD i 0x3c00) := by
      by_cases h1 : b.size = 1
      · have hi0 : i = 0 := by omega
        subst hi0; simp [Array.getD, h1]
      · simp [beq_false_of_ne h1, Array.getD, hi]
    rw [hElemB, ← hAB i hiLt]
    by_cases h1 : a.size = 1
    · simp [h1, Array.getD]; exact h 0 (by omega)
    · have hiA : i < a.size := by rcases hSa with hEq1 | hE <;> omega
      simp [beq_false_of_ne h1, Array.getD, hiA]; exact h i hiA
  have hAllEq : ∀ (pred : UInt16 → Bool), s1.all pred = s2.all pred := fun pred =>
    Bool.eq_iff_iff.mpr (by
      simp only [Array.all_eq_true]
      exact ⟨hAllImp s1 s2 pred hSz1 hSz2 hEq, hAllImp s2 s1 pred hSz2 hSz1 (fun i hi => (hEq i hi).symm)⟩)
  have hMapEq : ∀ {α : Type} (f : Fin biasWords.size → UInt16 → α),
      (Array.ofFn (n := biasWords.size) fun o =>
        f o (if s1.size == 1 then s1.getD 0 0x3c00 else s1.getD o.val 0x3c00)) =
      (Array.ofFn (n := biasWords.size) fun o =>
        f o (if s2.size == 1 then s2.getD 0 0x3c00 else s2.getD o.val 0x3c00)) := by
    intro α f; apply Array.ext; · simp
    intro i hi1 _; simp only [Array.size_ofFn] at hi1; simp only [Array.getElem_ofFn, hEq i hi1]
  have hBelowEq : ∀ sh : Nat,
      Vane.Quant.biasShiftAllBelow32768 s1 scalePexp sh biasWords =
      Vane.Quant.biasShiftAllBelow32768 s2 scalePexp sh biasWords := fun sh => by
    unfold Vane.Quant.biasShiftAllBelow32768
    exact congrArg (Array.all · id) (hMapEq fun o s => Vane.Quant.biasRatioBelow32768 biasWords[o] s scalePexp sh)
  have hAuxEq : ∀ n cur : Nat, maxQuantBiasShift - cur ≤ n →
      Vane.Quant.computeBiasShiftExactAux s1 scalePexp biasWords cur =
      Vane.Quant.computeBiasShiftExactAux s2 scalePexp biasWords cur := by
    intro n
    induction n with
    | zero =>
      intro cur hle
      have hge : cur ≥ maxQuantBiasShift := by omega
      unfold Vane.Quant.computeBiasShiftExactAux; simp [hge]
    | succ k ih =>
      intro cur hle
      by_cases hge : cur ≥ maxQuantBiasShift
      · unfold Vane.Quant.computeBiasShiftExactAux; simp [hge]
      · conv => lhs; unfold Vane.Quant.computeBiasShiftExactAux
        conv => rhs; unfold Vane.Quant.computeBiasShiftExactAux
        rw [← hBelowEq cur]
        by_cases hAll : Vane.Quant.biasShiftAllBelow32768 s1 scalePexp cur biasWords = true
        · simp [hge, hAll]
        · simp only [hge, hAll, ↓reduceIte]; exact ih (cur + 1) (by omega)
  have hNotEmpty : ∀ (a : Array UInt16), 0 < a.size → a.isEmpty = false := fun a hp => by
    cases hb : a.isEmpty with
    | false => rfl
    | true => rw [Array.isEmpty_iff] at hb; subst hb; simp at hp
  have hCompEq :
      Vane.Quant.computeBiasShiftExact s1 scalePexp biasWords =
      Vane.Quant.computeBiasShiftExact s2 scalePexp biasWords := by
    unfold Vane.Quant.computeBiasShiftExact
    simp only [hNotEmpty biasWords hPos,
      hNotEmpty s1 (by rcases hSz1 with h1 | hE <;> omega),
      hNotEmpty s2 (by rcases hSz2 with h1 | hE <;> omega),
      Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    exact hAuxEq maxQuantBiasShift 0 (by omega)
  unfold Vane.Quant.foldQuantBiasesExact
  simp only [hSzOk1, hSzOk2, Bool.false_eq_true, ↓reduceIte, hAllEq, hCompEq]
  split; · rfl
  split; · rfl
  cases forcedShift? with
  | some fs =>
    by_cases hgt : fs > maxQuantBiasShift
    · simp [hgt]
    · simp only [hgt, ↓reduceIte, hMapEq fun o s => Vane.Quant.divExactToF16Rne biasWords[o] s scalePexp fs]
  | none =>
    dsimp only; rw [hMapEq fun o s => Vane.Quant.divExactToF16Rne biasWords[o] s scalePexp _]

private theorem evalCoreConvQuantOutTensor_eq_evalNeConvQuantTensor
    {kh kw pt pl : Nat} {act : ConvActDesc} {inD outD : TensorDims}
    {tx : Tensor UInt16 inD} {w : TensorVal CoreQuantScalar}
    {qWeights : QuantConvWeights} {bWords? : Option (Array UInt16)}
    (hPos : 0 < outD.c ∧ 0 < inD.c ∧ 0 < kh ∧ 0 < kw)
    (hQW : qWeights.Valid outD.c inD.c (kh * kw))
    (hWSh : w.shape = [outD.c, inD.c, kh, kw])
    (hWData : ∀ (i : Fin (shapeProd w.shape)), w.data i = deqWeightAt inD.c kh kw qWeights i.val)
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
      rw [hb] at hBiasOk; unfold neConvQuantBiasOk at hBiasOk
      simp only [Bool.and_eq_true] at hBiasOk; exact hBiasOk.1.2)]
  simp only [hNWPos, ↓reduceDIte]
  dsimp only [deqWeightAt] at hWData
  cases qWeights with
  | pal wWidth pal codes =>
    unfold evalNeConvQuantTensor; dsimp only
    rcases hQW with ⟨hWW, hPalSz, hPalFin, hCodesSz, hCodesLt⟩
    have h0 : w.data ⟨0, hNWPos⟩ = .deqPal wWidth (codes.getD 0 0) (pal.getD (codes.getD 0 0).toNat 0x0000) :=
      hWData ⟨0, hNWPos⟩
    rw [h0]; dsimp only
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
    apply congrArg act.eval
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
    have hBaseLtOf : ∀ oc < outD.c, oc * (inD.c * (kh * kw)) < shapeProd w.shape := fun oc hoc => by
      rw [hNW, Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_right hoc hInnerPos
    have h0 := hWData ⟨0, hNWPos⟩
    simp only [hStrideNe0, Bool.false_eq_true, ↓reduceIte, Nat.zero_div] at h0
    rw [h0]; dsimp only
    have hScAtFin : ∀ oc < outD.c,
        let s := if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00
        (f16IsFinite s && s != 0 && (s &&& 0x8000) == 0) = true := by
      intro oc hoc; rw [Array.all_eq_true] at hScFin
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
        ¬ c → y = z → (if c then x else y) = z := fun hnc hyz => by simp [hnc, hyz]
    refine hIteFalse (fun hBad => ?_) ?_
    · simp only [hActSup, Bool.not_true, Bool.or_false, Bool.not_eq_true',
        hWK, hPexpLe, decide_true, Bool.true_and, Bool.and_eq_false_iff, List.all_eq_false] at hBad
      rcases hBad with hFbsBad | ⟨oc, hoc, hOcBad⟩
      · cases hF : forcedBiasShift? with
        | none => rw [hF] at hFbsBad; cases hFbsBad
        | some fbs => rw [hF] at hFbsBad; simp [hFbsLe fbs hF] at hFbsBad
      · rw [List.mem_range] at hoc
        have hBaseLt := hBaseLtOf oc hoc
        simp only [hBaseLt, ↓reduceDIte, hWData ⟨_, hBaseLt⟩, hStrideNe0, Bool.false_eq_true, ↓reduceIte, hBaseDiv] at hOcBad
        have hZpSome : (Option.map (fun zps => zps.getD oc 0) zeroPoints?).isSome =
            (Option.map (fun zps => zps.getD 0 0) zeroPoints?).isSome := by cases zeroPoints? <;> rfl
        have hFinOc := hScAtFin oc hoc
        dsimp only at hFinOc
        simp only [beq_self_eq_true, hFinOc, hZpSome, Bool.true_and, Bool.and_true] at hOcBad
        apply hOcBad; rw [List.all_eq_true]
        intro j hj; rw [List.mem_range] at hj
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
      apply Array.ext; · simp [hCodesSz]
      intro i hi1 hi2; simp only [Array.size_ofFn] at hi1
      have hiW : i < shapeProd w.shape := by omega
      simp only [Array.getElem_ofFn, hiW, ↓reduceDIte, hWData ⟨i, hiW⟩, Array.getD, hi2]; rfl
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
        apply Array.ext; · simp [hZLen]
        intro oc hoc1 hoc2; simp only [Array.size_ofFn] at hoc1
        have hBaseLt := hBaseLtOf oc hoc1
        simp only [Array.getElem_ofFn, hBaseLt, ↓reduceDIte, hWData ⟨_, hBaseLt⟩,
          hStrideNe0, Bool.false_eq_true, ↓reduceIte, hBaseDiv, hzp, Option.map_some, Array.getD, hoc2]; rfl
    let scalesRec : Array UInt16 := Array.ofFn (n := outD.c) fun oc =>
      let baseIdx := oc.val * (inD.c * (kh * kw))
      if hi : baseIdx < shapeProd w.shape then
        match w.data ⟨baseIdx, hi⟩ with | .deqInt _ _ _ sc _ _ => sc | _ => 0x3c00
      else 0x3c00
    have hScRecEq : ∀ oc < outD.c,
        (if scalesRec.size == 1 then scalesRec.getD 0 0x3c00 else scalesRec.getD oc 0x3c00) =
        (if storedScales.size == 1 then storedScales.getD 0 0x3c00 else storedScales.getD oc 0x3c00) := by
      intro oc hoc
      have hBaseLt := hBaseLtOf oc hoc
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
        subst hoc0; have hSz1 : scalesRec.size = 1 := by simp [scalesRec, h1]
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
      intro c1 s1 z1 hc1 hz1 hs1Sz hs1Eq; subst hc1 hz1
      unfold evalNeConvQuantTensor; dsimp only
      cases hbi : bWords? with
      | none =>
        simp only [Option.some.injEq]; funext ch r col
        apply congrArg act.eval; apply evalNeConvQuantIntPixel_congr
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
        dsimp only; rw [hFoldEq]
        cases Vane.Quant.foldQuantBiasesExact storedScales scalePexp bWords forcedBiasShift? with
        | error _ => rfl
        | ok bf =>
          rcases bf with ⟨bShift, folded⟩
          simp only [Option.some.injEq]; funext ch r col
          apply congrArg act.eval; apply evalNeConvQuantIntPixel_congr
          · intro _; rfl
          · exact hs1Eq ch.val ch.isLt
          · intro _ _ _ _; exact Iff.rfl
          · intro _ _ _ _ _ _ _ _; rfl
    exact hEqInt _ _ _ hCodesRec hZpRec (by simp) hScRecEq

private theorem extractQuantConvWeights?_valid {q : Vane.Quant.QuantWeightSpec}
    {cout cin taps : Nat} {qw : QuantConvWeights}
    (h : extractQuantConvWeights? q cout cin taps = some qw) :
    qw.Valid cout cin taps := by
  unfold extractQuantConvWeights? at h
  have _hTmp := ite_none_eq_some h; clear h; rcases _hTmp with ⟨hV, h⟩
  simp only [Bool.or_eq_false_iff] at hV
  have hFmtV : q.format.isValid = true := eq_true_of_not_eq_false hV.1
  have hSz : q.codes.size = cout * cin * taps := eq_of_bne_false hV.2
  by_cases hPal : q.format.isPalette = true
  · simp only [hPal, ↓reduceIte] at h
    have _hTmp := ite_some_none_eq_some h; clear h; rcases _hTmp with ⟨hCond, h⟩
    simp only [Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, beq_iff_eq] at hCond
    rcases hCond with ⟨⟨⟨⟨_, _⟩, hPalSz⟩, hPalFin⟩, hCodesLt⟩
    have hWW : q.format.wWidth = 1 ∨ q.format.wWidth = 2 ∨ q.format.wWidth = 4 ∨
        q.format.wWidth = 6 ∨ q.format.wWidth = 8 := by
      cases hf : q.format with
      | int8 | uint8 | int4 | uint4 => rw [hf] at hPal; cases hPal
      | pal b =>
        simp only [hf, Vane.Quant.QuantFormat.isValid, Bool.or_eq_true, beq_iff_eq] at hFmtV
        simp only [Vane.Quant.QuantFormat.wWidth]
        rcases hFmtV with (((h1 | h2) | h4) | h6) | h8
        · exact Or.inl h1
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr (Or.inl h4))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h6)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h8)))
    refine ⟨hWW, hPalSz, hPalFin, hSz, ?_⟩
    rw [Array.all_eq_true] at hCodesLt ⊢
    intro i hi; rw [hPalSz]; exact hCodesLt i hi
  · simp only [hPal, Bool.false_eq_true, ↓reduceIte] at h
    have _hTmp := ite_some_none_eq_some h; clear h; rcases _hTmp with ⟨hInt, h⟩
    have _hTmp := ite_some_none_eq_some h; clear h; rcases _hTmp with ⟨hCond, h⟩
    simp only [Option.some.injEq] at h; subst h
    unfold quantIntValidCond at hCond
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
    rcases hCond with ⟨⟨⟨⟨⟨⟨_, hPexp⟩, hScSz⟩, hScFin⟩, hFbs⟩, hZp⟩, _⟩
    have hWK : isIntegerWeightKind q.format.wKind = true := by
      cases hf : q.format with
      | int8 | uint8 | int4 | uint4 => rfl
      | pal _ => rw [hf] at hInt; cases hInt
    have hNormSz : (match q.format with
        | .int4 | .uint4 => q.codes.data.map (· &&& 0x0f)
        | _ => q.codes.data).size = cout * cin * taps := by
      have hD : q.codes.data.size = cout * cin * taps := hSz
      cases q.format <;> simp only [Array.size_map] <;> exact hD
    refine ⟨hWK, hNormSz, hScSz, hScFin, hPexp, ?_, ?_⟩
    · intro zps hz; rw [hz] at hZp; simp only [Bool.and_eq_true, beq_iff_eq] at hZp; exact hZp.1
    · intro fbs hf; rw [hf] at hFbs; exact of_decide_eq_true hFbs

private theorem extractCoreQuantConst_step
     {q : Vane.Quant.QuantWeightSpec}
    (hOutLt : outId < synthBase)
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat (unliftFp16Env qEnv) cEnvExt)
    (hqtyped : CoreQuantEnvTyped mat.qEnv qEnv)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .const (.quant q), ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId'))
    (hev : evalNode coreFp16QuantSem qEnv ⟨name, .const (.quant q), ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some qEnv') :
    ExtractQuantStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat' cNodes1 qEnv qEnv' cEnvExt := by
  dsimp only [extractCoreDagNode] at hext
  have _hTmp := fresh_guard_some hext; clear hext; rcases _hTmp with ⟨hfreshS, hfreshC, hfreshQ, hext1⟩
  have _hTmp := ite_none_eq_some hext1; clear hext1; rcases _hTmp with ⟨hCond, hext2⟩
  simp only [Bool.or_eq_false_iff] at hCond
  have hInNil : ins = [] := array_toList_nil_of_isEmpty (eq_true_of_not_eq_false hCond.1.1)
  have hPosDims : outTy.hasPositiveDims = true := eq_true_of_not_eq_false hCond.1.2
  have hDtF : (outTy.dtype != DType.ofQuantFormat q.format) = false := hCond.2
  subst hInNil
  rcases outTy with ⟨⟨outShL⟩, outDt⟩
  dsimp only at hext2
  rcases outShL with _ | ⟨cout, _ | ⟨cin, _ | ⟨kh, _ | ⟨kw, _ | _⟩⟩⟩⟩ <;>
    try exact False.elim (option_none_ne_some hext2)
  cases hQW : extractQuantConvWeights? q cout cin (kh * kw) with
  | none => simp [hQW] at hext2
  | some qWeights =>
    simp only [hQW, Option.some.injEq, Prod.mk.injEq] at hext2
    rcases hext2 with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    unfold evalNode at hev
    simp only [coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute, lookupAll,
      List.map_cons, List.map_nil, hPosDims, Bool.not_true, hDtF, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, hQW, shapesMatch, bindOutputs] at hev
    have _hTmp := ite_some_none_eq_some hev; clear hev; rcases _hTmp with ⟨_, hev⟩
    injection hev with hEq; subst hEq
    have hPos4 : 0 < cout ∧ 0 < cin ∧ 0 < kh ∧ 0 < kw := by
      unfold TensorType.hasPositiveDims at hPosDims
      rw [Array.all_eq_true] at hPosDims
      exact ⟨of_decide_eq_true (hPosDims 0 (by simp)), of_decide_eq_true (hPosDims 1 (by simp)),
        of_decide_eq_true (hPosDims 2 (by simp)), of_decide_eq_true (hPosDims 3 (by simp))⟩
    exact finishQuantEnvOnly hPre hqtyped hOutLt hfreshS hfreshC hfreshQ
      ⟨cout, cin, kh, kw, rfl, hPos4.1, hPos4.2.1, hPos4.2.2.1, hPos4.2.2.2,
        extractQuantConvWeights?_valid hQW, by simp [Env.set]⟩

private theorem extractCoreDequantize_step
     {fmt : Vane.Quant.QuantFormat}
    (hOutLt : outId < synthBase)
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat (unliftFp16Env qEnv) cEnvExt)
    (hqtyped : CoreQuantEnvTyped mat.qEnv qEnv)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .dequantize fmt, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId'))
    (hev : evalNode coreFp16QuantSem qEnv ⟨name, .dequantize fmt, ⟨ins⟩, ⟨[(outId, outTy)]⟩⟩ = some qEnv') :
    ExtractQuantStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat' cNodes1 qEnv qEnv' cEnvExt := by
  dsimp only [extractCoreDagNode] at hext
  have _hTmp := fresh_guard_some hext; clear hext; rcases _hTmp with ⟨hfreshS, hfreshC, hfreshQ, hext⟩
  have _hTmp := ite_none_eq_some hext; clear hext; rcases _hTmp with ⟨hDtF, hext⟩
  rcases ins with _ | ⟨qId, _ | _⟩
  · cases hext
  · cases hQLu : lookupCoreQuant mat.qEnv qId with
    | none => simp [hQLu] at hext
    | some qEntry =>
      rcases qEntry with ⟨isDeqQ, qShape, qWeights⟩
      cases isDeqQ with
      | true => simp [hQLu] at hext
      | false =>
        simp only [hQLu] at hext
        have _hTmp := ite_some_none_eq_some hext; clear hext; rcases _hTmp with ⟨hCond, hext⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hext
        rcases hext with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        simp only [Bool.and_eq_true, beq_iff_eq] at hCond
        rcases hCond with ⟨⟨hShEq, hFmtV⟩, hMatchFmt⟩
        obtain ⟨cout, cin, kh, kw, hQSh, hco, hci, hkh, hkw, hQWV, hQInEnv⟩ :=
          hqtyped qId false qShape qWeights hQLu
        dsimp only at hQInEnv
        have hIsQ : isQuantTensorOfFormat fmt (quantWeightsToTensorVal cout cin kh kw qWeights) = true := by
          unfold isQuantTensorOfFormat
          rw [hFmtV, Bool.true_and, List.all_eq_true]
          intro i hi; rw [List.mem_range] at hi
          simp only [hi, ↓reduceDIte]; dsimp only [quantWeightsToTensorVal]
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
        unfold evalNode at hev
        simp only [lookupAll, List.map_cons, List.map_nil] at hev
        rw [hQInEnv] at hev
        unfold coreFp16QuantSem mkCoreSemantics coreFp16QuantEvalCompute at hev
        dsimp only at hev
        unfold evalCoreDeqVal at hev
        rw [hIsQ] at hev
        have hQShEq : (quantWeightsToTensorVal cout cin kh kw qWeights).shape = [cout, cin, kh, kw] := rfl
        simp only [hDtF, hQShEq, ← hShEq, hQSh, bne_self_eq_false, Bool.not_true, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte, shapesMatch, beq_self_eq_true, Bool.and_self,
          bindOutputs, Option.some.injEq] at hev
        have hQEnv'Eq : qEnv' = Env.set qEnv outId deqVal := hev.symm
        rw [hQEnv'Eq]
        refine finishQuantEnvOnly hPre hqtyped hOutLt hfreshS hfreshC hfreshQ
          ⟨cout, cin, kh, kw, hQSh, hco, hci, hkh, hkw, hQWV, deqVal, by simp [Env.set], rfl, fun i => ?_⟩
        dsimp only [deqVal, quantWeightsToTensorVal, deqWeightAt]
        cases qWeights with
        | pal _ _ _ => rfl
        | int _ _ _ _ _ _ =>
          have hStr : cin * (kh * kw) = cin * kh * kw := (Nat.mul_assoc _ _ _).symm
          simp only [hStr]
  · cases hext

private theorem extractCoreQuantConv_finish
    {kh kw sh sw pt pl : Nat} {pads : Array Nat} {groups : Nat}
    {act : Conv.ConvActivation} {actDesc : ConvActDesc}
    {xId : ValueId} {qWeights : QuantConvWeights}
    {twVal : TensorVal CoreQuantScalar}
    {bWords? : Option (Array UInt16)} {tbVal? : Option (TensorVal UInt16)}
    {outVals : List (TensorVal CoreQuantScalar)}
    {htxLog : logicalToDims? txVal.shape = some inDims}
    {hrxLog : logicalToDims? rxVal.shape = some inDims}
    (hOutLt : outId < synthBase)
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat (unliftFp16Env qEnv) cEnvExt)
    (hqtyped : CoreQuantEnvTyped mat.qEnv qEnv)
    (hfreshS : lookupLogicalShape sEnv outId = none)
    (hfreshC : lookupCoreConst constEnv outId = none)
    (hfreshQ : lookupCoreQuant mat.qEnv outId = none)
    (hFp16 : outTy.dtype = .fp16)
    (hOutLog : logicalToDims? outTy.shape.toList = some outDims)
    (houtPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w)
    (hGrp1 : groups = 1) (hShEq1 : sh = 1) (hSwEq1 : sw = 1)
    (hKwKh : (!((kh == 1 && kw == 1) || (kh == 3 && kw == 3))) = false)
    (hActExt : extractConvAct? act = some actDesc)
    (hActSupT : actDesc.quantSupported qWeights.isPalette = true)
    (hPairTx : (!convShapePairOk txVal.shape outTy.shape.toList kh kw 1 1 pads 1) = false)
    (hGeom : checkCoreConvGeom? inDims outDims kh kw 1 1 pads 1 = some (pt, pl, false))
    (hPosW : 0 < outDims.c ∧ 0 < inDims.c ∧ 0 < kh ∧ 0 < kw)
    (hQWV : qWeights.Valid outDims.c inDims.c (kh * kw))
    (htwSh : twVal.shape = [outDims.c, inDims.c, kh, kw])
    (htwData : ∀ i : Fin (shapeProd twVal.shape), twVal.data i = deqWeightAt inDims.c kh kw qWeights i.val)
    (hRXSh : lookupLogicalShape sEnv (resolveAlias aEnv xId) = some (rxLog, inDims))
    (hrxEnv : unliftFp16Env qEnv (resolveAlias aEnv xId) = some rxVal)
    (hRXPix : ∀ ch r col, tensorValToTensorLogical inDims rxVal hrxLog ch r col =
      tensorValToTensorLogical inDims txVal htxLog ch r col)
    (hBRel : match bWords?, tbVal? with
      | none, none => True
      | some bWords, some tbVal => tbVal.shape = [outDims.c] ∧ bWords.size = outDims.c ∧
          ∀ i : Fin (shapeProd tbVal.shape), tbVal.data i = bWords.getD i.val 0x0000
      | _, _ => False)
    (hbOk : neConvQuantBiasOk qWeights outDims.c bWords? = true)
    (hEvV : evalCoreConvQuantVal kh kw sh sw pads groups act txVal twVal tbVal? outTy = some outVals)
    (hBind : (if shapesMatch [(outId, outTy)] outVals then some (bindOutputs qEnv [(outId, outTy)] outVals) else none) = some qEnv') :
    ExtractQuantStepPost synthBase nextSynthId nextSynthId
      sEnv ((outId, outTy.shape.toList, outDims) :: sEnv) constEnv aEnv mat
      [.neConvQuant (resolveAlias aEnv xId) outId inDims outDims kh kw pt pl qWeights bWords? actDesc]
      qEnv qEnv' cEnvExt := by
  have hEvEq : evalCoreConvQuantVal kh kw sh sw pads groups act txVal twVal tbVal? outTy =
      (evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bWords? actDesc
        (tensorValToTensorLogical inDims txVal htxLog)).map
        fun outT => [liftFp16Tensor (tensorToTensorValLogical outTy.shape.toList outDims hOutLog outT)] := by
    unfold evalCoreConvQuantVal
    simp only [bne_fp16_false hFp16, hGrp1, hShEq1, hSwEq1, bne_self_eq_false, hKwKh, hPairTx,
      Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i inD2 outD2 actD2 hxD2 hoD2 hAct2
      rcases Option.some.inj (htxLog.symm.trans hxD2) with rfl
      rcases Option.some.inj (hOutLog.symm.trans hoD2) with rfl
      rcases Option.some.inj (hActExt.symm.trans hAct2) with rfl
      cases bWords? <;> cases tbVal?
      · simp only [hGeom, htwSh, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.map_none]
        rw [evalCoreConvQuantOutTensor_eq_evalNeConvQuantTensor hPosW hQWV htwSh htwData hbOk hActSupT]
      · exact False.elim hBRel
      · exact False.elim hBRel
      · have hBShOk := beq_iff_eq.mpr hBRel.1
        simp only [hGeom, htwSh, hBShOk, beq_self_eq_true, Bool.and_self, ↓reduceIte, Option.map_some]
        rw [bias_ofFn_eq hBRel.1 hBRel.2.1 hBRel.2.2,
          evalCoreConvQuantOutTensor_eq_evalNeConvQuantTensor hPosW hQWV htwSh htwData hbOk hActSupT]
    · rename_i hN; exact False.elim (hN inDims outDims actDesc htxLog hOutLog hActExt)
  rw [hEvEq] at hEvV
  cases hET : evalNeConvQuantTensor inDims outDims kh kw pt pl qWeights bWords? actDesc
      (tensorValToTensorLogical inDims txVal htxLog) with
  | none => simp [hET] at hEvV
  | some outT =>
    simp only [hET, Option.map_some, Option.some.injEq] at hEvV; subst hEvV
    simp only [shapesMatch, liftFp16Tensor, tensorToTensorValLogical,
      beq_self_eq_true, Bool.and_self, ↓reduceIte, bindOutputs, Option.some.injEq] at hBind
    let tyVal : TensorVal UInt16 := tensorToTensorValLogical outTy.shape.toList outDims hOutLog outT
    have hUnl' : unliftFp16Env qEnv' = Env.set (unliftFp16Env qEnv) outId tyVal := by
      rw [← hBind]; exact unliftFp16Env_set_lift qEnv outId tyVal
    have hQTyped' : CoreQuantEnvTyped mat.qEnv qEnv' :=
      coreQuantEnvTyped_of_agree hqtyped fun v _ _ _ hlu => by
        have hne : v ≠ outId := fun hEq => by subst hEq; rw [hfreshQ] at hlu; cases hlu
        rw [← hBind]; unfold Env.set; simp [beq_false_of_ne hne]
    have hPresS := envSet_pres_shape (cEnv := unliftFp16Env qEnv) (tyVal := tyVal) hfreshS
    have hRxTensorEq : tensorValToTensorLogical inDims rxVal hrxLog =
        tensorValToTensorLogical inDims txVal htxLog := by funext ch r col; exact hRXPix ch r col
    have hPost := finishSingle1In
      (.neConvQuant (resolveAlias aEnv xId) outId inDims outDims kh kw pt pl qWeights bWords? actDesc)
      hPre hOutLt hfreshS hfreshC rfl houtPos hOutLog hRXSh rfl rfl
      ⟨rxVal, tyVal, hrxLog, hOutLog,
        by rw [hPresS _ rxLog inDims hRXSh]; exact hrxEnv,
        by simp [Env.set], by
          rw [hRxTensorEq, hET]
          exact congrArg some (tensorValToTensorLogical_tensorToTensorValLogical outTy.shape.toList outDims hOutLog outT).symm⟩
    exact ⟨hQTyped', hUnl' ▸ hPost.2⟩

private theorem extractCoreQuantConv_step
     {kh kw sh sw : Nat} {pads : Array Nat} {groups : Nat}
    {hasBias : Bool} {act : Conv.ConvActivation}
    {xId wId : ValueId} {rIn : List ValueId}
    (hOutLt : outId < synthBase)
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat (unliftFp16Env qEnv) cEnvExt)
    (hqtyped : CoreQuantEnvTyped mat.qEnv qEnv)
    (hwConstNone : lookupCoreConst constEnv wId = none)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId
      ⟨name, .conv kh kw sh sw pads groups hasBias act, ⟨xId :: wId :: rIn⟩, ⟨[(outId, outTy)]⟩⟩ =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId'))
    (hev : evalNode coreFp16QuantSem qEnv
      ⟨name, .conv kh kw sh sw pads groups hasBias act, ⟨xId :: wId :: rIn⟩, ⟨[(outId, outTy)]⟩⟩ = some qEnv') :
    ExtractQuantStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat' cNodes1 qEnv qEnv' cEnvExt := by
  dsimp only [extractCoreDagNode] at hext
  have _hTmp := fp16_guard_some hext; clear hext; rcases _hTmp with ⟨hfreshS, hfreshC, hfreshQ, hFp16, outDims, hOutLog, houtPos, hext⟩
  have hParseRes : ∃ bId? : Option ValueId,
      (match bId? with | none => rIn = [] ∧ hasBias = false | some bId => rIn = [bId] ∧ hasBias = true) ∧
      (match lookupLogicalShape sEnv xId with
       | none => none
       | some (inLog, inDims) =>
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
    rcases rIn with _ | ⟨bId, _ | _⟩
    · cases hasBias with
      | true => cases hext
      | false =>
        simp only [Bool.not_false, ↓reduceIte] at hext
        refine ⟨none, ⟨rfl, rfl⟩, ?_⟩
        cases hx : lookupLogicalShape sEnv xId <;> simp only [hx, hwConstNone] at hext ⊢ <;> exact hext
    · cases hasBias with
      | false => cases hext
      | true =>
        simp only [↓reduceIte] at hext
        refine ⟨some bId, ⟨rfl, rfl⟩, ?_⟩
        cases hx : lookupLogicalShape sEnv xId <;> simp only [hx, hwConstNone] at hext ⊢ <;> exact hext
    · cases hext
  clear hext; rcases hParseRes with ⟨bId?, hInSplit, hextQ⟩
  cases hxSh : lookupLogicalShape sEnv xId with
  | none => simp [hxSh] at hextQ
  | some inEntry =>
    rcases inEntry with ⟨inLog, inDims⟩
    simp only [hxSh] at hextQ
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
          have _hTmp := ite_none_eq_some hextQ; clear hextQ; rcases _hTmp with ⟨hCond, hextQ⟩
          simp only [Bool.or_eq_false_iff] at hCond
          rcases hCond with ⟨⟨⟨⟨⟨⟨hGrp, hSh1⟩, hSw1⟩, hKwKh⟩, hActSup⟩, hPairOk⟩, hWShOk⟩
          have hGrp1 : groups = 1 := eq_of_bne_false hGrp
          have hShEq1 : sh = 1 := eq_of_bne_false hSh1
          have hSwEq1 : sw = 1 := eq_of_bne_false hSw1
          have hActSupT : actDesc.quantSupported qWeights.isPalette = true := eq_true_of_not_eq_false hActSup
          have hWShEq : wShape = [outDims.c, inDims.c, kh, kw] := eq_of_bne_false hWShOk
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
              injection hDimEq4 with hCeq hTail1; injection hTail1 with hCieq hTail2
              injection hTail2 with hKheq hTail3; injection hTail3 with hKweq _
              subst coutW cinW khW kwW
              obtain ⟨txVal, rxVal, rxLog, htxEnv, htxSh, htxLog, hrxLog, hRXSh, hrxEnv, hRXPix, _⟩ :=
                resolve_in_val hPre hxSh
              have htxQ : qEnv xId = some (liftFp16Tensor txVal) := unliftFp16Env_eq_some_inv htxEnv
              have htwUnlNone : unliftFp16Tensor? twVal = none := by
                have hNWPos : 0 < shapeProd twVal.shape := by
                  rw [htwSh]; simp only [shapeProd, Nat.mul_one]
                  exact Nat.mul_pos hcoW (Nat.mul_pos hciW (Nat.mul_pos hkhW hkwW))
                unfold unliftFp16Tensor?
                have hNotAll : isAllFp16Tensor twVal = false := by
                  unfold isAllFp16Tensor; rw [List.all_eq_false]
                  refine ⟨0, List.mem_range.mpr hNWPos, ?_⟩
                  simp only [hNWPos, ↓reduceDIte, htwData ⟨0, hNWPos⟩]
                  cases qWeights <;> simp
                simp [hNotAll]
              have hPairTx : (!convShapePairOk txVal.shape outTy.shape.toList kh kw 1 1 pads 1) = false :=
                htxSh.symm ▸ hPairOk
              cases bId? with
              | none =>
                rcases hInSplit with ⟨rfl, rfl⟩
                simp only [Option.some.injEq, Prod.mk.injEq] at hextQ
                rcases hextQ with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                unfold evalNode at hev
                simp only [lookupAll, htxQ, htwEnv, List.map_cons, List.map_nil,
                  coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
                  unliftFp16Tensor_lift, htwUnlNone, Bool.false_eq_true, ↓reduceIte] at hev
                cases hEvV : evalCoreConvQuantVal kh kw sh sw pads groups act txVal twVal none outTy with
                | none => simp [hEvV] at hev
                | some outVals =>
                  simp only [hEvV] at hev
                  exact extractCoreQuantConv_finish (bWords? := none) (tbVal? := none)
                    hOutLt hPre hqtyped hfreshS hfreshC hfreshQ hFp16 hOutLog houtPos
                    hGrp1 hShEq1 hSwEq1 hKwKh hActExt hActSupT hPairTx hGeom
                    ⟨hcoW, hciW, hkhW, hkwW⟩ hQWV htwSh htwData hRXSh hrxEnv hRXPix trivial rfl hEvV hev
              | some bId =>
                rcases hInSplit with ⟨rfl, rfl⟩
                cases hbLu : lookupCoreConst constEnv bId with
                | none => simp [hbLu] at hextQ
                | some bPair =>
                  rcases bPair with ⟨bShape, bWords⟩
                  simp only [hbLu] at hextQ
                  have _hTmp := ite_some_none_eq_some hextQ; clear hextQ; rcases _hTmp with ⟨hbCond, hextQ⟩
                  simp only [Option.some.injEq, Prod.mk.injEq] at hextQ
                  rcases hextQ with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                  simp only [Bool.and_eq_true, beq_iff_eq] at hbCond
                  rcases hbCond with ⟨hbShEq, hbOk⟩
                  obtain ⟨hbSz, tbVal, htbEnv, htbSh, htbData⟩ := hPre.2.2.2.2.1 bId bShape bWords hbLu
                  have htbQ : qEnv bId = some (liftFp16Tensor tbVal) := unliftFp16Env_eq_some_inv htbEnv
                  have htbSh' : tbVal.shape = [outDims.c] := htbSh.trans hbShEq
                  have hbSz' : bWords.size = outDims.c := by rw [hbSz, hbShEq, shapeProd_1d_eq]
                  unfold evalNode at hev
                  simp only [lookupAll, htxQ, htwEnv, htbQ, List.map_cons, List.map_nil,
                    coreFp16QuantSem, mkCoreSemantics, coreFp16QuantEvalCompute,
                    unliftFp16Tensor_lift, htwUnlNone, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hev
                  cases hEvV : evalCoreConvQuantVal kh kw sh sw pads groups act txVal twVal (some tbVal) outTy with
                  | none => simp [hEvV] at hev
                  | some outVals =>
                    simp only [hEvV] at hev
                    exact extractCoreQuantConv_finish (bWords? := some bWords) (tbVal? := some tbVal)
                      hOutLt hPre hqtyped hfreshS hfreshC hfreshQ hFp16 hOutLog houtPos
                      hGrp1 hShEq1 hSwEq1 hKwKh hActExt hActSupT hPairTx hGeom
                      ⟨hcoW, hciW, hkhW, hkwW⟩ hQWV htwSh htwData hRXSh hrxEnv hRXPix
                      ⟨htbSh', hbSz', htbData⟩ hbOk hEvV hev

private theorem extractCoreDagNode_quant_step
    {nd : IRNode CoreOp}
    (hNdLt : maxGraphNodeValueId nd < synthBase)
    (hPre : ExtractStepPre synthBase nextSynthId sEnv constEnv aEnv mat (unliftFp16Env qEnv) cEnvExt)
    (hqtyped : CoreQuantEnvTyped mat.qEnv qEnv)
    (hext : extractCoreDagNode allowLogical sEnv constEnv aEnv mat nextSynthId nd =
      some (cNodes1, sEnv', constEnv', aEnv', mat', nextSynthId'))
    (hev : evalNode coreFp16QuantSem qEnv nd = some qEnv') :
    ExtractQuantStepPost synthBase nextSynthId nextSynthId'
      sEnv sEnv' constEnv' aEnv' mat' cNodes1 qEnv qEnv' cEnvExt := by
  rcases nd with ⟨name, op, ⟨ins⟩, ⟨outs⟩⟩
  rcases outs with _ | ⟨⟨outId, outTy⟩, _ | _⟩
  · cases hext
  · have hOutLt : outId < synthBase :=
      Nat.lt_of_le_of_lt (maxGraphNodeValueId_ge_out (List.mem_cons_self ..)) hNdLt
    by_cases hQConst : ∃ q, op = .const (.quant q)
    · rcases hQConst with ⟨q, rfl⟩
      exact extractCoreQuantConst_step hOutLt hPre hqtyped hext hev
    by_cases hDeq : ∃ fmt, op = .dequantize fmt
    · rcases hDeq with ⟨fmt, rfl⟩
      exact extractCoreDequantize_step hOutLt hPre hqtyped hext hev
    by_cases hQConv : ∃ kh kw sh sw pads groups hasBias act xId wId r,
        op = .conv kh kw sh sw pads groups hasBias act ∧
        ins = xId :: wId :: r ∧
        lookupCoreConst constEnv wId = none
    · rcases hQConv with ⟨kh, kw, sh, sw, pads, groups, hasBias, act, xId, wId, rIn, rfl, rfl, hwNone⟩
      exact extractCoreQuantConv_step hOutLt hPre hqtyped hwNone hext hev
    have hNotQConst : ∀ q, op ≠ .const (.quant q) := fun q h => hQConst ⟨q, h⟩
    have hNotDeq : ∀ fmt, op ≠ .dequantize fmt := fun fmt h => hDeq ⟨fmt, h⟩
    have hNotQConv : ∀ kh kw sh sw pads groups hasBias act,
        op = .conv kh kw sh sw pads groups hasBias act →
        ∀ xId wId r, ins = xId :: wId :: r →
          (lookupCoreConst constEnv wId).isSome = true := by
      intro kh kw sh sw pads groups hasBias act hOp xId wId r hIn
      cases hw : lookupCoreConst constEnv wId with
      | some _ => rfl
      | none => exact absurd ⟨kh, kw, sh, sw, pads, groups, hasBias, act, xId, wId, r, hOp, hIn, hw⟩ hQConv
    obtain ⟨hfreshQ, hInsMem⟩ := extractCoreDagNode_inputs_fp16 hNotQConst hNotDeq hNotQConv hext
    have hInsFp16 : ∀ v ∈ ins, (unliftFp16Env qEnv v).isSome = true := by
      intro v hv
      rcases hInsMem v hv with hS | hC
      · cases hl : lookupLogicalShape sEnv v with
        | none => simp [hl] at hS
        | some p => obtain ⟨tv, htv, _, _⟩ := hPre.2.2.2.1 v p.1 p.2 hl; simp [htv]
      · cases hl : lookupCoreConst constEnv v with
        | none => simp [hl] at hC
        | some p => obtain ⟨_, tv, htv, _, _⟩ := hPre.2.2.2.2.1 v p.1 p.2 hl; simp [htv]
    have ⟨hevF16, hPresQEnv⟩ := evalNode_quant_to_fp16 hNotQConst hNotDeq hInsFp16 hev
    have ⟨hQEnvEq, hRest⟩ := extractCoreDagNode_step hNdLt hPre hNotQConst hNotDeq hNotQConv hext hevF16
    have hQTyped' : CoreQuantEnvTyped mat'.qEnv qEnv' := by
      rw [hQEnvEq]
      exact coreQuantEnvTyped_of_agree hqtyped fun v _ _ _ hlu => hPresQEnv v (by
        simp only [IRNode.outputIds, List.map_cons, List.map_nil, List.mem_singleton]
        intro hEq; subst hEq; rw [hfreshQ] at hlu; cases hlu)
    exact ⟨hQTyped', hRest⟩
  · cases hext

-- ============================================================================
-- 5. Multi-Node Quantized CoreIR Extraction Soundness (Public Theorem)
-- ============================================================================

end StepProofs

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
          ∀ v ∈ cn.inIds, v < nextSynthIdFinal) := by
  intro allowLogical synthBase nextSynthId nextSynthIdFinal sEnv sEnvFinal
    constEnv constEnvFinal aEnv aEnvFinal mat matFinal rawNodes
  induction rawNodes generalizing nextSynthId sEnv constEnv aEnv mat with
  | nil =>
    intro cNodes qEnv qEnvFinal cEnvExt _ _ hShapeLt _ htyped _ _ hAliasValid _ hExtAgree hext hev
    cases hext; cases hev
    exact ⟨cEnvExt, Nat.le_refl _, hShapeLt, htyped, hAliasValid, hExtAgree,
      (fun _ _ _ _ => rfl), (fun _ _ _ => rfl), (fun _ hm => by cases hm)⟩
  | cons nd rest ih =>
    intro cNodes qEnv qEnvFinal cEnvExt hBaseLe hNdsLt hShapeLt hall htyped hctyped hqtyped
      hAliasValid hMatValid hExtAgree hext hev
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
          obtain ⟨hqtyped', cEnvExt', hNextLe1, hShapeLt', hall', htyped', hctyped', hAliasValid',
            hMatValid', hAgree', hPresS1, hPresSynth1, hPresShape1, hSat1⟩ :=
            extractCoreDagNode_quant_step (hNdsLt nd (List.mem_cons_self ..))
              ⟨hBaseLe, hShapeLt, hall, htyped, hctyped, hAliasValid, hMatValid, hExtAgree⟩
              hqtyped h1 hev1
          obtain ⟨cEnvExtFinal, hNextLe2, hShapeLtF, htypedF, hAliasF, hAgreeFinal, hPresS2, hPresSynth2, hSatRest⟩ :=
            ih (Nat.le_trans hBaseLe hNextLe1) (fun m hm => hNdsLt m (List.mem_cons_of_mem _ hm))
              hShapeLt' hall' htyped' hctyped' hqtyped' hAliasValid' hMatValid' hAgree' h2 hev
          have hPresAll : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
              unliftFp16Env qEnvFinal v = unliftFp16Env qEnv v := fun v logSh d hlv =>
            (hPresS2 v logSh d (hPresShape1 v logSh d hlv)).trans (hPresS1 v logSh d hlv)
          have hPresSynthAll : ∀ v, synthBase ≤ v → v < nextSynthId → cEnvExtFinal v = cEnvExt v := fun v hlo hhi =>
            (hPresSynth2 v hlo (Nat.lt_of_lt_of_le hhi hNextLe1)).trans (hPresSynth1 v hlo hhi)
          refine ⟨cEnvExtFinal, Nat.le_trans hNextLe1 hNextLe2, hShapeLtF, htypedF, hAliasF,
            hAgreeFinal, hPresAll, hPresSynthAll, ?_⟩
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

end Vane.Proofs
