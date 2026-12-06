module

public import Vane.Proofs.V2.CoreToHwx.MatmulView
import Vane.Proofs.ViewSimplify

public section

/-!
# Shared CoreIR → `DagAneNode` Invariants & Helpers for `Vane.Proofs.V2.CoreToHwx`

Defines `coreFp16Sem_viewLaw`, `CoreEnvTyped`, `CoreConstEnvTyped`, `CoreConcatInputs`,
`CoreNodeSatisfied`, shape/indexing helpers, and value-ID monotonicity lemmas shared by
`Extract.lean`, `Validate.lean`, and `CoreToHwx.lean`.
-/

namespace Vane.Proofs.V2

open Vane.Float16
open Vane.Pe
open Vane.Lut
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine
open Vane.Proofs

-- ============================================================================
-- 1. CoreIR Semantic Laws for `coreFp16Sem`
-- ============================================================================

theorem coreFp16Sem_viewLaw : CoreViewLawful coreFp16Sem :=
  mkCoreSemantics_lawful coreFp16EvalCompute coreFp16EvalCompute_len

-- ============================================================================
-- 2. Small Decidability & Lookup Helpers
-- ============================================================================

theorem except_bind_ok_c2a {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

theorem parseDims4D_props {sh : Array Nat} {d : TensorDims}
    (h : parseDims4D? sh = some d) :
    sh.toList = [1, d.c, d.h, d.w] ∧ 0 < d.c ∧ 0 < d.h ∧ 0 < d.w := by
  unfold parseDims4D? at h
  cases hlist : sh.toList with
  | nil => simp [hlist] at h
  | cons a l1 =>
    cases a with
    | zero => simp [hlist] at h
    | succ a' =>
      cases a' with
      | succ _ => simp [hlist] at h
      | zero =>
        cases l1 with
        | nil => simp [hlist] at h
        | cons c l2 =>
          cases l2 with
          | nil => simp [hlist] at h
          | cons hh l3 =>
            cases l3 with
            | nil => simp [hlist] at h
            | cons w l4 =>
              cases l4 with
              | cons _ _ => simp [hlist] at h
              | nil =>
                simp only [hlist] at h
                split at h
                · rename_i hc
                  cases h
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
                  exact ⟨rfl, hc.1.1, hc.1.2, hc.2⟩
                · cases h

theorem parseDims4DList_of_pos {d : TensorDims} (hp : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) :
    parseDims4DList? [1, d.c, d.h, d.w] = some d := by
  unfold parseDims4DList?
  have hc : (d.c > 0 && d.h > 0 && d.w > 0) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩
  simp [hc]

theorem tensorDims_eq_of_not_bne_c2a {a b : TensorDims} (h : ¬((a != b) = true)) : a = b := by
  apply tensorDims_eq_of_beq
  cases hb : (a == b)
  · exfalso; apply h; simp [bne, hb]
  · rfl

theorem bcastCompatible_props {dx dz outD : TensorDims}
    (hxp : 0 < dx.c ∧ 0 < dx.h ∧ 0 < dx.w)
    (hzp : 0 < dz.c ∧ 0 < dz.h ∧ 0 < dz.w)
    (hbc : bcastCompatible dx dz outD = true) :
    outD = bcastDims dx dz ∧ BcastValid dx outD ∧ BcastValid dz outD := by
  unfold bcastCompatible at hbc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbc
  rcases hbc with ⟨⟨⟨⟨⟨⟨⟨⟨hoc, hoh⟩, how⟩, hxc⟩, hxh⟩, hxw⟩, hzc⟩, hzh⟩, hzw⟩
  refine ⟨?_, ⟨hxp.1, hxp.2.1, hxp.2.2, hxc, hxh, hxw⟩, ⟨hzp.1, hzp.2.1, hzp.2.2, hzc, hzh, hzw⟩⟩
  cases outD; simp [bcastDims] at hoc hoh how ⊢; exact ⟨hoc, hoh, how⟩

theorem lookupShape_pos {env : List (ValueId × TensorDims)}
    (hall : ∀ p ∈ env, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
    {v : ValueId} {d : TensorDims} (hl : lookupShape env v = some d) :
    0 < d.c ∧ 0 < d.h ∧ 0 < d.w := by
  induction env with
  | nil => cases hl
  | cons p rest ih =>
    unfold lookupShape at hl
    split at hl
    · cases hl; exact hall p (List.mem_cons_self ..)
    · exact ih (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hl

theorem list_eq_of_beq {α : Type} [DecidableEq α] {a b : List α} (h : (a == b) = true) :
    a = b := by
  exact beq_iff_eq.mp h

theorem extractDagInputs_props_c2a :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput},
      extractDagInputs raw = some inps →
      inps.length = raw.length ∧
      (inps.map (·.id)).Nodup ∧
      (∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) ∧
      ∀ {env : Env UInt16}, inputShapesMatch env raw = true →
        ∀ v d, lookupShape (dagInputShapeEnv inps) v = some d →
          ∃ t, env v = some t ∧ t.shape = [1, d.c, d.h, d.w]
  | [], _, h => by
    cases h
    refine ⟨rfl, List.nodup_nil, (by intro _ hm; cases hm), ?_⟩
    intro _ _ _ _ hl; cases hl
  | (id, nm, ty) :: rest, inps, h => by
    unfold extractDagInputs at h
    split at h
    · cases h
    · cases hd : parseDims4D? ty.shape with
      | none => simp [hd] at h
      | some d =>
        cases hr : extractDagInputs rest with
        | none => simp [hd, hr] at h
        | some inps' =>
          simp only [hd, hr] at h
          split at h
          · cases h
          · rename_i hnot
            cases h
            have ⟨hlen, hnd, hpos, htyped⟩ := extractDagInputs_props_c2a hr
            have ⟨hshD, hposD⟩ := parseDims4D_props hd
            have hnotMem : id ∉ inps'.map (·.id) := by
              intro hmem
              rw [List.mem_map] at hmem
              rcases hmem with ⟨inp, hinp, hid⟩
              apply hnot
              rw [List.any_eq_true]
              exact ⟨inp, hinp, beq_iff_eq.mpr hid⟩
            refine ⟨by simp [hlen], List.nodup_cons.mpr ⟨hnotMem, hnd⟩, ?_, ?_⟩
            · intro inp hmem
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact hposD
              · exact hpos inp hmem'
            · intro env hm v dv hl
              unfold inputShapesMatch at hm
              cases hev : env id with
              | none => simp [hev] at hm
              | some t0 =>
                simp only [hev, Bool.and_eq_true] at hm
                unfold dagInputShapeEnv lookupShape at hl
                by_cases heq : id == v
                · simp only [heq, ↓reduceIte, Option.some.injEq] at hl
                  have hv : id = v := beq_iff_eq.mp heq
                  subst hv; subst hl
                  refine ⟨t0, hev, ?_⟩
                  rw [list_eq_of_beq hm.1, hshD]
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hl
                  exact htyped hm.2 v dv hl

theorem dagInputShapeEnv_pos_c2a {inps : List DagAneInput}
    (h : ∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) :
    ∀ p ∈ dagInputShapeEnv inps, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
  induction inps with
  | nil => intro _ hm; cases hm
  | cons inp rest ih =>
    intro p hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h inp (List.mem_cons_self ..)
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) p hm'

theorem lookupLogicalShape_ok {env : CoreShapeEnv}
    (hall : ∀ p ∈ env, logicalToDims? p.2.1 = some p.2.2)
    {v : ValueId} {logSh : List Nat} {d : TensorDims}
    (hl : lookupLogicalShape env v = some (logSh, d)) :
    logicalToDims? logSh = some d := by
  induction env with
  | nil => cases hl
  | cons p rest ih =>
    unfold lookupLogicalShape at hl
    split at hl
    · cases hl; exact hall p (List.mem_cons_self ..)
    · exact ih (fun q hq => hall q (List.mem_cons_of_mem _ hq)) hl

theorem lookupLogicalShape_pos {env : CoreShapeEnv}
    (hall : ∀ p ∈ env, logicalToDims? p.2.1 = some p.2.2)
    {v : ValueId} {logSh : List Nat} {d : TensorDims}
    (hl : lookupLogicalShape env v = some (logSh, d)) :
    0 < d.c ∧ 0 < d.h ∧ 0 < d.w :=
  logicalToDims_pos (lookupLogicalShape_ok hall hl)

theorem lookupLogicalShape_mem_id :
    ∀ {env : CoreShapeEnv} {v : ValueId} {logSh : List Nat} {d : TensorDims},
      lookupLogicalShape env v = some (logSh, d) → ∃ p ∈ env, p.1 = v
  | [], _, _, _, h => by cases h
  | p :: rest, v, logSh, d, h => by
    unfold lookupLogicalShape at h
    by_cases heq : p.1 == v
    · exact ⟨p, List.mem_cons_self .., beq_iff_eq.mp heq⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨q, hq, hqid⟩ := lookupLogicalShape_mem_id h
      exact ⟨q, List.mem_cons_of_mem _ hq, hqid⟩

theorem extractDagInputsLogical_props :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput} {shs : List (List Nat)},
      extractDagInputsLogical raw = some (inps, shs) →
      inps.length = raw.length ∧
      shs.length = inps.length ∧
      (inps.map (·.id)).Nodup ∧
      (∀ (i : Nat) (hi : i < inps.length) (hs : i < shs.length), logicalToDims? shs[i] = some inps[i].dims) ∧
      (∀ p ∈ dagInputLogicalShapeEnv inps shs, logicalToDims? p.2.1 = some p.2.2) ∧
      (∀ p ∈ dagInputLogicalShapeEnv inps shs, ∃ nm ty, (p.1, nm, ty) ∈ raw) ∧
      ∀ {env : Env UInt16}, inputShapesMatch env raw = true →
        ∀ v logSh d, lookupLogicalShape (dagInputLogicalShapeEnv inps shs) v = some (logSh, d) →
          ∃ t, env v = some t ∧ t.shape = logSh ∧ logicalToDims? t.shape = some d
  | [], _, _, h => by
    cases h
    refine ⟨rfl, rfl, List.nodup_nil, (fun _ hi _ => by cases hi), (fun _ hm => by cases hm),
      (fun _ hm => by cases hm), ?_⟩
    intro _ _ _ _ _ hl; cases hl
  | (id, nm, ty) :: rest, inps, shs, h => by
    unfold extractDagInputsLogical at h
    split at h
    · cases h
    · cases hd : logicalToDims? ty.shape.toList with
      | none => simp [hd] at h
      | some d =>
        cases hr : extractDagInputsLogical rest with
        | none => simp [hd, hr] at h
        | some pair =>
          rcases pair with ⟨inps', shs'⟩
          simp only [hd, hr] at h
          split at h
          · cases h
          · rename_i hnot
            cases h
            have ⟨hlen, hslen, hnd, hIdx, hEnvOk, hRaw, htyped⟩ := extractDagInputsLogical_props hr
            have hnotMem : id ∉ inps'.map (·.id) := by
              intro hmem
              rw [List.mem_map] at hmem
              rcases hmem with ⟨inp, hinp, hid⟩
              apply hnot
              rw [List.any_eq_true]
              exact ⟨inp, hinp, beq_iff_eq.mpr hid⟩
            refine ⟨by simp [hlen], by simp [hslen], List.nodup_cons.mpr ⟨hnotMem, hnd⟩, ?_, ?_, ?_, ?_⟩
            · intro i hi hs
              cases i with
              | zero => exact hd
              | succ k => exact hIdx k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hs)
            · intro p hm
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hd
              · exact hEnvOk p hm'
            · intro p hm
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact ⟨nm, ty, List.mem_cons_self ..⟩
              · obtain ⟨nm', ty', hm''⟩ := hRaw p hm'
                exact ⟨nm', ty', List.mem_cons_of_mem _ hm''⟩
            · intro env hm v logSh dv hl
              unfold inputShapesMatch at hm
              cases hev : env id with
              | none => simp [hev] at hm
              | some t0 =>
                simp only [hev, Bool.and_eq_true] at hm
                unfold dagInputLogicalShapeEnv lookupLogicalShape at hl
                by_cases heq : id == v
                · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hl
                  rcases hl with ⟨rfl, rfl⟩
                  have hv : id = v := beq_iff_eq.mp heq
                  subst hv
                  have htSh : t0.shape = ty.shape.toList := list_eq_of_beq hm.1
                  exact ⟨t0, hev, htSh, htSh.symm ▸ hd⟩
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hl
                  exact htyped hm.2 v logSh dv hl

theorem extractDagInputs_to_logical :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput},
      extractDagInputs raw = some inps →
      extractDagInputsLogical raw = some (inps, inps.map fun i => [1, i.dims.c, i.dims.h, i.dims.w])
  | [], _, h => by cases h; rfl
  | (id, nm, ty) :: rest, inps, h => by
    unfold extractDagInputs at h
    unfold extractDagInputsLogical
    split at h
    · cases h
    · rename_i hfp
      rw [ite_eq_right_of_eq_false (h := eq_false hfp)]
      cases hd : parseDims4D? ty.shape with
      | none => simp [hd] at h
      | some d =>
        have ⟨hsh, hpos⟩ := parseDims4D_props hd
        have hlog : logicalToDims? ty.shape.toList = some d := by rw [hsh]; exact logicalToDims_of_4D hpos
        cases hr : extractDagInputs rest with
        | none => simp [hd, hr] at h
        | some inps' =>
          simp only [hd, hr] at h
          rw [hlog, extractDagInputs_to_logical hr]
          dsimp only
          split at h
          · cases h
          · rename_i hnot
            rw [ite_eq_right_of_eq_false (h := eq_false hnot)]
            simp only [Option.some.injEq] at h ⊢
            subst h
            exact Prod.ext rfl (by simp [hsh])

-- ============================================================================
-- 3. CoreIR Evaluation Invariant vs `CoreDagDesc`
-- ============================================================================

@[expose] def CoreEnvTyped (sEnv : CoreShapeEnv) (cEnv : Env UInt16) : Prop :=
  ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
    ∃ t, cEnv v = some t ∧ t.shape = logSh ∧ logicalToDims? t.shape = some d

@[expose] def CoreConstEnvTyped (constEnv : CoreConstEnv) (cEnv : Env UInt16) : Prop :=
  ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
    ws.size = shapeProd sh ∧
    ∃ t, cEnv v = some t ∧ t.shape = sh ∧
      ∀ (idx : Fin (shapeProd t.shape)), t.data idx = ws.getD idx.val 0x0000

@[expose] def CoreConcatInputs (cEnv : Env UInt16) :
    List ValueId → List TensorDims → List ((d : TensorDims) × Tensor UInt16 d) → Prop
  | [], [], [] => True
  | v :: vs, d :: ds, ⟨d', t⟩ :: ts =>
    d' = d ∧
    (∃ (tVal : TensorVal UInt16) (hsh : logicalToDims? tVal.shape = some d'),
      cEnv v = some tVal ∧ ∀ ch r col, t ch r col = tensorValToTensorLogical d' tVal hsh ch r col) ∧
    CoreConcatInputs cEnv vs ds ts
  | _, _, _ => False

@[expose] def CoreNodeSatisfied (cEnvFinal : Env UInt16) : DagAneNode → Prop
  | .unary cIn cOut dims dagOp =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some dims)
      (hy : logicalToDims? tyVal.shape = some dims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin dims.c) (r : Fin dims.h) (col : Fin dims.w),
        tensorValToTensorLogical dims tyVal hy ch r col =
          evalDagUnaryOp dagOp (tensorValToTensorLogical dims txVal hx ch r col)
  | .binary cX cZ cOut xDims zDims outDims peBin rev =>
    rev = false ∧
    ∃ (txVal tzVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some xDims)
      (hz : logicalToDims? tzVal.shape = some zDims)
      (hy : logicalToDims? tyVal.shape = some outDims)
      (hbx : BcastValid xDims outDims)
      (hbz : BcastValid zDims outDims),
      cEnvFinal cX = some txVal ∧
      cEnvFinal cZ = some tzVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensorLogical outDims tyVal hy ch r col =
          peF16Binary (peBinOpToMachine peBin)
            ((tensorValToTensorLogical xDims txVal hx).bget hbx ch r col)
            ((tensorValToTensorLogical zDims tzVal hz).bget hbz ch r col)
  | .neConv cIn cOut inDims outDims kh kw sy sx pt pl isDw weights bias? act =>
    ∃ (effBias? : Option (Array UInt16)),
      effectiveConvBias? outDims.c bias? act = some effBias? ∧
      ∃ (txVal tyVal : TensorVal UInt16)
        (hx : logicalToDims? txVal.shape = some inDims)
        (hy : logicalToDims? tyVal.shape = some outDims),
        cEnvFinal cIn = some txVal ∧
        cEnvFinal cOut = some tyVal ∧
        ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
          let cinW := if isDw then 1 else inDims.c
          let taps := kh * kw
          let tx := tensorValToTensorLogical inDims txVal hx
          let readIn (c y x : Nat) : UInt16 :=
            if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
              tx ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
            else 0x0000
          let weightAt (oc ci tp : Nat) : UInt16 :=
            weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
          let biasAt (oc : Nat) : UInt16 :=
            match effBias? with
            | none => 0x0000
            | some b => b.getD oc 0x0000
          tensorValToTensorLogical outDims tyVal hy ch r col =
            act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw sy sx pt pl isDw
              readIn weightAt biasAt ch.val r.val col.val)
  | .pePool cIn cOut inDims outDims kh kw sy sx pt pl kind =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        let tx := tensorValToTensorLogical inDims txVal hx
        let readIn (c y x : Nat) : UInt16 :=
          if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            tx ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        tensorValToTensorLogical outDims tyVal hy ch r col =
          evalPePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
  | .nePool cIn cOut inDims outDims kh kw sy sx pt pl kind =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        let tx := tensorValToTensorLogical inDims txVal hx
        let readIn (c y x : Nat) : UInt16 :=
          if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            tx ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        tensorValToTensorLogical outDims tyVal hy ch r col =
          evalNePoolPixel inDims.h inDims.w kh kw sy sx pt pl kind readIn ch.val r.val col.val
  | .cSlice cIn cOut inDims outDims cStart =>
    ∃ (hH : outDims.h = inDims.h) (hW : outDims.w = inDims.w) (hCB : cStart + outDims.c ≤ inDims.c)
      (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensorLogical outDims tyVal hy ch r col =
          tensorValToTensorLogical inDims txVal hx ⟨cStart + ch.val, by omega⟩
            ⟨r.val, by omega⟩ ⟨col.val, by omega⟩
  | .cConcat cInIds cOut cInDims outDims =>
    ∃ (tyVal : TensorVal UInt16)
      (hy : logicalToDims? tyVal.shape = some outDims)
      (ts : List ((d : TensorDims) × Tensor UInt16 d)),
      cEnvFinal cOut = some tyVal ∧
      CoreConcatInputs cEnvFinal cInIds cInDims ts ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensorLogical outDims tyVal hy ch r col =
          evalConcatPixel outDims.h outDims.w ts ch.val r col
  | .peReduce cIn cOut inDims outDims rc rh kind =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensorLogical outDims tyVal hy ch r col =
          peReduceEvalTensor inDims outDims rc rh kind (tensorValToTensorLogical inDims txVal hx) ch r col
  | .neChannelReduce cIn cOut inDims outDims kind =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        let tx := tensorValToTensorLogical inDims txVal hx
        let readIn (c y x : Nat) : UInt16 :=
          if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            tx ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        tensorValToTensorLogical outDims tyVal hy ch r col =
          evalNeChannelReducePixel inDims.c kind readIn r.val col.val
  | .reshape cIn cOut inDims outDims applyNorm =>
    ReshapeSatisfied cEnvFinal cIn cOut inDims outDims applyNorm
  | .transpose cIn cOut inDims outDims perm =>
    TransposeSatisfied cEnvFinal cIn cOut inDims outDims perm
  | .matmulTr cIn cOut heads rows cols =>
    MatmulTrSatisfied cEnvFinal cIn cOut heads rows cols
  | .neMatmul cA cB cOut heads m k n m0 totalM scaleBits =>
    NeMatmulSatisfied cEnvFinal cA cB cOut heads m k n m0 totalM scaleBits
  | .matmulJoin cIns cOut heads totalM n sliceMs =>
    MatmulJoinSatisfied cEnvFinal cIns cOut heads totalM n sliceMs
  | .constAnchor cIn cOut inDims =>
    ∃ (hc : 0 < inDims.c) (hh : 0 < inDims.h) (hw : 0 < inDims.w)
      (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some { c := 1, h := 1, w := 1 }),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin 1) (r : Fin 1) (col : Fin 1),
        tensorValToTensorLogical { c := 1, h := 1, w := 1 } tyVal hy ch r col =
          neNorm (tensorValToTensorLogical inDims txVal hx ⟨0, hc⟩ ⟨0, hh⟩ ⟨0, hw⟩)
  | .slice4D cIn cOut inDims outDims c0 h0 w0 cStep hStep =>
    ∃ (hCB : c0 + (outDims.c - 1) * cStep < inDims.c)
      (hHB : h0 + (outDims.h - 1) * hStep < inDims.h)
      (hWB : w0 + outDims.w ≤ inDims.w)
      (txVal tyVal : TensorVal UInt16)
      (hx : logicalToDims? txVal.shape = some inDims)
      (hy : logicalToDims? tyVal.shape = some outDims),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        have hch : c0 + ch.val * cStep < inDims.c := by
          have hle : ch.val * cStep ≤ (outDims.c - 1) * cStep := Nat.mul_le_mul_right cStep (by omega)
          omega
        have hr : h0 + r.val * hStep < inDims.h := by
          have hle : r.val * hStep ≤ (outDims.h - 1) * hStep := Nat.mul_le_mul_right hStep (by omega)
          omega
        tensorValToTensorLogical outDims tyVal hy ch r col =
          tensorValToTensorLogical inDims txVal hx ⟨c0 + ch.val * cStep, hch⟩
            ⟨h0 + r.val * hStep, hr⟩ ⟨w0 + col.val, by omega⟩
  | .hwConcat cInIds cOut cInDims outDims axis =>
    ∃ (tyVal : TensorVal UInt16)
      (hy : logicalToDims? tyVal.shape = some outDims)
      (ts : List ((d : TensorDims) × Tensor UInt16 d)),
      cEnvFinal cOut = some tyVal ∧
      CoreConcatInputs cEnvFinal cInIds cInDims ts ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensorLogical outDims tyVal hy ch r col =
          evalHwConcatPixel axis outDims ts ch r col (if axis == 2 then r.val else col.val)

theorem flatIndex_4d (d : TensorDims) (ch r col : Nat) :
    flatIndex [1, d.c, d.h, d.w] [0, ch, r, col] = flatIdx4D d ch r col := by
  simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  rw [Nat.add_assoc]

theorem unflatten_flatIdx4D (d : TensorDims) (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    unflatten [1, d.c, d.h, d.w] (flatIdx4D d ch.val r.val col.val) = [0, ch.val, r.val, col.val] := by
  have hwPos : 0 < d.w := Nat.lt_of_le_of_lt (Nat.zero_le _) col.isLt
  have hhwPos : 0 < d.h * d.w := Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt) hwPos
  have hidxLt : flatIdx4D d ch.val r.val col.val < d.c * (d.h * d.w) := by
    have := flatIdx4D_lt d ch r col
    simpa [shapeProd, Nat.one_mul, Nat.mul_one] using this
  have hremLt : r.val * d.w + col.val < d.h * d.w := by
    have h1 : r.val * d.w + col.val < (r.val + 1) * d.w := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right d.w r.isLt)
  have hflatEq : flatIdx4D d ch.val r.val col.val = (r.val * d.w + col.val) + ch.val * (d.h * d.w) := by
    unfold flatIdx4D; rw [Nat.add_assoc, Nat.add_comm]
  have hdiv0 : flatIdx4D d ch.val r.val col.val / (d.c * (d.h * d.w)) = 0 := Nat.div_eq_of_lt hidxLt
  have hmod0 : flatIdx4D d ch.val r.val col.val % (d.c * (d.h * d.w)) = flatIdx4D d ch.val r.val col.val :=
    Nat.mod_eq_of_lt hidxLt
  have hdiv1 : flatIdx4D d ch.val r.val col.val / (d.h * d.w) = ch.val := by
    rw [hflatEq, Nat.add_mul_div_right _ _ hhwPos, Nat.div_eq_of_lt hremLt, Nat.zero_add]
  have hmod1 : flatIdx4D d ch.val r.val col.val % (d.h * d.w) = r.val * d.w + col.val := by
    rw [hflatEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremLt]
  have hdiv2 : (r.val * d.w + col.val) / d.w = r.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hwPos, Nat.div_eq_of_lt col.isLt, Nat.zero_add]
  have hmod2 : (r.val * d.w + col.val) % d.w = col.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt col.isLt]
  simp only [unflatten, shapeProd, Nat.mul_one, hdiv0, hmod0, hdiv1, hmod1, hdiv2, hmod2,
    Nat.div_one]

theorem flatIndex_2d (c ch : Nat) :
    flatIndex [1, c] [0, ch] = flatIdx4D { c := c, h := 1, w := 1 } ch 0 0 := by
  simp [flatIndex, shapeProd, flatIdx4D]

theorem flatIndex_3d (h0 m0 k0 bi mi ki : Nat) :
    flatIndex [h0, m0, k0] [bi, mi, ki] = flatIdx4D { c := h0 * m0, h := 1, w := k0 } (bi * m0 + mi) 0 ki := by
  simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  rw [← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul]

theorem unflatten_flatIdx4D_2d (c : Nat) (ch : Fin c) :
    unflatten [1, c] (flatIdx4D { c := c, h := 1, w := 1 } ch.val 0 0) = [0, ch.val] := by
  have hFlat : flatIdx4D { c := c, h := 1, w := 1 } ch.val 0 0 = ch.val := by
    simp [flatIdx4D]
  rw [hFlat]
  simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_one,
    Nat.div_eq_of_lt ch.isLt, Nat.mod_eq_of_lt ch.isLt]

theorem unflatten_flatIdx4D_3d (h0 m0 k0 : Nat) (ch : Fin (h0 * m0)) (col : Fin k0) :
    unflatten [h0, m0, k0] (flatIdx4D { c := h0 * m0, h := 1, w := k0 } ch.val 0 col.val) =
      [ch.val / m0, ch.val % m0, col.val] := by
  have hm0Pos : 0 < m0 := Nat.pos_of_ne_zero fun h => by have := ch.isLt; simp [h] at this
  have hk0Pos : 0 < k0 := Nat.lt_of_le_of_lt (Nat.zero_le _) col.isLt
  have hmkPos : 0 < m0 * k0 := Nat.mul_pos hm0Pos hk0Pos
  have hbi : ch.val / m0 < h0 := Nat.div_lt_of_lt_mul (Nat.mul_comm h0 m0 ▸ ch.isLt)
  have hmi : ch.val % m0 < m0 := Nat.mod_lt _ hm0Pos
  have hRec : ch.val / m0 * m0 + ch.val % m0 = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
  have hremLt : ch.val % m0 * k0 + col.val < m0 * k0 := by
    have h1 : (ch.val % m0 + 1) * k0 ≤ m0 * k0 := Nat.mul_le_mul_right k0 hmi
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hFlat : flatIdx4D { c := h0 * m0, h := 1, w := k0 } ch.val 0 col.val =
      (ch.val % m0 * k0 + col.val) + (ch.val / m0) * (m0 * k0) := by
    unfold flatIdx4D
    simp only [Nat.one_mul, Nat.zero_mul, Nat.add_zero]
    conv => lhs; rw [← hRec]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, Nat.add_comm (ch.val / m0 * (m0 * k0))]
  have hdiv0 : flatIdx4D { c := h0 * m0, h := 1, w := k0 } ch.val 0 col.val / (m0 * k0) = ch.val / m0 := by
    rw [hFlat, Nat.add_mul_div_right _ _ hmkPos, Nat.div_eq_of_lt hremLt, Nat.zero_add]
  have hmod0 : flatIdx4D { c := h0 * m0, h := 1, w := k0 } ch.val 0 col.val % (m0 * k0) = ch.val % m0 * k0 + col.val := by
    rw [hFlat, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hremLt]
  have hdiv1 : (ch.val % m0 * k0 + col.val) / k0 = ch.val % m0 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk0Pos, Nat.div_eq_of_lt col.isLt, Nat.zero_add]
  have hmod1 : (ch.val % m0 * k0 + col.val) % k0 = col.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt col.isLt]
  simp only [unflatten, shapeProd, Nat.mul_one, hdiv0, hmod0, hdiv1, hmod1, Nat.div_one]

/-- Pointwise correspondence between evaluated concat input `TensorVal`s, logical shape entries,
    and physical `Tensor`s. -/
@[expose] def ConcatValsMatch :
    List (TensorVal UInt16) → List (List Nat × TensorDims) → List ((d : TensorDims) × Tensor UInt16 d) → Prop
  | [], [], [] => True
  | tVal :: vals, (logSh, d) :: entries, ⟨d', t⟩ :: ts =>
    d' = d ∧ tVal.shape = logSh ∧
    (∃ hsh : logicalToDims? tVal.shape = some d',
      ∀ (ch : Fin d'.c) (r : Fin d'.h) (col : Fin d'.w),
        t ch r col = tensorValToTensorLogical d' tVal hsh ch r col) ∧
    ConcatValsMatch vals entries ts
  | _, _, _ => False

theorem lookupLogicalShapeList_base {sEnv : CoreShapeEnv} {cEnv : Env UInt16}
    (htyped : CoreEnvTyped sEnv cEnv) :
    ∀ {vs : List ValueId} {entries : List (List Nat × TensorDims)},
      lookupLogicalShapeList sEnv vs = some entries →
      (∀ v ∈ vs, (lookupLogicalShape sEnv v).isSome = true) ∧
      ∃ (vals : List (TensorVal UInt16)) (ts : List ((d : TensorDims) × Tensor UInt16 d)),
        lookupAll cEnv vs = some vals ∧
        CoreConcatInputs cEnv vs (entries.map Prod.snd) ts ∧
        ConcatValsMatch vals entries ts ∧
        vals.length = entries.length ∧
        (∀ (i : Nat) (hi1 : i < vals.length) (hi2 : i < entries.length),
          vals[i].shape = entries[i].1)
  | [], entries, hl => by
    cases hl
    exact ⟨(fun _ hm => by cases hm), [], [], rfl, trivial, trivial, rfl, fun _ h1 _ => by cases h1⟩
  | v :: vs, entries, hl => by
    unfold lookupLogicalShapeList at hl
    cases hv : lookupLogicalShape sEnv v with
    | none => simp [hv] at hl
    | some entry0 =>
      rcases entry0 with ⟨logSh0, d0⟩
      cases hrest : lookupLogicalShapeList sEnv vs with
      | none => simp [hv, hrest] at hl
      | some entriesRest =>
        simp only [hv, hrest, Option.some.injEq] at hl
        subst hl
        obtain ⟨tVal0, htEnv0, htSh0, htLog0⟩ := htyped v logSh0 d0 hv
        obtain ⟨hMemRest, valsRest, tsRest, hLuRest, hCciRest, hMatchRest, hLenRest, hShRest⟩ :=
          lookupLogicalShapeList_base htyped hrest
        refine ⟨?_, tVal0 :: valsRest, ⟨d0, tensorValToTensorLogical d0 tVal0 htLog0⟩ :: tsRest,
          by simp [lookupAll, htEnv0, hLuRest],
          ⟨rfl, ⟨tVal0, htLog0, htEnv0, fun _ _ _ => rfl⟩, hCciRest⟩,
          ⟨rfl, htSh0, ⟨htLog0, fun _ _ _ => rfl⟩, hMatchRest⟩,
          by simp [hLenRest],
          fun i hi1 hi2 => by
            cases i with
            | zero => exact htSh0
            | succ k => exact hShRest k (Nat.lt_of_succ_lt_succ hi1) (Nat.lt_of_succ_lt_succ hi2)⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · simp [hv]
        · exact hMemRest x hx'

private theorem logicalToDims_len4 {sh : List Nat} {d : TensorDims}
    (hlog : logicalToDims? sh = some d) (hlen : sh.length = 4) :
    sh = [1, d.c, d.h, d.w] := by
  unfold logicalToDims? at hlog
  split at hlog
  · split at hlog
    · simp only [Option.some.injEq] at hlog; subst hlog; rfl
    · cases hlog
  · simp at hlen
  · simp at hlen
  · cases hlog

private theorem logicalToDims_len2 {sh : List Nat} {d : TensorDims}
    (hlog : logicalToDims? sh = some d) (hlen : sh.length = 2) :
    sh = [1, d.c] ∧ d.h = 1 ∧ d.w = 1 := by
  unfold logicalToDims? at hlog
  split at hlog
  · simp at hlen
  · simp at hlen
  · split at hlog
    · simp only [Option.some.injEq] at hlog; subst hlog; exact ⟨rfl, rfl, rfl⟩
    · cases hlog
  · cases hlog

theorem concatValsMatch_4d_c :
    ∀ {vals : List (TensorVal UInt16)} {entries : List (List Nat × TensorDims)}
      {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      ConcatValsMatch vals entries ts →
      ∀ (hOut wOut ch : Nat) (r : Fin hOut) (col : Fin wOut),
        (∀ p ∈ entries, p.1.length = 4 ∧ p.2.h = hOut ∧ p.2.w = wOut) →
        ch < cConcatSumC (entries.map Prod.snd) →
        ∃ (srcT : TensorVal UInt16) (localAx : Nat)
          (hlt : flatIndex srcT.shape [0, localAx, r.val, col.val] < shapeProd srcT.shape),
          concatLookup 1 vals ch = some (srcT, localAx) ∧
          srcT.data ⟨flatIndex srcT.shape [0, localAx, r.val, col.val], hlt⟩ =
            evalConcatPixel hOut wOut ts ch r col
  | [], [], [], _, _, _, _, _, _, _, hch => by simp [cConcatSumC] at hch
  | tVal0 :: valsRest, (logSh0, d0) :: entriesRest, ⟨d0', t0⟩ :: tsRest,
    ⟨hd0Eq, htSh0, ⟨htLog0, htEq0⟩, hMatchRest⟩, hOut, wOut, ch, r, col, hAll, hch => by
    subst d0'
    have ⟨hLen0, hh0, hw0⟩ := hAll (logSh0, d0) (List.mem_cons_self ..)
    dsimp only at hLen0 hh0 hw0
    have htSh4D : tVal0.shape = [1, d0.c, d0.h, d0.w] :=
      logicalToDims_len4 htLog0 (by rw [htSh0]; exact hLen0)
    unfold concatLookup
    simp only [htSh4D, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    by_cases hlt0 : ch < d0.c
    · simp only [hlt0, ↓reduceIte]
      have hFlatEq : flatIndex [1, d0.c, d0.h, d0.w] [0, ch, r.val, col.val] =
          flatIdx4D d0 ch r.val col.val := flatIndex_4d d0 ch r.val col.val
      have hFlt : flatIndex tVal0.shape [0, ch, r.val, col.val] < shapeProd tVal0.shape := by
        rw [htSh4D, hFlatEq]
        exact flatIdx4D_lt d0 ⟨ch, hlt0⟩ ⟨r.val, hh0.symm ▸ r.isLt⟩ ⟨col.val, hw0.symm ▸ col.isLt⟩
      refine ⟨tVal0, ch, hFlt, rfl, ?_⟩
      unfold evalConcatPixel
      have hc : ch < d0.c ∧ d0.h = hOut ∧ d0.w = wOut := ⟨hlt0, hh0, hw0⟩
      rw [dite_eq_left_of_eq_true (eq_true hc), htEq0]
      dsimp only [tensorValToTensorLogical]
      congr 1; apply Fin.ext; dsimp only; rw [htSh4D, hFlatEq]
    · simp only [hlt0, ↓reduceIte]
      have hch' : ch - d0.c < cConcatSumC (entriesRest.map Prod.snd) := by simp [cConcatSumC] at hch; omega
      obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ :=
        concatValsMatch_4d_c hMatchRest hOut wOut (ch - d0.c) r col
          (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) hch'
      refine ⟨srcT, localAx, hlt, hCL, ?_⟩
      rw [hEq]
      have hc : ¬(ch < d0.c ∧ d0.h = hOut ∧ d0.w = wOut) := fun h => hlt0 h.1
      conv => rhs; unfold evalConcatPixel
      rw [dite_eq_right_of_eq_false (eq_false hc)]
  | [], _ :: _, _, h, _, _, _, _, _, _, _ | [], [], _ :: _, h, _, _, _, _, _, _, _
  | _ :: _, [], _, h, _, _, _, _, _, _, _ | _ :: _, _ :: _, [], h, _, _, _, _, _, _, _ => False.elim h

theorem concatValsMatch_2d_c :
    ∀ {vals : List (TensorVal UInt16)} {entries : List (List Nat × TensorDims)}
      {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      ConcatValsMatch vals entries ts →
      ∀ (ch : Nat) (r : Fin 1) (col : Fin 1),
        (∀ p ∈ entries, p.1.length = 2) →
        ch < cConcatSumC (entries.map Prod.snd) →
        ∃ (srcT : TensorVal UInt16) (localAx : Nat)
          (hlt : flatIndex srcT.shape [0, localAx] < shapeProd srcT.shape),
          concatLookup 1 vals ch = some (srcT, localAx) ∧
          srcT.data ⟨flatIndex srcT.shape [0, localAx], hlt⟩ =
            evalConcatPixel 1 1 ts ch r col
  | [], [], [], _, _, _, _, _, hch => by simp [cConcatSumC] at hch
  | tVal0 :: valsRest, (logSh0, d0) :: entriesRest, ⟨d0', t0⟩ :: tsRest,
    ⟨hd0Eq, htSh0, ⟨htLog0, htEq0⟩, hMatchRest⟩, ch, r, col, hAll, hch => by
    subst d0'
    have hLen0 : logSh0.length = 2 := hAll (logSh0, d0) (List.mem_cons_self ..)
    obtain ⟨htSh2D, hh0, hw0⟩ := logicalToDims_len2 htLog0 (by rw [htSh0]; exact hLen0)
    have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
    have hcol0 : col.val = 0 := Nat.lt_one_iff.mp col.isLt
    unfold concatLookup
    simp only [htSh2D, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    by_cases hlt0 : ch < d0.c
    · simp only [hlt0, ↓reduceIte]
      have hFlatEq : flatIndex [1, d0.c] [0, ch] = flatIdx4D d0 ch r.val col.val := by
        rw [hr0, hcol0, flatIndex_2d]; simp [flatIdx4D, hh0, hw0]
      have hFlt : flatIndex tVal0.shape [0, ch] < shapeProd tVal0.shape := by
        rw [htSh2D, hFlatEq, ← htSh2D]
        exact flatIdx4D_lt_of_logicalToDims htLog0 ⟨ch, hlt0⟩ ⟨r.val, hh0.symm ▸ r.isLt⟩ ⟨col.val, hw0.symm ▸ col.isLt⟩
      refine ⟨tVal0, ch, hFlt, rfl, ?_⟩
      unfold evalConcatPixel
      have hc : ch < d0.c ∧ d0.h = 1 ∧ d0.w = 1 := ⟨hlt0, hh0, hw0⟩
      rw [dite_eq_left_of_eq_true (eq_true hc), htEq0]
      dsimp only [tensorValToTensorLogical]
      congr 1; apply Fin.ext; dsimp only; rw [htSh2D, hFlatEq]
    · simp only [hlt0, ↓reduceIte]
      have hch' : ch - d0.c < cConcatSumC (entriesRest.map Prod.snd) := by simp [cConcatSumC] at hch; omega
      obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ :=
        concatValsMatch_2d_c hMatchRest (ch - d0.c) r col
          (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) hch'
      refine ⟨srcT, localAx, hlt, hCL, ?_⟩
      rw [hEq]
      have hc : ¬(ch < d0.c ∧ d0.h = 1 ∧ d0.w = 1) := fun h => hlt0 h.1
      conv => rhs; unfold evalConcatPixel
      rw [dite_eq_right_of_eq_false (eq_false hc)]
  | [], _ :: _, _, h, _, _, _, _, _ | [], [], _ :: _, h, _, _, _, _, _
  | _ :: _, [], _, h, _, _, _, _, _ | _ :: _, _ :: _, [], h, _, _, _, _, _ => False.elim h

theorem concatValsMatch_4d_hw :
    ∀ {vals : List (TensorVal UInt16)} {entries : List (List Nat × TensorDims)}
      {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      ConcatValsMatch vals entries ts →
      ∀ (axis : Nat) (outDims : TensorDims) (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w)
        (coord : Nat),
        (axis = 2 ∨ axis = 3) →
        (∀ p ∈ entries, p.1.length = 4 ∧ p.2.c = outDims.c ∧ (axis = 2 → p.2.w = outDims.w) ∧ (axis = 3 → p.2.h = outDims.h)) →
        coord < hwConcatSumAxis axis (entries.map Prod.snd) →
        ∃ (srcT : TensorVal UInt16) (localAx : Nat)
          (hlt : flatIndex srcT.shape (if axis == 2 then [0, ch.val, localAx, col.val] else [0, ch.val, r.val, localAx]) < shapeProd srcT.shape),
          concatLookup axis vals coord = some (srcT, localAx) ∧
          srcT.data ⟨flatIndex srcT.shape (if axis == 2 then [0, ch.val, localAx, col.val] else [0, ch.val, r.val, localAx]), hlt⟩ =
            evalHwConcatPixel axis outDims ts ch r col coord
  | [], [], [], _, _, _, _, _, _, _, _, _, hcoord => by simp [hwConcatSumAxis] at hcoord
  | tVal0 :: valsRest, (logSh0, d0) :: entriesRest, ⟨d0', t0⟩ :: tsRest,
    ⟨hd0Eq, htSh0, ⟨htLog0, htEq0⟩, hMatchRest⟩, axis, outDims, ch, r, col, coord, hAxis, hAll, hcoord => by
    subst d0'
    have ⟨hLen0, hc0, hw2, hh3⟩ := hAll (logSh0, d0) (List.mem_cons_self ..)
    dsimp only at hLen0 hc0 hw2 hh3
    have htSh4D : tVal0.shape = [1, d0.c, d0.h, d0.w] :=
      logicalToDims_len4 htLog0 (by rw [htSh0]; exact hLen0)
    rcases hAxis with rfl | rfl
    · have hw0 := hw2 rfl
      unfold concatLookup
      simp only [htSh4D, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        beq_self_eq_true, ↓reduceIte]
      by_cases hlt0 : coord < d0.h
      · simp only [hlt0, ↓reduceIte]
        have hFlatEq : flatIndex [1, d0.c, d0.h, d0.w] [0, ch.val, coord, col.val] =
            flatIdx4D d0 ch.val coord col.val := flatIndex_4d d0 ch.val coord col.val
        have hFlt : flatIndex tVal0.shape [0, ch.val, coord, col.val] < shapeProd tVal0.shape := by
          rw [htSh4D, hFlatEq]
          exact flatIdx4D_lt d0 ⟨ch.val, hc0.symm ▸ ch.isLt⟩ ⟨coord, hlt0⟩ ⟨col.val, hw0.symm ▸ col.isLt⟩
        refine ⟨tVal0, coord, hFlt, rfl, ?_⟩
        unfold evalHwConcatPixel
        have hc : coord < d0.h ∧ d0.c = outDims.c ∧ d0.w = outDims.w := ⟨hlt0, hc0, hw0⟩
        simp only [hc, and_self, ↓reduceDIte, htEq0]
        dsimp only [tensorValToTensorLogical]
        congr 1; apply Fin.ext; dsimp only; rw [htSh4D, hFlatEq]
      · simp only [hlt0, ↓reduceIte]
        have hcoord' : coord - d0.h < hwConcatSumAxis 2 (entriesRest.map Prod.snd) := by
          simp [hwConcatSumAxis] at hcoord; omega
        obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ :=
          concatValsMatch_4d_hw hMatchRest 2 outDims ch r col (coord - d0.h) (Or.inl rfl)
            (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) hcoord'
        simp only [beq_self_eq_true, ↓reduceIte] at hlt hEq
        refine ⟨srcT, localAx, hlt, hCL, ?_⟩
        rw [hEq]
        conv => rhs; unfold evalHwConcatPixel
        simp only [hlt0, false_and, ↓reduceDIte, ↓reduceIte]
    · have hh0 := hh3 rfl
      unfold concatLookup
      simp only [htSh4D, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
        show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt0 : coord < d0.w
      · simp only [hlt0, ↓reduceIte]
        have hFlatEq : flatIndex [1, d0.c, d0.h, d0.w] [0, ch.val, r.val, coord] =
            flatIdx4D d0 ch.val r.val coord := flatIndex_4d d0 ch.val r.val coord
        have hFlt : flatIndex tVal0.shape [0, ch.val, r.val, coord] < shapeProd tVal0.shape := by
          rw [htSh4D, hFlatEq]
          exact flatIdx4D_lt d0 ⟨ch.val, hc0.symm ▸ ch.isLt⟩ ⟨r.val, hh0.symm ▸ r.isLt⟩ ⟨coord, hlt0⟩
        refine ⟨tVal0, coord, hFlt, rfl, ?_⟩
        unfold evalHwConcatPixel
        have hc : coord < d0.w ∧ d0.c = outDims.c ∧ d0.h = outDims.h := ⟨hlt0, hc0, hh0⟩
        simp only [hc, and_self, ↓reduceDIte, htEq0]
        dsimp only [tensorValToTensorLogical]
        congr 1; apply Fin.ext; dsimp only; rw [htSh4D, hFlatEq]
      · simp only [hlt0, ↓reduceIte]
        have hcoord' : coord - d0.w < hwConcatSumAxis 3 (entriesRest.map Prod.snd) := by
          simp [hwConcatSumAxis] at hcoord; omega
        obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ :=
          concatValsMatch_4d_hw hMatchRest 3 outDims ch r col (coord - d0.w) (Or.inr rfl)
            (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) hcoord'
        simp only [show ((3 : Nat) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hlt hEq
        refine ⟨srcT, localAx, hlt, hCL, ?_⟩
        rw [hEq]
        conv => rhs; unfold evalHwConcatPixel
        simp only [show ((3 : Nat) = 2) = False by decide, hlt0, false_and, ↓reduceDIte, ↓reduceIte]
  | [], _ :: _, _, h, _, _, _, _, _, _, _, _, _ | [], [], _ :: _, h, _, _, _, _, _, _, _, _, _
  | _ :: _, [], _, h, _, _, _, _, _, _, _, _, _ | _ :: _, _ :: _, [], h, _, _, _, _, _, _, _, _, _ => False.elim h

theorem concatValsMatch_3d_w :
    ∀ {vals : List (TensorVal UInt16)} {entries : List (List Nat × TensorDims)}
      {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      ConcatValsMatch vals entries ts →
      ∀ (hO mO kO : Nat) (ch : Fin (hO * mO)) (r : Fin 1) (col : Fin kO) (coord : Nat),
        (∀ p ∈ entries, ∃ kI, p.1 = [hO, mO, kI] ∧ p.2 = { c := hO * mO, h := 1, w := kI }) →
        coord < hwConcatSumAxis 3 (entries.map Prod.snd) →
        ∃ (srcT : TensorVal UInt16) (localAx : Nat)
          (hlt : flatIndex srcT.shape [ch.val / mO, ch.val % mO, localAx] < shapeProd srcT.shape),
          concatLookup 2 vals coord = some (srcT, localAx) ∧
          srcT.data ⟨flatIndex srcT.shape [ch.val / mO, ch.val % mO, localAx], hlt⟩ =
            evalHwConcatPixel 3 { c := hO * mO, h := 1, w := kO } ts ch r col coord
  | [], [], [], _, _, _, _, _, _, _, _, _, hcoord => by simp [hwConcatSumAxis] at hcoord
  | tVal0 :: valsRest, (logSh0, d0) :: entriesRest, ⟨d0', t0⟩ :: tsRest,
    ⟨hd0Eq, htSh0, ⟨htLog0, htEq0⟩, hMatchRest⟩, hO, mO, kO, ch, r, col, coord, hAll, hcoord => by
    subst d0'
    obtain ⟨k0, hLog0, hd0Eq⟩ := hAll (logSh0, d0) (List.mem_cons_self ..)
    dsimp only at hLog0 hd0Eq
    have htSh3D : tVal0.shape = [hO, mO, k0] := htSh0.trans hLog0
    have hm0Pos : 0 < mO := Nat.pos_of_ne_zero fun h => by have := ch.isLt; simp [h] at this
    have hRec : ch.val / mO * mO + ch.val % mO = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
    have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
    unfold concatLookup
    simp only [htSh3D, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
    by_cases hlt0 : coord < k0
    · simp only [hlt0, ↓reduceIte]
      have hFlatEq : flatIndex [hO, mO, k0] [ch.val / mO, ch.val % mO, coord] =
          flatIdx4D d0 ch.val r.val coord := by
        rw [flatIndex_3d, hRec, hr0, hd0Eq]
      have hFlt : flatIndex tVal0.shape [ch.val / mO, ch.val % mO, coord] < shapeProd tVal0.shape := by
        rw [htSh3D, hFlatEq, ← htSh3D]
        exact flatIdx4D_lt_of_logicalToDims htLog0 ⟨ch.val, hd0Eq ▸ ch.isLt⟩
          ⟨r.val, hd0Eq ▸ r.isLt⟩ ⟨coord, hd0Eq ▸ hlt0⟩
      refine ⟨tVal0, coord, hFlt, rfl, ?_⟩
      unfold evalHwConcatPixel
      have hc : coord < d0.w ∧ d0.c = hO * mO ∧ d0.h = 1 := ⟨hd0Eq ▸ hlt0, by rw [hd0Eq], by rw [hd0Eq]⟩
      simp only [show ((3 : Nat) = 2) = False by decide, hc, and_self, ↓reduceIte, ↓reduceDIte, htEq0]
      dsimp only [tensorValToTensorLogical]
      congr 1; apply Fin.ext; dsimp only; rw [htSh3D, hFlatEq]
    · simp only [hlt0, ↓reduceIte]
      have hcoord' : coord - k0 < hwConcatSumAxis 3 (entriesRest.map Prod.snd) := by
        simp [hwConcatSumAxis, hd0Eq] at hcoord; omega
      obtain ⟨srcT, localAx, hlt, hCL, hEq⟩ :=
        concatValsMatch_3d_w hMatchRest hO mO kO ch r col (coord - k0)
          (fun p hp => hAll p (List.mem_cons_of_mem _ hp)) hcoord'
      refine ⟨srcT, localAx, hlt, hCL, ?_⟩
      rw [hEq]
      conv => rhs; unfold evalHwConcatPixel
      have hW0 : d0.w = k0 := by rw [hd0Eq]
      simp only [show ((3 : Nat) = 2) = False by decide, hW0, hlt0, false_and, ↓reduceIte, ↓reduceDIte]
  | [], _ :: _, _, h, _, _, _, _, _, _, _, _, _ | [], [], _ :: _, h, _, _, _, _, _, _, _, _, _
  | _ :: _, [], _, h, _, _, _, _, _, _, _, _, _ | _ :: _, _ :: _, [], h, _, _, _, _, _, _, _, _, _ => False.elim h

theorem coreConcatInputs_of_agree {cEnv1 cEnv2 : Env UInt16} :
    ∀ {vs : List ValueId} {ds : List TensorDims} {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      CoreConcatInputs cEnv1 vs ds ts →
      (∀ v ∈ vs, cEnv2 v = cEnv1 v) →
      CoreConcatInputs cEnv2 vs ds ts
  | [], [], [], _, _ => trivial
  | v :: _, _ :: _, ⟨_, _⟩ :: _, ⟨hd, ⟨tVal, hsh, h1, hEq⟩, hRest⟩, hAgree =>
    ⟨hd, ⟨tVal, hsh, (hAgree v (List.mem_cons_self ..)).trans h1, hEq⟩,
      coreConcatInputs_of_agree hRest (fun x hx => hAgree x (List.mem_cons_of_mem _ hx))⟩
  | [], _ :: _, _, h, _ | [], [], _ :: _, h, _ | _ :: _, [], _, h, _ | _ :: _, _ :: _, [], h, _ => False.elim h

private theorem shapeProd_4d_eq (a b c d : Nat) :
    shapeProd [a, b, c, d] = a * (b * (c * d)) := by
  simp [shapeProd, Nat.mul_one]

theorem shapeProd_1d_eq (a : Nat) : shapeProd [a] = a := by
  simp [shapeProd, Nat.mul_one]

theorem conv_weight_idx_lt {cout cinW kh kw oc ci tp : Nat}
    (hoc : oc < cout) (hci : ci < cinW) (htp : tp < kh * kw) :
    (oc * cinW + ci) * (kh * kw) + tp < shapeProd [cout, cinW, kh, kw] := by
  rw [shapeProd_4d_eq]
  have h1 : (oc * cinW + ci) * (kh * kw) + tp < (oc * cinW + ci + 1) * (kh * kw) := by
    rw [Nat.add_mul (oc * cinW + ci) 1 (kh * kw), Nat.one_mul]; omega
  have h2 : oc * cinW + ci + 1 ≤ (oc + 1) * cinW := by
    rw [Nat.add_mul oc 1 cinW, Nat.one_mul]; omega
  have h3 : (oc + 1) * cinW ≤ cout * cinW := Nat.mul_le_mul_right cinW hoc
  have h4 : (oc * cinW + ci + 1) * (kh * kw) ≤ (cout * cinW) * (kh * kw) :=
    Nat.mul_le_mul_right (kh * kw) (Nat.le_trans h2 h3)
  rw [Nat.mul_assoc] at h4
  omega

theorem constPayloadToF16Words?_size {p : ConstPayload} {dt : DType} {nElems : Nat}
    {ws : Array UInt16} (h : constPayloadToF16Words? p dt nElems = some ws) :
    ws.size = nElems := by
  unfold constPayloadToF16Words? at h
  cases p with
  | fp16 bytes =>
    cases dt with
    | fp16 =>
      dsimp only at h
      split at h
      · rename_i hsz
        simp only [Option.some.injEq] at h; subst h
        have hsz' : bytes.size = 2 * nElems := beq_iff_eq.mp hsz
        simp only [f16BytesToWords, Array.size_ofFn, hsz']; omega
      · cases h
    | _ => simp at h
  | f32 vals =>
    cases dt with
    | f32 =>
      dsimp only at h
      split at h
      · cases h
      · split at h
        · split at h
          · rename_i bytes _ hsz
            simp only [Option.some.injEq] at h; subst h
            have hsz' : bytes.size = 2 * nElems := beq_iff_eq.mp hsz
            simp only [f16BytesToWords, Array.size_ofFn, hsz']; omega
          · cases h
        · cases h
    | _ => simp at h
  | _ => cases dt <;> simp at h

theorem tensorValToTensor_tensorToTensorVal (d : TensorDims) (t : Tensor UInt16 d) :
    tensorValToTensor d (tensorToTensorVal d t) rfl = t := by
  funext ch r col
  exact tensorToTensorVal_data_flatIdx4D d t ch r col

private theorem maxValIdList_ge : ∀ {vs : List ValueId} {v : ValueId}, v ∈ vs → v ≤ maxValIdList vs
  | [], _, h => by cases h
  | w :: ws, v, h => by
    unfold maxValIdList
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (maxValIdList_ge hm) (Nat.le_max_right _ _)

theorem maxGraphNodeValueId_ge_out {nd : IRNode CoreOp} {v : ValueId} {ty : TensorType}
    (h : (v, ty) ∈ nd.outputs.toList) : v ≤ maxGraphNodeValueId nd := by
  unfold maxGraphNodeValueId
  exact Nat.le_trans (maxValIdList_ge (List.mem_map.mpr ⟨(v, ty), h, rfl⟩)) (Nat.le_max_right _ _)

private theorem maxGraphNodesValueId_ge :
    ∀ {nds : List (IRNode CoreOp)} {nd : IRNode CoreOp}, nd ∈ nds → maxGraphNodeValueId nd ≤ maxGraphNodesValueId nds
  | [], _, h => by cases h
  | x :: xs, nd, h => by
    unfold maxGraphNodesValueId
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (maxGraphNodesValueId_ge hm) (Nat.le_max_right _ _)

theorem maxGraphValueId_ge_input {g : SSAGraph CoreOp} {v : ValueId} {nm : String} {ty : TensorType}
    (h : (v, nm, ty) ∈ g.inputs.toList) : v ≤ maxGraphValueId g := by
  unfold maxGraphValueId
  exact Nat.le_trans (maxValIdList_ge (List.mem_map.mpr ⟨(v, nm, ty), h, rfl⟩)) (Nat.le_max_left _ _)

theorem maxGraphValueId_ge_node {g : SSAGraph CoreOp} {nd : IRNode CoreOp}
    (h : nd ∈ g.nodes.toList) : maxGraphNodeValueId nd ≤ maxGraphValueId g := by
  unfold maxGraphValueId
  exact Nat.le_trans (maxGraphNodesValueId_ge h) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))

theorem maxGraphValueId_ge_output {g : SSAGraph CoreOp} {v : ValueId}
    (h : v ∈ g.outputs.toList) : v ≤ maxGraphValueId g := by
  unfold maxGraphValueId
  exact Nat.le_trans (maxValIdList_ge h) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

theorem lookupShape_mem_id :
    ∀ {env : List (ValueId × TensorDims)} {v : ValueId} {d : TensorDims},
      lookupShape env v = some d → ∃ p ∈ env, p.1 = v
  | [], _, _, h => by cases h
  | p :: rest, v, d, h => by
    unfold lookupShape at h
    by_cases heq : p.1 == v
    · exact ⟨p, List.mem_cons_self .., beq_iff_eq.mp heq⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨q, hq, hqid⟩ := lookupShape_mem_id h
      exact ⟨q, List.mem_cons_of_mem _ hq, hqid⟩

theorem extractDagInputs_mem_raw :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput},
      extractDagInputs raw = some inps →
      ∀ inp ∈ inps, ∃ nm ty, (inp.id, nm, ty) ∈ raw
  | [], _, h => by cases h; intro _ hm; cases hm
  | (id, nm, ty) :: rest, inps, h => by
    unfold extractDagInputs at h
    split at h
    · cases h
    · cases hd : parseDims4D? ty.shape with
      | none => simp [hd] at h
      | some d =>
        cases hr : extractDagInputs rest with
        | none => simp [hd, hr] at h
        | some inps' =>
          simp only [hd, hr] at h
          split at h
          · cases h
          · cases h
            intro inp hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact ⟨nm, ty, List.mem_cons_self ..⟩
            · obtain ⟨nm', ty', hm''⟩ := extractDagInputs_mem_raw hr inp hm'
              exact ⟨nm', ty', List.mem_cons_of_mem _ hm''⟩

theorem extractDagInputsLogical_mem_raw :
    ∀ {raw : List (ValueId × String × TensorType)} {inps : List DagAneInput} {shs : List (List Nat)},
      extractDagInputsLogical raw = some (inps, shs) →
      ∀ inp ∈ inps, ∃ nm ty, (inp.id, nm, ty) ∈ raw
  | [], _, _, h => by cases h; intro _ hm; cases hm
  | (id, nm, ty) :: rest, inps, shs, h => by
    unfold extractDagInputsLogical at h
    split at h
    · cases h
    · cases hd : logicalToDims? ty.shape.toList with
      | none => simp [hd] at h
      | some d =>
        cases hr : extractDagInputsLogical rest with
        | none => simp [hd, hr] at h
        | some res' =>
          rcases res' with ⟨inps', shs'⟩
          simp only [hd, hr] at h
          split at h
          · cases h
          · cases h
            intro inp hm
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact ⟨nm, ty, List.mem_cons_self ..⟩
            · obtain ⟨nm', ty', hm''⟩ := extractDagInputsLogical_mem_raw hr inp hm'
              exact ⟨nm', ty', List.mem_cons_of_mem _ hm''⟩

theorem coreNodeSatisfied_of_agree {cEnv1 cEnv2 : Env UInt16} {cn : DagAneNode}
    (hsat : CoreNodeSatisfied cEnv1 cn)
    (hOut : cEnv2 cn.outId = cEnv1 cn.outId)
    (hIn : ∀ v ∈ cn.inIds, cEnv2 v = cEnv1 v) :
    CoreNodeSatisfied cEnv2 cn := by
  cases cn with
  | unary cIn cOut dims dagOp =>
    rcases hsat with ⟨txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2
  | binary cX cZ cOut xDims zDims outDims peBin rev =>
    rcases hsat with ⟨hrev, txVal, tzVal, tyVal, hx, hz, hy, hbx, hbz, h1, h2, h3, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨hrev, txVal, tzVal, tyVal, hx, hz, hy, hbx, hbz, ?_, ?_, ?_, heq⟩
    · rw [hIn cX (by simp [DagAneNode.inIds])]; exact h1
    · rw [hIn cZ (by simp [DagAneNode.inIds])]; exact h2
    · rw [hOut]; exact h3
  | neConv cIn cOut inDims outDims kh kw sy sx pt pl isDw weights bias? act =>
    rcases hsat with ⟨effBias?, hEff, txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨effBias?, hEff, txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2
  | pePool cIn cOut inDims outDims kh kw sy sx pt pl kind =>
    rcases hsat with ⟨txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2
  | nePool cIn cOut inDims outDims kh kw sy sx pt pl kind =>
    rcases hsat with ⟨txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2
  | cSlice cIn cOut inDims outDims cStart =>
    rcases hsat with ⟨hh, hw, hcb, txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨hh, hw, hcb, txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2
  | cConcat cInIds cOut cInDims outDims =>
    rcases hsat with ⟨tyVal, hy, ts, hOut1, hCci, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨tyVal, hy, ts, by rw [hOut]; exact hOut1, coreConcatInputs_of_agree hCci (fun v hv => hIn v hv), heq⟩
  | peReduce cIn cOut inDims outDims rc rh kind =>
    rcases hsat with ⟨txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2
  | neChannelReduce cIn cOut inDims outDims kind =>
    rcases hsat with ⟨txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2
  | reshape cIn cOut inDims outDims applyNorm =>
    exact matmulSubNodeSatisfied_of_agree (cn := .reshape cIn cOut inDims outDims applyNorm) hsat hOut hIn
  | transpose cIn cOut inDims outDims perm =>
    rcases hsat with ⟨txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    exact ⟨txVal, tyVal, hx, hy,
      by rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1, by rw [hOut]; exact h2, heq⟩
  | matmulTr cIn cOut heads rows cols =>
    exact matmulSubNodeSatisfied_of_agree (cn := .matmulTr cIn cOut heads rows cols) hsat hOut hIn
  | neMatmul cA cB cOut heads m k n m0 totalM scaleBits =>
    exact matmulSubNodeSatisfied_of_agree (cn := .neMatmul cA cB cOut heads m k n m0 totalM scaleBits) hsat hOut hIn
  | matmulJoin cIns cOut heads totalM n sliceMs =>
    exact matmulSubNodeSatisfied_of_agree (cn := .matmulJoin cIns cOut heads totalM n sliceMs) hsat hOut hIn
  | constAnchor cIn cOut inDims =>
    rcases hsat with ⟨hc, hh, hw, txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨hc, hh, hw, txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2
  | slice4D cIn cOut inDims outDims c0 h0 w0 cStep hStep =>
    rcases hsat with ⟨hcb, hhb, hwb, txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨hcb, hhb, hwb, txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2
  | hwConcat cInIds cOut cInDims outDims axis =>
    rcases hsat with ⟨tyVal, hy, ts, hOut1, hCci, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨tyVal, hy, ts, by rw [hOut]; exact hOut1, coreConcatInputs_of_agree hCci (fun v hv => hIn v hv), heq⟩

-- ============================================================================
-- 4. Alias Environment Invariant, Extensionality & Op-Validity Helpers
-- ============================================================================

/-- Invariant on `CoreAliasEnv` threaded through `extractCoreDagNodes`:
    every aliased key is bound in `sEnv`, and for every `v` bound in `sEnv` with physical
    `TensorDims` `d`, `resolveAlias aEnv v` is bound in `sEnv` with the SAME physical `d`
    and pixel-for-pixel identical `Tensor UInt16 d` in `cEnv` (allowing cross-rank no-op
    reshapes such as `[1, C] ↔ [1, C, 1, 1]` and `[H, M, K] ↔ [1, H*M, 1, K]`). -/
@[expose] def CoreAliasEnvValid (sEnv : CoreShapeEnv) (aEnv : CoreAliasEnv)
    (cEnv : Env UInt16) : Prop :=
  (∀ p ∈ aEnv, (lookupLogicalShape sEnv p.1).isSome = true) ∧
  ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
    ∃ rLogSh, lookupLogicalShape sEnv (resolveAlias aEnv v) = some (rLogSh, d) ∧
      ∀ (txVal : TensorVal UInt16) (hx : logicalToDims? txVal.shape = some d),
        cEnv v = some txVal →
        ∃ (rxVal : TensorVal UInt16) (hrx : logicalToDims? rxVal.shape = some d),
          cEnv (resolveAlias aEnv v) = some rxVal ∧
          ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
            tensorValToTensorLogical d rxVal hrx ch r col =
              tensorValToTensorLogical d txVal hx ch r col

theorem coreAliasEnvValid_nil (sEnv : CoreShapeEnv) (cEnv : Env UInt16) :
    CoreAliasEnvValid sEnv [] cEnv :=
  ⟨fun _ h => (by cases h), fun _ logSh _ hl => ⟨logSh, hl, fun txVal hx hEnv => ⟨txVal, hx, hEnv, fun _ _ _ => rfl⟩⟩⟩

theorem resolveAlias_fresh {sEnv : CoreShapeEnv} {aEnv : CoreAliasEnv} {outId : ValueId}
    (hKeys : ∀ p ∈ aEnv, (lookupLogicalShape sEnv p.1).isSome = true)
    (hFresh : lookupLogicalShape sEnv outId = none) :
    resolveAlias aEnv outId = outId := by
  induction aEnv with
  | nil => rfl
  | cons p rest ih =>
    unfold resolveAlias
    have hne : (p.1 == outId) = false := by
      cases hb : (p.1 == outId) with
      | false => rfl
      | true =>
        have heq := beq_iff_eq.mp hb
        have hsome := hKeys p (List.mem_cons_self ..)
        rw [heq, hFresh] at hsome; cases hsome
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun q hq => hKeys q (List.mem_cons_of_mem _ hq))

theorem coreAliasEnvValid_const {sEnv : CoreShapeEnv} {aEnv : CoreAliasEnv}
    {cEnv : Env UInt16} {outId : ValueId} {tyVal : TensorVal UInt16}
    (hAlias : CoreAliasEnvValid sEnv aEnv cEnv)
    (hPresS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v) :
    CoreAliasEnvValid sEnv aEnv (Env.set cEnv outId tyVal) := by
  refine ⟨hAlias.1, fun v logSh d hlv => ?_⟩
  obtain ⟨rLogSh, hRSh, hREnv⟩ := hAlias.2 v logSh d hlv
  refine ⟨rLogSh, hRSh, fun txVal hx hEnv => ?_⟩
  rw [hPresS v logSh d hlv] at hEnv
  obtain ⟨rxVal, hrx, hRE, hPix⟩ := hREnv txVal hx hEnv
  exact ⟨rxVal, hrx, (hPresS _ rLogSh d hRSh).trans hRE, hPix⟩

theorem coreAliasEnvValid_step {sEnv : CoreShapeEnv} {aEnv : CoreAliasEnv}
    {cEnv : Env UInt16} {outId : ValueId} {outLog : List Nat} {outDims : TensorDims} {tyVal : TensorVal UInt16}
    (hAlias : CoreAliasEnvValid sEnv aEnv cEnv)
    (hFresh : lookupLogicalShape sEnv outId = none)
    (hPresS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v)
    (hPresShape : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
      lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d)) :
    CoreAliasEnvValid ((outId, outLog, outDims) :: sEnv) aEnv (Env.set cEnv outId tyVal) := by
  refine ⟨fun p hp => ?_, fun v logSh d hlv => ?_⟩
  · have hs := hAlias.1 p hp
    cases hl : lookupLogicalShape sEnv p.1 with
    | none => simp [hl] at hs
    | some entry => rw [hPresShape p.1 entry.1 entry.2 hl]; rfl
  · unfold lookupLogicalShape at hlv
    by_cases heq : outId == v
    · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
      have hvEq : v = outId := (beq_iff_eq.mp heq).symm
      rcases hlv with ⟨rfl, rfl⟩; subst hvEq
      rw [resolveAlias_fresh hAlias.1 hFresh]
      exact ⟨outLog, by simp [lookupLogicalShape], fun txVal hx hEnv => ⟨txVal, hx, hEnv, fun _ _ _ => rfl⟩⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
      obtain ⟨rLogSh, hRSh, hREnv⟩ := hAlias.2 v logSh d hlv
      refine ⟨rLogSh, hPresShape _ rLogSh d hRSh, fun txVal hx hEnv => ?_⟩
      rw [hPresS v logSh d hlv] at hEnv
      obtain ⟨rxVal, hrx, hRE, hPix⟩ := hREnv txVal hx hEnv
      exact ⟨rxVal, hrx, (hPresS _ rLogSh d hRSh).trans hRE, hPix⟩

theorem coreAliasEnvValid_alias {sEnv : CoreShapeEnv} {aEnv : CoreAliasEnv}
    {cEnv : Env UInt16} {inId outId : ValueId} {inLog outLog : List Nat} {outDims : TensorDims}
    {txVal tyVal : TensorVal UInt16}
    (hAlias : CoreAliasEnvValid sEnv aEnv cEnv)
    (hInSh : lookupLogicalShape sEnv inId = some (inLog, outDims))
    (hInEnv : cEnv inId = some txVal)
    (hInLog : logicalToDims? txVal.shape = some outDims)
    (hOutLog : logicalToDims? tyVal.shape = some outDims)
    (hPix : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      tensorValToTensorLogical outDims tyVal hOutLog ch r col =
        tensorValToTensorLogical outDims txVal hInLog ch r col)
    (hPresS : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) → Env.set cEnv outId tyVal v = cEnv v)
    (hPresShape : ∀ v logSh d, lookupLogicalShape sEnv v = some (logSh, d) →
      lookupLogicalShape ((outId, outLog, outDims) :: sEnv) v = some (logSh, d)) :
    CoreAliasEnvValid ((outId, outLog, outDims) :: sEnv) ((outId, resolveAlias aEnv inId) :: aEnv)
      (Env.set cEnv outId tyVal) := by
  refine ⟨fun p hp => ?_, fun v logSh d hlv => ?_⟩
  · rcases List.mem_cons.mp hp with rfl | hp'
    · simp [lookupLogicalShape]
    · have hs := hAlias.1 p hp'
      cases hl : lookupLogicalShape sEnv p.1 with
      | none => simp [hl] at hs
      | some entry => rw [hPresShape p.1 entry.1 entry.2 hl]; rfl
  · unfold lookupLogicalShape at hlv
    by_cases heq : outId == v
    · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
      have hvEq : v = outId := (beq_iff_eq.mp heq).symm
      rcases hlv with ⟨rfl, rfl⟩; subst hvEq
      simp only [resolveAlias, beq_self_eq_true, ↓reduceIte]
      obtain ⟨rLogSh, hRInSh, hRInEnv⟩ := hAlias.2 inId inLog outDims hInSh
      refine ⟨rLogSh, hPresShape _ rLogSh outDims hRInSh, fun tyVal' hty' hEnv' => ?_⟩
      simp only [Env.set, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hEnv'
      subst hEnv'
      obtain ⟨rxVal, hrx, hRE, hRPix⟩ := hRInEnv txVal hInLog hInEnv
      exact ⟨rxVal, hrx, (hPresS _ rLogSh outDims hRInSh).trans hRE, fun ch r col =>
        (hRPix ch r col).trans (hPix ch r col).symm⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
      simp only [resolveAlias, heq, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨rLogSh, hRSh, hREnv⟩ := hAlias.2 v logSh d hlv
      refine ⟨rLogSh, hPresShape _ rLogSh d hRSh, fun txVal' hx' hEnv' => ?_⟩
      rw [hPresS v logSh d hlv] at hEnv'
      obtain ⟨rxVal, hrx, hRE, hRPix⟩ := hREnv txVal' hx' hEnv'
      exact ⟨rxVal, hrx, (hPresS _ rLogSh d hRSh).trans hRE, hRPix⟩

theorem tensorVal_eq_of_4d_pixel_eq {d : TensorDims} {t1 t2 : TensorVal UInt16}
    (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w)
    (h1 : t1.shape = [1, d.c, d.h, d.w])
    (h2 : t2.shape = [1, d.c, d.h, d.w])
    (hPix : ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
      tensorValToTensor d t1 h1 ch r col = tensorValToTensor d t2 h2 ch r col) :
    t1 = t2 := by
  cases t1 with | mk sh1 d1 =>
  cases t2 with | mk sh2 d2 =>
  dsimp only at h1 h2 hPix
  subst h1
  have hsh : sh2 = [1, d.c, d.h, d.w] := h2
  subst hsh
  congr 1
  funext idx
  have hHwPos : 0 < d.h * d.w := Nat.mul_pos hPos.2.1 hPos.2.2
  have hIdxLt : idx.val < d.c * (d.h * d.w) :=
    Nat.lt_of_lt_of_eq idx.isLt (shapeProd_dimsToShape4D d)
  let ch : Fin d.c := ⟨idx.val / (d.h * d.w), Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let r : Fin d.h := ⟨(idx.val % (d.h * d.w)) / d.w,
    Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq (Nat.mod_lt _ hHwPos) (Nat.mul_comm d.h d.w))⟩
  let col : Fin d.w := ⟨(idx.val % (d.h * d.w)) % d.w, Nat.mod_lt _ hPos.2.2⟩
  have hRecomb : flatIdx4D d ch.val r.val col.val = idx.val :=
    flatIdx4D_recomb d hPos hIdxLt
  have hP := hPix ch r col
  dsimp only [tensorValToTensor] at hP
  have hFinEq : (⟨flatIdx4D d ch.val r.val col.val, flatIdx4D_lt d ch r col⟩ :
      Fin (shapeProd [1, d.c, d.h, d.w])) = idx := Fin.ext hRecomb
  rw [hFinEq] at hP
  exact hP

theorem coreConcatInputs_resolveAlias {sEnv : CoreShapeEnv} {aEnv : CoreAliasEnv}
    {cEnv : Env UInt16} (hAlias : CoreAliasEnvValid sEnv aEnv cEnv) :
    ∀ {vs : List ValueId} {entries : List (List Nat × TensorDims)} {ts : List ((d : TensorDims) × Tensor UInt16 d)},
      lookupLogicalShapeList sEnv vs = some entries →
      CoreConcatInputs cEnv vs (entries.map Prod.snd) ts →
      CoreConcatInputs cEnv (vs.map (resolveAlias aEnv)) (entries.map Prod.snd) ts ∧
      (∀ v ∈ vs.map (resolveAlias aEnv), (lookupLogicalShape sEnv v).isSome = true)
  | [], [], [], _, _ => ⟨trivial, fun _ h => by cases h⟩
  | v :: vs, (logSh, d) :: entries, ⟨d', t⟩ :: ts, hLu, ⟨hdEq, ⟨tVal, hsh, hEnv, hEq⟩, hRest⟩ => by
    unfold lookupLogicalShapeList at hLu
    cases hv : lookupLogicalShape sEnv v with
    | none => simp [hv] at hLu
    | some entry0 =>
      rcases entry0 with ⟨logSh0, dv⟩
      cases hr : lookupLogicalShapeList sEnv vs with
      | none => simp [hv, hr] at hLu
      | some entries' =>
        simp only [hv, hr, Option.some.injEq, List.cons.injEq, Prod.mk.injEq] at hLu
        rcases hLu with ⟨⟨rfl, rfl⟩, rfl⟩
        have hdEq' : d' = dv := hdEq
        subst hdEq'
        obtain ⟨rLogSh, hRSh, hREnv⟩ := hAlias.2 v logSh0 d' hv
        obtain ⟨rxVal, hrx, hRE, hRPix⟩ := hREnv tVal hsh hEnv
        obtain ⟨hCciRest, hMemRest⟩ := coreConcatInputs_resolveAlias hAlias hr hRest
        refine ⟨⟨rfl, ⟨rxVal, hrx, hRE, fun ch r col => (hEq ch r col).trans (hRPix ch r col).symm⟩, hCciRest⟩,
          fun w hw => ?_⟩
        simp only [List.map_cons, List.mem_cons] at hw
        rcases hw with rfl | hw'
        · simp [hRSh]
        · exact hMemRest w hw'
  | [], _ :: _, _, hLu, _ => by cases hLu
  | _ :: _, [], _, hLu, _ => by
    unfold lookupLogicalShapeList at hLu
    split at hLu <;> cases hLu
  | [], [], _ :: _, _, hCci | _ :: _, _ :: _, [], _, hCci => False.elim hCci

private theorem floatToFiniteNormF16?_valid {v : Float} {lbl : String} {h : UInt16}
    (heq : floatToFiniteNormF16? v lbl = some h) :
    isFiniteNormF16 h = true := by
  unfold floatToFiniteNormF16? at heq
  cases hf : floatToFiniteF16? v lbl with
  | error _ => simp [hf] at heq
  | ok u =>
    simp only [hf] at heq
    split at heq
    · rename_i hok; cases heq; exact hok
    · cases heq

theorem extractNeActOp?_valid {spec : NeActSpec} {op : NeActOpDesc}
    (h : extractNeActOp? spec = some op) : op.Valid := by
  unfold extractNeActOp? at h
  split at h
  · cases h; trivial
  · cases h; trivial
  · cases h; trivial
  · rename_i lo hi
    split at h
    · cases h
    · cases hlo : floatToFiniteNormF16? lo "clip.lo" with
      | none => simp [hlo] at h
      | some loH =>
        cases hhi : floatToFiniteNormF16? hi "clip.hi" with
        | none => simp [hlo, hhi] at h
        | some hiH =>
          simp only [hlo, hhi] at h
          split at h
          · rename_i hord; cases h
            exact ⟨floatToFiniteNormF16?_valid hlo, floatToFiniteNormF16?_valid hhi,
              of_decide_eq_true hord⟩
          · cases h
  · cases h; trivial
  · cases h; trivial
  · rename_i a
    cases hf : floatToFiniteNormF16? a "threshold.a" with
    | none => simp [hf] at h
    | some aH =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h; exact floatToFiniteNormF16?_valid hf
  · rename_i a
    cases hf : floatToFiniteNormF16? a "thresholded_relu.a" with
    | none => simp [hf] at h
    | some aH =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h; exact floatToFiniteNormF16?_valid hf
  · rename_i v
    cases hf : floatToFiniteNormF16? v "clamp_max.v" with
    | none => simp [hf] at h
    | some vH =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h; exact floatToFiniteNormF16?_valid hf
  · rename_i v
    cases hf : floatToFiniteNormF16? v "clamp_min.v" with
    | none => simp [hf] at h
    | some vH =>
      simp only [hf, Option.map_some, Option.some.injEq] at h
      subst h; exact floatToFiniteNormF16?_valid hf
  · rename_i lspec _ _ _ _ _ _ _ _
    cases hb : buildLutTable lspec with
    | error _ => simp [hb] at h
    | ok lp =>
      simp only [hb] at h
      split at h
      · cases h
      · rename_i hps
        have hpsTrue : isFiniteNormF16 lp.preScaleBits = true := by
          cases hp : isFiniteNormF16 lp.preScaleBits with
          | true => rfl
          | false => simp [hp] at hps
        cases hs : lp.inputShiftBits with
        | none =>
          simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          cases hd : decodeLutBytes lp.bytes 0 with
          | error _ => simp [hd] at h
          | ok tbl =>
            simp only [hd, Option.some.injEq] at h; subst h
            exact ⟨hpsTrue, by simp⟩
        | some sh =>
          simp only [hs] at h
          split at h
          · cases h
          · rename_i hsh
            have hshTrue : isFiniteNormF16 sh = true := by
              cases hok : isFiniteNormF16 sh with
              | true => rfl
              | false => simp [hok] at hsh
            cases hd : decodeLutBytes lp.bytes 0 with
            | error _ => simp [hd] at h
            | ok tbl =>
              simp only [hd, Option.some.injEq] at h; subst h
              exact ⟨hpsTrue, by simp [hshTrue]⟩

theorem extractConvAct?_valid {act : Vane.Conv.ConvActivation} {desc : ConvActDesc}
    (h : extractConvAct? act = some desc) : desc.Valid := by
  cases act with
  | none => cases h; trivial
  | relu => cases h; trivial
  | lut lspec =>
    unfold extractConvAct? at h
    cases ho : extractNeActOp? (.lut lspec) with
    | none => simp [ho] at h
    | some op =>
      simp only [ho] at h
      cases op with
      | copy | relu => cases h
      | relu6 | clip _ _ | abs | sign | threshold _ | thresholdedRelu _ | clampMax _ | clampMin _
      | generalLut _ _ _ =>
        cases h
        exact ⟨extractNeActOp?_valid ho, (by intro hc; cases hc), (by intro hc; cases hc)⟩

theorem coreUnaryToDagOp?_valid {uop : ElemUnaryOp} {dagOp : DagNodeOp}
    (h : coreUnaryToDagOp? uop = some dagOp) : dagOp.Valid := by
  cases uop with
  | abs | neg | square | scalarAdd _ | scalarSub _ | scalarRSub _ | scalarMul _ | linearAct _ _ =>
    cases h; first | trivial | rfl
  | log | softplus => cases h
  | scalarDiv c =>
    unfold coreUnaryToDagOp? at h
    cases hd : PeOp.scalarDiv c with
    | error _ => simp [hd] at h
    | ok pop =>
      cases pop with
      | chain inS bi sc =>
        cases inS <;> cases bi <;> cases sc <;> simp [hd] at h
        subst h; rfl
      | _ => simp [hd] at h

end Vane.Proofs.V2
