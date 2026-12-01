import Vane.Spec.FrozenCoreToHwx
import Vane.Proofs.CoreIR
import Vane.Proofs.ViewSimplify
import Vane.Proofs.V2.CoreFuse
import Vane.Proofs.V2.BackendDag

/-!
# Target 4 Soundness Proof — End-to-End CoreIR → CoreFuse → LayoutSelect → compileAneProgram → HWX

Proves:
1. `coreFp16Sem_viewLaw : CoreViewLawful coreFp16Sem` and `coreFp16Sem_siluLaw : SiluFusionLaw coreFp16Sem`.
2. `validateCoreToAne_sound` & `lowerCoreToAne_sound : Vane.Spec.S_lowerCoreToAne`.
3. `e2e_core_to_hwx_sound : Vane.Spec.S_e2e_core_to_hwx` and `s_e2e_core_to_hwx_unfolded`
   (composing `evalGraph_dce`, `evalGraph_viewSimplify`, `s_fuseSiluCore_unfolded`,
   `lowerCoreToAne_sound`, and `backend_dag_sound`).

Zero proofs of `Vane.Backend.LayoutSelect.lowerCoreToAneRaw` body; zero float reasoning.
-/

namespace Vane.Proofs.V2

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

-- ============================================================================
-- 1. CoreIR Semantic Laws for `coreFp16Sem`
-- ============================================================================

theorem coreFp16Sem_viewLaw : CoreViewLawful coreFp16Sem :=
  mkCoreSemantics_lawful coreFp16EvalCompute coreFp16EvalCompute_len

theorem coreFp16Sem_siluLaw : SiluFusionLaw coreFp16Sem := by
  intro x s y sigTy outTy _ hsig _
  unfold coreFp16Sem mkCoreSemantics at hsig
  dsimp only [coreFp16EvalCompute] at hsig
  split at hsig <;> simp [extractNeActOp?] at hsig

-- ============================================================================
-- 2. Small Decidability & Lookup Helpers
-- ============================================================================

private theorem except_bind_ok_c2a {α β : Type} {x : Except String α} {f : α → Except String β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error e => simp [bind, Except.bind] at h
  | ok a => exact ⟨a, rfl, h⟩

private theorem parseDims4D_props {sh : Array Nat} {d : TensorDims}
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

private theorem parseDims4DList_of_pos {d : TensorDims} (hp : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) :
    parseDims4DList? [1, d.c, d.h, d.w] = some d := by
  unfold parseDims4DList?
  have hc : (d.c > 0 && d.h > 0 && d.w > 0) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩
  simp [hc]

private theorem tensorDims_eq_of_not_bne_c2a {a b : TensorDims} (h : ¬((a != b) = true)) : a = b := by
  apply tensorDims_eq_of_beq
  cases hb : (a == b)
  · exfalso; apply h; simp [bne, hb]
  · rfl

private theorem bcastCompatible_props {dx dz outD : TensorDims}
    (hxp : 0 < dx.c ∧ 0 < dx.h ∧ 0 < dx.w)
    (hzp : 0 < dz.c ∧ 0 < dz.h ∧ 0 < dz.w)
    (hbc : bcastCompatible dx dz outD = true) :
    outD = bcastDims dx dz ∧ BcastValid dx outD ∧ BcastValid dz outD := by
  unfold bcastCompatible at hbc
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hbc
  rcases hbc with ⟨⟨⟨⟨⟨⟨⟨⟨hoc, hoh⟩, how⟩, hxc⟩, hxh⟩, hxw⟩, hzc⟩, hzh⟩, hzw⟩
  refine ⟨?_, ⟨hxp.1, hxp.2.1, hxp.2.2, hxc, hxh, hxw⟩, ⟨hzp.1, hzp.2.1, hzp.2.2, hzc, hzh, hzw⟩⟩
  cases outD; simp [bcastDims] at hoc hoh how ⊢; exact ⟨hoc, hoh, how⟩

private theorem lookupShape_pos {env : List (ValueId × TensorDims)}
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

private theorem list_eq_of_beq {α : Type} [DecidableEq α] {a b : List α} (h : (a == b) = true) :
    a = b := by
  exact beq_iff_eq.mp h

private theorem extractDagInputs_props_c2a :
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

private theorem dagInputShapeEnv_pos_c2a {inps : List DagAneInput}
    (h : ∀ inp ∈ inps, 0 < inp.dims.c ∧ 0 < inp.dims.h ∧ 0 < inp.dims.w) :
    ∀ p ∈ dagInputShapeEnv inps, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
  induction inps with
  | nil => intro _ hm; cases hm
  | cons inp rest ih =>
    intro p hm
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h inp (List.mem_cons_self ..)
    · exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) p hm'

-- ============================================================================
-- 3. CoreIR Evaluation Invariant vs `CoreDagDesc`
-- ============================================================================

private def CoreEnvTyped (sEnv : List (ValueId × TensorDims)) (cEnv : Env UInt16) : Prop :=
  ∀ v d, lookupShape sEnv v = some d → ∃ t, cEnv v = some t ∧ t.shape = [1, d.c, d.h, d.w]

private def CoreConstEnvTyped (constEnv : CoreConstEnv) (cEnv : Env UInt16) : Prop :=
  ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
    ∃ t, cEnv v = some t ∧ t.shape = sh ∧
      ∀ (idx : Fin (shapeProd t.shape)), t.data idx = ws.getD idx.val 0x0000

private def CoreNodeSatisfied (cEnvFinal : Env UInt16) : DagAneNode → Prop
  | .unary cIn cOut dims dagOp =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : txVal.shape = [1, dims.c, dims.h, dims.w])
      (hy : tyVal.shape = [1, dims.c, dims.h, dims.w]),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin dims.c) (r : Fin dims.h) (col : Fin dims.w),
        tensorValToTensor dims tyVal hy ch r col =
          evalDagUnaryOp dagOp (tensorValToTensor dims txVal hx ch r col)
  | .binary cX cZ cOut xDims zDims outDims peBin rev =>
    rev = false ∧
    ∃ (txVal tzVal tyVal : TensorVal UInt16)
      (hx : txVal.shape = [1, xDims.c, xDims.h, xDims.w])
      (hz : tzVal.shape = [1, zDims.c, zDims.h, zDims.w])
      (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w])
      (hbx : BcastValid xDims outDims)
      (hbz : BcastValid zDims outDims),
      cEnvFinal cX = some txVal ∧
      cEnvFinal cZ = some tzVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        tensorValToTensor outDims tyVal hy ch r col =
          peF16Binary (peBinOpToMachine peBin)
            ((tensorValToTensor xDims txVal hx).bget hbx ch r col)
            ((tensorValToTensor zDims tzVal hz).bget hbz ch r col)
  | .neConv cIn cOut inDims outDims kh kw sy sx pt pl isDw weights bias? act =>
    ∃ (txVal tyVal : TensorVal UInt16)
      (hx : txVal.shape = [1, inDims.c, inDims.h, inDims.w])
      (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w]),
      cEnvFinal cIn = some txVal ∧
      cEnvFinal cOut = some tyVal ∧
      ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
        let cinW := if isDw then 1 else inDims.c
        let taps := kh * kw
        let tx := tensorValToTensor inDims txVal hx
        let readIn (c y x : Nat) : UInt16 :=
          if hc : c < inDims.c ∧ y < inDims.h ∧ x < inDims.w then
            tx ⟨c, hc.1⟩ ⟨y, hc.2.1⟩ ⟨x, hc.2.2⟩
          else 0x0000
        let weightAt (oc ci tp : Nat) : UInt16 :=
          weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
        let biasAt (oc : Nat) : UInt16 :=
          match bias? with
          | none => 0x0000
          | some b => b.getD oc 0x0000
        tensorValToTensor outDims tyVal hy ch r col =
          act.eval (evalNeConvPixel inDims.h inDims.w cinW kh kw sy sx pt pl isDw
            readIn weightAt biasAt ch.val r.val col.val)

private theorem shapeProd_4d_eq (a b c d : Nat) :
    shapeProd [a, b, c, d] = a * (b * (c * d)) := by
  simp [shapeProd, Nat.mul_one]

private theorem shapeProd_1d_eq (a : Nat) : shapeProd [a] = a := by
  simp [shapeProd, Nat.mul_one]

private theorem conv_weight_idx_lt {cout cinW kh kw oc ci tp : Nat}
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

private theorem extractCoreDagNode_step
    {sEnv sEnv' : List (ValueId × TensorDims)} {constEnv constEnv' : CoreConstEnv}
    {nd : IRNode CoreOp} {cn? : Option DagAneNode}
    {cEnv cEnv' : Env UInt16}
    (hall : ∀ p ∈ sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w)
    (htyped : CoreEnvTyped sEnv cEnv)
    (hctyped : CoreConstEnvTyped constEnv cEnv)
    (hext : extractCoreDagNode sEnv constEnv nd = some (cn?, sEnv', constEnv'))
    (hev : evalNode coreFp16Sem cEnv nd = some cEnv') :
    (∀ p ∈ sEnv', 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) ∧
    CoreEnvTyped sEnv' cEnv' ∧
    CoreConstEnvTyped constEnv' cEnv' ∧
    (∀ v d, lookupShape sEnv v = some d → cEnv' v = cEnv v) ∧
    (∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) → cEnv' v = cEnv v) ∧
    (match cn? with
     | none => sEnv' = sEnv ∧
         ∀ v sh ws, lookupCoreConst constEnv v = some (sh, ws) →
           lookupCoreConst constEnv' v = some (sh, ws)
     | some cn =>
       sEnv' = (cn.outId, cn.outDims) :: sEnv ∧
       constEnv' = constEnv ∧
       lookupShape sEnv cn.outId = none ∧
       CoreNodeSatisfied cEnv' cn ∧
       (∀ v ∈ cn.inIds, (lookupShape sEnv v).isSome = true)) := by
  unfold extractCoreDagNode at hext
  cases houtList : nd.outputs.toList with
  | nil => simp [houtList] at hext
  | cons o0 orest =>
    cases orest with
    | cons _ _ => simp [houtList] at hext
    | nil =>
      rcases o0 with ⟨outId, outTy⟩
      simp only [houtList] at hext
      split at hext
      · cases hext
      · rename_i hfresh
        simp only [Bool.or_eq_true, not_or] at hfresh
        have hfreshS : lookupShape sEnv outId = none := by
          cases hl : lookupShape sEnv outId with | none => rfl | some _ => simp [hl] at hfresh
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
                  have hcEnv'Eq : bindOutputs cEnv [(outId, outTy)] [tyVal] = Env.set cEnv outId tyVal := rfl
                  have hPresS : ∀ v d, lookupShape sEnv v = some d →
                      Env.set cEnv outId tyVal v = cEnv v := by
                    intro v d hlv; unfold Env.set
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
                  cases hOp : nd.op with
                  | const payload =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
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
                      | none => simp [hcw] at hext
                      | some words =>
                        simp only [hcw, Option.some.injEq, Prod.mk.injEq] at hext
                        rcases hext with ⟨rfl, rfl, rfl⟩
                        change coreFp16EvalCompute (.const payload) [] [outTy] = some [tyVal] at hopEval
                        simp only [coreFp16EvalCompute, hPosDims, Bool.not_true, Bool.false_eq_true,
                          ↓reduceIte, hcw, Option.some.injEq, List.cons.injEq, and_true] at hopEval
                        have hTyped' : CoreEnvTyped sEnv (Env.set cEnv outId tyVal) := fun v d hlv => by
                          rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped ((outId, outTy.shape.toList, words) :: constEnv)
                            (Env.set cEnv outId tyVal) := by
                          intro v sh ws hlv
                          unfold lookupCoreConst at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlv
                            rcases hlv with ⟨rfl, rfl⟩
                            have hvEq : v = outId := (beq_iff_eq.mp heq).symm; subst hvEq
                            refine ⟨tyVal, by simp [Env.set], htyShRaw, fun idx => ?_⟩
                            subst hopEval; rfl
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        refine ⟨hall, hTyped', hCTyped', hPresS, hPresC, rfl, fun v sh ws hlv => ?_⟩
                        unfold lookupCoreConst
                        have hne : (outId == v) = false := by
                          cases hb : (outId == v) with
                          | false => rfl
                          | true => have heq := beq_iff_eq.mp hb; subst heq; rw [hfreshC] at hlv; cases hlv
                        simp [hne, hlv]
                  | elemUnary uop =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hdtype
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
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
                            cases hinSh : lookupShape sEnv inId with
                            | none => simp [hinSh] at hext
                            | some inDims =>
                              cases hdu : coreUnaryToDagOp? uop with
                              | none => simp [hinSh, hdu] at hext
                              | some dagOp =>
                                simp only [hinSh, hdu] at hext
                                split at hext
                                · cases hext
                                · rename_i hdeq
                                  have hdeq' : inDims = outDims := tensorDims_eq_of_not_bne_c2a hdeq
                                  subst hdeq'
                                  cases hext
                                  obtain ⟨txVal, htxEnv, htxSh⟩ := htyped inId inDims hinSh
                                  simp only [lookupAll, htxEnv] at hlu
                                  cases hlu
                                  change coreFp16EvalCompute (.elemUnary uop) [txVal] [outTy] = some [tyVal] at hopEval
                                  simp only [coreFp16EvalCompute, hBneFp16,
                                    Bool.false_eq_true, ↓reduceIte, hdu, hdims, htxSh, ↓reduceDIte,
                                    Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                  refine ⟨hall', hTyped', hCTyped', hPresS, hPresC, rfl, rfl, hfreshS, ?_, ?_⟩
                                  · refine ⟨txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                    · rw [hcEnv'Eq, hPresS inId inDims hinSh]; exact htxEnv
                                    · simp [bindOutputs, Env.set]
                                    · subst hopEval
                                      exact tensorToTensorVal_data_flatIdx4D inDims _ ch r col
                                  · intro v hv
                                    simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                    subst hv; simp [hinSh]
                  | lut act =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hdtype
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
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
                            cases hinSh : lookupShape sEnv inId with
                            | none => simp [hinSh] at hext
                            | some inDims =>
                              cases hact : extractNeActOp? act with
                              | none => simp [hinSh, hact] at hext
                              | some actOp =>
                                simp only [hinSh, hact] at hext
                                split at hext
                                · cases hext
                                · rename_i hdeq
                                  have hdeq' : inDims = outDims := tensorDims_eq_of_not_bne_c2a hdeq
                                  subst hdeq'
                                  cases hext
                                  obtain ⟨txVal, htxEnv, htxSh⟩ := htyped inId inDims hinSh
                                  simp only [lookupAll, htxEnv] at hlu
                                  cases hlu
                                  change coreFp16EvalCompute (.lut act) [txVal] [outTy] = some [tyVal] at hopEval
                                  simp only [coreFp16EvalCompute, hBneFp16,
                                    Bool.false_eq_true, ↓reduceIte, hact, hdims, htxSh, ↓reduceDIte,
                                    Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                  refine ⟨hall', hTyped', hCTyped', hPresS, hPresC, rfl, rfl, hfreshS, ?_, ?_⟩
                                  · refine ⟨txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                    · rw [hcEnv'Eq, hPresS inId inDims hinSh]; exact htxEnv
                                    · simp [bindOutputs, Env.set]
                                    · subst hopEval
                                      exact tensorToTensorVal_data_flatIdx4D inDims _ ch r col
                                  · intro v hv
                                    simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                    subst hv; simp [hinSh]
                  | elemBinary bop =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hdtype
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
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
                              cases hxSh : lookupShape sEnv xId with
                              | none => simp [hxSh] at hext
                              | some xDims =>
                                cases hzSh : lookupShape sEnv zId with
                                | none => simp [hxSh, hzSh] at hext
                                | some zDims =>
                                  cases hbin : coreBinaryToPeBinOp? bop with
                                  | none => simp [hxSh, hzSh, hbin] at hext
                                  | some peBin =>
                                    simp only [hxSh, hzSh, hbin] at hext
                                    split at hext
                                    · rename_i hbc
                                      cases hext
                                      obtain ⟨txVal, htxEnv, htxSh⟩ := htyped xId xDims hxSh
                                      obtain ⟨tzVal, htzEnv, htzSh⟩ := htyped zId zDims hzSh
                                      simp only [lookupAll, htxEnv, htzEnv] at hlu
                                      cases hlu
                                      have hxp := lookupShape_pos hall hxSh
                                      have hzp := lookupShape_pos hall hzSh
                                      have ⟨houtEq, hbx, hbz⟩ := bcastCompatible_props hxp hzp hbc
                                      have hpX : parseDims4DList? txVal.shape = some xDims := by
                                        rw [htxSh]; exact parseDims4DList_of_pos hxp
                                      have hpZ : parseDims4DList? tzVal.shape = some zDims := by
                                        rw [htzSh]; exact parseDims4DList_of_pos hzp
                                      have hcond : txVal.shape = [1, xDims.c, xDims.h, xDims.w] ∧
                                          tzVal.shape = [1, zDims.c, zDims.h, zDims.w] ∧
                                          outDims = bcastDims xDims zDims := ⟨htxSh, htzSh, houtEq⟩
                                      have hb : BcastValid xDims outDims ∧ BcastValid zDims outDims := ⟨hbx, hbz⟩
                                      change coreFp16EvalCompute (.elemBinary bop) [txVal, tzVal] [outTy] = some [tyVal] at hopEval
                                      simp only [coreFp16EvalCompute, hBneFp16,
                                        Bool.false_eq_true, ↓reduceIte, hbin, hpX, hpZ, hdims] at hopEval
                                      rw [dite_eq_left_of_eq_true (eq_true hcond),
                                        dite_eq_left_of_eq_true (eq_true hb)] at hopEval
                                      simp only [Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                      refine ⟨hall', hTyped', hCTyped', hPresS, hPresC, rfl, rfl, hfreshS, ?_, ?_⟩
                                      · refine ⟨rfl, txVal, tzVal, tyVal, htxSh, htzSh, htySh, hbx, hbz,
                                          ?_, ?_, ?_, fun ch r col => ?_⟩
                                        · rw [hcEnv'Eq, hPresS xId xDims hxSh]; exact htxEnv
                                        · rw [hcEnv'Eq, hPresS zId zDims hzSh]; exact htzEnv
                                        · simp [bindOutputs, Env.set]
                                        · subst hopEval
                                          exact tensorToTensorVal_data_flatIdx4D outDims _ ch r col
                                      · intro v hv
                                        simp only [DagAneNode.inIds, List.mem_cons, List.not_mem_nil,
                                          or_false] at hv
                                        rcases hv with rfl | rfl
                                        · simp [hxSh]
                                        · simp [hzSh]
                                    · cases hext
                  | conv kh kw sh sw pads groups hasBias act =>
                    simp only [hOp] at hext hopEval
                    split at hext
                    · cases hext
                    · rename_i hdtype
                      have hfp16 : outTy.dtype = .fp16 := by
                        cases hd0 : outTy.dtype <;> first | rfl | (rw [hd0] at hdtype; simp [bne, BEq.beq, instBEqDType.beq] at hdtype)
                      have hBneFp16 : (outTy.dtype != .fp16) = false := by rw [hfp16]; rfl
                      cases hdims : parseDims4D? outTy.shape with
                      | none => simp [hdims] at hext
                      | some outDims =>
                        simp only [hdims] at hext
                        have ⟨houtSh, houtPos⟩ := parseDims4D_props hdims
                        have htySh : tyVal.shape = [1, outDims.c, outDims.h, outDims.w] := htyShRaw.trans houtSh
                        have hTyped' : CoreEnvTyped ((outId, outDims) :: sEnv) (Env.set cEnv outId tyVal) := by
                          intro v d hlv; unfold lookupShape at hlv
                          by_cases heq : outId == v
                          · simp only [heq, ↓reduceIte, Option.some.injEq] at hlv; subst hlv
                            have hveq := (beq_iff_eq.mp heq).symm; subst hveq
                            exact ⟨tyVal, by simp [Env.set], htySh⟩
                          · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                            rw [hPresS v d hlv]; exact htyped v d hlv
                        have hCTyped' : CoreConstEnvTyped constEnv (Env.set cEnv outId tyVal) := fun v sh ws hlv => by
                          rw [hPresC v sh ws hlv]; exact hctyped v sh ws hlv
                        have hall' : ∀ p ∈ (outId, outDims) :: sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w := by
                          intro p hm; rcases List.mem_cons.mp hm with rfl | hm'
                          · exact houtPos
                          · exact hall p hm'
                        cases hact : extractConvAct? act with
                        | none => simp [hact] at hext
                        | some actDesc =>
                          simp only [hact] at hext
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
                                  cases hxSh : lookupShape sEnv xId with
                                  | none => simp [hxSh] at hext
                                  | some inDims =>
                                    cases hwLu : lookupCoreConst constEnv wId with
                                    | none => simp [hxSh, hwLu] at hext
                                    | some wPair =>
                                      rcases wPair with ⟨wShape, wWords⟩
                                      simp only [hxSh, hwLu] at hext
                                      cases hGeom : checkCoreConvGeom? inDims outDims kh kw sh sw pads groups with
                                      | none => simp [hGeom] at hext
                                      | some gTriple =>
                                        rcases gTriple with ⟨pt, pl, isDw⟩
                                        simp only [hGeom] at hext
                                        by_cases hwShEq : wShape = [outDims.c, if isDw then 1 else inDims.c, kh, kw]
                                        · have hwBneF : (wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw]) = false := by
                                            simp [bne, hwShEq]
                                          simp only [hwBneF, Bool.false_eq_true, ↓reduceIte,
                                            Option.some.injEq, Prod.mk.injEq] at hext
                                          rcases hext with ⟨rfl, rfl, rfl⟩
                                          obtain ⟨txVal, htxEnv, htxSh⟩ := htyped xId inDims hxSh
                                          obtain ⟨twVal, htwEnv, htwSh, htwData⟩ := hctyped wId wShape wWords hwLu
                                          simp only [lookupAll, htxEnv, htwEnv] at hlu
                                          cases hlu
                                          have hinPos := lookupShape_pos hall hxSh
                                          have hpX : parseDims4DList? [1, inDims.c, inDims.h, inDims.w] = some inDims :=
                                            parseDims4DList_of_pos hinPos
                                          have htwSh' : twVal.shape = [outDims.c, if isDw then 1 else inDims.c, kh, kw] :=
                                            htwSh.trans hwShEq
                                          change coreFp16EvalCompute (.conv kh kw sh sw pads groups false act)
                                            [txVal, twVal] [outTy] = some [tyVal] at hopEval
                                          simp only [coreFp16EvalCompute, Bool.false_eq_true, ↓reduceIte,
                                            evalCoreConvVal, coreConvWBShapeOk, hBneFp16, htxSh, hpX, hdims, hact, hGeom,
                                            htwSh', beq_self_eq_true, Bool.and_self, ↓reduceDIte,
                                            Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                          refine ⟨hall', hTyped', hCTyped', hPresS, hPresC, rfl, rfl, hfreshS, ?_, ?_⟩
                                          · refine ⟨txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                            · rw [hcEnv'Eq, hPresS xId inDims hxSh]; exact htxEnv
                                            · simp [bindOutputs, Env.set]
                                            · subst hopEval
                                              dsimp only [tensorValToTensor]
                                              rw [tensorToTensorVal_data_flatIdx4D]
                                              exact congrArg actDesc.eval (evalNeConvPixel_congr rfl
                                                (fun ci hci tp htp _ => by
                                                  have hlt : (ch.val * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp <
                                                      shapeProd [outDims.c, if isDw then 1 else inDims.c, kh, kw] :=
                                                    conv_weight_idx_lt ch.isLt hci htp
                                                  simp only [hlt, ↓reduceDIte, htwData])
                                                (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ _ _ _ _ => rfl))
                                          · intro v hv
                                            simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                            subst hv; simp [hxSh]
                                        · have hwBneT : (wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw]) = true := by
                                            simp [bne, hwShEq]
                                          simp [hwBneT] at hext
                              | cons bId r3 =>
                                cases r3 with
                                | cons _ _ => simp [hInList] at hext
                                | nil =>
                                  cases hasBias with
                                  | false => simp [hInList] at hext
                                  | true =>
                                    simp only [hInList, ↓reduceIte] at hext hlu
                                    cases hxSh : lookupShape sEnv xId with
                                    | none => simp [hxSh] at hext
                                    | some inDims =>
                                      cases hwLu : lookupCoreConst constEnv wId with
                                      | none => simp [hxSh, hwLu] at hext
                                      | some wPair =>
                                        rcases wPair with ⟨wShape, wWords⟩
                                        simp only [hxSh, hwLu] at hext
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
                                                simp only [hbBneF, Bool.false_eq_true, ↓reduceIte,
                                                  Option.some.injEq, Prod.mk.injEq] at hext
                                                rcases hext with ⟨rfl, rfl, rfl⟩
                                                obtain ⟨txVal, htxEnv, htxSh⟩ := htyped xId inDims hxSh
                                                obtain ⟨twVal, htwEnv, htwSh, htwData⟩ := hctyped wId wShape wWords hwLu
                                                obtain ⟨tbVal, htbEnv, htbSh, htbData⟩ := hctyped bId bShape bWords hbLu
                                                simp only [lookupAll, htxEnv, htwEnv, htbEnv] at hlu
                                                cases hlu
                                                have hinPos := lookupShape_pos hall hxSh
                                                have hpX : parseDims4DList? [1, inDims.c, inDims.h, inDims.w] = some inDims :=
                                                  parseDims4DList_of_pos hinPos
                                                have htwSh' : twVal.shape = [outDims.c, if isDw then 1 else inDims.c, kh, kw] :=
                                                  htwSh.trans hwShEq
                                                have htbSh' : tbVal.shape = [outDims.c] := htbSh.trans hbShEq
                                                change coreFp16EvalCompute (.conv kh kw sh sw pads groups true act)
                                                  [txVal, twVal, tbVal] [outTy] = some [tyVal] at hopEval
                                                simp only [coreFp16EvalCompute, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
                                                  evalCoreConvVal, coreConvWBShapeOk, hBneFp16, htxSh, hpX, hdims, hact, hGeom,
                                                  htwSh', htbSh', beq_self_eq_true, Bool.and_self, ↓reduceDIte,
                                                  Option.some.injEq, List.cons.injEq, and_true] at hopEval
                                                refine ⟨hall', hTyped', hCTyped', hPresS, hPresC, rfl, rfl, hfreshS, ?_, ?_⟩
                                                · refine ⟨txVal, tyVal, htxSh, htySh, ?_, ?_, fun ch r col => ?_⟩
                                                  · rw [hcEnv'Eq, hPresS xId inDims hxSh]; exact htxEnv
                                                  · simp [bindOutputs, Env.set]
                                                  · subst hopEval
                                                    dsimp only [tensorValToTensor]
                                                    rw [tensorToTensorVal_data_flatIdx4D]
                                                    exact congrArg actDesc.eval (evalNeConvPixel_congr
                                                      (by
                                                        have hltB : ch.val < shapeProd [outDims.c] := by
                                                          rw [shapeProd_1d_eq]; exact ch.isLt
                                                        simp only [hltB, ↓reduceDIte, htbData])
                                                      (fun ci hci tp htp _ => by
                                                        have hlt : (ch.val * (if isDw then 1 else inDims.c) + ci) * (kh * kw) + tp <
                                                            shapeProd [outDims.c, if isDw then 1 else inDims.c, kh, kw] :=
                                                          conv_weight_idx_lt ch.isLt hci htp
                                                        simp only [hlt, ↓reduceDIte, htwData])
                                                      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ _ _ _ _ => rfl))
                                                · intro v hv
                                                  simp only [DagAneNode.inIds, List.mem_singleton] at hv
                                                  subst hv; simp [hxSh]
                                              · have hbBneT : (bShape != [outDims.c]) = true := by simp [bne, hbShEq]
                                                simp [hbBneT] at hext
                                          · have hwBneT : (wShape != [outDims.c, if isDw then 1 else inDims.c, kh, kw]) = true := by
                                              simp [bne, hwShEq]
                                            simp [hwBneT] at hext
                  | dequantize _ | matmul _ _ _ | pool _ _ _ _ _ _ _ | reduce _ _ _ _
                  | reshape _ | transpose _ | slice _ _ _ | concat _ =>
                    simp only [hOp] at hext
                    split at hext
                    · cases hext
                    · split at hext <;> cases hext
            · cases hev

private theorem coreNodeSatisfied_of_agree {cEnv1 cEnv2 : Env UInt16} {cn : DagAneNode}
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
    rcases hsat with ⟨txVal, tyVal, hx, hy, h1, h2, heq⟩
    simp only [DagAneNode.outId] at hOut
    refine ⟨txVal, tyVal, hx, hy, ?_, ?_, heq⟩
    · rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1
    · rw [hOut]; exact h2

private theorem evalCoreNodes_satisfies :
    ∀ {sEnv sEnvFinal : List (ValueId × TensorDims)} {constEnv constEnvFinal : CoreConstEnv}
      {rawNodes : List (IRNode CoreOp)}
      {cNodes : List DagAneNode} {cEnv cEnvFinal : Env UInt16},
      (∀ p ∈ sEnv, 0 < p.2.c ∧ 0 < p.2.h ∧ 0 < p.2.w) →
      CoreEnvTyped sEnv cEnv →
      CoreConstEnvTyped constEnv cEnv →
      extractCoreDagNodes sEnv constEnv rawNodes = some (cNodes, sEnvFinal, constEnvFinal) →
      evalNodes coreFp16Sem cEnv rawNodes = some cEnvFinal →
      (∀ v d, lookupShape sEnv v = some d → cEnvFinal v = cEnv v) ∧
      (∀ cn ∈ cNodes, CoreNodeSatisfied cEnvFinal cn)
  | sEnv, sEnvFinal, constEnv, constEnvFinal, [], cNodes, cEnv, cEnvFinal, _, _, _, hext, hev => by
    cases hext; cases hev
    exact ⟨fun _ _ _ => rfl, fun _ hm => by cases hm⟩
  | sEnv, sEnvFinal, constEnv, constEnvFinal, nd :: rest, cNodes, cEnv, cEnvFinal, hall, htyped, hctyped, hext, hev => by
    unfold extractCoreDagNodes at hext
    cases h1 : extractCoreDagNode sEnv constEnv nd with
    | none => simp [h1] at hext
    | some triple1 =>
      rcases triple1 with ⟨cn?, sEnv', constEnv'⟩
      simp only [h1] at hext
      cases h2 : extractCoreDagNodes sEnv' constEnv' rest with
      | none => simp [h2] at hext
      | some triple2 =>
        rcases triple2 with ⟨cRest, sEnvF, constEnvF⟩
        simp only [h2] at hext
        unfold evalNodes at hev
        cases hev1 : evalNode coreFp16Sem cEnv nd with
        | none => simp [hev1] at hev
        | some cEnv' =>
          simp only [hev1] at hev
          have ⟨hall', htyped', hctyped', hpresS1, _, hBranch⟩ :=
            extractCoreDagNode_step hall htyped hctyped h1 hev1
          have ⟨hpres2, hsatRest⟩ := evalCoreNodes_satisfies hall' htyped' hctyped' h2 hev
          cases cn? with
          | none =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hext
            rcases hext with ⟨rfl, rfl, rfl⟩
            rcases hBranch with ⟨hsEnvEq, _⟩
            subst hsEnvEq
            refine ⟨fun v d hlv => (hpres2 v d hlv).trans (hpresS1 v d hlv), hsatRest⟩
          | some cn =>
            simp only [Option.some.injEq, Prod.mk.injEq] at hext
            rcases hext with ⟨rfl, rfl, rfl⟩
            rcases hBranch with ⟨hsEnv', _, hfresh, hsat1, hinSome⟩
            have hPresAll : ∀ v d, lookupShape sEnv v = some d → cEnvFinal v = cEnv v := by
              intro v d hlv
              have hne : (cn.outId == v) = false := by
                cases hbv : (cn.outId == v)
                · rfl
                · have heq : cn.outId = v := beq_iff_eq.mp hbv
                  subst heq; rw [hfresh] at hlv; cases hlv
              have hlv' : lookupShape sEnv' v = some d := by
                rw [hsEnv']; unfold lookupShape; simp [hne, hlv]
              rw [hpres2 v d hlv', hpresS1 v d hlv]
            refine ⟨hPresAll, ?_⟩
            intro cn0 hm
            rcases List.mem_cons.mp hm with hcnEq | hm'
            · subst hcnEq
              apply coreNodeSatisfied_of_agree hsat1
              · exact hpres2 cn0.outId cn0.outDims (by rw [hsEnv']; simp [lookupShape])
              · intro v hv
                have hsome := hinSome v hv
                cases hlv : lookupShape sEnv v with
                | none => simp [hlv] at hsome
                | some d =>
                  rw [hPresAll v d hlv, hpresS1 v d hlv]
            · exact hsatRest cn0 hm'

-- ============================================================================
-- 4. Option A Validator Soundness (`validateCoreToAne_sound`)
-- ============================================================================

private theorem isRelated_iff {rel : List (ValueId × ValueId)} {a c : ValueId} :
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

private def RelMatchesCore (rel : List (ValueId × ValueId)) (vEnv : DagEnv) (cEnvFinal : Env UInt16) :
    Prop :=
  ∀ aVid cVid, isRelated rel aVid cVid = true →
    ∀ d t, lookupDagVal vEnv aVid = some ⟨d, t⟩ →
      ∃ (cVal : TensorVal UInt16) (hsh : cVal.shape = [1, d.c, d.h, d.w]),
        cEnvFinal cVid = some cVal ∧
        ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
          t ch r col = tensorValToTensor d cVal hsh ch r col

private def RelDomainIn (sEnv : List (ValueId × TensorDims)) (rel : List (ValueId × ValueId)) :
    Prop :=
  ∀ p ∈ rel, (lookupShape sEnv p.1).isSome = true

private theorem matchInputs_props :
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
      obtain ⟨mRest, hmRest, hOk⟩ := except_bind_ok_c2a h
      cases hOk
      have ⟨hlen, hdims, hzip⟩ := matchInputs_props hmRest
      refine ⟨by simp [hlen], ?_, by simp [hzip]⟩
      intro i hi hc
      cases i with
      | zero => exact hdimEq
      | succ k => exact hdims k (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hc)

private theorem peBinOp_eq_of_beq {a b : PeBinOp} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

private theorem neActOpDesc_eq_of_beq {a b : NeActOpDesc} (h : (a == b) = true) : a = b := by
  cases a <;> cases b <;>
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
      simp only [BEq.beq, instBEqDagNodeOp.beq, Bool.and_eq_true] at h
      have hi : i1 = i2 := beq_iff_eq.mp (show (i1 == i2) = true from h.1)
      have hb : b1 = b2 := beq_iff_eq.mp (show (b1 == b2) = true from h.2.1)
      have hs : s1 = s2 := beq_iff_eq.mp (show (s1 == s2) = true from h.2.2)
      subst hi; subst hb; subst hs; rfl
    | _ => cases h
  | neAct op1 =>
    cases b with
    | neAct op2 =>
      exact congrArg DagNodeOp.neAct (neActOpDesc_eq_of_beq (show (op1 == op2) = true from h))
    | _ => cases h

private theorem surfaceOf_tensorValToTensor_eq {d1 d2 : TensorDims} (hd : d1 = d2)
    (t : TensorVal UInt16) (h1 : t.shape = [1, d1.c, d1.h, d1.w])
    (h2 : t.shape = [1, d2.c, d2.h, d2.w]) :
    surfaceOf d1 (tensorValToTensor d1 t h1) = surfaceOf d2 (tensorValToTensor d2 t h2) := by
  subst hd; rfl

private theorem convActDesc_eq_of_beq {a b : ConvActDesc} (h : (a == b) = true) : a = b := by
  cases a with
  | none => cases b <;> first | rfl | cases h
  | relu => cases b <;> first | rfl | cases h
  | lut op1 =>
    cases b with
    | lut op2 => exact congrArg ConvActDesc.lut (neActOpDesc_eq_of_beq (show (op1 == op2) = true from h))
    | _ => cases h

private theorem matchesCoreUnary_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aDims : TensorDims} {aOp : DagNodeOp} {cn : DagAneNode}
    (h : matchesCoreUnary rel aIn aDims aOp cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧ cn = .unary cIn cn.outId aDims aOp := by
  cases cn with
  | binary => simp [matchesCoreUnary] at h
  | neConv => simp [matchesCoreUnary] at h
  | unary cIn' cOut cDims cOp =>
    simp only [matchesCoreUnary, Bool.and_eq_true] at h
    have h2 : cDims = aDims := tensorDims_eq_of_beq h.1.2
    have h3 : cOp = aOp := dagNodeOp_eq_of_beq h.2
    subst h2; subst h3
    exact ⟨cIn', h.1.1, rfl⟩

private theorem matchesCoreBinary_spec {rel : List (ValueId × ValueId)} {aX aZ : ValueId}
    {aXDims aZDims aOutDims : TensorDims} {aOp : PeBinOp} {cn : DagAneNode}
    (h : matchesCoreBinary rel aX aZ aXDims aZDims aOutDims aOp cn = true) :
    ∃ cX cZ, isRelated rel aX cX = true ∧ isRelated rel aZ cZ = true ∧
      cn = .binary cX cZ cn.outId aXDims aZDims aOutDims aOp false := by
  cases cn with
  | unary => simp [matchesCoreBinary] at h
  | neConv => simp [matchesCoreBinary] at h
  | binary cX' cZ' cOut cXDims cZDims cOutDims cOp cRev =>
    simp only [matchesCoreBinary, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hrev, hx⟩, hz⟩, hxd⟩, hzd⟩, hod⟩, hop⟩
    have h3 : cXDims = aXDims := tensorDims_eq_of_beq hxd
    have h4 : cZDims = aZDims := tensorDims_eq_of_beq hzd
    have h5 : cOutDims = aOutDims := tensorDims_eq_of_beq hod
    have h6 : cOp = aOp := peBinOp_eq_of_beq hop
    subst hrev; subst h3; subst h4; subst h5; subst h6
    exact ⟨cX', cZ', hx, hz, rfl⟩

private theorem matchesCoreNeConv_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aKh aKw aSy aSx aPt aPl : Nat} {aIsDw : Bool}
    {aWeights : Array UInt16} {aBias? : Option (Array UInt16)} {aAct : ConvActDesc}
    {cn : DagAneNode}
    (h : matchesCoreNeConv rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw
      aWeights aBias? aAct cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .neConv cIn cn.outId aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw
        aWeights aBias? aAct := by
  cases cn with
  | unary => simp [matchesCoreNeConv] at h
  | binary => simp [matchesCoreNeConv] at h
  | neConv cIn' cOut cInDims cOutDims cKh cKw cSy cSx cPt cPl cIsDw cWeights cBias? cAct =>
    simp only [matchesCoreNeConv, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hInRel, hid⟩, hod⟩, hkh⟩, hkw⟩, hsy⟩, hsx⟩, hpt⟩, hpl⟩, hdw⟩, hw⟩, hb⟩, hact⟩
    have h1 := tensorDims_eq_of_beq hid
    have h2 := tensorDims_eq_of_beq hod
    have h3 := beq_iff_eq.mp hkh
    have h4 := beq_iff_eq.mp hkw
    have h5 := beq_iff_eq.mp hsy
    have h6 := beq_iff_eq.mp hsx
    have h7 := beq_iff_eq.mp hpt
    have h8 := beq_iff_eq.mp hpl
    have h9 := beq_iff_eq.mp hdw
    have h10 := beq_iff_eq.mp hw
    have h11 := beq_iff_eq.mp hb
    have h12 := convActDesc_eq_of_beq hact
    subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
    exact ⟨cIn', hInRel, rfl⟩

private theorem validateDagNodes_sound :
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
    obtain ⟨cOutIds, hFind, hValRest⟩ := except_bind_ok_c2a hVal
    unfold evalDagNodes at hEv
    cases hEv1 : evalDagNode vEnv an with
    | none => simp [hEv1] at hEv
    | some vEnv' =>
      simp only [hEv1] at hEv
      have hFreshOut : lookupShape sEnv an.outId = none := by
        cases an with
        | unary _ _ _ _ => exact hndV.2.2.2.1
        | binary _ _ _ _ _ _ _ _ => exact hndV.2.2.2.1
        | neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ => exact hndV.2.2.2.1
      have hNotInRel : ∀ cVid, (an.outId, cVid) ∉ rel := by
        intro cVid hmem
        have hsome := hDom (an.outId, cVid) hmem
        simp [hFreshOut] at hsome
      have hDom' : RelDomainIn ((an.outId, an.outDims) :: sEnv)
          ((cOutIds.map fun cOut => (an.outId, cOut)) ++ rel) := by
        intro p hp
        rcases List.mem_append.mp hp with hpNew | hpOld
        · rw [List.mem_map] at hpNew
          rcases hpNew with ⟨cOut, _, rfl⟩
          simp [lookupShape]
        · have hne : (an.outId == p.1) = false := by
            cases hb : (an.outId == p.1)
            · rfl
            · exfalso
              have heq : an.outId = p.1 := beq_iff_eq.mp hb
              have hsome := hDom p hpOld
              rw [← heq, hFreshOut] at hsome
              simp at hsome
          unfold lookupShape
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact hDom p hpOld
      have hRel' : RelMatchesCore ((cOutIds.map fun cOut => (an.outId, cOut)) ++ rel) vEnv' cEnvFinal := by
        cases an with
        | unary aIn aOut aDims aOp =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hdEq
                subst hdEq
                cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel
                unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm
                  subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv
                  cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew
                    rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq
                    subst hCOutEq
                    rw [List.mem_map] at hcOutMem
                    rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt
                    rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreUnary_spec hcnPred
                    have hCnSat := hSat cn hcnMem
                    rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv)
                    subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    rw [hCoreEq ch r col, ← hInEq ch r col]
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew
                    rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _
                    dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
        | binary aX aZ aOut aXDims aZDims aOutDims aOp rev =>
          unfold findMatchingCoreNodes at hFind
          cases rev with
          | true => simp at hFind
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hFind
            split at hFind
            · cases hFind
            · cases hFind
              unfold evalDagNode at hEv1
              cases hluVX : lookupDagVal vEnv aX with
              | none => simp [hluVX] at hEv1
              | some valX =>
                cases hluVZ : lookupDagVal vEnv aZ with
                | none => simp [hluVX, hluVZ] at hEv1
                | some valZ =>
                  rcases valX with ⟨dx, tx⟩
                  rcases valZ with ⟨dz, tz⟩
                  simp only [hluVX, hluVZ] at hEv1
                  split at hEv1
                  · rename_i hdEqs
                    rcases hdEqs with ⟨rfl, rfl, houtEq⟩
                    split at hEv1
                    · rename_i hbA
                      cases hEv1
                      intro aVid cVid hIsRel d t hlv
                      rw [isRelated_iff] at hIsRel
                      unfold lookupDagVal at hlv
                      by_cases heq : aOut == aVid
                      · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm
                        subst hAVidEq
                        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv
                        cases hlv
                        rcases List.mem_append.mp hIsRel with hNew | hOld
                        · rw [List.mem_map] at hNew
                          rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                          injection hPair with _ hCOutEq
                          subst hCOutEq
                          rw [List.mem_map] at hcOutMem
                          rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                          rw [List.mem_filter] at hcnFilt
                          rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                          obtain ⟨cX, cZ, hXRel, hZRel, hCnEq⟩ := matchesCoreBinary_spec hcnPred
                          have hCnSat := hSat cn hcnMem
                          rw [hCnEq] at hCnSat
                          rcases hCnSat with ⟨_, txVal, tzVal, tyVal, hxSh, hzSh, hySh, hbxC, hbzC,
                            hTxEnv, hTzEnv, hTyEnv, hCoreEq⟩
                          obtain ⟨cValX, hxSh', hXEnv, hXEq⟩ := hRel aX cX hXRel dx tx hluVX
                          obtain ⟨cValZ, hzSh', hZEnv, hZEq⟩ := hRel aZ cZ hZRel dz tz hluVZ
                          have hTxEq : cValX = txVal := Option.some.inj (hXEnv.symm.trans hTxEnv)
                          have hTzEq : cValZ = tzVal := Option.some.inj (hZEnv.symm.trans hTzEnv)
                          subst hTxEq; subst hTzEq
                          refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          rw [hCoreEq ch r col]
                          have hEqX : tx.bget hbA.1 ch r col =
                              (tensorValToTensor dx cValX hxSh).bget hbxC ch r col := by
                            unfold Tensor.bget; exact hXEq _ _ _
                          have hEqZ : tz.bget hbA.2 ch r col =
                              (tensorValToTensor dz cValZ hzSh).bget hbzC ch r col := by
                            unfold Tensor.bget; exact hZEq _ _ _
                          rw [hEqX, hEqZ]
                        · exact absurd hOld (hNotInRel cVid)
                      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                        rcases List.mem_append.mp hIsRel with hNew | hOld
                        · rw [List.mem_map] at hNew
                          rcases hNew with ⟨_, _, hPair⟩
                          injection hPair with hAOutEq _
                          dsimp only [DagAneNode.outId] at hAOutEq
                          subst hAOutEq; simp at heq
                        · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
                    · cases hEv1
                  · cases hEv1
        | neConv aIn aOut aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw aWeights aBias? aAct =>
          unfold findMatchingCoreNodes at hFind
          dsimp only at hFind
          split at hFind
          · cases hFind
          · cases hFind
            unfold evalDagNode at hEv1
            cases hluV : lookupDagVal vEnv aIn with
            | none => simp [hluV] at hEv1
            | some val =>
              rcases val with ⟨dIn, tIn⟩
              simp only [hluV] at hEv1
              split at hEv1
              · rename_i hdEq
                subst hdEq
                cases hEv1
                intro aVid cVid hIsRel d t hlv
                rw [isRelated_iff] at hIsRel
                unfold lookupDagVal at hlv
                by_cases heq : aOut == aVid
                · have hAVidEq : aVid = aOut := (beq_iff_eq.mp heq).symm
                  subst hAVidEq
                  simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlv
                  cases hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew
                    rcases hNew with ⟨cOut, hcOutMem, hPair⟩
                    injection hPair with _ hCOutEq
                    subst hCOutEq
                    rw [List.mem_map] at hcOutMem
                    rcases hcOutMem with ⟨cn, hcnFilt, hcnOut⟩
                    rw [List.mem_filter] at hcnFilt
                    rcases hcnFilt with ⟨hcnMem, hcnPred⟩
                    obtain ⟨cIn, hInRel, hCnEq⟩ := matchesCoreNeConv_spec hcnPred
                    have hCnSat := hSat cn hcnMem
                    rw [hCnEq] at hCnSat
                    rcases hCnSat with ⟨txVal, tyVal, hxSh, hySh, hTxEnv, hTyEnv, hCoreEq⟩
                    obtain ⟨cValIn, hInSh, hInEnv, hInEq⟩ := hRel aIn cIn hInRel dIn tIn hluV
                    have hTxEq : cValIn = txVal := Option.some.inj (hInEnv.symm.trans hTxEnv)
                    subst hTxEq
                    refine ⟨tyVal, hySh, hcnOut ▸ hTyEnv, fun ch r col => ?_⟩
                    rw [hCoreEq ch r col]
                    exact congrArg aAct.eval (evalNeConvPixel_congr rfl (fun _ _ _ _ _ => rfl)
                      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) fun ci _ y hy x hx => by
                        by_cases hch : (if aIsDw then ch.val else ci) < dIn.c
                        · simp only [hch, hy, hx, and_self, ↓reduceDIte]
                          exact hInEq ⟨_, hch⟩ ⟨y, hy⟩ ⟨x, hx⟩
                        · simp [hch])
                  · exact absurd hOld (hNotInRel cVid)
                · simp only [heq, Bool.false_eq_true, ↓reduceIte] at hlv
                  rcases List.mem_append.mp hIsRel with hNew | hOld
                  · rw [List.mem_map] at hNew
                    rcases hNew with ⟨_, _, hPair⟩
                    injection hPair with hAOutEq _
                    dsimp only [DagAneNode.outId] at hAOutEq
                    subst hAOutEq; simp at heq
                  · exact hRel aVid cVid (isRelated_iff.mpr hOld) d t hlv
              · cases hEv1
      exact validateDagNodes_sound hSat hrestV hDom' hRel' hValRest hEv

private theorem relMatchesCore_init_aux :
    ∀ {n : Nat} (fA fC : Fin n → DagAneInput)
      (xs : (i : Fin n) → Tensor UInt16 (fA i).dims)
      (cEnvFinal : Env UInt16),
      (List.ofFn fun i : Fin n => (fA i).id).Nodup →
      (∀ i : Fin n,
        ∃ (cVal : TensorVal UInt16) (hsh : cVal.shape = [1, (fA i).dims.c, (fA i).dims.h, (fA i).dims.w]),
          cEnvFinal (fC i).id = some cVal ∧
          ∀ ch r col, xs i ch r col = tensorValToTensor (fA i).dims cVal hsh ch r col) →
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

private theorem coreInputSurfacesList_ofFn :
    ∀ {n : Nat} (fC : Fin n → DagAneInput) (fS : Fin n → Machine.Surface UInt16) (env : Env UInt16),
      (∀ i : Fin n, coreInputSurface? (fC i) env = some (fS i)) →
      coreInputSurfacesList (List.ofFn fC) env = some (List.ofFn fS)
  | 0, _, _, _, _ => by simp [List.ofFn, coreInputSurfacesList]
  | k + 1, fC, fS, env, hAll => by
    rw [List.ofFn_succ, List.ofFn_succ, coreInputSurfacesList, hAll 0,
      coreInputSurfacesList_ofFn (fun i => fC i.succ) (fun i => fS i.succ) env (fun i => hAll i.succ)]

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

/-- Reusable soundness theorem for the Option A `CoreOp` → `AneProgram` translation validator. -/
theorem validateCoreToAne_sound
    (g : SSAGraph CoreOp) (aneProg : AneProgram)
    (hCore : CoreDagGraph g)
    (hVal : validateCoreToAne g aneProg = .ok ()) :
    ∃ (hDag : DagAneProgram aneProg)
      (hDim : dagAneOutDims aneProg hDag = coreDagOutDims g hCore),
      ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
        evalGraphOutputs coreFp16Sem g env = some [yCore] →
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
  let cdesc := coreDagDesc g hCore
  unfold validateCoreToAne at hVal
  rw [hExtCore] at hVal
  dsimp only at hVal
  cases hExtAne : extractDagAne? aneProg with
  | none => simp [hExtAne] at hVal
  | some adesc =>
    simp only [hExtAne] at hVal
    have hDag : DagAneProgram aneProg := by simp [DagAneProgram, hExtAne]
    have hAdescEq : adesc = dagAneDesc aneProg hDag := by simp [dagAneDesc, hExtAne]
    subst hAdescEq
    obtain ⟨rel0, hMatchIn, hRest1⟩ := except_bind_ok_c2a hVal
    obtain ⟨relFinal, hValNodes, hOutCheck⟩ := except_bind_ok_c2a hRest1
    split at hOutCheck
    · cases hOutCheck
    · rename_i hOutNotRel
      split at hOutCheck
      · cases hOutCheck
      · rename_i hOutDimNotNe
        have hOutRel : isRelated relFinal (dagAneDesc aneProg hDag).outId cdesc.outId = true := by
          cases hr : isRelated relFinal (dagAneDesc aneProg hDag).outId cdesc.outId
          · dsimp only [cdesc] at hr; simp [hr] at hOutNotRel
          · rfl
        have hOutDimEq : (dagAneDesc aneProg hDag).outDims = cdesc.outDims :=
          tensorDims_eq_of_not_bne_c2a hOutDimNotNe
        have hDim : dagAneOutDims aneProg hDag = coreDagOutDims g hCore := hOutDimEq
        refine ⟨hDag, hDim, ?_⟩
        intro env yCore hEvalOut
        -- Unpack `extractCoreDag? g = some cdesc`
        have hExtCore' := hExtCore
        unfold extractCoreDag? at hExtCore'
        split at hExtCore'
        · cases hExtCore'
        · cases hGOut : g.outputs.toList with
          | nil => simp [hGOut] at hExtCore'
          | cons outId0 outRest =>
            cases outRest with
            | cons _ _ => simp [hGOut] at hExtCore'
            | nil =>
              simp only [hGOut] at hExtCore'
              cases hInExt : extractDagInputs g.inputs.toList with
              | none => simp [hInExt] at hExtCore'
              | some inps =>
                simp only [hInExt] at hExtCore'
                cases hNdExt : extractCoreDagNodes (dagInputShapeEnv inps) [] g.nodes.toList with
                | none => simp [hNdExt] at hExtCore'
                | some triple =>
                  rcases triple with ⟨cNodes, sEnvFinal, constEnvFinal⟩
                  simp only [hNdExt] at hExtCore'
                  split at hExtCore'
                  · cases hExtCore'
                  · cases hOutLu : lookupShape sEnvFinal outId0 with
                    | none => simp [hOutLu] at hExtCore'
                    | some outDims0 =>
                      simp only [hOutLu, Option.some.injEq] at hExtCore'
                      -- Unpack `evalGraphOutputs coreFp16Sem g env = some [yCore]`
                      unfold evalGraphOutputs evalGraph at hEvalOut
                      cases hInMatch : inputShapesMatch env g.inputs.toList with
                      | false => simp [hInMatch] at hEvalOut
                      | true =>
                        simp only [hInMatch, ↓reduceIte] at hEvalOut
                        cases hEvNodes : evalNodes coreFp16Sem env g.nodes.toList with
                        | none => simp [hEvNodes] at hEvalOut
                        | some cEnvFinal =>
                          simp only [hEvNodes, hGOut, lookupAll] at hEvalOut
                          cases hYLookup : cEnvFinal outId0 with
                          | none => simp [hYLookup] at hEvalOut
                          | some yVal =>
                            simp only [hYLookup, Option.some.injEq, List.cons.injEq, and_true] at hEvalOut
                            subst hEvalOut
                            have ⟨_, hInNodup, hInPos, hInTyped⟩ := extractDagInputs_props_c2a hInExt
                            have hCEmpty : CoreConstEnvTyped [] env := fun _ _ _ hl => by cases hl
                            have ⟨hPres0, hSatCore⟩ := evalCoreNodes_satisfies
                              (dagInputShapeEnv_pos_c2a hInPos) (hInTyped hInMatch) hCEmpty hNdExt hEvNodes
                            -- Input correspondence between `(dagAneDesc aneProg hDag).inputs` and `cdesc.inputs`
                            have ⟨hInLen, hInDims, hm0Zip⟩ := matchInputs_props hMatchIn
                            have hInSz : (dagAneDesc aneProg hDag).inputs.size = cdesc.inputs.size := by
                              simpa [Array.length_toList] using hInLen
                            have hCdescEq : cdesc = {
                                inputs := inps.toArray, nodes := cNodes.toArray,
                                outId := outId0, outDims := outDims0 } := hExtCore'.symm
                            have hCdescInps : cdesc.inputs.toList = inps := by
                              rw [hCdescEq]
                            have hCdescNodes : cdesc.nodes.toList = cNodes := by
                              rw [hCdescEq]
                            have hCdescOutId : cdesc.outId = outId0 := by
                              rw [hCdescEq]
                            have hInDimsFin : ∀ i : Fin (dagAneDesc aneProg hDag).inputs.size,
                                (dagAneDesc aneProg hDag).inputs[i].dims =
                                  (cdesc.inputs[i.val]'(by omega)).dims := by
                              intro i
                              have hi1 : i.val < (dagAneDesc aneProg hDag).inputs.toList.length := by simp
                              have hi2 : i.val < cdesc.inputs.toList.length := by simp [← hInSz]
                              simpa using hInDims i.val hi1 hi2
                            -- Construct `xs : DagAneInputs aneProg hDag` directly from `env`
                            let xs : DagAneInputs aneProg hDag := fun i =>
                              let cInp := cdesc.inputs[i.val]'(by omega)
                              match env cInp.id with
                              | some t =>
                                if hsh : t.shape = [1, (dagAneDesc aneProg hDag).inputs[i].dims.c,
                                    (dagAneDesc aneProg hDag).inputs[i].dims.h,
                                    (dagAneDesc aneProg hDag).inputs[i].dims.w] then
                                  tensorValToTensor (dagAneDesc aneProg hDag).inputs[i].dims t hsh
                                else fun _ _ _ => 0
                              | none => fun _ _ _ => 0
                            -- Prove each input `i` in `env` matches `xs i` and `cEnvFinal`
                            have hEachIn : ∀ i : Fin (dagAneDesc aneProg hDag).inputs.size,
                                ∃ (cVal : TensorVal UInt16)
                                  (hsh : cVal.shape = [1, (dagAneDesc aneProg hDag).inputs[i].dims.c,
                                    (dagAneDesc aneProg hDag).inputs[i].dims.h,
                                    (dagAneDesc aneProg hDag).inputs[i].dims.w]),
                                  env (cdesc.inputs[i.val]'(by omega)).id = some cVal ∧
                                  cEnvFinal (cdesc.inputs[i.val]'(by omega)).id = some cVal ∧
                                  xs i = tensorValToTensor (dagAneDesc aneProg hDag).inputs[i].dims cVal hsh ∧
                                  coreInputSurface? (cdesc.inputs[i.val]'(by omega)) env =
                                    some (surfaceOf (dagAneDesc aneProg hDag).inputs[i].dims (xs i)) := by
                              intro i
                              have hcLt : i.val < inps.length := by rw [← hCdescInps]; simp [← hInSz]
                              have hInpEq : cdesc.inputs[i.val]'(by omega) = inps[i.val] := by
                                rw [← Array.getElem_toList]; simp [hCdescInps]
                              have hluS : lookupShape (dagInputShapeEnv inps) inps[i.val].id = some inps[i.val].dims :=
                                lookupShape_dagInputShapeEnv_of_nodup hInNodup i.val hcLt
                              obtain ⟨cVal, hcEnv, hcSh⟩ := hInTyped hInMatch inps[i.val].id inps[i.val].dims hluS
                              have hPresI : cEnvFinal inps[i.val].id = some cVal := by
                                rw [hPres0 _ _ hluS]; exact hcEnv
                              have hDimEqI : inps[i.val].dims = (dagAneDesc aneProg hDag).inputs[i].dims := by
                                rw [← hInpEq]; exact (hInDimsFin i).symm
                              have hcShA : cVal.shape = [1, (dagAneDesc aneProg hDag).inputs[i].dims.c,
                                  (dagAneDesc aneProg hDag).inputs[i].dims.h,
                                  (dagAneDesc aneProg hDag).inputs[i].dims.w] := by
                                rw [← hDimEqI]; exact hcSh
                              have hxsEq : xs i = tensorValToTensor (dagAneDesc aneProg hDag).inputs[i].dims cVal hcShA := by
                                dsimp only [xs]
                                rw [hInpEq, hcEnv]
                                simp only [hcShA, ↓reduceDIte]
                              have hSurfEq : coreInputSurface? (cdesc.inputs[i.val]'(by omega)) env =
                                  some (surfaceOf (dagAneDesc aneProg hDag).inputs[i].dims (xs i)) := by
                                rw [hInpEq]
                                unfold coreInputSurface?
                                rw [hcEnv]
                                dsimp only
                                rw [dite_eq_left_of_eq_true (eq_true hcSh), hxsEq]
                                exact congrArg some (surfaceOf_tensorValToTensor_eq hDimEqI cVal hcSh hcShA)
                              exact ⟨cVal, hcShA, hInpEq ▸ hcEnv, hInpEq ▸ hPresI, hxsEq, hSurfEq⟩
                            -- Establish `RelMatchesCore rel0 (initDagEnv (dagAneDesc aneProg hDag) xs) cEnvFinal`
                            have hrel0OfFn : rel0 = List.ofFn fun i : Fin (dagAneDesc aneProg hDag).inputs.size =>
                                ((dagAneDesc aneProg hDag).inputs[i].id, (cdesc.inputs[i.val]'(by omega)).id) := by
                              rw [hm0Zip]
                              apply List.ext_getElem
                              · simp [hInSz, cdesc]
                              · intro j hj1 hj2
                                simp only [List.getElem_map, List.getElem_zip, Array.getElem_toList,
                                  List.getElem_ofFn, Fin.getElem_fin]
                                rfl
                            -- Evaluate `dagAneDesc aneProg hDag` via `evalDagNodes_valid`
                            have hAdescValid : (dagAneDesc aneProg hDag).Valid := dagAneDesc_valid aneProg hDag
                            rcases hAdescValid with ⟨_, _, _, hAInNd, _, sEnvAne, hNodesV, _, hOutAne⟩
                            have hAInNdOfFn : (List.ofFn fun i : Fin (dagAneDesc aneProg hDag).inputs.size =>
                                (dagAneDesc aneProg hDag).inputs[i].id).Nodup := by
                              have hEqList : (List.ofFn fun i : Fin (dagAneDesc aneProg hDag).inputs.size =>
                                  (dagAneDesc aneProg hDag).inputs[i].id) =
                                  (dagAneDesc aneProg hDag).inputs.toList.map (·.id) := by
                                apply List.ext_getElem
                                · simp
                                · intro j hj1 hj2; simp
                              rw [hEqList]; exact hAInNd
                            have hRel0 : RelMatchesCore rel0 (initDagEnv (dagAneDesc aneProg hDag) xs) cEnvFinal := by
                              rw [hrel0OfFn]
                              unfold initDagEnv
                              apply relMatchesCore_init_aux
                                (fun i : Fin (dagAneDesc aneProg hDag).inputs.size => (dagAneDesc aneProg hDag).inputs[i])
                                (fun i : Fin (dagAneDesc aneProg hDag).inputs.size => cdesc.inputs[i.val]'(by omega))
                                xs cEnvFinal hAInNdOfFn
                              intro i
                              obtain ⟨cVal, hsh, _, hFinal, hxsEq, _⟩ := hEachIn i
                              exact ⟨cVal, hsh, hFinal, fun ch r col => by rw [hxsEq]⟩
                            have hDom0 : RelDomainIn (dagInputShapeEnv (dagAneDesc aneProg hDag).inputs.toList) rel0 := by
                              rw [hrel0OfFn]
                              intro p hp
                              rw [List.mem_ofFn] at hp
                              rcases hp with ⟨i, rfl⟩
                              have hlu := lookupShape_dagInputShapeEnv_of_nodup hAInNd i.val (by simp)
                              simp only [Array.getElem_toList] at hlu
                              simp [hlu]
                            obtain ⟨vEnvFinal, hEvDag, hShapesOut⟩ :=
                              evalDagNodes_valid (initDagEnv_shapesMatch (dagAneDesc aneProg hDag) xs) hNodesV
                            obtain ⟨tOut, htOut⟩ := hShapesOut (dagAneDesc aneProg hDag).outId
                              (dagAneDesc aneProg hDag).outDims hOutAne
                            have hRelFinal : RelMatchesCore relFinal vEnvFinal cEnvFinal :=
                              validateDagNodes_sound
                                (fun cn hm => hSatCore cn (hCdescNodes ▸ hm))
                                hNodesV hDom0 hRel0 hValNodes hEvDag
                            obtain ⟨cOutVal, hOutSh, hOutEnv, hOutEq⟩ :=
                              hRelFinal (dagAneDesc aneProg hDag).outId cdesc.outId hOutRel
                                (dagAneDesc aneProg hDag).outDims tOut htOut
                            have hYEq : yVal = cOutVal := by
                              rw [hCdescOutId] at hOutEnv
                              exact Option.some.inj (hYLookup.symm.trans hOutEnv)
                            subst hYEq
                            -- Connect `tOut` to `dagAneSem`
                            have hEvalTensor : (dagAneDesc aneProg hDag).evalTensor xs = some tOut := by
                              simp [DagAneDesc.evalTensor, hEvDag, htOut]
                            have hEvalGet : (dagAneDesc aneProg hDag).eval (dagAneDesc_valid aneProg hDag) xs = tOut := by
                              unfold DagAneDesc.eval; simp [hEvalTensor]
                            -- Connect `coreInputSurfaces` to `dagAneInputSurfaces aneProg hDag xs`
                            have hSurfsList : coreInputSurfacesList cdesc.inputs.toList env =
                                some (List.ofFn fun i : Fin (dagAneDesc aneProg hDag).inputs.size =>
                                  surfaceOf (dagAneDesc aneProg hDag).inputs[i].dims (xs i)) := by
                              have hListEq : cdesc.inputs.toList =
                                  List.ofFn (fun i : Fin (dagAneDesc aneProg hDag).inputs.size =>
                                    cdesc.inputs[i.val]'(by omega)) := by
                                apply List.ext_getElem
                                · simp [hInSz]
                                · intro j hj1 hj2; simp
                              rw [hListEq]
                              exact coreInputSurfacesList_ofFn _ _ env (fun i => by
                                obtain ⟨_, _, _, _, _, hSurf⟩ := hEachIn i
                                exact hSurf)
                            have hSurfsEq : coreInputSurfaces g hCore env =
                                some (dagAneInputSurfaces aneProg hDag xs) := by
                              unfold coreInputSurfaces dagAneInputSurfaces
                              change (coreInputSurfacesList cdesc.inputs.toList env).map List.toArray =
                                some ((dagAneDesc aneProg hDag).inputSurfaces xs)
                              rw [hSurfsList]
                              simp only [Option.map_some, Option.some.injEq, DagAneDesc.inputSurfaces]
                              apply Array.ext
                              · simp
                              · intro j hj1 hj2; simp
                            have hOutShCore : yVal.shape =
                                [1, (coreDagOutDims g hCore).c, (coreDagOutDims g hCore).h, (coreDagOutDims g hCore).w] := by
                              unfold coreDagOutDims
                              rw [← hOutDimEq]
                              exact hOutSh
                            refine ⟨xs, hOutShCore, hSurfsEq, ?_⟩
                            intro ch r col
                            unfold dagAneSem
                            rw [hEvalGet, hOutEq ch r col]
                            unfold tensorValToTensor
                            congr 1
                            apply Fin.ext
                            simp [flatIdx4D, coreDagOutDims, hOutDimEq, cdesc]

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

/-- Single-stage soundness of `Vane.Backend.LayoutSelect.lowerCoreToAne`. -/
theorem lowerCoreToAne_sound : Vane.Spec.S_lowerCoreToAne := by
  intro g opts aneProg hCore hLower
  exact validateCoreToAne_sound g aneProg hCore (lowerCoreToAne_validated g opts aneProg hLower)

/-- Unbroken end-to-end compilation soundness from `WellFormed` L1b `SSAGraph CoreOp`,
    through `dce → viewSimplify → fuseSiluCore → lowerCoreToAne → compileAneProgram`,
    to decoded ANE `.hwx` execution under `Vane.Spec.Machine.runProgram`. -/
theorem e2e_core_to_hwx_sound : Vane.Spec.S_e2e_core_to_hwx := by
  intro g0 fuel opts stripMode allowW aneProg aneOut cm hwf0 g2 hCore hLower hComp hTot env yCore hEval0
  let g_dce := dce g0
  have hwf_dce : WellFormed g_dce := wellFormed_dce g0 hwf0
  have hev_dce : evalGraphOutputs coreFp16Sem g_dce env = some [yCore] :=
    evalGraph_dce coreFp16Sem g0 hwf0 env [yCore] hEval0
  let g1 := viewSimplify g_dce fuel
  have hvs := evalGraph_viewSimplify coreFp16Sem coreFp16Sem_viewLaw fuel
  have hwf1 : WellFormed g1 := hvs.1 g_dce hwf_dce
  have hev1 : evalGraphOutputs coreFp16Sem g1 env = some [yCore] :=
    hvs.2 g_dce hwf_dce env [yCore] hev_dce
  have hev2 : evalGraphOutputs coreFp16Sem g2 env = some [yCore] :=
    s_fuseSiluCore_unfolded coreFp16Sem coreFp16Sem_siluLaw g1 hwf1 env [yCore] hev1
  obtain ⟨hDag, hDim, hLow⟩ := lowerCoreToAne_sound g2 opts aneProg hCore hLower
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

/-- Unfolded form of `e2e_core_to_hwx_sound` (registered in `Test/Audit.lean`). -/
theorem s_e2e_core_to_hwx_unfolded :
    ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
      (stripMode : StripMode) (allowW : Bool)
      (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
      WellFormed g0 →
      let g2 := fuseSiluCore (viewSimplify (dce g0) fuel)
      (hCore : CoreDagGraph g2) →
      lowerCoreToAne g2 opts = .ok aneProg →
      compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
      cm.verifySummary.total = aneProg.graph.nodes.size →
      ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
        evalGraphOutputs coreFp16Sem g0 env = some [yCore] →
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

end Vane.Proofs.V2
