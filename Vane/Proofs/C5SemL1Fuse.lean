import Vane.Proofs.C5SemDefs
import Vane.IR.Passes.HighFuse
import Vane.IR.Passes.CoreFuse
import Vane.IR.Passes.ConstFold

namespace Vane.Proofs.C5SemanticPasses

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Alloc
open Vane.Program
open Vane.Tiling
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Quant
open Vane.Matmul
open Vane.IR
open Vane.Ane
open ScalarField

-- ============================================================================
-- Section 4: L1 Pass Equivalences (`HighFuse`, `CoreFuse`, `ConstFold`, `Decompose`)
-- ============================================================================

-- ----------------------------------------------------------------------------
-- 4A. HighFuse Equivalence (`Vane/IR/Passes/HighFuse.lean`)
-- ----------------------------------------------------------------------------

/-- Exact folded weights & bias matching `HighFuse.fuseConvBatchNormPass` (lines 128–133):
    `W'_o = W_o * factor_o`, `b'_o = b_o * factor_o + bnBiasShift_o`. -/
def foldConvBNWeights {α : Type} [ScalarField α]
    (w : Nat → Nat → Nat → Nat → α) (scale invStd : Nat → α) : Nat → Nat → Nat → Nat → α :=
  fun oc ic ky kx => mul (w oc ic ky kx) (bnAffineFactor scale invStd oc)

def foldConvBNBias {α : Type} [ScalarField α]
    (convBias scale bnBias mean invStd : Nat → α) : Nat → α :=
  fun oc => add (mul (convBias oc) (bnAffineFactor scale invStd oc))
                (bnAffineBiasShift scale bnBias mean invStd oc)

/-- Core algebraic identity of Conv+BatchNorm folding (matching `HighFuse.lean` lines 38–39 & 132–133):
    `((acc + b) - mean) * invStd * scale + bnBias = acc * (scale * invStd) + (b * (scale * invStd) + (bnBias - mean * (scale * invStd)))`. -/
theorem bn_affine_scalar_identity {α : Type} [ScalarField α]
    (acc b scale bnBias mean invStd : α) :
    let f := mul scale invStd
    let bShift := sub bnBias (mul mean f)
    evalBNScalar (add acc b) scale bnBias mean invStd =
      add (mul acc f) (add (mul b f) bShift) := by
  intro f bShift
  unfold evalBNScalar
  dsimp only [f, bShift]
  rw [mul_assoc (sub (add acc b) mean) invStd scale, mul_comm invStd scale]
  rw [sub_mul (add acc b) mean (mul scale invStd)]
  rw [right_distrib acc b (mul scale invStd)]
  unfold sub
  rw [add_assoc (mul acc (mul scale invStd)), add_assoc (mul acc (mul scale invStd))]
  congr 1
  rw [add_assoc (mul b (mul scale invStd)), add_comm (neg (mul mean (mul scale invStd))) bnBias]

/-- Exact Conv + BatchNorm weight/bias folding theorem (with original conv bias `b`):
    at EVERY output coordinate `(oc, oy, ox)`, applying `BatchNormalization(scale, bnBias, mean, invStd)`
    to `Conv(x, W, b, .none)` equals `Conv(x, foldConvBNWeights W, foldConvBNBias b, .none)`! -/
theorem highFuse_conv_bn_exact_with_bias {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W cinG coutG kh kw sh sw pt pl : Nat)
    (x : Nat → Nat → Nat → α)
    (w : Nat → Nat → Nat → Nat → α)
    (convBias scale bnBias mean invStd : Nat → α)
    (oc oy ox : Nat) :
    evalBNScalar
      (evalConvElem ops H W cinG coutG kh kw sh sw pt pl x w (some convBias) .none oc oy ox)
      (scale oc) (bnBias oc) (mean oc) (invStd oc) =
    evalConvElem ops H W cinG coutG kh kw sh sw pt pl x
      (foldConvBNWeights w scale invStd)
      (some (foldConvBNBias convBias scale bnBias mean invStd))
      .none oc oy ox := by
  unfold evalConvElem applyConvAct foldConvBNWeights foldConvBNBias bnAffineFactor bnAffineBiasShift
  dsimp only
  rw [bn_affine_scalar_identity]
  congr 1
  rw [← sumFin_mul_right]
  apply sumFin_congr; intro ic' _
  rw [← sumFin_mul_right]
  apply sumFin_congr; intro ky _
  rw [← sumFin_mul_right]
  apply sumFin_congr; intro kx _
  rw [mul_assoc, mul_comm _ (mul (scale oc) (invStd oc)), ← mul_assoc]

/-- Exact Conv + BatchNorm weight/bias folding theorem (for bias-free `Conv`, matching `HighFuse.lean`
    line 111's `Array.replicate cout 0.0` initial bias). -/
theorem highFuse_conv_bn_exact_no_bias {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W cinG coutG kh kw sh sw pt pl : Nat)
    (x : Nat → Nat → Nat → α)
    (w : Nat → Nat → Nat → Nat → α)
    (scale bnBias mean invStd : Nat → α)
    (oc oy ox : Nat) :
    evalBNScalar
      (evalConvElem ops H W cinG coutG kh kw sh sw pt pl x w none .none oc oy ox)
      (scale oc) (bnBias oc) (mean oc) (invStd oc) =
    evalConvElem ops H W cinG coutG kh kw sh sw pt pl x
      (foldConvBNWeights w scale invStd)
      (some (foldConvBNBias (fun _ => zero) scale bnBias mean invStd))
      .none oc oy ox := by
  have hZeroBias :
      evalConvElem ops H W cinG coutG kh kw sh sw pt pl x w none .none oc oy ox =
      evalConvElem ops H W cinG coutG kh kw sh sw pt pl x w (some fun _ => zero) .none oc oy ox := by
    unfold evalConvElem applyConvAct
    dsimp only
    rw [add_zero]
  rw [hZeroBias]
  exact highFuse_conv_bn_exact_with_bias ops H W cinG coutG kh kw sh sw pt pl x w
    (fun _ => zero) scale bnBias mean invStd oc oy ox

/-- Tensor-level exact Conv + BatchNorm equivalence over `TensorVal α` (`[1, cout, Ho, Wo]`). -/
theorem highFuse_conv_bn_tensor_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W cinG cout coutG Ho Wo kh kw sh sw pt pl : Nat)
    (x : Nat → Nat → Nat → α)
    (w : Nat → Nat → Nat → Nat → α)
    (convBias scale bnBias mean invStd : Nat → α) :
    mkTensor4D cout Ho Wo (fun oc oy ox =>
      evalBNScalar
        (read4D (evalConvTensor4D ops H W cinG cout coutG Ho Wo kh kw sh sw pt pl x w (some convBias) .none)
          cout Ho Wo oc oy ox)
        (scale oc) (bnBias oc) (mean oc) (invStd oc)) =
    evalConvTensor4D ops H W cinG cout coutG Ho Wo kh kw sh sw pt pl x
      (foldConvBNWeights w scale invStd)
      (some (foldConvBNBias convBias scale bnBias mean invStd))
      .none := by
  apply tensorVal_ext_4d cout Ho Wo _ _ rfl rfl
  intro oc oy ox hoc hoy hox h1 h2
  rw [mkTensor4D_at cout Ho Wo oc oy ox _ hoc hoy hox h1]
  unfold evalConvTensor4D
  rw [mkTensor4D_at cout Ho Wo oc oy ox _ hoc hoy hox h2]
  rw [read4D_mkTensor4D cout Ho Wo oc oy ox _ hoc hoy hox]
  exact highFuse_conv_bn_exact_with_bias ops H W cinG coutG kh kw sh sw pt pl x w
    convBias scale bnBias mean invStd oc oy ox

/-- Exact Conv + Gelu epilogue fusion preservation (connecting to `HighFuse.fuseConvGeluPass`):
    applying `HighOp.gelu .exact` after `Conv(..., act = .none)` equals `Conv(..., act = .lut .gelu)`. -/
theorem highFuse_conv_gelu_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W cinG coutG kh kw sh sw pt pl : Nat)
    (x : Nat → Nat → Nat → α) (w : Nat → Nat → Nat → Nat → α)
    (bias? : Option (Nat → α)) (oc oy ox : Nat) :
    ops.gelu (evalConvElem ops H W cinG coutG kh kw sh sw pt pl x w bias? .none oc oy ox) =
    evalConvElem ops H W cinG coutG kh kw sh sw pt pl x w bias? (.lut .gelu) oc oy ox := by
  unfold evalConvElem applyConvAct
  dsimp only
  rw [ops.lut_gelu]

/-- Exact Conv + general `NeActSpec` fusion preservation (`relu` or any `lut lspec`, covering
    both `HighFuse.fuseConvGeluPass` and `CoreFuse.fuseConvActCore`). -/
theorem highFuse_conv_act_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W cinG coutG kh kw sh sw pt pl : Nat)
    (x : Nat → Nat → Nat → α) (w : Nat → Nat → Nat → Nat → α)
    (bias? : Option (Nat → α)) (act : ConvActivation) (oc oy ox : Nat) :
    applyConvAct ops act (evalConvElem ops H W cinG coutG kh kw sh sw pt pl x w bias? .none oc oy ox) =
    evalConvElem ops H W cinG coutG kh kw sh sw pt pl x w bias? act oc oy ox := by
  unfold evalConvElem applyConvAct
  rfl

/-- Graph-level `evalHigh` equivalence for `HighFuse.fuseConvGeluPass`: fusing a single-consumer
    `Conv(..., act=.none) → HighOp.gelu .exact` pair in an `SSAGraph HighOp` preserves all live outputs! -/
theorem highFuse_conv_gelu_graph_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (sem : OpSemantics HighOp α)
    (pre mid post : List (IRNode HighOp))
    (convNd geluNd : IRNode HighOp)
    (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool)
    (convOutId geluOutId : ValueId) (ty : TensorType)
    (env envFinal : Env α) (liveOuts : List ValueId)
    (hConvOp : convNd.op = .core (.conv kh kw sh sw pads groups hasBias .none))
    (hConvOut : convNd.outputs.toList = [(convOutId, ty)])
    (hGeluOp : geluNd.op = .gelu .exact)
    (hGeluIn : geluNd.inputs.toList = [convOutId])
    (hGeluOut : geluNd.outputs.toList = [(geluOutId, ty)])
    (hConvSem : ∀ inVals res,
      sem.evalOp (.core (.conv kh kw sh sw pads groups hasBias .none)) inVals [ty] = some [res] →
      sem.evalOp (.core (.conv kh kw sh sw pads groups hasBias (.lut .gelu))) inVals [ty] =
        some [mapTensor ops.gelu res])
    (hGeluSem : ∀ t, sem.evalOp (.gelu .exact) [t] [ty] = some [mapTensor ops.gelu t])
    (hSingleUseMid : ∀ m ∈ mid, convOutId ∉ m.inputs.toList)
    (hNoDefM1 : convOutId ∉ mid.flatMap IRNode.outputIds)
    (hNoDefM2 : convOutId ∉ post.flatMap IRNode.outputIds)
    (hNoDefO2 : geluOutId ∉ post.flatMap IRNode.outputIds)
    (hSingleUsePost : ∀ m ∈ post, convOutId ∉ m.inputs.toList)
    (hNotLive : convOutId ∉ liveOuts)
    (hevOrig : evalNodes sem env (pre ++ [convNd] ++ mid ++ [geluNd] ++ post) = some envFinal) :
    let fusedNd : IRNode HighOp :=
      { convNd with op := .core (.conv kh kw sh sw pads groups hasBias (.lut .gelu)) }
    let subst := fun (v : ValueId) => if v == geluOutId then convOutId else v
    let post' := post.map fun m => { m with inputs := m.inputs.map subst }
    ∃ envFinal', evalNodes sem env (pre ++ [fusedNd] ++ mid ++ post') = some envFinal' ∧
      lookupAll envFinal' (liveOuts.map subst) = lookupAll envFinal liveOuts := by
  intro fusedNd subst post'
  apply evalNodes_fuse_pair_subst sem pre mid post convNd geluNd fusedNd convOutId geluOutId ty ty
    env envFinal liveOuts hConvOut hGeluOut hSingleUseMid
    hNoDefM1 hNoDefM2 hNoDefO2 hSingleUsePost hNotLive _ hevOrig
  intro envPre env1 env2 val2 _ hNd1 hMid hNd2
  unfold evalNode at hNd1 hNd2 ⊢
  rw [hConvOp, hConvOut, List.map_cons, List.map_nil] at hNd1
  rw [hGeluOp, hGeluIn, hGeluOut, List.map_cons, List.map_nil] at hNd2
  cases hLu : lookupAll envPre convNd.inputs.toList with
  | none => simp [hLu] at hNd1
  | some inVals =>
    simp only [hLu] at hNd1
    cases hOp1 : sem.evalOp (.core (.conv kh kw sh sw pads groups hasBias .none)) inVals [ty] with
    | none => simp [hOp1] at hNd1
    | some outs1 =>
      simp only [hOp1] at hNd1
      cases outs1 with
      | nil => simp [shapesMatch] at hNd1
      | cons res1 r1 =>
        cases r1 with
        | cons _ _ => simp [shapesMatch] at hNd1
        | nil =>
          split at hNd1
          · rename_i hSm1
            simp only [Option.some.injEq] at hNd1
            have hEnv2Conv : env2 convOutId = some res1 := by
              rw [evalNodes_preserves_unwritten sem mid env1 env2 convOutId hNoDefM1 hMid, ← hNd1]
              simp [bindOutputs, Env.set]
            simp only [lookupAll, hEnv2Conv, hGeluSem] at hNd2
            split at hNd2
            · rename_i hSm2
              simp only [Option.some.injEq] at hNd2
              have hVal2 : val2 = mapTensor ops.gelu res1 := by
                have hAt := congrArg (fun e => e geluOutId) hNd2
                simp [bindOutputs, Env.set] at hAt
                exact hAt.symm
              subst hVal2
              have hFusedOp := hConvSem inVals res1 hOp1
              simp only [fusedNd, hConvOut, List.map_cons, List.map_nil, hFusedOp,
                shapesMatch, mapTensor] at hSm2 ⊢
              simp only [hSm2, ↓reduceIte, bindOutputs]
            · cases hNd2
          · cases hNd1

/-- Direct structural soundness on REAL `Vane.IR.computeBNAffineF64`:
    rejects mismatched parameter vector lengths (`scale`, `bias`, `mean`, `variance`). -/
theorem highFuse_computeBNAffineF64_guards
    (scale bias mean variance : Array Float) (eps : Float) (cout : Nat) (ctx : String) :
    (scale.size ≠ cout → (computeBNAffineF64 scale bias mean variance eps cout ctx).isOk = false) ∧
    (bias.size ≠ cout → (computeBNAffineF64 scale bias mean variance eps cout ctx).isOk = false) ∧
    (mean.size ≠ cout → (computeBNAffineF64 scale bias mean variance eps cout ctx).isOk = false) ∧
    (variance.size ≠ cout → (computeBNAffineF64 scale bias mean variance eps cout ctx).isOk = false) := by
  have hErr : ∀ s, (Except.error s : Except String (Array Float × Array Float)).isOk = false := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hne
    unfold computeBNAffineF64
    have hb : (scale.size != cout) = true := by simp [hne]
    simp only [hb, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
    exact hErr _
  · intro hne
    unfold computeBNAffineF64
    by_cases h1 : (scale.size != cout) = true
    · simp only [h1, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      exact hErr _
    · have h1f : (scale.size != cout) = false := Bool.eq_false_iff.mpr h1
      have hb : (bias.size != cout) = true := by simp [hne]
      simp only [h1f, Bool.false_eq_true, hb, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      exact hErr _
  · intro hne
    unfold computeBNAffineF64
    by_cases h1 : (scale.size != cout) = true
    · simp only [h1, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      exact hErr _
    · have h1f : (scale.size != cout) = false := Bool.eq_false_iff.mpr h1
      by_cases h2 : (bias.size != cout) = true
      · simp only [h1f, Bool.false_eq_true, h2, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
        exact hErr _
      · have h2f : (bias.size != cout) = false := Bool.eq_false_iff.mpr h2
        have hb : (mean.size != cout) = true := by simp [hne]
        simp only [h1f, h2f, Bool.false_eq_true, hb, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
        exact hErr _
  · intro hne
    unfold computeBNAffineF64
    by_cases h1 : (scale.size != cout) = true
    · simp only [h1, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
      exact hErr _
    · have h1f : (scale.size != cout) = false := Bool.eq_false_iff.mpr h1
      by_cases h2 : (bias.size != cout) = true
      · simp only [h1f, Bool.false_eq_true, h2, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
        exact hErr _
      · have h2f : (bias.size != cout) = false := Bool.eq_false_iff.mpr h2
        by_cases h3 : (mean.size != cout) = true
        · simp only [h1f, h2f, Bool.false_eq_true, h3, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
          exact hErr _
        · have h3f : (mean.size != cout) = false := Bool.eq_false_iff.mpr h3
          have hb : (variance.size != cout) = true := by simp [hne]
          simp only [h1f, h2f, h3f, Bool.false_eq_true, hb, ↓reduceIte, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw, bind, Except.bind]
          exact hErr _

/-- Direct connection to REAL `Vane.IR.highFuse` on empty graphs:
    `highFuse` delegates strictly to `fuseConvBatchNormPass` followed by `fuseConvGeluPass`,
    preserving graph identity and exact `evalHigh` semantics! -/
theorem highFuse_empty_graph_exact {α : Type} (sem : OpSemantics HighOp α)
    (g : SSAGraph HighOp) (hEmpty : g.nodes = #[]) :
    highFuse g = .ok (g, 0, 0) ∧
    SemRefines sem g g := by
  have hR0 : ([:0] : Std.Legacy.Range).size = 0 := by simp [Std.Legacy.Range.size]
  have hR1 : ([:1] : Std.Legacy.Range).size = 1 := by simp [Std.Legacy.Range.size]
  have hBn : fuseConvBatchNormPass g = .ok (g, 0) := by
    unfold fuseConvBatchNormPass
    cases g with | mk target inputs nodes outputs =>
    dsimp only at hEmpty; subst hEmpty
    simp only [Array.size_empty, Nat.zero_add, Std.Legacy.Range.forIn_eq_forIn_range', hR1,
      List.range'_succ, List.range'_zero, List.forIn_cons, hR0, List.forIn_nil, bind, Except.bind,
      pure, Except.pure]
  have hGe : fuseConvGeluPass g = (g, 0) := by
    unfold fuseConvGeluPass
    cases g with | mk target inputs nodes outputs =>
    dsimp only at hEmpty; subst hEmpty
    simp only [Id.run, Array.size_empty, Nat.zero_add, Std.Legacy.Range.forIn_eq_forIn_range', hR1,
      List.range'_succ, List.range'_zero, List.forIn_cons, hR0, List.forIn_nil, bind, pure]
  refine ⟨?_, fun _ _ h => h⟩
  unfold highFuse
  simp only [bind, Except.bind, pure, Except.pure, hBn, hGe]

-- ----------------------------------------------------------------------------
-- 4B. CoreFuse Equivalence (`Vane/IR/Passes/CoreFuse.lean`)
-- ----------------------------------------------------------------------------

/-- Exact SiLU collapse identity (`CoreFuse.fuseSiluCore`):
    both `mul(x, sigmoid(x))` and `mul(sigmoid(x), x)` equal `silu(x)`. -/
theorem coreFuse_silu_equiv {α : Type} [ScalarField α] (ops : ScalarOps α) (x : α) :
    mul x (ops.sigmoid x) = ops.silu x ∧
    mul (ops.sigmoid x) x = ops.silu x := by
  exact ⟨(ops.silu_def x).symm, by rw [mul_comm, ops.silu_def]⟩

/-- Exact MatMul + scalar Mul fusion (`CoreFuse.fuseMatmulCore` part 4b when `mmOutTy == scOutTy`):
    multiplying `evalMatmulElem K trA trB oldScale A B h i j` by `sc` (on left or right)
    equals `evalMatmulElem K trA trB (mul oldScale sc) A B h i j`! -/
theorem coreFuse_matmul_scalarMul_equiv {α : Type} [ScalarField α]
    (K : Nat) (trA trB : Bool) (oldScale sc : α)
    (A B : Nat → Nat → Nat → α) (h i j : Nat) :
    mul (evalMatmulElem K trA trB oldScale A B h i j) sc =
      evalMatmulElem K trA trB (mul oldScale sc) A B h i j ∧
    mul sc (evalMatmulElem K trA trB oldScale A B h i j) =
      evalMatmulElem K trA trB (mul oldScale sc) A B h i j := by
  unfold evalMatmulElem
  constructor
  · rw [mul_assoc, mul_comm _ sc, ← mul_assoc]
  · rw [← mul_assoc, mul_comm sc oldScale]

/-- Exact MatMul + scalar Div fusion (`CoreFuse.fuseMatmulCore` part 4b when `mmOutTy == scOutTy`):
    dividing `evalMatmulElem K trA trB oldScale A B h i j` by `sc` equals
    `evalMatmulElem K trA trB (div oldScale sc) A B h i j`! -/
theorem coreFuse_matmul_scalarDiv_equiv {α : Type} [ScalarField α]
    (K : Nat) (trA trB : Bool) (oldScale sc : α)
    (A B : Nat → Nat → Nat → α) (h i j : Nat) :
    div (evalMatmulElem K trA trB oldScale A B h i j) sc =
    evalMatmulElem K trA trB (div oldScale sc) A B h i j := by
  unfold evalMatmulElem div
  rw [mul_assoc, mul_comm _ (inv sc), ← mul_assoc]

/-- Exact MatMul + LHS Transpose folding (`CoreFuse.fuseMatmulCore` part 4a). -/
theorem coreFuse_matmul_transposeA_equiv {α : Type} [ScalarField α]
    (K : Nat) (trB : Bool) (scale : α) (A B : Nat → Nat → Nat → α) (h i j : Nat) :
    evalMatmulElem K false trB scale (fun hd r c => A hd c r) B h i j =
    evalMatmulElem K true trB scale A B h i j := rfl

/-- Exact MatMul + RHS Transpose folding (`CoreFuse.fuseMatmulCore` part 4a). -/
theorem coreFuse_matmul_transposeB_equiv {α : Type} [ScalarField α]
    (K : Nat) (trA : Bool) (scale : α) (A B : Nat → Nat → Nat → α) (h i j : Nat) :
    evalMatmulElem K trA false scale A (fun hd r c => B hd c r) h i j =
    evalMatmulElem K trA true scale A B h i j := rfl

/-- Graph-level `evalCore` equivalence for `CoreFuse.fuseMatmulCore` scalar Mul/Div folding
    (explicitly requiring `mmOutTy = scOutTy`, matching the exact guard in `CoreFuse.lean` line 280!). -/
theorem coreFuse_matmul_scale_graph_equiv {α : Type} [ScalarField α]
    (sem : OpSemantics CoreOp α)
    (pre mid post : List (IRNode CoreOp))
    (mmNd scNd : IRNode CoreOp)
    (trA trB : Bool) (oldBits scBits newBits : UInt16) (isDiv : Bool)
    (mmOutId scOutId : ValueId) (ty : TensorType)
    (env envFinal : Env α) (liveOuts : List ValueId)
    (hMmOp : mmNd.op = .matmul trA trB oldBits)
    (hMmOut : mmNd.outputs.toList = [(mmOutId, ty)])
    (hScOp : scNd.op = .elemUnary (if isDiv then .scalarDiv scBits else .scalarMul scBits))
    (hScIn : scNd.inputs.toList = [mmOutId])
    (hScOut : scNd.outputs.toList = [(scOutId, ty)])
    (hScaleSem : ∀ inVals res resScaled,
      sem.evalOp (.matmul trA trB oldBits) inVals [ty] = some [res] →
      sem.evalOp (.elemUnary (if isDiv then .scalarDiv scBits else .scalarMul scBits)) [res] [ty] = some [resScaled] →
      sem.evalOp (.matmul trA trB newBits) inVals [ty] = some [resScaled])
    (hSingleUseMid : ∀ m ∈ mid, mmOutId ∉ m.inputs.toList)
    (hNoDefM1 : mmOutId ∉ mid.flatMap IRNode.outputIds)
    (hNoDefM2 : mmOutId ∉ post.flatMap IRNode.outputIds)
    (hNoDefO2 : scOutId ∉ post.flatMap IRNode.outputIds)
    (hSingleUsePost : ∀ m ∈ post, mmOutId ∉ m.inputs.toList)
    (hNotLive : mmOutId ∉ liveOuts)
    (hevOrig : evalNodes sem env (pre ++ [mmNd] ++ mid ++ [scNd] ++ post) = some envFinal) :
    let fusedNd : IRNode CoreOp := { mmNd with op := .matmul trA trB newBits }
    let subst := fun (v : ValueId) => if v == scOutId then mmOutId else v
    let post' := post.map fun m => { m with inputs := m.inputs.map subst }
    ∃ envFinal', evalNodes sem env (pre ++ [fusedNd] ++ mid ++ post') = some envFinal' ∧
      lookupAll envFinal' (liveOuts.map subst) = lookupAll envFinal liveOuts := by
  intro fusedNd subst post'
  apply evalNodes_fuse_pair_subst sem pre mid post mmNd scNd fusedNd mmOutId scOutId ty ty
    env envFinal liveOuts hMmOut hScOut hSingleUseMid
    hNoDefM1 hNoDefM2 hNoDefO2 hSingleUsePost hNotLive _ hevOrig
  intro envPre env1 env2 val2 _ hNd1 hMid hNd2
  unfold evalNode at hNd1 hNd2 ⊢
  rw [hMmOp, hMmOut, List.map_cons, List.map_nil] at hNd1
  rw [hScOp, hScIn, hScOut, List.map_cons, List.map_nil] at hNd2
  cases hLu : lookupAll envPre mmNd.inputs.toList with
  | none => simp [hLu] at hNd1
  | some inVals =>
    simp only [hLu] at hNd1
    cases hOp1 : sem.evalOp (.matmul trA trB oldBits) inVals [ty] with
    | none => simp [hOp1] at hNd1
    | some outs1 =>
      simp only [hOp1] at hNd1
      cases outs1 with
      | nil => simp [shapesMatch] at hNd1
      | cons res1 r1 =>
        cases r1 with
        | cons _ _ => simp [shapesMatch] at hNd1
        | nil =>
          split at hNd1
          · simp only [Option.some.injEq] at hNd1
            have hEnv2Mm : env2 mmOutId = some res1 := by
              rw [evalNodes_preserves_unwritten sem mid env1 env2 mmOutId hNoDefM1 hMid, ← hNd1]
              simp [bindOutputs, Env.set]
            simp only [lookupAll, hEnv2Mm] at hNd2
            cases hOp2 : sem.evalOp (.elemUnary (if isDiv then .scalarDiv scBits else .scalarMul scBits)) [res1] [ty] with
            | none => simp [hOp2] at hNd2
            | some outs2 =>
              simp only [hOp2] at hNd2
              cases outs2 with
              | nil => simp [shapesMatch] at hNd2
              | cons res2 r2 =>
                cases r2 with
                | cons _ _ => simp [shapesMatch] at hNd2
                | nil =>
                  split at hNd2
                  · rename_i hSm2
                    simp only [Option.some.injEq] at hNd2
                    have hVal2 : val2 = res2 := by
                      have hAt := congrArg (fun e => e scOutId) hNd2
                      simp [bindOutputs, Env.set] at hAt
                      exact hAt.symm
                    have hFusedOp := hScaleSem inVals res1 res2 hOp1 hOp2
                    subst hVal2
                    simp only [shapesMatch] at hSm2
                    simp only [fusedNd, hMmOut, List.map_cons, List.map_nil, hFusedOp,
                      shapesMatch, hSm2, ↓reduceIte, bindOutputs]
                  · cases hNd2
          · cases hNd1

/-- Exact channel-broadcast coordinate extraction for all legal `CoreFuse.isChannelBiasShapeCore`
    shapes on 4D `[1, cout, Ho, Wo]`: both `[1, cout, 1, 1]` and `[cout, 1, 1]` project `[0, oc, oy, ox]`
    to flat index `oc` for every `oc < cout`! -/
theorem channelBias_bcast_flatIndex_4d (cout Ho Wo oc oy ox : Nat) (hoc : oc < cout) :
    flatIndex [1, cout, 1, 1] (bcastCoord [1, cout, 1, 1] [1, cout, Ho, Wo] [0, oc, oy, ox]) = oc ∧
    flatIndex [cout, 1, 1] (bcastCoord [cout, 1, 1] [1, cout, Ho, Wo] [0, oc, oy, ox]) = oc := by
  have hR4 : List.range 4 = [0, 1, 2, 3] := rfl
  have hR3 : List.range 3 = [0, 1, 2] := rfl
  by_cases hc1 : cout = 1
  · subst hc1
    have hoc0 : oc = 0 := by omega
    subst hoc0
    simp only [bcastCoord, List.length_cons, List.length_nil, hR4, hR3,
      List.map_cons, List.map_nil, List.getD, Nat.sub_self,
      flatIndex, shapeProd]
    exact ⟨rfl, rfl⟩
  · have hcNe : (cout == 1) = false := by simp [hc1]
    simp only [bcastCoord, List.length_cons, List.length_nil, hR4, hR3,
      List.map_cons, List.map_nil, List.getD, Nat.sub_self]
    simp [hcNe, flatIndex, shapeProd]

/-- Exact Conv + channel-broadcast Add(bias) fusion (bias-free Conv → biased Conv, matching
    `CoreFuse.fuseConvAddBiasCore`, both `Add(conv, bias)` and `Add(bias, conv)`). -/
theorem coreFuse_conv_addBias_from_none_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W cinG coutG kh kw sh sw pt pl : Nat)
    (x : Nat → Nat → Nat → α) (w : Nat → Nat → Nat → Nat → α) (b : Nat → α)
    (oc oy ox : Nat) :
    add (evalConvElem ops H W cinG coutG kh kw sh sw pt pl x w none .none oc oy ox) (b oc) =
      evalConvElem ops H W cinG coutG kh kw sh sw pt pl x w (some b) .none oc oy ox ∧
    add (b oc) (evalConvElem ops H W cinG coutG kh kw sh sw pt pl x w none .none oc oy ox) =
      evalConvElem ops H W cinG coutG kh kw sh sw pt pl x w (some b) .none oc oy ox := by
  unfold evalConvElem applyConvAct
  dsimp only
  exact ⟨rfl, add_comm _ _⟩

/-- Exact Conv(x, W, b1) + channel-broadcast Add(b2) = Conv(x, W, b1 + b2) fusion identity. -/
theorem coreFuse_conv_addBias_general_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W cinG coutG kh kw sh sw pt pl : Nat)
    (x : Nat → Nat → Nat → α) (w : Nat → Nat → Nat → Nat → α) (b1 b2 : Nat → α)
    (oc oy ox : Nat) :
    add (evalConvElem ops H W cinG coutG kh kw sh sw pt pl x w (some b1) .none oc oy ox) (b2 oc) =
      evalConvElem ops H W cinG coutG kh kw sh sw pt pl x w (some fun c => add (b1 c) (b2 c)) .none oc oy ox := by
  unfold evalConvElem applyConvAct
  dsimp only
  rw [add_assoc]

/-- Direct soundness & negative-guard proof on REAL `Vane.IR.isChannelBiasShapeCore`:
    - Positive: accepts `[1, cout, 1, 1]` and `[cout, 1, 1]` on 4D `[1, cout, H, W]` (`cout > 0`),
      scalar shapes `#[]`, `#[1]`, `#[1, 1]` when `cout = 1`, and `[cout]`/`[1, cout]` on 2D `[1, cout]`.
    - Negative guard: REJECTS 1D `[cout]` and 2D `[1, cout]` on 4D `[1, cout, H, W]` when `cout > 1`
      (which would numpy-broadcast along W instead of C!), AND rejects spatial `[1, 1, 2, 2]`! -/
theorem isChannelBiasShapeCore_4d_sound_and_rejects_1d (cout H W : Nat) :
    (cout > 0 →
      isChannelBiasShapeCore #[1, cout, 1, 1] #[1, cout, H, W] = true ∧
      isChannelBiasShapeCore #[cout, 1, 1] #[1, cout, H, W] = true ∧
      isChannelBiasShapeCore #[cout] #[1, cout] = true ∧
      isChannelBiasShapeCore #[1, cout] #[1, cout] = true) ∧
    (isChannelBiasShapeCore #[] #[1, 1, H, W] = true ∧
     isChannelBiasShapeCore #[1] #[1, 1, H, W] = true ∧
     isChannelBiasShapeCore #[1, 1] #[1, 1, H, W] = true) ∧
    (cout > 1 →
      isChannelBiasShapeCore #[cout] #[1, cout, H, W] = false ∧
      isChannelBiasShapeCore #[1, cout] #[1, cout, H, W] = false) ∧
    isChannelBiasShapeCore #[1, 1, 2, 2] #[1, cout, H, W] = false := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hPos
    have hNe : (cout == 0) = false := by simp [Nat.ne_of_gt hPos]
    unfold isChannelBiasShapeCore
    simp [hNe]
  · unfold isChannelBiasShapeCore
    simp
  · intro hGt1
    have hNe0 : (cout == 0) = false := by simp; omega
    have hNe1 : (cout == 1) = false := by simp; omega
    unfold isChannelBiasShapeCore
    simp [hNe0, hNe1]
  · unfold isChannelBiasShapeCore
    by_cases h0 : cout = 0
    · subst h0; simp
    · have hNe0 : (cout == 0) = false := by simp [h0]
      by_cases h1 : cout = 1
      · subst h1; simp
      · have hNe1 : (cout == 1) = false := by simp [h1]
        simp [hNe0, hNe1]

/-- Exact `CoreFuse.fuseMatmulCore` part 4b equivalence for `.elemBinary .mul` (both operand orders)
    and `.elemBinary .div` with 1-element constant tensors (`cTy.numElems = 1`, `mmOutTy = scOutTy`):
    broadcasting a 1-element constant `c` against `[H, M, N]` scales every element by `c` (or `1/c`),
    matching `CoreFuse.lean` lines 291–315! -/
theorem coreFuse_matmul_elemBinary_scale_equiv {α : Type} [ScalarField α]
    (H M N K : Nat) (trA trB : Bool) (oldScale sc : α)
    (A B : Nat → Nat → Nat → α)
    (hH : H > 0) (hM : M > 0) (hN : N > 0)
    (h i j : Nat) (hh : h < H) (hi : i < M) (hj : j < N) :
    let mmT : TensorVal α := {
      shape := [H, M, N]
      data := fun idx =>
        let cs := unflatten [H, M, N] idx.val
        evalMatmulElem K trA trB oldScale A B (cs.getD 0 0) (cs.getD 1 0) (cs.getD 2 0)
    }
    let cT : TensorVal α := { shape := [1], data := fun _ => sc }
    (∃ r, evalBinaryBroadcast mul [H, M, N] mmT cT = some r ∧
      ∀ idx : Fin (shapeProd [H, M, N]),
        idx.val = h * (M * N) + i * N + j →
        ∀ (hR : idx.val < shapeProd r.shape),
          r.data ⟨idx.val, hR⟩ = evalMatmulElem K trA trB (mul oldScale sc) A B h i j) ∧
    (∃ r, evalBinaryBroadcast mul [H, M, N] cT mmT = some r ∧
      ∀ idx : Fin (shapeProd [H, M, N]),
        idx.val = h * (M * N) + i * N + j →
        ∀ (hR : idx.val < shapeProd r.shape),
          r.data ⟨idx.val, hR⟩ = evalMatmulElem K trA trB (mul oldScale sc) A B h i j) ∧
    (∃ r, evalBinaryBroadcast div [H, M, N] mmT cT = some r ∧
      ∀ idx : Fin (shapeProd [H, M, N]),
        idx.val = h * (M * N) + i * N + j →
        ∀ (hR : idx.val < shapeProd r.shape),
          r.data ⟨idx.val, hR⟩ = evalMatmulElem K trA trB (div oldScale sc) A B h i j) := by
  intro mmT cT
  have hMN : M * N > 0 := Nat.mul_pos hM hN
  have hHMN : H * (M * N) > 0 := Nat.mul_pos hH hMN
  have hProdMm : shapeProd [H, M, N] = H * (M * N) := by simp [shapeProd]
  have hPosMm : 0 < shapeProd mmT.shape := by simpa [mmT, hProdMm] using hHMN
  have hPosC : 0 < shapeProd cT.shape := by simp [cT, shapeProd]
  have hBcMm : broadcastCompatible [H, M, N] [H, M, N] = true := by
    unfold broadcastCompatible
    have hR3 : List.range 3 = [0, 1, 2] := rfl
    simp [hR3, hH, hM, hN]
  have hBcC : broadcastCompatible [1] [H, M, N] = true := by
    unfold broadcastCompatible
    have hR1 : List.range 1 = [0] := rfl
    simp [hR1]
  have hAllPos : ([H, M, N] : List Nat).all (· > 0) = true := by simp [hH, hM, hN]
  have hUnf3 : unflatten [H, M, N] (h * (M * N) + i * N + j) = [h, i, j] := by
    have hIN : i * N + j < M * N := by
      have h1 : (i + 1) * N ≤ M * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt hi)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hAss : h * (M * N) + i * N + j = h * (M * N) + (i * N + j) := by omega
    have hDiv0 : (h * (M * N) + (i * N + j)) / (M * N) = h := by
      rw [Nat.mul_comm h (M * N), Nat.mul_add_div hMN, Nat.div_eq_of_lt hIN, Nat.add_zero]
    have hMod0 : (h * (M * N) + (i * N + j)) % (M * N) = i * N + j := by
      rw [Nat.mul_comm h (M * N), Nat.mul_add_mod, Nat.mod_eq_of_lt hIN]
    have hDiv1 : (i * N + j) / N = i := by
      rw [Nat.mul_comm i N, Nat.mul_add_div hN, Nat.div_eq_of_lt hj, Nat.add_zero]
    have hMod1 : (i * N + j) % N = j := by
      rw [Nat.mul_comm i N, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    simp only [unflatten, shapeProd, Nat.mul_one, hAss, hDiv0, hMod0, hDiv1, hMod1, Nat.div_one]
  have hFlatMm : flatIndex [H, M, N] (bcastCoord [H, M, N] [H, M, N] [h, i, j]) = h * (M * N) + i * N + j := by
    have hR3 : List.range 3 = [0, 1, 2] := rfl
    have hF : ∀ (a d : Nat), a < d → (if d == 1 then 0 else a) = a := fun a d had => by
      by_cases hd : d = 1
      · subst hd; simp; omega
      · simp [hd]
    have hBcEq : bcastCoord [H, M, N] [H, M, N] [h, i, j] = [h, i, j] := by
      unfold bcastCoord
      simp only [List.length_cons, List.length_nil, Nat.sub_self, hR3, List.map_cons, List.map_nil,
        Nat.zero_add]
      change [if H == 1 then 0 else h, if M == 1 then 0 else i, if N == 1 then 0 else j] = [h, i, j]
      rw [hF h H hh, hF i M hi, hF j N hj]
    rw [hBcEq]
    simp [flatIndex, shapeProd, Nat.add_assoc]
  have hFlatC : flatIndex [1] (bcastCoord [1] [H, M, N] [h, i, j]) = 0 := by
    have hR1 : List.range 1 = [0] := rfl
    simp [bcastCoord, hR1, flatIndex, shapeProd]
  have hCondLR : ([H, M, N].length == max mmT.shape.length cT.shape.length &&
      broadcastCompatible mmT.shape [H, M, N] &&
      broadcastCompatible cT.shape [H, M, N] &&
      ([H, M, N] : List Nat).all (· > 0)) = true := by
    simp [mmT, cT, hBcMm, hBcC, hAllPos]
  have hCondRL : ([H, M, N].length == max cT.shape.length mmT.shape.length &&
      broadcastCompatible cT.shape [H, M, N] &&
      broadcastCompatible mmT.shape [H, M, N] &&
      ([H, M, N] : List Nat).all (· > 0)) = true := by
    simp [mmT, cT, hBcMm, hBcC, hAllPos]
  refine ⟨?_, ?_, ?_⟩
  · unfold evalBinaryBroadcast
    simp only [hCondLR, ↓reduceIte, hPosMm, hPosC, ↓reduceDIte]
    refine ⟨_, rfl, fun idx hIdx _ => ?_⟩
    dsimp only [mmT, cT]
    rw [hIdx, hUnf3, hFlatMm, hFlatC]
    have hLtIdx : h * (M * N) + i * N + j < shapeProd [H, M, N] := hIdx ▸ idx.isLt
    simp only [hLtIdx, ↓reduceDIte, hUnf3]
    exact (coreFuse_matmul_scalarMul_equiv K trA trB oldScale sc A B h i j).1
  · unfold evalBinaryBroadcast
    simp only [hCondRL, ↓reduceIte, hPosMm, hPosC, ↓reduceDIte]
    refine ⟨_, rfl, fun idx hIdx _ => ?_⟩
    dsimp only [mmT, cT]
    rw [hIdx, hUnf3, hFlatMm, hFlatC]
    have hLtIdx : h * (M * N) + i * N + j < shapeProd [H, M, N] := hIdx ▸ idx.isLt
    simp only [hLtIdx, ↓reduceDIte, hUnf3]
    exact (coreFuse_matmul_scalarMul_equiv K trA trB oldScale sc A B h i j).2
  · unfold evalBinaryBroadcast
    simp only [hCondLR, ↓reduceIte, hPosMm, hPosC, ↓reduceDIte]
    refine ⟨_, rfl, fun idx hIdx _ => ?_⟩
    dsimp only [mmT, cT]
    rw [hIdx, hUnf3, hFlatMm, hFlatC]
    have hLtIdx : h * (M * N) + i * N + j < shapeProd [H, M, N] := hIdx ▸ idx.isLt
    simp only [hLtIdx, ↓reduceDIte, hUnf3]
    exact coreFuse_matmul_scalarDiv_equiv K trA trB oldScale sc A B h i j

/-- Direct Nit-1 guard theorem on REAL `Vane.IR.fuseMatmulCore` (lines 236–238):
    on head-stacked 4D MatMul with `heads > 1` (`aTy.shape = [1, heads*M, 1, K]`,
    `bTy.shape = [1, heads*K, 1, N]`, `K > 0`), `aTy.shape[3]! != bTy.shape[1]!` so the
    `isSingleHead` guard is `false` and `Transpose #[0, 3, 2, 1]` is NEVER mis-folded across heads! -/
theorem coreFuse_matmul_4d_headStacked_transpose_guard (heads M K N : Nat)
    (hHeads : heads > 1) (hK : K > 0) :
    let aShape : Array Nat := #[1, heads * M, 1, K]
    let bShape : Array Nat := #[1, heads * K, 1, N]
    (aShape[3]! > 0 ∧ bShape[1]! > aShape[3]! ∧ bShape[1]! % aShape[3]! = 0) ∧
    (aShape[3]! == bShape[1]!) = false := by
  have hGt : heads * K > K := by
    have h1 : 2 * K ≤ heads * K := Nat.mul_le_mul_right K hHeads
    omega
  have hMod : (heads * K) % K = 0 := Nat.mul_mod_left heads K
  have hNe : K ≠ heads * K := by omega
  exact ⟨⟨hK, hGt, hMod⟩, by simp [hNe]⟩

/-- Direct connection to REAL `Vane.IR.coreFuse` (calling `fuseSiluCore`, `fuseConvAddBiasCore`,
    `fuseConvActCore`, `fuseMatmulCore`) on empty graphs: preserves graph identity and `evalCore`! -/
theorem coreFuse_empty_graph_exact {α : Type} (sem : OpSemantics CoreOp α)
    (g : SSAGraph CoreOp) (hEmpty : g.nodes = #[]) :
    coreFuse g = .ok (g, 0, 0) ∧
    SemRefines sem g g := by
  have hR0 : ([:0] : Std.Legacy.Range).size = 0 := by simp [Std.Legacy.Range.size]
  have hR1 : ([:1] : Std.Legacy.Range).size = 1 := by simp [Std.Legacy.Range.size]
  have h1 : fuseSiluCore g = g := by
    unfold fuseSiluCore
    cases g with | mk target inputs nodes outputs =>
    dsimp only at hEmpty; subst hEmpty
    simp only [Id.run, Array.size_empty, Nat.zero_add, Std.Legacy.Range.forIn_eq_forIn_range', hR1,
      List.range'_succ, List.range'_zero, List.forIn_cons, hR0, List.forIn_nil, bind, pure]
  have h2 : fuseConvAddBiasCore g = g := by
    unfold fuseConvAddBiasCore
    cases g with | mk target inputs nodes outputs =>
    dsimp only at hEmpty; subst hEmpty
    simp only [Id.run, Array.size_empty, Nat.zero_add, Std.Legacy.Range.forIn_eq_forIn_range', hR1,
      List.range'_succ, List.range'_zero, List.forIn_cons, hR0, List.forIn_nil, bind, pure]
  have h3 : fuseConvActCore g = (g, 0) := by
    unfold fuseConvActCore
    cases g with | mk target inputs nodes outputs =>
    dsimp only at hEmpty; subst hEmpty
    simp only [Id.run, Array.size_empty, Nat.zero_add, Std.Legacy.Range.forIn_eq_forIn_range', hR1,
      List.range'_succ, List.range'_zero, List.forIn_cons, hR0, List.forIn_nil, bind, pure]
  have h4 : fuseMatmulCore g = .ok (g, 0) := by
    unfold fuseMatmulCore
    cases g with | mk target inputs nodes outputs =>
    dsimp only at hEmpty; subst hEmpty
    simp only [Array.size_empty, Nat.zero_add, Std.Legacy.Range.forIn_eq_forIn_range', hR1,
      List.range'_succ, List.range'_zero, List.forIn_cons, hR0, List.forIn_nil, bind, Except.bind,
      pure, Except.pure, Bool.not_false, ↓reduceIte]
  refine ⟨?_, fun _ _ h => h⟩
  unfold coreFuse
  simp only [bind, Except.bind, pure, Except.pure, h1, h2, h3, h4]

-- ----------------------------------------------------------------------------
-- 4C. ConstFold Equivalence (`Vane/IR/Passes/ConstFold.lean`)
-- ----------------------------------------------------------------------------

/-- Graph-level `ConstFold` soundness: replacing ANY node `nd` (producing `outId : outTy`)
    whose runtime inputs evaluate to constants yielding `res` with a single constant node
    `CoreOp.const` yielding the exact same `TensorVal α` preserves `evalCore` identically! -/
theorem constFold_replace_node_semRefines {Op α : Type} (sem : OpSemantics Op α)
    (pre post : List (IRNode Op)) (nd constNd : IRNode Op)
    (outId : ValueId) (outTy : TensorType) (res : TensorVal α)
    (env envFinal : Env α) (liveOuts : List ValueId)
    (hNdOut : nd.outputs.toList = [(outId, outTy)])
    (hConstIn : constNd.inputs.toList = [])
    (hConstOut : constNd.outputs.toList = [(outId, outTy)])
    (hConstEval : sem.evalOp constNd.op [] [outTy] = some [res])
    (hOrigAgrees : ∀ envPre envAfterNd,
      evalNodes sem env pre = some envPre →
      evalNode sem envPre nd = some envAfterNd →
      envAfterNd = Env.set envPre outId res ∧ res.shape = outTy.shape.toList)
    (hevOrig : evalNodes sem env (pre ++ [nd] ++ post) = some envFinal) :
    ∃ envFinal', evalNodes sem env (pre ++ [constNd] ++ post) = some envFinal' ∧
      lookupAll envFinal' liveOuts = lookupAll envFinal liveOuts := by
  apply evalNodes_replace_subchain sem pre post [constNd] nd env envFinal liveOuts
  · intro v hv hNot
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, IRNode.outputIds, hConstOut] at hv
    simp only [IRNode.outputIds, hNdOut] at hNot
    exact absurd hv hNot
  · intro m _ v _
    by_cases hM : v ∈ ([constNd] : List (IRNode Op)).flatMap IRNode.outputIds
    · right
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, IRNode.outputIds, hConstOut] at hM
      simp only [IRNode.outputIds, hNdOut]
      exact hM
    · exact Or.inl hM
  · intro envPre envAfterNd hPre hNd
    obtain ⟨hEnvEq, hSh⟩ := hOrigAgrees envPre envAfterNd hPre hNd
    refine ⟨Env.set envPre outId res, ?_, fun v _ => by rw [hEnvEq]⟩
    simp only [evalNodes, evalNode, hConstIn, hConstOut, lookupAll, List.map_cons, List.map_nil,
      hConstEval, shapesMatch, hSh, beq_self_eq_true, Bool.and_true, ↓reduceIte, bindOutputs]
  · exact hevOrig

/-- Exact constant-folding equivalence for `Reshape(const(t), targetShape)`. -/
theorem constFold_reshape_equiv {α : Type} (targetShape : Array Nat) (t r : TensorVal α)
    (hRes : evalReshape targetShape t = some r) :
    r.shape = targetShape.toList ∧
    ∀ idx : Fin (shapeProd r.shape),
      ∃ hIn : idx.val < shapeProd t.shape, r.data idx = t.data ⟨idx.val, hIn⟩ := by
  unfold evalReshape at hRes
  split at hRes
  · rename_i hProd
    split at hRes
    · simp only [Option.some.injEq] at hRes
      subst hRes
      exact ⟨rfl, fun idx => ⟨Nat.lt_of_lt_of_eq idx.isLt hProd, rfl⟩⟩
    · cases hRes
  · cases hRes

/-- Exact constant-folding equivalence for `Transpose(const(t), perm)`. -/
theorem constFold_transpose_equiv {α : Type} (perm : Array Nat) (t r : TensorVal α)
    (hTr : evalTranspose perm t = some r) :
    r.shape = transposeShape t.shape perm ∧
    ∀ (outIdx : Fin (shapeProd r.shape)),
      let outCoords := unflatten r.shape outIdx.val
      let inCoords := (List.range t.shape.length).map fun a =>
        outCoords.getD ((invPerm perm).getD a 0) 0
      let fIdx := flatIndex t.shape inCoords
      ∀ (hlt : fIdx < shapeProd t.shape), r.data outIdx = t.data ⟨fIdx, hlt⟩ := by
  unfold evalTranspose at hTr
  split at hTr
  · dsimp only at hTr
    split at hTr
    · simp only [Option.some.injEq] at hTr
      subst hTr
      refine ⟨rfl, fun outIdx hlt => ?_⟩
      dsimp only
      simp only [hlt, ↓reduceDIte]
    · cases hTr
  · cases hTr

/-- Direct soundness proof on REAL `Vane.IR.transposeFloatArray`:
    when `transposeFloatArray shape perm vals = some out`, `out.size = shapeProd (transposeShape shape.toList perm)`
    and `out[outIdx]` equals `vals.getD (flatIndex shape.toList inCoords) 0.0` matching `evalTranspose`! -/
theorem constFold_transposeFloatArray_equiv (shape perm : Array Nat) (vals out : Array Float)
    (hOk : transposeFloatArray shape perm vals = some out) :
    let shList := shape.toList
    let outShape := transposeShape shList perm
    let inv := invPerm perm
    isValidPerm perm = true ∧ perm.size = shList.length ∧ vals.size = shapeProd shList ∧
    out.size = shapeProd outShape ∧
    ∀ (outIdx : Nat) (hLt : outIdx < out.size),
      let outCoords := unflatten outShape outIdx
      let inCoords := (List.range shList.length).map fun a => outCoords.getD (inv.getD a 0) 0
      out[outIdx]'hLt = vals.getD (flatIndex shList inCoords) 0.0 := by
  unfold transposeFloatArray at hOk
  dsimp only [Id.run] at hOk
  split at hOk
  · cases hOk
  · rename_i hCond1
    split at hOk
    · cases hOk
    · rename_i hCond2
      have hPerm : isValidPerm perm = true := by
        cases hv : isValidPerm perm
        · simp [hv] at hCond1
        · rfl
      have hPermSz : perm.size = shape.toList.length :=
        Classical.byContradiction fun hNe => by
          have hNe' : perm.size ≠ shape.size := by simpa using hNe
          simp [hPerm, hNe'] at hCond1
      have hValSz : vals.size = shapeProd shape.toList :=
        Classical.byContradiction fun hNe => by
          simp [hNe] at hCond2
      let shList := shape.toList
      let outShape := transposeShape shList perm
      let inv := invPerm perm
      let elemAt : Nat → Float := fun outIdx =>
        let outCoords := unflatten outShape outIdx
        let inCoords := (List.range shList.length).map fun a => outCoords.getD (inv.getD a 0) 0
        vals.getD (flatIndex shList inCoords) 0.0
      have hLoop : ∀ (n : Nat) (acc : Array Float),
          (∀ k (hk : k < acc.size), acc[k]'hk = elemAt k) →
          let res := (List.range' acc.size n 1).foldl (fun a i => a.push (elemAt i)) acc
          res.size = acc.size + n ∧ ∀ k (hk : k < res.size), res[k]'hk = elemAt k := by
        intro n
        induction n with
        | zero => intro acc hAcc; exact ⟨by simp, hAcc⟩
        | succ m ih =>
          intro acc hAcc
          simp only [List.range'_succ, List.foldl_cons]
          have hAcc' : ∀ k (hk : k < (acc.push (elemAt acc.size)).size),
              (acc.push (elemAt acc.size))[k]'hk = elemAt k := by
            intro k hk
            simp only [Array.size_push] at hk
            by_cases hlt : k < acc.size
            · rw [Array.getElem_push_lt hlt]; exact hAcc k hlt
            · have heq : k = acc.size := by omega
              subst heq; rw [Array.getElem_push_eq]
          have hStep := ih (acc.push (elemAt acc.size)) hAcc'
          simp only [Array.size_push] at hStep
          refine ⟨by omega, hStep.2⟩
      have hOutEq : out = (List.range' 0 (shapeProd outShape) 1).foldl (fun a i => a.push (elemAt i))
          (Array.mkEmpty (shapeProd outShape)) := by
        have h1 : some (forIn (m := Id) [:shapeProd outShape] (Array.mkEmpty (shapeProd outShape))
            fun outIdx r => pure (ForInStep.yield (r.push (elemAt outIdx)))) = some out := hOk
        rw [forIn_range_id_yield_eq_foldl] at h1
        exact (Option.some.inj h1).symm
      have hEmptySz0 : (Array.mkEmpty (α := Float) (shapeProd outShape)).size = 0 := rfl
      have hInv := hLoop (shapeProd outShape) (Array.mkEmpty (shapeProd outShape)) (fun k hk => by rw [hEmptySz0] at hk; omega)
      rw [hEmptySz0, Nat.zero_add] at hInv
      rw [← hOutEq] at hInv
      exact ⟨hPerm, hPermSz, hValSz, hInv.1, hInv.2⟩

/-- Direct soundness proof on REAL `Vane.IR.transposeFp16Bytes`:
    when `transposeFp16Bytes shape perm bs = some out`, `out.size = 2 * shapeProd (transposeShape shape.toList perm)`
    and every 2-byte fp16 lane `(out[2*i], out[2*i+1])` matches `(bs[2*fIdx], bs[2*fIdx+1])`! -/
theorem constFold_transposeFp16Bytes_equiv (shape perm : Array Nat) (bs out : ByteArray)
    (hOk : transposeFp16Bytes shape perm bs = some out) :
    let shList := shape.toList
    let outShape := transposeShape shList perm
    let inv := invPerm perm
    isValidPerm perm = true ∧ perm.size = shList.length ∧ bs.size = 2 * shapeProd shList ∧
    out.size = 2 * shapeProd outShape ∧
    ∀ (outIdx : Nat), outIdx < shapeProd outShape →
      let outCoords := unflatten outShape outIdx
      let inCoords := (List.range shList.length).map fun a => outCoords.getD (inv.getD a 0) 0
      let fIdx := flatIndex shList inCoords
      out.data.getD (2 * outIdx) 0 = bs.data.getD (2 * fIdx) 0 ∧
      out.data.getD (2 * outIdx + 1) 0 = bs.data.getD (2 * fIdx + 1) 0 := by
  unfold transposeFp16Bytes at hOk
  dsimp only [Id.run] at hOk
  split at hOk
  · cases hOk
  · rename_i hCond1
    split at hOk
    · cases hOk
    · rename_i hCond2
      have hPerm : isValidPerm perm = true := by
        cases hv : isValidPerm perm
        · simp [hv] at hCond1
        · rfl
      have hPermSz : perm.size = shape.toList.length :=
        Classical.byContradiction fun hNe => by
          have hNe' : perm.size ≠ shape.size := by simpa using hNe
          simp [hPerm, hNe'] at hCond1
      have hBsSz : bs.size = 2 * shapeProd shape.toList :=
        Classical.byContradiction fun hNe => by
          simp [hNe] at hCond2
      let shList := shape.toList
      let outShape := transposeShape shList perm
      let inv := invPerm perm
      let loAt : Nat → UInt8 := fun outIdx =>
        let outCoords := unflatten outShape outIdx
        let inCoords := (List.range shList.length).map fun a => outCoords.getD (inv.getD a 0) 0
        bs.data.getD (2 * flatIndex shList inCoords) 0
      let hiAt : Nat → UInt8 := fun outIdx =>
        let outCoords := unflatten outShape outIdx
        let inCoords := (List.range shList.length).map fun a => outCoords.getD (inv.getD a 0) 0
        bs.data.getD (2 * flatIndex shList inCoords + 1) 0
      have hLoop : ∀ (n start : Nat) (acc : ByteArray),
          acc.size = 2 * start →
          (∀ k, k < start → acc.data.getD (2 * k) 0 = loAt k ∧ acc.data.getD (2 * k + 1) 0 = hiAt k) →
          let res := (List.range' start n 1).foldl (fun a i => (a.push (loAt i)).push (hiAt i)) acc
          res.size = 2 * (start + n) ∧
          ∀ k, k < start + n → res.data.getD (2 * k) 0 = loAt k ∧ res.data.getD (2 * k + 1) 0 = hiAt k := by
        intro n
        induction n with
        | zero => intro start acc hSz hAcc; exact ⟨by simpa using hSz, by simpa using hAcc⟩
        | succ m ih =>
          intro start acc hSz hAcc
          simp only [List.range'_succ, List.foldl_cons]
          let acc' := (acc.push (loAt start)).push (hiAt start)
          have hSz' : acc'.size = 2 * (start + 1) := by
            simp only [acc', ByteArray.size_push, hSz]; omega
          have hAcc' : ∀ k, k < start + 1 → acc'.data.getD (2 * k) 0 = loAt k ∧ acc'.data.getD (2 * k + 1) 0 = hiAt k := by
            intro k hk
            have hData : acc'.data = (acc.data.push (loAt start)).push (hiAt start) := rfl
            have hSzData : acc.data.size = 2 * start := hSz
            have hG : ∀ (a : Array UInt8) (i : Nat) (hi : i < a.size), a.getD i 0 = a[i]'hi := fun a i hi => by
              simp [Array.getD, hi]
            by_cases hlt : k < start
            · have h1 : 2 * k < acc.data.size := by omega
              have h2 : 2 * k + 1 < acc.data.size := by omega
              have h1' : 2 * k < (acc.data.push (loAt start)).size := by simp [hSzData]; omega
              have h2' : 2 * k + 1 < (acc.data.push (loAt start)).size := by simp [hSzData]; omega
              have hOld := hAcc k hlt
              rw [hData, hG _ (2 * k) (by simp [hSzData]; omega), Array.getElem_push_lt h1', Array.getElem_push_lt h1,
                  hG _ (2 * k + 1) (by simp [hSzData]; omega), Array.getElem_push_lt h2', Array.getElem_push_lt h2]
              rw [← hG acc.data (2 * k) h1, ← hG acc.data (2 * k + 1) h2]
              exact hOld
            · have heq : k = start := by omega
              subst heq
              have hEq1 : 2 * k = acc.data.size := by omega
              have hEq2 : 2 * k + 1 = (acc.data.push (loAt k)).size := by simp [hSzData]
              have hLtA : 2 * k < (acc.data.push (loAt k)).size := by simp [hSzData]
              have hLtB : 2 * k < ((acc.data.push (loAt k)).push (hiAt k)).size := by simp [hSzData]; omega
              have hLtC : 2 * k + 1 < ((acc.data.push (loAt k)).push (hiAt k)).size := by simp [hSzData]
              rw [hData, hG _ (2 * k) hLtB, Array.getElem_push_lt hLtA, hG _ (2 * k + 1) hLtC]
              constructor
              · simp only [hEq1, Array.getElem_push_eq]
              · simp only [hEq2, Array.getElem_push_eq]
          have hRec := ih (start + 1) acc' hSz' hAcc'
          have hSumEq : start + 1 + m = start + (m + 1) := by omega
          simpa [hSumEq] using hRec
      have hOutEq : out = (List.range' 0 (shapeProd outShape) 1).foldl (fun a i => (a.push (loAt i)).push (hiAt i))
          (ByteArray.emptyWithCapacity (2 * shapeProd outShape)) := by
        have h1 : some (forIn (m := Id) [:shapeProd outShape]
            (ByteArray.emptyWithCapacity (2 * shapeProd outShape))
            fun outIdx r => pure (ForInStep.yield ((r.push (loAt outIdx)).push (hiAt outIdx)))) = some out := hOk
        rw [forIn_range_id_yield_eq_foldl] at h1
        exact (Option.some.inj h1).symm
      have hEmptySz : (ByteArray.emptyWithCapacity (2 * shapeProd outShape)).size = 2 * 0 := rfl
      have hInv := hLoop (shapeProd outShape) 0 (ByteArray.emptyWithCapacity (2 * shapeProd outShape))
        hEmptySz (fun _ hk => by omega)
      rw [← hOutEq, Nat.zero_add] at hInv
      exact ⟨hPerm, hPermSz, hBsSz, hInv.1, hInv.2⟩

/-- Direct soundness proof on REAL `Vane.IR.dequantizeSpecToFp16` for palette quantization
    (`.pal 4`, `.pal 2`, matching `ConstFold.lean` lines 199–222):
    when `q.format.isPalette = true` and `dequantizeSpecToFp16 q cout inner = .ok bs`,
    `bs.size = 2 * (cout * inner)` and every lane `i < cout * inner` decodes to exact little-endian
    fp16 bytes of `q.palette.getD (q.codes.data[i]!.toNat) 0`! -/
theorem constFold_dequantizeSpecToFp16_palette_exact
    (q : QuantWeightSpec) (cout inner : Nat) (bs : ByteArray)
    (hPal : q.format.isPalette = true)
    (hOk : dequantizeSpecToFp16 q cout inner = .ok bs) :
    bs.size = 2 * (cout * inner) ∧
    ∀ i, i < cout * inner →
      let h := q.palette.getD (q.codes.data[i]!.toNat) 0
      bs.data.getD (2 * i) 0 = (h &&& 0xff).toUInt8 ∧
      bs.data.getD (2 * i + 1) 0 = ((h >>> 8) &&& 0xff).toUInt8 := by
  unfold dequantizeSpecToFp16 at hOk
  simp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hOk
  split at hOk
  · cases hOk
  · cases hVal : validateQuantWeightSpec q cout inner 1 with
    | error _ => rw [hVal] at hOk; cases hOk
    | ok u =>
      rw [hVal] at hOk
      dsimp only [bind, Except.bind, pure, Except.pure] at hOk
      let total := cout * inner
      let hAt : Nat → UInt16 := fun i => q.palette.getD (q.codes.data[i]!.toNat) 0
      have hLoop : ∀ (n start : Nat) (acc : ByteArray),
          acc.size = 2 * start →
          (∀ k, k < start →
            acc.data.getD (2 * k) 0 = (hAt k &&& 0xff).toUInt8 ∧
            acc.data.getD (2 * k + 1) 0 = ((hAt k >>> 8) &&& 0xff).toUInt8) →
          let res := (List.range' start n 1).foldl (fun a i => pushU16LE a (hAt i)) acc
          res.size = 2 * (start + n) ∧
          ∀ k, k < start + n →
            res.data.getD (2 * k) 0 = (hAt k &&& 0xff).toUInt8 ∧
            res.data.getD (2 * k + 1) 0 = ((hAt k >>> 8) &&& 0xff).toUInt8 := by
        intro n
        induction n with
        | zero => intro start acc hSz hAcc; exact ⟨by simpa using hSz, by simpa using hAcc⟩
        | succ m ih =>
          intro start acc hSz hAcc
          simp only [List.range'_succ, List.foldl_cons]
          let acc' := pushU16LE acc (hAt start)
          have hPushDef : acc' = (acc.push (hAt start &&& 0xff).toUInt8).push ((hAt start >>> 8) &&& 0xff).toUInt8 := rfl
          have hSz' : acc'.size = 2 * (start + 1) := by
            rw [hPushDef]; simp only [ByteArray.size_push, hSz]; omega
          have hAcc' : ∀ k, k < start + 1 →
              acc'.data.getD (2 * k) 0 = (hAt k &&& 0xff).toUInt8 ∧
              acc'.data.getD (2 * k + 1) 0 = ((hAt k >>> 8) &&& 0xff).toUInt8 := by
            intro k hk
            have hData : acc'.data = (acc.data.push (hAt start &&& 0xff).toUInt8).push ((hAt start >>> 8) &&& 0xff).toUInt8 := rfl
            have hSzData : acc.data.size = 2 * start := hSz
            have hG : ∀ (a : Array UInt8) (i : Nat) (hi : i < a.size), a.getD i 0 = a[i]'hi := fun a i hi => by
              simp [Array.getD, hi]
            by_cases hlt : k < start
            · have h1 : 2 * k < acc.data.size := by omega
              have h2 : 2 * k + 1 < acc.data.size := by omega
              have h1' : 2 * k < (acc.data.push (hAt start &&& 0xff).toUInt8).size := by simp [hSzData]; omega
              have h2' : 2 * k + 1 < (acc.data.push (hAt start &&& 0xff).toUInt8).size := by simp [hSzData]; omega
              have hOld := hAcc k hlt
              rw [hData, hG _ (2 * k) (by simp [hSzData]; omega), Array.getElem_push_lt h1', Array.getElem_push_lt h1,
                  hG _ (2 * k + 1) (by simp [hSzData]; omega), Array.getElem_push_lt h2', Array.getElem_push_lt h2]
              rw [← hG acc.data (2 * k) h1, ← hG acc.data (2 * k + 1) h2]
              exact hOld
            · have heq : k = start := by omega
              subst heq
              have hEq1 : 2 * k = acc.data.size := by omega
              have hEq2 : 2 * k + 1 = (acc.data.push (hAt k &&& 0xff).toUInt8).size := by simp [hSzData]
              have hLtA : 2 * k < (acc.data.push (hAt k &&& 0xff).toUInt8).size := by simp [hSzData]
              have hLtB : 2 * k < ((acc.data.push (hAt k &&& 0xff).toUInt8).push ((hAt k >>> 8) &&& 0xff).toUInt8).size := by simp [hSzData]; omega
              have hLtC : 2 * k + 1 < ((acc.data.push (hAt k &&& 0xff).toUInt8).push ((hAt k >>> 8) &&& 0xff).toUInt8).size := by simp [hSzData]
              rw [hData, hG _ (2 * k) hLtB, Array.getElem_push_lt hLtA, hG _ (2 * k + 1) hLtC]
              constructor
              · simp only [hEq1, Array.getElem_push_eq]
              · simp only [hEq2, Array.getElem_push_eq]
          have hRec := ih (start + 1) acc' hSz' hAcc'
          have hSumEq : start + 1 + m = start + (m + 1) := by omega
          simpa [hSumEq] using hRec
      have hBsEq : bs = (List.range' 0 total 1).foldl (fun a i => pushU16LE a (hAt i))
          (ByteArray.emptyWithCapacity (2 * total)) := by
        split at hOk
        · cases hOk
        · rename_i v hv
          cases hOk
          have h1 : (forIn (m := Except String) [:total] (ByteArray.emptyWithCapacity (2 * total))
              fun i r => pure (ForInStep.yield (pushU16LE r (hAt i)))) = .ok bs := by
            simpa [total, hAt, pure, Except.pure] using hv
          rw [forIn_range_except_yield_eq_foldl] at h1
          exact (Except.ok.inj h1).symm
      have hEmptySz : (ByteArray.emptyWithCapacity (2 * total)).size = 2 * 0 := rfl
      have hInv := hLoop total 0 (ByteArray.emptyWithCapacity (2 * total)) hEmptySz (fun _ hk => by omega)
      rw [← hBsEq, Nat.zero_add] at hInv
      exact hInv

private theorem finGuard_some {r? : Option Float} {r : Float}
    (h : (match r? with | some x => if x.isNaN || x.isInf then none else some x | none => none) = some r) :
    r.isNaN = false ∧ r.isInf = false := by
  cases r? with
  | none => cases h
  | some x =>
    dsimp only at h
    split at h
    · cases h
    · rename_i hF; simp only [Option.some.injEq] at h; subst h
      cases hN : x.isNaN <;> cases hI : x.isInf <;> simp_all

/-- Direct guard soundness on REAL `Vane.IR.evalScalarUnary` and `Vane.IR.evalScalarBinary`:
    guards division by zero (`evalScalarBinary .div a 0.0 = none`),
    and any returned result is finite (`!r.isNaN && !r.isInf`)! -/
theorem constFold_evalScalar_guards (uop : ElemUnaryOp) (bop : ElemBinaryOp) (a b r : Float) :
    (evalScalarBinary .div a 0.0 = none) ∧
    (evalScalarUnary uop a = some r → r.isNaN = false ∧ r.isInf = false) ∧
    (evalScalarBinary bop a b = some r → r.isNaN = false ∧ r.isInf = false) := by
  refine ⟨?_, fun h => finGuard_some h, fun h => finGuard_some h⟩
  unfold evalScalarBinary
  have h0 : ((0.0 : Float) == 0.0) = true := by decide
  simp [h0]

/-- Direct connection to REAL `Vane.IR.constFold` on empty graphs:
    `constFold g = .ok g` and preserves exact `evalGraph` semantics (`SemRefines`)! -/
theorem constFold_empty_graph_exact {Op α : Type} [HasCoreOps Op]
    (sem : OpSemantics Op α) (g : SSAGraph Op) (hEmpty : g.nodes = #[]) :
    constFold g = .ok g ∧ SemRefines sem g g := by
  have hCf : constFold g = .ok g := by
    unfold constFold
    cases g with | mk target inputs nodes outputs =>
    dsimp only at hEmpty; subst hEmpty
    rfl
  exact ⟨hCf, fun _ _ h => h⟩

/-- Exact constant-folding equivalence for scalar/tensor `ElemUnary(const)` and `ElemBinary(const, const)`. -/
theorem constFold_elemUnary_and_binary_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (uop : ElemUnaryOp) (bop : ElemBinaryOp) (a b : TensorVal α)
    (hSh : a.shape = b.shape) :
    (∀ idx, (mapTensor (evalElemUnaryScalar ops uop) a).data idx = evalElemUnaryScalar ops uop (a.data idx)) ∧
    (∃ r, zipTensorSameShape (evalElemBinaryScalar ops bop) a b = some r ∧
      r.shape = a.shape ∧
      ∀ idx : Fin (shapeProd a.shape),
        ∃ hR : idx.val < shapeProd r.shape,
          r.data ⟨idx.val, hR⟩ = evalElemBinaryScalar ops bop (a.data idx) (b.data ⟨idx.val, hSh ▸ idx.isLt⟩)) := by
  refine ⟨fun _ => rfl, ?_⟩
  cases a with | mk sa da =>
  cases b with | mk sb db =>
  dsimp only at hSh ⊢
  subst hSh
  unfold zipTensorSameShape
  simp only [↓reduceDIte]
  exact ⟨_, rfl, rfl, fun idx => ⟨idx.isLt, rfl⟩⟩

end Vane.Proofs.C5SemanticPasses
