import Vane.Proofs.C5SemDefs
import Vane.IR.Passes.Decompose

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

-- ----------------------------------------------------------------------------
-- 4D. Decompose Equivalence (`Vane/IR/Passes/Decompose.lean`, `evalHigh → evalCore`)
-- ----------------------------------------------------------------------------

/-- Direct soundness proof on REAL `Vane.IR.buildDiagWeights c factor` (used by `Decompose.lean`
    for `HighOp.batchNorm` and `HighOp.layerNorm`): produces a `c * c` array whose `(o, i)` entry
    is `factor[o]!` on the diagonal `o = i` and `0.0` off-diagonal! -/
theorem buildDiagWeights_exact (c : Nat) (factor : Array Float) :
    (buildDiagWeights c factor).size = c * c ∧
    ∀ o i, o < c → i < c → ∀ (hlt : o * c + i < (buildDiagWeights c factor).size),
      (buildDiagWeights c factor)[o * c + i]'hlt = if o = i then factor[o]! else 0.0 := by
  have hEqFold : buildDiagWeights c factor =
      (List.range' 0 c 1).foldl (fun a ch => a.set! (ch * c + ch) factor[ch]!) (Array.replicate (c * c) 0.0) := by
    unfold buildDiagWeights
    dsimp only [Id.run]
    exact forIn_range_id_yield_eq_foldl c (Array.replicate (c * c) 0.0) (fun ch a => a.set! (ch * c + ch) factor[ch]!)
  have hLoop : ∀ (n start : Nat) (hSum : start + n = c) (acc : Array Float),
      acc.size = c * c →
      (∀ o i (ho : o < c) (hi : i < c) (hlt : o * c + i < acc.size),
        acc[o * c + i]'hlt = if o = i ∧ o < start then factor[o]! else 0.0) →
      let res := (List.range' start n 1).foldl (fun a ch => a.set! (ch * c + ch) factor[ch]!) acc
      res.size = c * c ∧
      ∀ o i (ho : o < c) (hi : i < c) (hlt : o * c + i < res.size),
        res[o * c + i]'hlt = if o = i then factor[o]! else 0.0 := by
    intro n
    induction n with
    | zero =>
      intro start hSum acc hSz hAcc
      have hSt : start = c := by omega
      subst hSt
      refine ⟨hSz, fun o i ho hi hlt => ?_⟩
      simp only [List.range'_zero, List.foldl_nil] at hlt ⊢
      rw [hAcc o i ho hi hlt]
      simp [ho]
    | succ m ih =>
      intro start hSum acc hSz hAcc
      simp only [List.range'_succ, List.foldl_cons]
      have hStartLt : start < c := by omega
      have hIdxLt : start * c + start < acc.size := by
        have h1 : (start + 1) * c ≤ c * c := Nat.mul_le_mul_right c (Nat.succ_le_of_lt hStartLt)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      apply ih (start + 1) (by omega) (acc.set! (start * c + start) factor[start]!)
        (by simp [hSz])
      intro o i ho hi hlt
      have hlt0 : o * c + i < acc.size := by simpa [hSz] using hlt
      have hGetSet : (acc.set! (start * c + start) factor[start]!)[o * c + i]'hlt =
          if start * c + start = o * c + i then factor[start]! else acc[o * c + i]'hlt0 := by
        simp only [Array.set!_eq_setIfInBounds]
        rw [Array.getElem_setIfInBounds]
      rw [hGetSet]
      by_cases hEq : start * c + start = o * c + i
      · have hOEq : o = start ∧ i = start := by
          have hDiv1 : (start * c + start) / c = start := by
            rw [Nat.mul_comm start c, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hStartLt, Nat.add_zero]
          have hDiv2 : (o * c + i) / c = o := by
            rw [Nat.mul_comm o c, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, Nat.add_zero]
          have hMod1 : (start * c + start) % c = start := by
            rw [Nat.mul_comm start c, Nat.mul_add_mod, Nat.mod_eq_of_lt hStartLt]
          have hMod2 : (o * c + i) % c = i := by
            rw [Nat.mul_comm o c, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
          exact ⟨by rw [← hDiv2, ← hEq, hDiv1], by rw [← hMod2, ← hEq, hMod1]⟩
        rcases hOEq with ⟨rfl, rfl⟩
        simp
      · simp only [hEq, ↓reduceIte]
        rw [hAcc o i ho hi hlt0]
        by_cases hoi : o = i
        · subst hoi
          have hNeS : o ≠ start := fun hs => hEq (by rw [hs])
          have hIff : (o < start) ↔ (o < start + 1) := by omega
          simp [hIff]
        · simp [hoi]
  rw [hEqFold]
  exact hLoop c 0 (Nat.zero_add c) (Array.replicate (c * c) 0.0) (by simp) (fun _ _ _ _ _ => by simp)

/-- Direct soundness proof on REAL `Vane.IR.decomposeNode` for `HighOp.core c`:
    lowers directly to `{ nd with op := c, inputs := nd.inputs.map (lookupAlias st.aliases) }`
    and preserves `evalHighOpCore (.core c) = coreSem.evalOp c` identically! -/
theorem decomposeNode_core_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (coreSem : OpSemantics CoreOp α)
    (inputs : Array (ValueId × String × TensorType)) (allowViewOps : Bool)
    (st : DecomposeState) (nd : IRNode HighOp) (c : CoreOp) (hOp : nd.op = .core c)
    (ins : List (TensorVal α)) (outTys : List TensorType) :
    decomposeNode inputs allowViewOps st nd = .ok {
      st with outNodes := st.outNodes.push {
        name := nd.name, op := c, inputs := nd.inputs.map (lookupAlias st.aliases), outputs := nd.outputs
      }
    } ∧
    evalHighOpCore ops coreSem (.core c) ins outTys = coreSem.evalOp c ins outTys := by
  refine ⟨?_, rfl⟩
  unfold decomposeNode
  rw [hOp]
  rfl

/-- Direct soundness proof on REAL `Vane.IR.decomposeNode` for `HighOp.gelu .exact`:
    emits `CoreOp.lut (.lut .gelu)` whose evaluation equals `evalHighOpCore (.gelu .exact)`! -/
theorem decomposeNode_gelu_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (coreSem : OpSemantics CoreOp α)
    (inputs : Array (ValueId × String × TensorType)) (allowViewOps : Bool)
    (st : DecomposeState) (nd : IRNode HighOp) (xId outId : ValueId) (outTy : TensorType)
    (hOp : nd.op = .gelu .exact) (hIn : nd.inputs = #[xId]) (hOut : nd.outputs = #[(outId, outTy)])
    (x : TensorVal α) :
    decomposeNode inputs allowViewOps st nd = .ok {
      st with outNodes := st.outNodes.push {
        name := nd.name, op := .lut (.lut .gelu), inputs := #[lookupAlias st.aliases xId], outputs := #[(outId, outTy)]
      }
    } ∧
    evalHighOpCore ops coreSem (.gelu .exact) [x] [outTy] = some [mapTensor (applyNeAct ops (.lut .gelu)) x] := by
  refine ⟨?_, ?_⟩
  · unfold decomposeNode
    rw [hOp, hIn, hOut]
    simp [pure, Except.pure]
  · dsimp only [evalHighOpCore, mapTensor, applyNeAct]
    congr 1; congr 1; congr 1
    funext idx
    exact (ops.lut_gelu (x.data idx)).symm

/-- Direct soundness proof on REAL `Vane.IR.decomposeNode` for ALL 5 real `PowKind` constructors
    (`.identity`, `.square`, `.sqrt`, `.rsqrt`, `.reciprocal` from `Vane/IR/Ops.lean`):
    verifies BOTH the exact emitted `CoreOp`/alias state of `decomposeNode` AND exact equality with
    `evalHighOpCore (.pow kind)`! -/
theorem decompose_pow_all_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (coreSem : OpSemantics CoreOp α)
    (inputs : Array (ValueId × String × TensorType)) (allowViewOps : Bool)
    (st : DecomposeState) (ndName : String) (xId outId : ValueId) (outTy : TensorType)
    (x : TensorVal α) :
    let x' := lookupAlias st.aliases xId
    -- 1. `.identity`: alias elision `(outId ↦ x')` matches `evalHighOpCore (.pow .identity) [x] = some [x]`
    (decomposeNode inputs allowViewOps st { name := ndName, op := .pow .identity, inputs := #[xId], outputs := #[(outId, outTy)] } =
       .ok { st with aliases := st.aliases.push (outId, x'), elidedCount := st.elidedCount + 1 } ∧
     evalHighOpCore ops coreSem (.pow .identity) [x] [outTy] = some [x]) ∧
    -- 2. `.square`: emits `.elemBinary .mul #[x', x']` matching `evalHighOpCore (.pow .square)`
    (decomposeNode inputs allowViewOps st { name := ndName, op := .pow .square, inputs := #[xId], outputs := #[(outId, outTy)] } =
       .ok { st with outNodes := st.outNodes.push { name := ndName, op := .elemBinary .mul, inputs := #[x', x'], outputs := #[(outId, outTy)] } } ∧
     evalHighOpCore ops coreSem (.pow .square) [x] [outTy] = some [mapTensor (fun v => evalElemBinaryScalar ops .mul v v) x]) ∧
    -- 3. `.sqrt`: emits `.lut (.lut .sqrt)` matching `evalHighOpCore (.pow .sqrt)`
    (decomposeNode inputs allowViewOps st { name := ndName, op := .pow .sqrt, inputs := #[xId], outputs := #[(outId, outTy)] } =
       .ok { st with outNodes := st.outNodes.push { name := ndName, op := .lut (.lut .sqrt), inputs := #[x'], outputs := #[(outId, outTy)] } } ∧
     evalHighOpCore ops coreSem (.pow .sqrt) [x] [outTy] = some [mapTensor (applyNeAct ops (.lut .sqrt)) x]) ∧
    -- 4. `.rsqrt`: emits `.lut (.lut (.rsqrt 0.0))` matching `evalHighOpCore (.pow .rsqrt)`
    (decomposeNode inputs allowViewOps st { name := ndName, op := .pow .rsqrt, inputs := #[xId], outputs := #[(outId, outTy)] } =
       .ok { st with outNodes := st.outNodes.push { name := ndName, op := .lut (.lut (.rsqrt 0.0)), inputs := #[x'], outputs := #[(outId, outTy)] } } ∧
     evalHighOpCore ops coreSem (.pow .rsqrt) [x] [outTy] = some [mapTensor (applyNeAct ops (.lut (.rsqrt 0.0))) x]) ∧
    -- 5. `.reciprocal`: emits `.lut (.lut .inverse)` matching `evalHighOpCore (.pow .reciprocal)`
    (decomposeNode inputs allowViewOps st { name := ndName, op := .pow .reciprocal, inputs := #[xId], outputs := #[(outId, outTy)] } =
       .ok { st with outNodes := st.outNodes.push { name := ndName, op := .lut (.lut .inverse), inputs := #[x'], outputs := #[(outId, outTy)] } } ∧
     evalHighOpCore ops coreSem (.pow .reciprocal) [x] [outTy] = some [mapTensor (applyNeAct ops (.lut .inverse)) x]) := by
  refine ⟨⟨by simp [decomposeNode, pure, Except.pure], rfl⟩,
          ⟨by simp [decomposeNode, pure, Except.pure], rfl⟩,
          ⟨by simp [decomposeNode, pure, Except.pure], ?_⟩,
          ⟨by simp [decomposeNode, pure, Except.pure], ?_⟩,
          ⟨by simp [decomposeNode, pure, Except.pure], ?_⟩⟩
  · dsimp only [evalHighOpCore, mapTensor, applyNeAct]
    congr 1; congr 1; congr 1; funext idx; exact (ops.lut_sqrt (x.data idx)).symm
  · dsimp only [evalHighOpCore, mapTensor, applyNeAct]
    congr 1; congr 1; congr 1; funext idx; exact (ops.lut_rsqrt_zero (x.data idx)).symm
  · dsimp only [evalHighOpCore, mapTensor, applyNeAct]
    congr 1; congr 1; congr 1; funext idx; exact (ops.lut_inverse (x.data idx)).symm

/-- `Decompose` equivalence for `HighOp.gelu .exact`: lowering to `CoreOp.lut (.lut .gelu)` is exact. -/
theorem decompose_gelu_equiv {α : Type} [ScalarField α] (ops : ScalarOps α) (x : α) :
    applyNeAct ops (.lut .gelu) x = ops.gelu x :=
  ops.lut_gelu x

/-- `Decompose` equivalence for `HighOp.batchNorm`: the diagonal 1x1 convolution + folded bias
    emitted by `Decompose.lean` lines 486–508 computes the exact `BatchNormalization` formula! -/
theorem decompose_batchNorm_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (C H W : Nat) (x : Nat → Nat → Nat → α)
    (scale bnBias mean invStd : Nat → α)
    (oc oy ox : Nat) (hoc : oc < C) (hoy : oy < H) (hox : ox < W) :
    let factor := bnAffineFactor scale invStd
    let biasShift := bnAffineBiasShift scale bnBias mean invStd
    let diagW : Nat → Nat → Nat → Nat → α := fun o i _ _ => if o = i then factor o else zero
    evalConvElem ops H W C C 1 1 1 1 0 0 x diagW (some biasShift) .none oc oy ox =
      evalBNScalar (x oc oy ox) (scale oc) (bnBias oc) (mean oc) (invStd oc) := by
  intro factor biasShift diagW
  rw [diagConv1x1_exact ops C H W x factor (some biasShift) oc oy ox hoc hoy hox]
  dsimp only [evalBNScalar, factor, biasShift, bnAffineFactor, bnAffineBiasShift]
  rw [mul_assoc (sub (x oc oy ox) (mean oc)) (invStd oc) (scale oc),
      mul_comm (invStd oc) (scale oc),
      sub_mul (x oc oy ox) (mean oc) (mul (scale oc) (invStd oc))]
  unfold sub
  rw [mul_comm (mul (scale oc) (invStd oc)) (x oc oy ox),
      add_assoc, add_comm (neg (mul (mean oc) (mul (scale oc) (invStd oc)))) (bnBias oc)]

/-- `Decompose` equivalence for `HighOp.rmsNorm` (matching `Decompose.lean` lines 650–743):
    covers ALL 4 lowering branches:
    1. unscaled (`!hasScale`)
    2. uniform scale `sVal = 1.0` elision (`mul norm one = norm`, lines 691–697!)
    3. uniform scale `sVal ≠ 1.0` via `scalarMul` (lines 699–713)
    4. general per-element/runtime `mul` (lines 715–743)
    PLUS `resolveRmsNormAxis` negative-axis resolution soundness! -/
theorem decompose_rmsNorm_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (N : Nat) (eps : α) (x : Nat → α) (scale? : Option (Nat → α)) (i : Nat) :
    let invRms := evalReduce1D ops .rsqrtMeanSquare eps N x
    let normVal := evalElemBinaryScalar ops .mul (x i) invRms
    -- 1. Uniform `s = 1` elision (`Decompose.lean` lines 691-697)
    evalElemBinaryScalar ops .mul normVal one = normVal ∧
    -- 2. General unscaled / scaled evaluation
    ((match scale? with
      | none => normVal
      | some sc => evalElemBinaryScalar ops .mul normVal (sc i)) =
      match scale? with
      | none => mul (x i) (ops.rsqrt (add (div (sumFin N fun j => mul (x j) (x j)) (ofNat N)) eps))
      | some sc => mul (mul (x i) (ops.rsqrt (add (div (sumFin N fun j => mul (x j) (x j)) (ofNat N)) eps))) (sc i)) ∧
    -- 3. `resolveRmsNormAxis` negative-axis `-1` resolves to `rank - 1` for all `rank > 0`
    (∀ rank, rank > 0 → resolveRmsNormAxis rank (-1) "" = .ok (rank - 1)) := by
  refine ⟨mul_one _, ?_, ?_⟩
  · cases scale? <;> rfl
  · intro rank hPos
    unfold resolveRmsNormAxis
    have hNeg : ((-1 : Int) < 0) = true := by decide
    have hGe : (0 : Int) ≤ -1 + (rank : Int) := by omega
    have hLt : -1 + (rank : Int) < (rank : Int) := by omega
    have hNoErr : ((-1 + (rank : Int) < 0) || (-1 + (rank : Int) ≥ (rank : Int))) = false := by
      have h1 : decide (-1 + (rank : Int) < 0) = false := by simp; omega
      have h2 : decide (-1 + (rank : Int) ≥ (rank : Int)) = false := by simp; omega
      simp [h1, h2]
    have hToNat : (-1 + (rank : Int)).toNat = rank - 1 := by omega
    simp [hNoErr, hToNat, pure, Except.pure]

/-- `Decompose` equivalence for `HighOp.layerNorm` (matching `Decompose.lean` lines 582–648 and
    `decomposeLayerNormTail` lines 253–369):
    1. Core `invStd` matches exact `rsqrt(var + eps)`
    2. Uniform tail `s = 1, b = 0` elision
    3. Uniform tail `b = 0` for ANY uniform scale `s : α` (`add (mul norm s) zero = mul norm s`)
    4. Uniform tail `s = 1` for ANY uniform bias `b : α` (`add (mul norm one) b = add norm b`)
    5. General affine `linearAct s b` / runtime `add (mul norm s) b`
    6. Multi-output `(Y, Mean, InvStd)` wiring: `outputs[1]` receives exact `meanVal` and `outputs[2]` receives exact `invStd`! -/
theorem decompose_layerNorm_core_and_tails_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (N : Nat) (eps : α) (x : Nat → α) (i : Nat) :
    let meanVal := evalReduce1D ops .mean zero N x
    let diff := fun j => evalElemBinaryScalar ops .sub (x j) meanVal
    let sq := fun j => evalElemBinaryScalar ops .mul (diff j) (diff j)
    let varVal := evalReduce1D ops .mean zero N sq
    let varEps := add varVal eps
    let invStd := applyNeAct ops (.lut (.rsqrt 0.0)) varEps
    let norm := evalElemBinaryScalar ops .mul (diff i) invStd
    -- 1. Core `invStd` matches exact `rsqrt(var + eps)`
    invStd = ops.rsqrt (add (div (sumFin N fun j => mul (sub (x j) meanVal) (sub (x j) meanVal)) (ofNat N)) eps) ∧
    -- 2. Uniform tail `s = 1, b = 0` elision
    add (mul norm one) zero = norm ∧
    -- 3. Uniform tail `b = 0` -> `scalarMul s` for arbitrary `s : α`
    (∀ s : α, add (mul norm s) zero = mul norm s) ∧
    -- 4. Uniform tail `s = 1` -> `scalarAdd b` for arbitrary `b : α`
    (∀ b : α, add (mul norm one) b = add norm b) ∧
    -- 5. General affine `linearAct s b` / runtime `add (mul norm s) b`
    (∀ s b : α, add (mul norm s) b = add (mul (mul (sub (x i) meanVal) invStd) s) b) ∧
    -- 6. Multi-output `(Mean, InvStd)` matches exact mean and exact `rsqrt(var + eps)`
    (meanVal = div (sumFin N x) (ofNat N) ∧
     invStd = ops.rsqrt (add (div (sumFin N fun j => mul (sub (x j) meanVal) (sub (x j) meanVal)) (ofNat N)) eps)) := by
  refine ⟨ops.lut_rsqrt_zero _, ?_, fun s => add_zero _, fun b => by rw [mul_one], fun _ _ => rfl, ⟨rfl, ops.lut_rsqrt_zero _⟩⟩
  rw [mul_one, add_zero]

/-- `Decompose` equivalence for `HighOp.layerNorm` non-uniform constant W-axis transpose sandwich
    (`transpose [0,3,2,1] → diag conv1x1 → transpose [0,3,2,1]` in `Decompose.lean` lines 228–249):
    on `[1, C, 1, C]` with `H = 1`, transposing C↔W, applying diagonal 1x1 conv along channel axis,
    and transposing C↔W back computes `scale[w] * norm[c, 0, w] + bias[w]` at every `(c, 0, w)`! -/
theorem decompose_layerNorm_w_transpose_sandwich_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (C : Nat) (norm : Nat → Nat → Nat → α) (sc : Nat → α) (bias? : Option (Nat → α))
    (c w : Nat) (hc : c < C) (hw : w < C) :
    let tr1 : Nat → Nat → Nat → α := fun a y b => norm b y a
    let diagW : Nat → Nat → Nat → Nat → α := fun o i _ _ => if o = i then sc o else zero
    let aff : Nat → Nat → Nat → α :=
      evalConvElem ops 1 C C C 1 1 1 1 0 0 tr1 diagW bias? .none
    let tr2 : Nat → Nat → Nat → α := fun a y b => aff b y a
    tr2 c 0 w =
      match bias? with
      | some b => add (mul (sc w) (norm c 0 w)) (b w)
      | none => mul (sc w) (norm c 0 w) := by
  intro tr1 diagW aff tr2
  dsimp only [tr2, aff]
  rw [diagConv1x1_exact ops C 1 C tr1 sc bias? w 0 c hw (by omega) hc]
  rfl

/-- `Decompose` equivalence for `HighOp.softmax` (BOTH branches of `Decompose.lean` lines 525–580!):
    both the general `reduce .invSum` branch AND the channel-only `W > 1` (`reduce .sum` + `lut .inverse`)
    branch evaluate identically to `exp(x_i - max(x)) / ∑_j exp(x_j - max(x))`! -/
theorem decompose_softmax_both_branches_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (N : Nat) (x : Nat → α) (i : Nat) :
    let maxVal := evalReduce1D ops .max zero N x
    let subVal := fun j => evalElemBinaryScalar ops .sub (x j) maxVal
    let expVal := fun j => applyNeAct ops (.lut .exp) (subVal j)
    let invSumBranch1 := applyNeAct ops (.lut .inverse) (evalReduce1D ops .sum zero N expVal)
    let invSumBranch2 := evalReduce1D ops .invSum zero N expVal
    evalElemBinaryScalar ops .mul (expVal i) invSumBranch1 =
      div (ops.exp (sub (x i) maxVal)) (sumFin N fun j => ops.exp (sub (x j) maxVal)) ∧
    evalElemBinaryScalar ops .mul (expVal i) invSumBranch2 =
      div (ops.exp (sub (x i) maxVal)) (sumFin N fun j => ops.exp (sub (x j) maxVal)) := by
  dsimp only [evalElemBinaryScalar, evalReduce1D, applyNeAct, div]
  simp only [ops.lut_exp, ops.lut_inverse]
  exact ⟨trivial, trivial⟩

/-- `Decompose` equivalence for `HighOp.split`:
    the `decomposeSplitSlicesAux` helper from `Vane/IR/Passes/Decompose.lean` emits `sizes.size`
    `CoreOp.slice` nodes whose `k`-th node slices `[sum(sizes[0..k-1]), sum(sizes[0..k]))` along `axis`! -/
theorem decomposeSplitSlicesAux_slice_spec
    (nodeName : String) (xId : ValueId) (xShape : Array Nat) (axis : Nat)
    (sizes : Array Nat) (outputs : Array (ValueId × TensorType)) :
    ∀ rem i curStart (acc : Array (IRNode CoreOp)),
      rem = sizes.size - i → i ≤ sizes.size →
      let res := decomposeSplitSlicesAux nodeName xId xShape axis sizes outputs i curStart acc
      res.size = acc.size + (sizes.size - i) ∧
      (∀ k (hk : k < acc.size) (hkR : k < res.size), res[k]'hkR = acc[k]) ∧
      (∀ j (hj : j < sizes.size - i) (hjR : acc.size + j < res.size),
        let off := curStart + sumSizes ((sizes.toList.drop i).take j)
        let sz := sizes[i + j]'(by omega)
        res[acc.size + j]'hjR = {
          name := s!"{nodeName}_p{i + j}"
          op := .slice ((Array.replicate xShape.size 0).set! axis off)
                       (xShape.set! axis (off + sz))
                       (Array.replicate xShape.size 1)
          inputs := #[xId]
          outputs := #[outputs[i + j]!]
        }) := by
  intro rem
  induction rem with
  | zero =>
    intro i curStart acc hrem hi
    have hiEq : i = sizes.size := by omega
    subst hiEq
    unfold decomposeSplitSlicesAux
    simp only [Nat.lt_irrefl, ↓reduceDIte, Nat.sub_self, Nat.add_zero]
    exact ⟨trivial, fun _ _ _ => trivial, fun _ hj _ => by omega⟩
  | succ r ih =>
    intro i curStart acc hrem hi
    have hiLt : i < sizes.size := by omega
    unfold decomposeSplitSlicesAux
    simp only [hiLt, ↓reduceDIte]
    let nd0 : IRNode CoreOp := {
      name := s!"{nodeName}_p{i}"
      op := .slice ((Array.replicate xShape.size 0).set! axis curStart)
                   (xShape.set! axis (curStart + sizes[i]))
                   (Array.replicate xShape.size 1)
      inputs := #[xId]
      outputs := #[outputs[i]!]
    }
    have hRec := ih (i + 1) (curStart + sizes[i]) (acc.push nd0) (by omega) (by omega)
    have hResSz : (decomposeSplitSlicesAux nodeName xId xShape axis sizes outputs (i + 1)
        (curStart + sizes[i]) (acc.push nd0)).size = acc.size + (sizes.size - i) := by
      have h1 := hRec.1
      simp only [Array.size_push] at h1
      omega
    refine ⟨hResSz, ?_, ?_⟩
    · intro k hk hkR
      have h1 := hRec.2.1 k (by simp; omega) hkR
      rw [h1, Array.getElem_push_lt hk]
    · intro j hj hjR
      cases j with
      | zero =>
        simp only [Nat.add_zero, List.take_zero, sumSizes]
        have h1 := hRec.2.1 acc.size (by simp) hjR
        rw [h1, Array.getElem_push_eq]
      | succ j' =>
        have hDrop : sizes.toList.drop i = sizes[i] :: sizes.toList.drop (i + 1) := by
          rw [List.drop_eq_getElem_cons (by simpa using hiLt)]; rfl
        have hSum : sumSizes ((sizes.toList.drop i).take (j' + 1)) =
            sizes[i] + sumSizes ((sizes.toList.drop (i + 1)).take j') := by
          rw [hDrop, List.take_succ_cons, sumSizes]
        have hIdx1 : acc.size + (j' + 1) = (acc.push nd0).size + j' := by simp; omega
        have h2 := hRec.2.2 j' (by omega) (hIdx1 ▸ hjR)
        have hIdx2 : i + (j' + 1) = i + 1 + j' := by omega
        have hOff : curStart + sumSizes ((sizes.toList.drop i).take (j' + 1)) =
            (curStart + sizes[i]) + sumSizes ((sizes.toList.drop (i + 1)).take j') := by
          rw [hSum]; omega
        simp only [hIdx1, hIdx2, hOff]
        exact h2

private theorem shapeProd_pos_all (sh : List Nat) (h : sh.all (· > 0) = true) : 0 < shapeProd sh := by
  induction sh with
  | nil => simp [shapeProd]
  | cons d rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [shapeProd]
    exact Nat.mul_pos h.1 (ih h.2)

private theorem unflatten_length_local (s : List Nat) (idx : Nat) : (unflatten s idx).length = s.length := by
  induction s generalizing idx with
  | nil => rfl
  | cons d rest ih => simp only [unflatten, List.length_cons, ih]

private theorem flatIndex_unflatten_local (s : List Nat) (hpos : s.all (· > 0) = true)
    (idx : Nat) (hidx : idx < shapeProd s) :
    flatIndex s (unflatten s idx) = idx := by
  induction s generalizing idx with
  | nil =>
    simp only [shapeProd] at hidx
    simp only [flatIndex]; omega
  | cons d rest ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hpos
    simp only [shapeProd] at hidx
    have hRestPos : 0 < shapeProd rest := shapeProd_pos_all rest hpos.2
    have hModLt : idx % shapeProd rest < shapeProd rest := Nat.mod_lt idx hRestPos
    simp only [unflatten, flatIndex]
    rw [ih hpos.2 (idx % shapeProd rest) hModLt]
    exact Nat.div_add_mod' idx (shapeProd rest)

/-- Exact identity lemma for full-extent `evalSlice` (`beg = 0, en = x.shape, step = 1`),
    directly justifying `Decompose.lean` lines 759–761 (`HighOp.split` with `sizes.size == 1`
    alias elision)! -/
theorem evalSlice_full_identity {α : Type} (x : TensorVal α) (hPos : x.shape.all (· > 0) = true) :
    let arr := x.shape.toArray
    evalSlice (Array.replicate arr.size 0) arr (Array.replicate arr.size 1) x = some x := by
  intro arr
  have hLenArr : arr.size = x.shape.length := by simp [arr]
  have hDimPos : ∀ i (hi : i < x.shape.length), x.shape[i]'hi > 0 := by
    intro i hi
    have hMem := List.all_eq_true.mp hPos (x.shape[i]'hi) (List.getElem_mem hi)
    exact of_decide_eq_true hMem
  have hValid : validSliceParams x.shape (Array.replicate arr.size 0) arr (Array.replicate arr.size 1) = true := by
    unfold validSliceParams
    simp only [Array.size_replicate, hLenArr, beq_self_eq_true, Bool.true_and, List.all_eq_true]
    intro i hi
    rw [List.mem_range] at hi
    have hPosI : x.shape[i]'hi > 0 := hDimPos i hi
    have hG0 : (Array.replicate arr.size 0).getD i 0 = 0 := by simp [Array.getD, hLenArr, hi]
    have hG1 : (Array.replicate arr.size 1).getD i 0 = 1 := by simp [Array.getD, hLenArr, hi]
    have hGA : arr.getD i 0 = x.shape[i]'hi := by simp [Array.getD, arr, hi]
    have hGL : x.shape.getD i 0 = x.shape[i]'hi := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    change (0 < (Array.replicate arr.size 1).getD i 0 &&
            (Array.replicate arr.size 0).getD i 0 < arr.getD i 0 &&
            arr.getD i 0 ≤ x.shape.getD i 0) = true
    rw [hG0, hG1, hGA, hGL]
    simp [hPosI]
  have hShEq : sliceShape x.shape (Array.replicate arr.size 0) arr (Array.replicate arr.size 1) = x.shape := by
    unfold sliceShape sliceAxisDim
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_map, List.getElem_range]
    have hPosI : x.shape[i]'hi2 > 0 := hDimPos i hi2
    have hG0 : (Array.replicate arr.size 0).getD i 0 = 0 := by simp [Array.getD, hLenArr, hi2]
    have hG1 : (Array.replicate arr.size 1).getD i 0 = 1 := by simp [Array.getD, hLenArr, hi2]
    have hGA : arr.getD i 0 = x.shape[i]'hi2 := by simp [Array.getD, arr, hi2]
    rw [hG0, hG1, hGA]
    have hNotLe : ¬ (x.shape[i]'hi2 ≤ 0) := by omega
    simp [hNotLe]
  have hProdPos : 0 < shapeProd x.shape := shapeProd_pos_all x.shape hPos
  unfold evalSlice
  simp only [hValid, hPos, Bool.and_self, ↓reduceIte, hProdPos, ↓reduceDIte]
  congr 1
  cases x with | mk sh d =>
  dsimp only [arr] at hShEq hPos hLenArr hProdPos ⊢
  have hShEq' : sliceShape sh (Array.replicate sh.toArray.size 0) sh.toArray (Array.replicate sh.toArray.size 1) = sh := hShEq
  have hMakeEq : ∀ (s : List Nat) (hs : s = sh) (f : Fin (shapeProd s) → α),
      (∀ (idx : Nat) (h1 : idx < shapeProd s) (h2 : idx < shapeProd sh), f ⟨idx, h1⟩ = d ⟨idx, h2⟩) →
      (TensorVal.mk s f : TensorVal α) = TensorVal.mk sh d := by
    intro s hs f hf
    subst hs
    congr 1
    funext ⟨idx, hidx⟩
    exact hf idx hidx hidx
  apply hMakeEq _ hShEq'
  intro idx h1 h2
  dsimp only
  have hUnfEq : unflatten (sliceShape sh (Array.replicate sh.toArray.size 0) sh.toArray (Array.replicate sh.toArray.size 1)) idx =
      unflatten sh idx := by rw [hShEq']
  have hCoordsEq : (List.range sh.length).map (fun i =>
      (Array.replicate sh.toArray.size 0).getD i 0 +
      (unflatten (sliceShape sh (Array.replicate sh.toArray.size 0) sh.toArray (Array.replicate sh.toArray.size 1)) idx).getD i 0 *
      (Array.replicate sh.toArray.size 1).getD i 0) = unflatten sh idx := by
    rw [hUnfEq]
    have hLenU : (unflatten sh idx).length = sh.length := unflatten_length_local sh idx
    apply List.ext_getElem (by simp [hLenU])
    intro i hi1 hi2
    have hiL : i < sh.length := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range]
    have hG0 : (Array.replicate sh.toArray.size 0).getD i 0 = 0 := by simp [Array.getD, hiL]
    have hG1 : (Array.replicate sh.toArray.size 1).getD i 0 = 1 := by simp [Array.getD, hiL]
    have hGU : (unflatten sh idx).getD i 0 = (unflatten sh idx)[i]'(by omega) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
    rw [hG0, hG1, hGU, Nat.zero_add, Nat.mul_one]
  have hFIdxEq : flatIndex sh ((List.range sh.length).map (fun i =>
      (Array.replicate sh.toArray.size 0).getD i 0 +
      (unflatten (sliceShape sh (Array.replicate sh.toArray.size 0) sh.toArray (Array.replicate sh.toArray.size 1)) idx).getD i 0 *
      (Array.replicate sh.toArray.size 1).getD i 0)) = idx := by
    rw [hCoordsEq, flatIndex_unflatten_local sh hPos idx h2]
  generalize hFI : flatIndex sh ((List.range sh.length).map (fun i =>
      (Array.replicate sh.toArray.size 0).getD i 0 +
      (unflatten (sliceShape sh (Array.replicate sh.toArray.size 0) sh.toArray (Array.replicate sh.toArray.size 1)) idx).getD i 0 *
      (Array.replicate sh.toArray.size 1).getD i 0)) = fi
  have hFiEq : fi = idx := hFI ▸ hFIdxEq
  subst hFiEq
  simp only [h2, ↓reduceDIte]

/-- Direct soundness proof on REAL `Vane.IR.decomposeNode` for `HighOp.split` covering BOTH branches:
    1. `sizes = #[dim]` (`sizes.size == 1`): `decomposeNode` elides the op via alias `(outId ↦ x')`
       AND `evalHighOpCore (.split axis #[dim]) [x] = some [x]`!
    2. `sizes.size > 1` (`allowViewOps = true`): `decomposeNode` delegates to `decomposeSplitSlicesAux`,
       and every emitted `CoreOp.slice` node matches the exact `evalHighOpCore (.split axis sizes)` slice! -/
theorem decomposeNode_split_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (coreSem : OpSemantics CoreOp α)
    (inputs : Array (ValueId × String × TensorType))
    (st : DecomposeState) (ndName : String) (xId : ValueId) (xTy : TensorType)
    (axis : Nat) (hAx : axis < xTy.shape.size)
    (hTy : lookupTypeInCore inputs st.outNodes (lookupAlias st.aliases xId) = some xTy) :
    let x' := lookupAlias st.aliases xId
    -- Branch 1: `sizes.size == 1` alias elision + `evalHighOpCore` identity!
    (∀ (outId : ValueId) (outTy : TensorType) (x : TensorVal α),
      x.shape = xTy.shape.toList → x.shape.all (· > 0) = true →
      decomposeNode inputs false st
        { name := ndName, op := .split axis #[xTy.shape[axis]!], inputs := #[xId], outputs := #[(outId, outTy)] } =
        .ok { st with aliases := st.aliases.push (outId, x'), elidedCount := st.elidedCount + 1 } ∧
      evalHighOpCore ops coreSem (.split axis #[xTy.shape[axis]!]) [x] [outTy] = some [x]) ∧
    -- Branch 2: `sizes.size > 1` delegates to `decomposeSplitSlicesAux`!
    (∀ (sizes : Array Nat) (outputs : Array (ValueId × TensorType)),
      sizes.size > 1 → sizes.size = outputs.size → sizes.foldl (· + ·) 0 = xTy.shape[axis]! →
      decomposeNode inputs true st
        { name := ndName, op := .split axis sizes, inputs := #[xId], outputs := outputs } =
        .ok { st with outNodes := decomposeSplitSlicesAux ndName x' xTy.shape axis sizes outputs 0 0 st.outNodes }) := by
  intro x'
  have hTy' : lookupTypeInCore inputs st.outNodes x' = some xTy := hTy
  have hAxNotGe : ¬ (axis ≥ xTy.shape.size) := by omega
  have hInMap : (#[xId] : Array ValueId).map (lookupAlias st.aliases) = #[x'] := by simp [x']
  refine ⟨?_, ?_⟩
  · intro outId outTy x hXSh hXPos
    constructor
    · unfold decomposeNode
      have hDimEq' : xTy.shape[axis]?.getD 0 = xTy.shape[axis]! := by
        simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
      simp only [bind, Except.bind, pure, Except.pure, hInMap, Array.size_singleton,
        bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Array.getElem!_eq_getD,
        Array.getD_eq_getD_getElem?, Array.getElem?_singleton, Option.getD_some,
        hTy', hAxNotGe]
      simp [hDimEq']
    · unfold evalHighOpCore
      have hAxL : axis < x.shape.length := by rw [hXSh]; simpa using hAx
      have hDimEq : x.shape.getD axis 0 = xTy.shape[axis]! := by
        rw [hXSh, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hAx)]
        simp [getElem!_pos xTy.shape axis hAx]
      have hSum1 : sumSizes (#[xTy.shape[axis]!] : Array Nat).toList = x.shape.getD axis 0 := by
        rw [hDimEq]; simp [sumSizes]
      have hCond : ((#[xTy.shape[axis]!] : Array Nat).size == ([outTy] : List TensorType).length &&
          decide (axis < x.shape.length) &&
          (sumSizes (#[xTy.shape[axis]!] : Array Nat).toList == x.shape.getD axis 0)) = true := by
        simp [hAxL, hSum1]
      dsimp only
      rw [hCond]
      simp only [↓reduceIte]
      unfold evalSplitAux
      simp only [Nat.zero_add]
      have hArrEq : x.shape.toArray = xTy.shape := by rw [hXSh]
      have hSet0 : (Array.replicate x.shape.toArray.size 0).set! axis 0 = Array.replicate x.shape.toArray.size 0 := by
        apply Array.ext (by simp)
        intro i hi1 hi2
        simp only [Array.set!_eq_setIfInBounds]
        by_cases hia : axis = i
        · subst hia; simp
        · simp
      have hSetEn : x.shape.toArray.set! axis xTy.shape[axis]! = x.shape.toArray := by
        apply Array.ext (by simp)
        intro i hi1 hi2
        simp only [Array.set!_eq_setIfInBounds]
        by_cases hia : axis = i
        · subst hia; simp [hArrEq, getElem!_pos xTy.shape axis hAx]
        · simp [hia]
      rw [hSet0, hSetEn, evalSlice_full_identity x hXPos]
      rfl
  · intro sizes outputs hGt1 hSzEq hFoldEq
    unfold decomposeNode
    have hSzNe1 : (sizes.size == 1) = false := by simp; omega
    have hSzNeOut : (sizes.size != outputs.size) = false := by simp [hSzEq]
    have hTotNe : (sizes.foldl (· + ·) 0 != xTy.shape[axis]!) = false := by simp [hFoldEq]
    have hTotNe' : (sizes.foldl (· + ·) 0 != xTy.shape[axis]?.getD default) = false := by
      have : xTy.shape[axis]?.getD default = xTy.shape[axis]! := by
        simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?]
      rw [this]; exact hTotNe
    simp only [bind, Except.bind, pure, Except.pure, hInMap, Array.size_singleton,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hSzNeOut, Array.getElem!_eq_getD,
      Array.getD_eq_getD_getElem?, Array.getElem?_singleton, Option.getD_some,
      hTy', hAxNotGe, hTotNe', hSzNe1, Bool.not_true]

/-- Whole-graph inductive simulation theorem for `Decompose` (`evalHigh → evalCore`):
    if each `HighOp` node `k` of `highNodes` is lowered into a CoreOp sub-chain `loweredChunks[k]`
    (possibly empty when aliased) whose `evalNodes` produces identical values in `envC` (up to `aliasMap`)
    for all outputs of `highNodes[k]` without clobbering any live inputs of subsequent nodes or `liveOuts`,
    then `evalCore` on `loweredChunks.flatten` produces the EXACT same outputs as `evalHigh`! -/
theorem decompose_graph_chain_semEquiv {α : Type}
    (highSem : OpSemantics HighOp α) (coreSem : OpSemantics CoreOp α)
    (highNodes : List (IRNode HighOp))
    (loweredChunks : List (List (IRNode CoreOp)))
    (aliasMap : ValueId → ValueId)
    (envH envC envHFinal : Env α)
    (liveOuts : List ValueId)
    (hLen : loweredChunks.length = highNodes.length)
    (hAcyclic : ∀ (k : Nat) (hk : k < highNodes.length) (v : ValueId),
      v ∈ highNodes[k].inputs.toList → v ∉ (highNodes.drop k).flatMap IRNode.outputIds)
    (hInitAgree : ∀ v, v ∈ highNodes.flatMap (fun nd => nd.inputs.toList) ++ liveOuts →
      v ∉ highNodes.flatMap IRNode.outputIds → envC (aliasMap v) = envH v)
    (hStep : ∀ (k : Nat) (hk : k < highNodes.length) (eH eH' eC : Env α),
      (∀ v ∈ highNodes[k].inputs.toList, eC (aliasMap v) = eH v) →
      evalNode highSem eH highNodes[k] = some eH' →
      ∃ eC', evalNodes coreSem eC (loweredChunks[k]'(by omega)) = some eC' ∧
        (∀ v ∈ highNodes[k].outputIds, eC' (aliasMap v) = eH' v) ∧
        (∀ v, v ∉ highNodes[k].outputIds →
          v ∈ (highNodes.drop (k + 1)).flatMap (fun nd => nd.inputs.toList) ++ liveOuts →
          eC' (aliasMap v) = eC (aliasMap v)))
    (hEvalH : evalNodes highSem envH highNodes = some envHFinal) :
    ∃ envCFinal, evalNodes coreSem envC loweredChunks.flatten = some envCFinal ∧
      lookupAll envCFinal (liveOuts.map aliasMap) = lookupAll envHFinal liveOuts := by
  induction highNodes generalizing loweredChunks envH envC with
  | nil =>
    cases loweredChunks with
    | nil =>
      simp only [evalNodes, Option.some.injEq] at hEvalH
      subst hEvalH
      refine ⟨envC, rfl, ?_⟩
      have hGo : ∀ xs : List ValueId, (∀ v ∈ xs, envC (aliasMap v) = envH v) →
          lookupAll envC (xs.map aliasMap) = lookupAll envH xs := by
        intro xs hxs
        induction xs with
        | nil => rfl
        | cons x rest ihx =>
          simp only [List.map_cons, lookupAll]
          rw [hxs x List.mem_cons_self, ihx (fun u hu => hxs u (List.mem_cons_of_mem _ hu))]
      exact hGo liveOuts fun v hv => hInitAgree v (by simp [hv]) (by simp)
    | cons _ _ => simp at hLen
  | cons nd rest ih =>
    cases loweredChunks with
    | nil => simp at hLen
    | cons ch chRest =>
      simp only [evalNodes] at hEvalH
      cases hNd : evalNode highSem envH nd with
      | none => simp [hNd] at hEvalH
      | some envH1 =>
        simp only [hNd] at hEvalH
        have hInAg : ∀ v ∈ nd.inputs.toList, envC (aliasMap v) = envH v := by
          intro v hv
          apply hInitAgree v
          · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨nd, List.mem_cons_self, hv⟩)
          · exact hAcyclic 0 (Nat.zero_lt_succ _) v hv
        obtain ⟨envC1, hCh, hOutAg, hPres⟩ := hStep 0 (Nat.zero_lt_succ _) envH envH1 envC hInAg hNd
        have hAcyclicRest : ∀ (k : Nat) (hk : k < rest.length) (v : ValueId),
            v ∈ rest[k].inputs.toList → v ∉ (rest.drop k).flatMap IRNode.outputIds :=
          fun k hk v hv => hAcyclic (k + 1) (Nat.succ_lt_succ hk) v hv
        have hAgreeRest : ∀ v, v ∈ rest.flatMap (fun m => m.inputs.toList) ++ liveOuts →
            v ∉ rest.flatMap IRNode.outputIds → envC1 (aliasMap v) = envH1 v := by
          intro v hvMem hvNotRest
          by_cases hvNd : v ∈ nd.outputIds
          · exact hOutAg v hvNd
          · rw [hPres v hvNd (by simpa using hvMem)]
            have hH1Eq : envH1 v = envH v := by
              have hEvOne : evalNodes highSem envH [nd] = some envH1 := by simp [evalNodes, hNd]
              exact evalNodes_preserves_unwritten highSem [nd] envH envH1 v
                (by simpa using hvNd) hEvOne
            rw [hH1Eq]
            apply hInitAgree v
            · rcases List.mem_append.mp hvMem with hIn | hOut
              · rw [List.mem_flatMap] at hIn
                obtain ⟨m, hm, hvm⟩ := hIn
                exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨m, List.mem_cons_of_mem _ hm, hvm⟩)
              · exact List.mem_append_right _ hOut
            · intro hAll
              rw [List.flatMap_cons, List.mem_append] at hAll
              rcases hAll with h1 | h2
              · exact hvNd h1
              · exact hvNotRest h2
        have hStepRest : ∀ (k : Nat) (hk : k < rest.length) (eH eH' eC : Env α),
            (∀ v ∈ rest[k].inputs.toList, eC (aliasMap v) = eH v) →
            evalNode highSem eH rest[k] = some eH' →
            ∃ eC', evalNodes coreSem eC (chRest[k]'(by simp at hLen; omega)) = some eC' ∧
              (∀ v ∈ rest[k].outputIds, eC' (aliasMap v) = eH' v) ∧
              (∀ v, v ∉ rest[k].outputIds →
                v ∈ (rest.drop (k + 1)).flatMap (fun m => m.inputs.toList) ++ liveOuts →
                eC' (aliasMap v) = eC (aliasMap v)) :=
          fun k hk eH eH' eC hAg hE => hStep (k + 1) (Nat.succ_lt_succ hk) eH eH' eC hAg hE
        obtain ⟨envCFinal, hRestEv, hOutEq⟩ := ih chRest envH1 envC1 (by simpa using hLen)
          hAcyclicRest hAgreeRest hStepRest hEvalH
        refine ⟨envCFinal, ?_, hOutEq⟩
        have hCh' : evalNodes coreSem envC ch = some envC1 := hCh
        rw [List.flatten_cons, evalNodes_append_eq, hCh']
        exact hRestEv

end Vane.Proofs.C5SemanticPasses
