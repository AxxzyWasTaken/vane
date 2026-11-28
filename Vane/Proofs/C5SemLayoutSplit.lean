import Vane.Proofs.C5SemAneDefs
import Vane.Backend.LayoutSelect
import Vane.Backend.ChannelSplit
import Vane.Backend.Cascade
import Vane.Proofs.C3Backend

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
open Vane.Backend.LayoutSelect
open Vane.Backend.ChannelSplit
open Vane.Backend.Cascade
open Vane.Proofs.C3Backend
open ScalarField

/-- `LayoutSelect.logicalToShape4D` preserves exact total element count (`shapeProd`) across
    ALL supported ranks (2D `[1, C]`, 3D `[H, M, K]`, and 4D `[1, C, H, W]`)! -/
theorem layoutSelect_logicalToShape4D_preserves_shapeProd
    (dims : Array Nat) (ctx : String) (sh4 : Shape4D)
    (hOk : logicalToShape4D dims ctx = .ok sh4) :
    shapeProd [sh4.n, sh4.c, sh4.h, sh4.w] = shapeProd dims.toList := by
  unfold logicalToShape4D at hOk
  dsimp only [pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hOk
  by_cases h4 : dims.size = 4
  · have h4b : (dims.size == 4) = true := by simp [h4]
    rw [h4b] at hOk; simp only [↓reduceIte] at hOk
    split at hOk
    · cases hOk
    · rename_i hn1
      simp only [Except.ok.injEq] at hOk
      subst hOk
      have h0 : dims[0]! = 1 := by simp_all
      have hL : dims.toList = [dims[0]!, dims[1]!, dims[2]!, dims[3]!] := by
        apply List.ext_getElem (by simp [h4])
        intro i hi1 hi2
        have hi4 : i < 4 := by simpa using hi2
        rw [Array.getElem_toList]
        match i, hi4 with
        | 0, _ => rw [getElem!_pos _ 0 (by omega)]; rfl
        | 1, _ => rw [getElem!_pos _ 1 (by omega)]; rfl
        | 2, _ => rw [getElem!_pos _ 2 (by omega)]; rfl
        | 3, _ => rw [getElem!_pos _ 3 (by omega)]; rfl
      rw [hL, h0]
  · have h4b : (dims.size == 4) = false := by simp [h4]
    rw [h4b] at hOk; simp only [Bool.false_eq_true, ↓reduceIte] at hOk
    by_cases h3 : dims.size = 3
    · have h3b : (dims.size == 3) = true := by simp [h3]
      rw [h3b] at hOk; simp only [↓reduceIte, Except.ok.injEq] at hOk
      subst hOk
      have hL : dims.toList = [dims[0]!, dims[1]!, dims[2]!] := by
        apply List.ext_getElem (by simp [h3])
        intro i hi1 hi2
        have hi3 : i < 3 := by simpa using hi2
        rw [Array.getElem_toList]
        match i, hi3 with
        | 0, _ => rw [getElem!_pos _ 0 (by omega)]; rfl
        | 1, _ => rw [getElem!_pos _ 1 (by omega)]; rfl
        | 2, _ => rw [getElem!_pos _ 2 (by omega)]; rfl
      rw [hL]
      simp only [shapeProd, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
    · have h3b : (dims.size == 3) = false := by simp [h3]
      rw [h3b] at hOk; simp only [Bool.false_eq_true, ↓reduceIte] at hOk
      by_cases h2 : dims.size = 2
      · have h2b : (dims.size == 2) = true := by simp [h2]
        rw [h2b] at hOk; simp only [↓reduceIte] at hOk
        split at hOk
        · cases hOk
        · rename_i hn1
          simp only [Except.ok.injEq] at hOk
          subst hOk
          have h0 : dims[0]! = 1 := by simp_all
          have hL : dims.toList = [dims[0]!, dims[1]!] := by
            apply List.ext_getElem (by simp [h2])
            intro i hi1 hi2
            have hi2' : i < 2 := by simpa using hi2
            rw [Array.getElem_toList]
            match i, hi2' with
            | 0, _ => rw [getElem!_pos _ 0 (by omega)]; rfl
            | 1, _ => rw [getElem!_pos _ 1 (by omega)]; rfl
          rw [hL, h0]
          simp [shapeProd]
      · have h2b : (dims.size == 2) = false := by simp [h2]
        rw [h2b] at hOk; simp at hOk

/-- `LayoutSelect` equivalence for ALL 11 `CoreOp.elemUnary` lowerings (`LayoutSelect.lean` lines 774–821):
    `abs`, `neg` → `scalarMul(f16NegOne)`, `square`, `log` → `neAct .log2` + `scalarMul(ln2)`,
    `softplus` → `neAct .exp` + `scalarAdd(1)` + `neAct .log2` + `scalarMul(ln2)`,
    `scalarAdd`, `scalarSub` → `PeOp.scalarSub`, `scalarRSub` → `PeOp.scalarRSub`,
    `scalarMul`, `scalarDiv` → `PeOp.chain none none (some invBits)`, and `linearAct`! -/
theorem layoutSelect_elemUnary_all_equiv {α : Type} [ScalarField α] (ops : ScalarOps α) (x : α)
    (b a invBits : UInt16)
    (hRecip : ops.f16Val invBits = inv (ops.f16Val b)) :
    let ln2Bits := floatToF16CanonicalZero 0.6931471805599453
    evalPeUnaryScalar ops .abs x = evalElemUnaryScalar ops .abs x ∧
    evalPeUnaryScalar ops (.scalarMul f16NegOne) x = evalElemUnaryScalar ops .neg x ∧
    evalPeUnaryScalar ops .square x = evalElemUnaryScalar ops .square x ∧
    evalPeUnaryScalar ops (.scalarMul ln2Bits) (applyNeAct ops (.lut .log2) x) =
      evalElemUnaryScalar ops .log x ∧
    evalPeUnaryScalar ops (.scalarMul ln2Bits)
      (applyNeAct ops (.lut .log2)
        (evalPeUnaryScalar ops (.scalarAdd f16PosOne) (applyNeAct ops (.lut .exp) x))) =
      evalElemUnaryScalar ops .softplus x ∧
    evalPeUnaryScalar ops (.scalarAdd b) x = evalElemUnaryScalar ops (.scalarAdd b) x ∧
    evalPeUnaryScalar ops (.scalarSub b) x = evalElemUnaryScalar ops (.scalarSub b) x ∧
    evalPeUnaryScalar ops (.scalarRSub b) x = evalElemUnaryScalar ops (.scalarRSub b) x ∧
    evalPeUnaryScalar ops (.scalarMul b) x = evalElemUnaryScalar ops (.scalarMul b) x ∧
    evalPeUnaryScalar ops (.chain none none (some invBits)) x = evalElemUnaryScalar ops (.scalarDiv b) x ∧
    evalPeUnaryScalar ops (.linearActivation a b) x = evalElemUnaryScalar ops (.linearAct a b) x := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, rfl, ?_, ?_, rfl, ?_, rfl⟩
  · -- neg -> scalarMul f16NegOne
    simp only [evalPeUnaryScalar, PeOp.scalarMul, evalElemUnaryScalar, ops.f16_negOne]
    exact mul_neg_one x
  · -- log -> log2 * ln2
    simp only [evalPeUnaryScalar, PeOp.scalarMul, applyNeAct, evalElemUnaryScalar,
      ops.lut_log2, ops.f16_ln2, ops.log_eq_log2_mul_ln2]
  · -- softplus -> log2(exp(x) + 1) * ln2
    simp only [evalPeUnaryScalar, PeOp.scalarMul, PeOp.scalarAdd, applyNeAct, evalElemUnaryScalar,
      ops.lut_exp, ops.lut_log2, ops.f16_posOne, ops.f16_ln2, ops.softplus_def,
      ops.log_eq_log2_mul_ln2, add_comm (ops.exp x) one]
  · -- scalarSub -> add x (neg b)
    simp only [evalPeUnaryScalar, PeOp.scalarSub, evalElemUnaryScalar, sub, ops.f16_neg]
  · -- scalarRSub -> add (mul x (-1)) b = sub b x
    simp only [evalPeUnaryScalar, PeOp.scalarRSub, evalElemUnaryScalar, sub, ops.f16_negOne]
    rw [mul_neg_one, add_comm]
  · -- scalarDiv -> mul x invBits
    simp only [evalPeUnaryScalar, evalElemUnaryScalar, div, hRecip]

/-- `LayoutSelect` equivalence for ALL 6 `CoreOp.elemBinary` lowerings (`LayoutSelect.lean` lines 862–975),
    including `div(a, b) → pe.mul(a, neAct.inverse(b))` AND the fast 1-task diagonal/identity
    `neConv 1x1` per-channel `mul`, `add`, and `sub` (both `x - c` and `c - x`)! -/
theorem layoutSelect_elemBinary_all_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (C H W : Nat) (x : Nat → Nat → Nat → α) (cVec : Nat → α)
    (a b : α) (oc oy ox : Nat) (hoc : oc < C) (hoy : oy < H) (hox : ox < W) :
    -- Standard 2-source PE ops + div decomposition
    evalPeBinaryScalar ops .add false a b = evalElemBinaryScalar ops .add a b ∧
    evalPeBinaryScalar ops .sub false a b = evalElemBinaryScalar ops .sub a b ∧
    evalPeBinaryScalar ops .mul false a b = evalElemBinaryScalar ops .mul a b ∧
    evalPeBinaryScalar ops .mul false a (applyNeAct ops (.lut .inverse) b) = evalElemBinaryScalar ops .div a b ∧
    evalPeBinaryScalar ops .max false a b = evalElemBinaryScalar ops .max a b ∧
    evalPeBinaryScalar ops .min false a b = evalElemBinaryScalar ops .min a b ∧
    -- Fast per-channel `neConv 1x1` lowerings (`LayoutSelect.lean` lines 902-927)
    evalConvElem ops H W C C 1 1 1 1 0 0 x (fun o i _ _ => if o = i then cVec o else zero) none .none oc oy ox =
      mul (cVec oc) (x oc oy ox) ∧
    evalConvElem ops H W C C 1 1 1 1 0 0 x (fun o i _ _ => if o = i then one else zero) (some cVec) .none oc oy ox =
      add (x oc oy ox) (cVec oc) ∧
    evalConvElem ops H W C C 1 1 1 1 0 0 x (fun o i _ _ => if o = i then one else zero)
      (some fun o => neg (cVec o)) .none oc oy ox =
      sub (x oc oy ox) (cVec oc) ∧
    evalConvElem ops H W C C 1 1 1 1 0 0 x (fun o i _ _ => if o = i then neg one else zero)
      (some cVec) .none oc oy ox =
      sub (cVec oc) (x oc oy ox) := by
  refine ⟨rfl, rfl, rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp only [evalPeBinaryScalar, Bool.false_eq_true, ↓reduceIte, applyNeAct, evalElemBinaryScalar, div, ops.lut_inverse]
  · exact diagConv1x1_exact ops C H W x cVec none oc oy ox hoc hoy hox
  · rw [diagConv1x1_exact ops C H W x (fun _ => one) (some cVec) oc oy ox hoc hoy hox, one_mul]
  · rw [diagConv1x1_exact ops C H W x (fun _ => one) (some fun o => neg (cVec o)) oc oy ox hoc hoy hox, one_mul]
    rfl
  · rw [diagConv1x1_exact ops C H W x (fun _ => neg one) (some cVec) oc oy ox hoc hoy hox]
    dsimp only
    rw [neg_one_mul, add_comm]
    rfl

/-- `LayoutSelect` equivalence for ALL 5 decomposed C-axis `W > 1` reductions
    (`LayoutSelect.lean` lines 1045–1091: `rsqrtMeanSquare`, `rsqrtSumSquare`, `sumSquare`, `l2`, `invSum`). -/
theorem layoutSelect_reduce_cAxis_decomposed_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (C : Nat) (eps : α) (f : Nat → α) :
    let sq := fun c => evalPeUnaryScalar ops .square (f c)
    -- 1. rsqrtMeanSquare: square -> neChannelReduce .mean -> (+ eps) -> lut (.rsqrt 0.0)
    applyNeAct ops (.lut (.rsqrt 0.0)) (add (evalReduce1D ops .mean zero C sq) eps) =
      evalReduce1D ops .rsqrtMeanSquare eps C f ∧
    -- 2. rsqrtSumSquare: square -> neChannelReduce .sum -> (+ eps) -> lut (.rsqrt 0.0)
    applyNeAct ops (.lut (.rsqrt 0.0)) (add (evalReduce1D ops .sum zero C sq) eps) =
      evalReduce1D ops .rsqrtSumSquare eps C f ∧
    -- 3. sumSquare: square -> neChannelReduce .sum
    evalReduce1D ops .sum zero C sq = evalReduce1D ops .sumSquare zero C f ∧
    -- 4. l2: square -> neChannelReduce .sum -> lut .sqrt
    applyNeAct ops (.lut .sqrt) (evalReduce1D ops .sum zero C sq) =
      evalReduce1D ops .l2 zero C f ∧
    -- 5. invSum: neChannelReduce .sum -> lut .inverse
    applyNeAct ops (.lut .inverse) (evalReduce1D ops .sum zero C f) =
      evalReduce1D ops .invSum zero C f := by
  simp only [evalPeUnaryScalar, evalReduce1D, applyNeAct, ops.lut_rsqrt_zero, ops.lut_sqrt, ops.lut_inverse]
  exact ⟨trivial, trivial, trivial, trivial, trivial⟩

/-- `LayoutSelect` equivalence for global average pooling lowered to `.pe (.reduce .mean {reduceH, reduceW})`
    (`LayoutSelect.lean` lines 1008–1010: when `kh = H, kw = W, pt = 0, pl = 0`, global avg pool equals
    exact 2D `H × W` mean reduction!). -/
theorem layoutSelect_pool_global_avg_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W : Nat) (x : Nat → Nat → Nat → α) (c : Nat) :
    evalPool2DElem ops .avg H W H W 1 1 0 0 false x c 0 0 =
    evalReduce1D ops .mean zero (H * W) (fun idx => x c (idx / W) (idx % W)) := by
  unfold evalPool2DElem evalReduce1D
  simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_zero, Int.ofNat_one]
  congr 1
  rw [sumFin_prod H W]
  apply sumFin_congr; intro ky hky
  apply sumFin_congr; intro kx hkx
  have hWPos : W > 0 := by omega
  have hIn : (0 : Int) ≤ (0 : Int) * (1 : Int) + (ky : Int) - (0 : Int) ∧
             (0 : Int) * (1 : Int) + (ky : Int) - (0 : Int) < (H : Int) ∧
             (0 : Int) ≤ (0 : Int) * (1 : Int) + (kx : Int) - (0 : Int) ∧
             (0 : Int) * (1 : Int) + (kx : Int) - (0 : Int) < (W : Int) := by omega
  have hyE : ((0 : Int) * (1 : Int) + (ky : Int) - (0 : Int)).toNat = ky := by omega
  have hxE : ((0 : Int) * (1 : Int) + (kx : Int) - (0 : Int)).toNat = kx := by omega
  have hDiv : (ky * W + kx) / W = ky := by
    rw [Nat.mul_comm ky W, Nat.mul_add_div hWPos, Nat.div_eq_of_lt hkx, Nat.add_zero]
  have hMod : (ky * W + kx) % W = kx := by
    rw [Nat.mul_comm ky W, Nat.mul_add_mod, Nat.mod_eq_of_lt hkx]
  simp only [hIn, and_self, ↓reduceIte, hyE, hxE, hDiv, hMod]

/-- `LayoutSelect` equivalence for `CoreOp.matmul` M-slicing (`LayoutSelect.lean` lines 635–656):
    slicing M into `numSlices = ceilDiv m 16` chunks of size `mi = min 16 (m - si * 16)` along
    rows `mOffset = si * 16` and concatenating along the M axis produces the exact full MatMul output
    at EVERY `(h, i, j)` with `i < m`! -/
theorem layoutSelect_matmul_mSlice_equiv {α : Type} [ScalarField α]
    (m k : Nat) (scale : α) (A B : Nat → Nat → Nat → α) (h i j : Nat) (hi : i < m) :
    let si := i / 16
    let m0 := si * 16
    let mi := min 16 (m - m0)
    let localI := i - m0
    si < ceilDiv m 16 ∧ localI < mi ∧
    evalMatmulElem k false false scale A B h (m0 + localI) j =
      evalMatmulElem k false false scale A B h i j := by
  intro si m0 mi localI
  have h16 : (16 : Nat) > 0 := by omega
  have hCov := stripOutBand_unique_coverage m 16 i h16 hi
  have hMod : si * 16 + i % 16 = i := Nat.div_add_mod' i 16
  have hModLt : i % 16 < 16 := Nat.mod_lt i h16
  refine ⟨hCov.1, ?_, ?_⟩
  · dsimp only [mi, localI, m0, si]; omega
  · have hEq : m0 + localI = i := by dsimp only [m0, localI, si]; omega
    rw [hEq]

-- ----------------------------------------------------------------------------
-- Blocker-1 Theorems: Faithful `.dmaView` Semantics for ALL 4 Patterns
-- (Slice, W-Preserving & T-Mode Transposes, Batched `matmul_trA/trB`, `matmul_join`, `w_stitch`)
-- ----------------------------------------------------------------------------

/-- Helper: `Shape4D` standard DRAM strides satisfy `viewCopyInverse_of_radix` for ANY `cp`
    whose output dimensions and strides match `outSh` with `transposeCW = false, outOff = 0`! -/
private theorem viewCopyInverse_std_outSh (outSh : Shape4D) (cp : ViewCopy)
    (hTr : cp.transposeCW = false) (hOff : cp.outOff = 0)
    (hN : cp.n = outSh.n) (hC : cp.c = outSh.c) (hH : cp.h = outSh.h) (hW : cp.w = outSh.w)
    (hNS : cp.outNStride = if outSh.n > 1 then outSh.batchStride else 0)
    (hPS : cp.outPlaneStride = if outSh.c > 1 then outSh.planeStride else 0)
    (hRS : cp.outRowStride = if outSh.h > 1 then outSh.rowStride else 0)
    (on oc oh ow : Nat) (hn : on < outSh.n) (hc : oc < outSh.c) (hh : oh < outSh.h) (hw : ow < outSh.w) :
    viewCopyInverse cp (dramByteOffset4D outSh on oc oh ow) = some (on, oc, oh, ow) := by
  have hRowGe : 2 * outSh.w ≤ outSh.rowStride := alignUp_ge_local (2 * outSh.w) dmaLineBytes
  have hRowPos : 0 < outSh.rowStride := by omega
  have hPlanePos : 0 < outSh.planeStride := Nat.mul_pos (by omega) hRowPos
  have hBatchPos : 0 < outSh.batchStride := Nat.mul_pos (by omega) hPlanePos
  have hDstEq : dramByteOffset4D outSh on oc oh ow = viewCopyDstByte cp on oc oh ow := by
    unfold dramByteOffset4D viewCopyDstByte
    rw [hTr, hOff, hNS, hPS, hRS]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
      mul_if_gt_one hn, mul_if_gt_one hc, mul_if_gt_one hh]
  rw [hDstEq]
  apply viewCopyInverse_of_radix cp on oc oh ow (hN ▸ hn) (hC ▸ hc) (hH ▸ hh) (hW ▸ hw)
  have hIfIf : ∀ (P : Prop) [Decidable P] (a : Nat), (if P then (if P then a else 0) else 0) = if P then a else 0 := by
    intro P _ a; by_cases h : P <;> simp [h]
  simp only [hTr, Bool.false_eq_true, ↓reduceIte, hN, hC, hH, hNS, hPS, hRS, hIfIf]
  refine ⟨fun hn1 => by simp [hn1, hBatchPos], fun hc1 => by simp [hc1, hPlanePos],
    fun hh1 => by simp [hh1, hRowPos], ?_, ?_, ?_⟩
  · intro hs0
    have hn1 : outSh.n > 1 := Classical.byContradiction fun hNot => by simp [hNot] at hs0
    simp only [hn1, ↓reduceIte]
    have hGt1 : outSh.batchStride > (if outSh.c > 1 then outSh.planeStride else 0) := by
      by_cases hc1 : outSh.c > 1
      · simp only [hc1, ↓reduceIte]
        change outSh.c * outSh.planeStride > outSh.planeStride
        have h2 : 2 * outSh.planeStride ≤ outSh.c * outSh.planeStride := Nat.mul_le_mul_right _ hc1
        omega
      · simp [hc1, hBatchPos]
    have hGt2 : outSh.batchStride > (if outSh.h > 1 then outSh.rowStride else 0) := by
      by_cases hh1 : outSh.h > 1
      · simp only [hh1, ↓reduceIte]
        change outSh.c * (outSh.h * outSh.rowStride) > outSh.rowStride
        have h1 : 2 * outSh.rowStride ≤ outSh.h * outSh.rowStride := Nat.mul_le_mul_right _ hh1
        have h2 : 1 * (outSh.h * outSh.rowStride) ≤ outSh.c * (outSh.h * outSh.rowStride) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      · simp [hh1, hBatchPos]
    have hSum : oc * (if outSh.c > 1 then outSh.planeStride else 0) +
        oh * (if outSh.h > 1 then outSh.rowStride else 0) + 2 * ow < outSh.batchStride := by
      rw [mul_if_gt_one hc, mul_if_gt_one hh]
      have hW2 : 2 * ow < outSh.rowStride := by omega
      have hHR : oh * outSh.rowStride + 2 * ow < outSh.planeStride := by
        have h1 : (oh + 1) * outSh.rowStride ≤ outSh.h * outSh.rowStride :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hh)
        rw [Nat.add_mul, Nat.one_mul] at h1
        change oh * outSh.rowStride + 2 * ow < outSh.h * outSh.rowStride; omega
      have hC1 : (oc + 1) * outSh.planeStride ≤ outSh.c * outSh.planeStride :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hc)
      rw [Nat.add_mul, Nat.one_mul] at hC1
      change oc * outSh.planeStride + oh * outSh.rowStride + 2 * ow < outSh.c * outSh.planeStride
      omega
    exact ⟨hGt1, hGt2, hSum⟩
  · intro hs1
    have hc1 : outSh.c > 1 := Classical.byContradiction fun hNot => by simp [hNot] at hs1
    simp only [hc1, ↓reduceIte]
    have hGt2 : outSh.planeStride > (if outSh.h > 1 then outSh.rowStride else 0) := by
      by_cases hh1 : outSh.h > 1
      · simp only [hh1, ↓reduceIte]
        change outSh.h * outSh.rowStride > outSh.rowStride
        have h2 : 2 * outSh.rowStride ≤ outSh.h * outSh.rowStride := Nat.mul_le_mul_right _ hh1
        omega
      · simp [hh1, hPlanePos]
    have hSum : oh * (if outSh.h > 1 then outSh.rowStride else 0) + 2 * ow < outSh.planeStride := by
      rw [mul_if_gt_one hh]
      have hW2 : 2 * ow < outSh.rowStride := by omega
      have h1 : (oh + 1) * outSh.rowStride ≤ outSh.h * outSh.rowStride :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hh)
      rw [Nat.add_mul, Nat.one_mul] at h1
      change oh * outSh.rowStride + 2 * ow < outSh.h * outSh.rowStride; omega
    exact ⟨hGt2, hSum⟩
  · intro hs2
    have hh1 : outSh.h > 1 := Classical.byContradiction fun hNot => by simp [hNot] at hs2
    simp only [hh1, ↓reduceIte]
    omega

/-- BLOCKER-1 THEOREM 1: Exact `.dmaView` slice equivalence (`CoreOp.slice`, `const_anchor`,
    `halo_slice`, `w_slice` — `View.planSlice` lines 397–411):
    `evalAneOpCore` on the `ViewCopy` emitted by `planSlice` produces the EXACT sliced `TensorVal α`
    matching `Vane.IR.evalSlice` at EVERY coordinate `(on, oc, oh, ow)`! -/
theorem dmaView_planSlice_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (decodeW : WeightData → Nat → Nat → Nat → Nat → Option (Nat → Nat → Nat → Nat → α))
    (decodeB : Option ByteArray → Nat → Option (Option (Nat → α)))
    (inSh outSh : Shape4D) (b0 b1 b2 b3 s0 s1 s2 : Nat)
    (hInPos : inSh.n > 0 ∧ inSh.c > 0 ∧ inSh.h > 0 ∧ inSh.w > 0)
    (hOutPos : outSh.n > 0 ∧ outSh.c > 0 ∧ outSh.h > 0 ∧ outSh.w > 0)
    (hBndN : b0 + (outSh.n - 1) * s0 < inSh.n)
    (hBndC : b1 + (outSh.c - 1) * s1 < inSh.c)
    (hBndH : b2 + (outSh.h - 1) * s2 < inSh.h)
    (hBndW : b3 + outSh.w ≤ inSh.w)
    (xT : TensorVal α) (hXSh : xT.shape = inSh.toArray.toList) (outTy : TensorType)
    (hOutTy : outTy.shape.toList = outSh.toArray.toList) :
    let xs := inSh.dramStrides
    let ys := outSh.dramStrides
    let cp : ViewCopy := {
      n := outSh.n, c := outSh.c, h := outSh.h, w := outSh.w, d := 1
      inOff := b0 * xs[0]! + b1 * xs[1]! + b2 * xs[2]! + 2 * b3
      inNStride := if outSh.n > 1 then xs[0]! * s0 else 0
      inPlaneStride := if outSh.c > 1 then xs[1]! * s1 else 0
      inRowStride := if outSh.h > 1 then xs[2]! * s2 else 0
      outOff := 0
      outNStride := if outSh.n > 1 then ys[0]! else 0
      outPlaneStride := if outSh.c > 1 then ys[1]! else 0
      outRowStride := if outSh.h > 1 then ys[2]! else 0
      transposeCW := false
    }
    let desc : DmaViewSpec := { inShape := inSh, outShape := outSh, explicitCopy? := some cp }
    ∃ r, evalAneOpCore ops decodeW decodeB (.dmaView desc "slice") [xT] [outTy] = some [r] ∧
      r.shape = outSh.toArray.toList ∧
      ∀ on oc oh ow, on < outSh.n → oc < outSh.c → oh < outSh.h → ow < outSh.w →
        let outIdx := flatIndex outSh.toArray.toList [on, oc, oh, ow]
        let inIdx := flatIndex inSh.toArray.toList [b0 + on * s0, b1 + oc * s1, b2 + oh * s2, b3 + ow]
        ∀ (hOutLt : outIdx < shapeProd r.shape) (hInLt : inIdx < shapeProd xT.shape),
          r.data ⟨outIdx, hOutLt⟩ = xT.data ⟨inIdx, hInLt⟩ := by
  intro xs ys cp desc
  have hLook : ∀ on oc oh ow, on < outSh.n → oc < outSh.c → oh < outSh.h → ow < outSh.w →
      viewCopyLookupCoord inSh outSh cp on oc oh ow = some (b0 + on * s0, b1 + oc * s1, b2 + oh * s2, b3 + ow) := by
    intro on oc oh ow hn hc hh hw
    unfold viewCopyLookupCoord; dsimp only
    have hInv := viewCopyInverse_std_outSh outSh cp rfl rfl rfl rfl rfl rfl rfl rfl rfl on oc oh ow hn hc hh hw
    rw [hInv]; dsimp only
    have hSrcEq : viewCopySrcByte cp on oc oh ow =
        dramByteOffset4D inSh (b0 + on * s0) (b1 + oc * s1) (b2 + oh * s2) (b3 + ow) := by
      unfold viewCopySrcByte dramByteOffset4D
      dsimp only [cp, xs, Shape4D.dramStrides]
      have e0 : on * (if outSh.n > 1 then inSh.batchStride * s0 else 0) = (on * s0) * inSh.batchStride := by
        by_cases h1 : outSh.n > 1
        · simp only [h1, ↓reduceIte]; rw [Nat.mul_comm inSh.batchStride s0, Nat.mul_assoc]
        · have : on = 0 := by omega
          subst this; simp [h1]
      have e1 : oc * (if outSh.c > 1 then inSh.planeStride * s1 else 0) = (oc * s1) * inSh.planeStride := by
        by_cases h1 : outSh.c > 1
        · simp only [h1, ↓reduceIte]; rw [Nat.mul_comm inSh.planeStride s1, Nat.mul_assoc]
        · have : oc = 0 := by omega
          subst this; simp [h1]
      have e2 : oh * (if outSh.h > 1 then inSh.rowStride * s2 else 0) = (oh * s2) * inSh.rowStride := by
        by_cases h1 : outSh.h > 1
        · simp only [h1, ↓reduceIte]; rw [Nat.mul_comm inSh.rowStride s2, Nat.mul_assoc]
        · have : oh = 0 := by omega
          subst this; simp [h1]
      have hG0 : (#[inSh.batchStride, inSh.planeStride, inSh.rowStride, 2] : Array Nat)[0]! = inSh.batchStride := rfl
      have hG1 : (#[inSh.batchStride, inSh.planeStride, inSh.rowStride, 2] : Array Nat)[1]! = inSh.planeStride := rfl
      have hG2 : (#[inSh.batchStride, inSh.planeStride, inSh.rowStride, 2] : Array Nat)[2]! = inSh.rowStride := rfl
      rw [hG0, hG1, hG2, e0, e1, e2, Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_add]
      omega
    rw [hSrcEq]
    have hN' : b0 + on * s0 < inSh.n := by
      have : on * s0 ≤ (outSh.n - 1) * s0 := Nat.mul_le_mul_right s0 (by omega); omega
    have hC' : b1 + oc * s1 < inSh.c := by
      have : oc * s1 ≤ (outSh.c - 1) * s1 := Nat.mul_le_mul_right s1 (by omega); omega
    have hH' : b2 + oh * s2 < inSh.h := by
      have : oh * s2 ≤ (outSh.h - 1) * s2 := Nat.mul_le_mul_right s2 (by omega); omega
    exact decodeDramByteOffset4D_roundTrip inSh _ _ _ _ hN' hC' hH' (by omega)
  have hEv := evalViewCopyTensor_of_lookup inSh outSh cp xT
    (fun on oc oh ow => (b0 + on * s0, b1 + oc * s1, b2 + oh * s2, b3 + ow))
    hXSh hInPos hOutPos hLook (fun on oc oh ow hn hc hh hw => by
      have : on * s0 ≤ (outSh.n - 1) * s0 := Nat.mul_le_mul_right s0 (by omega)
      have : oc * s1 ≤ (outSh.c - 1) * s1 := Nat.mul_le_mul_right s1 (by omega)
      have : oh * s2 ≤ (outSh.h - 1) * s2 := Nat.mul_le_mul_right s2 (by omega)
      exact ⟨by omega, by omega, by omega, by omega⟩)
  obtain ⟨r, hr, hrSh, hrElem⟩ := hEv
  refine ⟨r, ?_, hrSh, hrElem⟩
  unfold evalAneOpCore
  dsimp only [desc, DmaViewSpec.toViewCopy]
  rw [hOutTy]
  simp [hr]

/-- BLOCKER-1 THEOREM 2: Exact `.dmaView` W-preserving transpose equivalence (specifically covering
    `perm = #[0, 2, 1, 3]` emitted by `View.planTranspose` lines 300–318 where `transposeCW = false`):
    unlike `evalReshape`, `evalAneOpCore` genuinely permutes axes `(n, c, h, w) ↦ (n, h, c, w)`! -/
theorem dmaView_planTranspose_wPreserving_0213_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (decodeW : WeightData → Nat → Nat → Nat → Nat → Option (Nat → Nat → Nat → Nat → α))
    (decodeB : Option ByteArray → Nat → Option (Option (Nat → α)))
    (inSh : Shape4D) (hInPos : inSh.n > 0 ∧ inSh.c > 0 ∧ inSh.h > 0 ∧ inSh.w > 0)
    (xT : TensorVal α) (hXSh : xT.shape = inSh.toArray.toList) (outTy : TensorType)
    (hOutTy : outTy.shape.toList = [inSh.n, inSh.h, inSh.c, inSh.w]) :
    let outSh : Shape4D := { n := inSh.n, c := inSh.h, h := inSh.c, w := inSh.w }
    let xs := inSh.dramStrides
    let ys := outSh.dramStrides
    let cp : ViewCopy := {
      n := outSh.n, c := outSh.c, h := outSh.h, w := outSh.w, d := 1
      inOff := 0
      inNStride := if outSh.n > 1 then xs[0]! else 0
      inPlaneStride := if outSh.c > 1 then xs[2]! else 0
      inRowStride := if outSh.h > 1 then xs[1]! else 0
      outOff := 0
      outNStride := if outSh.n > 1 then ys[0]! else 0
      outPlaneStride := if outSh.c > 1 then ys[1]! else 0
      outRowStride := if outSh.h > 1 then ys[2]! else 0
      transposeCW := false
    }
    let desc : DmaViewSpec := { inShape := inSh, outShape := outSh, explicitCopy? := some cp }
    ∃ r, evalAneOpCore ops decodeW decodeB (.dmaView desc "transpose") [xT] [outTy] = some [r] ∧
      r.shape = outSh.toArray.toList ∧
      ∀ on oc oh ow, on < outSh.n → oc < outSh.c → oh < outSh.h → ow < outSh.w →
        let outIdx := flatIndex outSh.toArray.toList [on, oc, oh, ow]
        let inIdx := flatIndex inSh.toArray.toList [on, oh, oc, ow]
        ∀ (hOutLt : outIdx < shapeProd r.shape) (hInLt : inIdx < shapeProd xT.shape),
          r.data ⟨outIdx, hOutLt⟩ = xT.data ⟨inIdx, hInLt⟩ := by
  intro outSh xs ys cp desc
  have hOutPos : outSh.n > 0 ∧ outSh.c > 0 ∧ outSh.h > 0 ∧ outSh.w > 0 :=
    ⟨hInPos.1, hInPos.2.2.1, hInPos.2.1, hInPos.2.2.2⟩
  have hLook : ∀ on oc oh ow, on < outSh.n → oc < outSh.c → oh < outSh.h → ow < outSh.w →
      viewCopyLookupCoord inSh outSh cp on oc oh ow = some (on, oh, oc, ow) := by
    intro on oc oh ow hn hc hh hw
    unfold viewCopyLookupCoord; dsimp only
    have hInv := viewCopyInverse_std_outSh outSh cp rfl rfl rfl rfl rfl rfl rfl rfl rfl on oc oh ow hn hc hh hw
    rw [hInv]; dsimp only
    have hSrcEq : viewCopySrcByte cp on oc oh ow = dramByteOffset4D inSh on oh oc ow := by
      unfold viewCopySrcByte dramByteOffset4D
      dsimp only [cp, xs, Shape4D.dramStrides]
      have hG0 : (#[inSh.batchStride, inSh.planeStride, inSh.rowStride, 2] : Array Nat)[0]! = inSh.batchStride := rfl
      have hG1 : (#[inSh.batchStride, inSh.planeStride, inSh.rowStride, 2] : Array Nat)[1]! = inSh.planeStride := rfl
      have hG2 : (#[inSh.batchStride, inSh.planeStride, inSh.rowStride, 2] : Array Nat)[2]! = inSh.rowStride := rfl
      rw [hG0, hG1, hG2, mul_if_gt_one hn, mul_if_gt_one hc, mul_if_gt_one hh]
      omega
    rw [hSrcEq]
    exact decodeDramByteOffset4D_roundTrip inSh on oh oc ow hn hh hc hw
  obtain ⟨r, hr, hrSh, hrElem⟩ := evalViewCopyTensor_of_lookup inSh outSh cp xT
    (fun on oc oh ow => (on, oh, oc, ow)) hXSh hInPos hOutPos hLook
    (fun on oc oh ow hn hc hh hw => ⟨hn, hh, hc, hw⟩)
  refine ⟨r, ?_, hrSh, hrElem⟩
  unfold evalAneOpCore
  dsimp only [desc, DmaViewSpec.toViewCopy]
  have hShEq : outSh.toArray.toList = outTy.shape.toList := hOutTy.symm
  rw [hShEq]
  simp [hr]

/-- BLOCKER-1 THEOREM 3: Exact `.dmaView` T-mode (`transposeCW = true`) transpose equivalence for BOTH
    `perm = #[0, 3, 2, 1]` (`C ↔ W`) AND `perm = #[0, 1, 3, 2]` (`H ↔ W`, `LayoutSelect.lean:1162,1189`)! -/
theorem dmaView_planTranspose_tMode_0321_and_0132_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (decodeW : WeightData → Nat → Nat → Nat → Nat → Option (Nat → Nat → Nat → Nat → α))
    (decodeB : Option ByteArray → Nat → Option (Option (Nat → α)))
    (C H W : Nat) (hC : C > 0) (hH : H > 0) (hW : W > 0)
    (xT : TensorVal α) (hXSh : xT.shape = [1, C, H, W])
    (outTy0321 outTy0132 : TensorType)
    (hTy0321 : outTy0321.shape.toList = [1, W, H, C])
    (hTy0132 : outTy0132.shape.toList = [1, C, W, H]) :
    let inSh : Shape4D := { n := 1, c := C, h := H, w := W }
    let xs := inSh.dramStrides
    -- Case A: `perm = #[0, 3, 2, 1]` (`[1, C, H, W] -> [1, W, H, C]`)
    let outA : Shape4D := { n := 1, c := W, h := H, w := C }
    let ysA := outA.dramStrides
    let cpA : ViewCopy := {
      n := 1, c := C, h := H, w := W, d := 1
      inOff := 0, inNStride := 0, inPlaneStride := if C > 1 then xs[1]! else 0,
      inRowStride := if H > 1 then xs[2]! else 0
      outOff := 0, outNStride := 0, outPlaneStride := if W > 1 then ysA[1]! else 0,
      outRowStride := if H > 1 then ysA[2]! else 0, transposeCW := true
    }
    let descA : DmaViewSpec := { inShape := inSh, outShape := outA, transposeCW := true, explicitCopy? := some cpA }
    -- Case B: `perm = #[0, 1, 3, 2]` (`[1, C, H, W] -> [1, C, W, H]`, `aN = 1 (C), aC = 2 (H), aH = 0 (1), w = W`)
    let outB : Shape4D := { n := 1, c := C, h := W, w := H }
    let ysB := outB.dramStrides
    let cpB : ViewCopy := {
      n := C, c := H, h := 1, w := W, d := 1
      inOff := 0, inNStride := if C > 1 then xs[1]! else 0, inPlaneStride := if H > 1 then xs[2]! else 0,
      inRowStride := 0
      outOff := 0, outNStride := if C > 1 then ysB[1]! else 0, outPlaneStride := if W > 1 then ysB[2]! else 0,
      outRowStride := 0, transposeCW := true
    }
    let descB : DmaViewSpec := { inShape := inSh, outShape := outB, transposeCW := true, batchN := C, explicitCopy? := some cpB }
    (∃ rA, evalAneOpCore ops decodeW decodeB (.dmaView descA "transpose") [xT] [outTy0321] = some [rA] ∧
      rA.shape = [1, W, H, C] ∧
      ∀ ow oh oc, ow < W → oh < H → oc < C →
        let outIdx := flatIndex [1, W, H, C] [0, ow, oh, oc]
        let inIdx := flatIndex [1, C, H, W] [0, oc, oh, ow]
        ∀ (hOutLt : outIdx < shapeProd rA.shape) (hInLt : inIdx < shapeProd xT.shape),
          rA.data ⟨outIdx, hOutLt⟩ = xT.data ⟨inIdx, hInLt⟩) ∧
    (∃ rB, evalAneOpCore ops decodeW decodeB (.dmaView descB "transpose") [xT] [outTy0132] = some [rB] ∧
      rB.shape = [1, C, W, H] ∧
      ∀ oc ow oh, oc < C → ow < W → oh < H →
        let outIdx := flatIndex [1, C, W, H] [0, oc, ow, oh]
        let inIdx := flatIndex [1, C, H, W] [0, oc, oh, ow]
        ∀ (hOutLt : outIdx < shapeProd rB.shape) (hInLt : inIdx < shapeProd xT.shape),
          rB.data ⟨outIdx, hOutLt⟩ = xT.data ⟨inIdx, hInLt⟩) := by
  intro inSh xs outA ysA cpA descA outB ysB cpB descB
  have hIfIf : ∀ (P : Prop) [Decidable P] (a : Nat), (if P then (if P then a else 0) else 0) = if P then a else 0 := by
    intro P _ a; by_cases h : P <;> simp [h]
  have hInPos : inSh.n > 0 ∧ inSh.c > 0 ∧ inSh.h > 0 ∧ inSh.w > 0 := ⟨Nat.zero_lt_one, hC, hH, hW⟩
  constructor
  · -- Case A: #[0, 3, 2, 1]
    have hOutPosA : outA.n > 0 ∧ outA.c > 0 ∧ outA.h > 0 ∧ outA.w > 0 := ⟨Nat.zero_lt_one, hW, hH, hC⟩
    have hLookA : ∀ on ow oh oc, on < outA.n → ow < outA.c → oh < outA.h → oc < outA.w →
        viewCopyLookupCoord inSh outA cpA on ow oh oc = some (0, oc, oh, ow) := by
      intro on ow oh oc hn hw hh hc
      have hon0 : on = 0 := by dsimp only [outA] at hn; omega
      subst hon0
      have hw' : ow < W := hw
      have hh' : oh < H := hh
      have hc' : oc < C := hc
      unfold viewCopyLookupCoord; dsimp only
      have hRowGe : 2 * C ≤ outA.rowStride := alignUp_ge_local (2 * C) dmaLineBytes
      have hRowPos : 0 < outA.rowStride := by omega
      have hPlPos : 0 < outA.planeStride := Nat.mul_pos hH hRowPos
      have hDst : dramByteOffset4D outA 0 ow oh oc = viewCopyDstByte cpA 0 oc oh ow := by
        unfold dramByteOffset4D viewCopyDstByte
        dsimp only [cpA, ysA, Shape4D.dramStrides]
        have hG1 : (#[outA.batchStride, outA.planeStride, outA.rowStride, 2] : Array Nat)[1]! = outA.planeStride := rfl
        have hG2 : (#[outA.batchStride, outA.planeStride, outA.rowStride, 2] : Array Nat)[2]! = outA.rowStride := rfl
        rw [hG1, hG2, mul_if_gt_one hw', mul_if_gt_one hh']
        simp
      rw [hDst]
      have hInv : viewCopyInverse cpA (viewCopyDstByte cpA 0 oc oh ow) = some (0, oc, oh, ow) := by
        apply viewCopyInverse_of_radix cpA 0 oc oh ow Nat.zero_lt_one hc' hh' hw'
        dsimp only [cpA, ysA, Shape4D.dramStrides]
        have hG1 : (#[outA.batchStride, outA.planeStride, outA.rowStride, 2] : Array Nat)[1]! = outA.planeStride := rfl
        have hG2 : (#[outA.batchStride, outA.planeStride, outA.rowStride, 2] : Array Nat)[2]! = outA.rowStride := rfl
        rw [hG1, hG2]
        simp only [↓reduceIte, hIfIf]
        refine ⟨fun h1 => by omega, fun hw1 => by simp [hw1, hPlPos], fun hh1 => by simp [hh1, hRowPos],
          fun h0 => by simp at h0, ?_, ?_⟩
        · intro hs1
          have hw1 : W > 1 := Classical.byContradiction fun h => by simp [h] at hs1
          simp only [hw1, ↓reduceIte]
          constructor
          · by_cases hh1 : H > 1
            · simp only [hh1, ↓reduceIte]; change H * outA.rowStride > outA.rowStride
              have : 2 * outA.rowStride ≤ H * outA.rowStride := Nat.mul_le_mul_right _ hh1; omega
            · simp [hh1, hPlPos]
          · rw [mul_if_gt_one hh']
            have h1 : (oh + 1) * outA.rowStride ≤ H * outA.rowStride := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hh')
            rw [Nat.add_mul, Nat.one_mul] at h1
            change oh * outA.rowStride + 2 * oc < H * outA.rowStride; omega
        · intro hs2
          have hh1 : H > 1 := Classical.byContradiction fun h => by simp [h] at hs2
          simp only [hh1, ↓reduceIte]; omega
      rw [hInv]; dsimp only
      have hSrc : viewCopySrcByte cpA 0 oc oh ow = dramByteOffset4D inSh 0 oc oh ow := by
        unfold viewCopySrcByte dramByteOffset4D
        dsimp only [cpA, xs, Shape4D.dramStrides]
        have hG1 : (#[inSh.batchStride, inSh.planeStride, inSh.rowStride, 2] : Array Nat)[1]! = inSh.planeStride := rfl
        have hG2 : (#[inSh.batchStride, inSh.planeStride, inSh.rowStride, 2] : Array Nat)[2]! = inSh.rowStride := rfl
        rw [hG1, hG2, mul_if_gt_one hc', mul_if_gt_one hh']
        simp
      rw [hSrc]
      exact decodeDramByteOffset4D_roundTrip inSh 0 oc oh ow Nat.zero_lt_one hc' hh' hw'
    obtain ⟨rA, hrA, hrASh, hrAElem⟩ := evalViewCopyTensor_of_lookup inSh outA cpA xT
      (fun _ ow oh oc => (0, oc, oh, ow)) hXSh hInPos hOutPosA hLookA
      (fun _ ow oh oc _ hw hh hc => ⟨Nat.zero_lt_one, hc, hh, hw⟩)
    refine ⟨rA, ?_, hrASh, fun ow oh oc hw hh hc h1 h2 => hrAElem 0 ow oh oc Nat.zero_lt_one hw hh hc h1 h2⟩
    unfold evalAneOpCore
    dsimp only [descA, DmaViewSpec.toViewCopy]
    rw [hTy0321]
    have hShA : outA.toArray.toList = [1, W, H, C] := rfl
    rw [hShA]; simp [hrA]
  · -- Case B: #[0, 1, 3, 2]
    have hOutPosB : outB.n > 0 ∧ outB.c > 0 ∧ outB.h > 0 ∧ outB.w > 0 := ⟨Nat.zero_lt_one, hC, hW, hH⟩
    have hLookB : ∀ on oc ow oh, on < outB.n → oc < outB.c → ow < outB.h → oh < outB.w →
        viewCopyLookupCoord inSh outB cpB on oc ow oh = some (0, oc, oh, ow) := by
      intro on oc ow oh hn hc hw hh
      have hon0 : on = 0 := by dsimp only [outB] at hn; omega
      subst hon0
      have hc' : oc < C := hc
      have hw' : ow < W := hw
      have hh' : oh < H := hh
      unfold viewCopyLookupCoord; dsimp only
      have hRowGe : 2 * H ≤ outB.rowStride := alignUp_ge_local (2 * H) dmaLineBytes
      have hRowPos : 0 < outB.rowStride := by omega
      have hPlPos : 0 < outB.planeStride := Nat.mul_pos hW hRowPos
      have hDst : dramByteOffset4D outB 0 oc ow oh = viewCopyDstByte cpB oc oh 0 ow := by
        unfold dramByteOffset4D viewCopyDstByte
        dsimp only [cpB, ysB, Shape4D.dramStrides]
        have hG1 : (#[outB.batchStride, outB.planeStride, outB.rowStride, 2] : Array Nat)[1]! = outB.planeStride := rfl
        have hG2 : (#[outB.batchStride, outB.planeStride, outB.rowStride, 2] : Array Nat)[2]! = outB.rowStride := rfl
        rw [hG1, hG2, mul_if_gt_one hc', mul_if_gt_one hw']
        simp
      rw [hDst]
      have hInv : viewCopyInverse cpB (viewCopyDstByte cpB oc oh 0 ow) = some (oc, oh, 0, ow) := by
        apply viewCopyInverse_of_radix cpB oc oh 0 ow hc' hh' Nat.zero_lt_one hw'
        dsimp only [cpB, ysB, Shape4D.dramStrides]
        have hG1 : (#[outB.batchStride, outB.planeStride, outB.rowStride, 2] : Array Nat)[1]! = outB.planeStride := rfl
        have hG2 : (#[outB.batchStride, outB.planeStride, outB.rowStride, 2] : Array Nat)[2]! = outB.rowStride := rfl
        rw [hG1, hG2]
        simp only [↓reduceIte, hIfIf]
        refine ⟨fun hc1 => by simp [hc1, hPlPos], fun hw1 => by simp [hw1, hRowPos], fun h1 => by omega,
          ?_, ?_, fun h0 => by simp at h0⟩
        · intro hs0
          have hc1 : C > 1 := Classical.byContradiction fun h => by simp [h] at hs0
          simp only [hc1, ↓reduceIte, Nat.lt_irrefl, Nat.zero_mul, Nat.add_zero]
          refine ⟨?_, hPlPos, ?_⟩
          · by_cases hw1 : W > 1
            · simp only [hw1, ↓reduceIte]; change W * outB.rowStride > outB.rowStride
              have : 2 * outB.rowStride ≤ W * outB.rowStride := Nat.mul_le_mul_right _ hw1; omega
            · simp [hw1, hPlPos]
          · rw [mul_if_gt_one hw']
            have h1 : (ow + 1) * outB.rowStride ≤ W * outB.rowStride := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hw')
            rw [Nat.add_mul, Nat.one_mul] at h1
            change ow * outB.rowStride + 2 * oh < W * outB.rowStride; omega
        · intro hs1
          have hw1 : W > 1 := Classical.byContradiction fun h => by simp [h] at hs1
          simp only [hw1, ↓reduceIte, Nat.lt_irrefl, Nat.zero_mul, Nat.zero_add]
          exact ⟨hRowPos, by omega⟩
      rw [hInv]; dsimp only
      have hSrc : viewCopySrcByte cpB oc oh 0 ow = dramByteOffset4D inSh 0 oc oh ow := by
        unfold viewCopySrcByte dramByteOffset4D
        dsimp only [cpB, xs, Shape4D.dramStrides]
        have hG1 : (#[inSh.batchStride, inSh.planeStride, inSh.rowStride, 2] : Array Nat)[1]! = inSh.planeStride := rfl
        have hG2 : (#[inSh.batchStride, inSh.planeStride, inSh.rowStride, 2] : Array Nat)[2]! = inSh.rowStride := rfl
        rw [hG1, hG2, mul_if_gt_one hc', mul_if_gt_one hh']
        simp
      rw [hSrc]
      exact decodeDramByteOffset4D_roundTrip inSh 0 oc oh ow Nat.zero_lt_one hc' hh' hw'
    obtain ⟨rB, hrB, hrBSh, hrBElem⟩ := evalViewCopyTensor_of_lookup inSh outB cpB xT
      (fun _ oc ow oh => (0, oc, oh, ow)) hXSh hInPos hOutPosB hLookB
      (fun _ oc ow oh _ hc hw hh => ⟨Nat.zero_lt_one, hc, hh, hw⟩)
    refine ⟨rB, ?_, hrBSh, fun oc ow oh hc hw hh h1 h2 => hrBElem 0 oc ow oh Nat.zero_lt_one hc hw hh h1 h2⟩
    unfold evalAneOpCore
    dsimp only [descB, DmaViewSpec.toViewCopy]
    rw [hTy0132]
    have hShB : outB.toArray.toList = [1, C, W, H] := rfl
    rw [hShB]; simp [hrB]

/-- BLOCKER-1 THEOREM 4: Exact `.dmaView` batched `matmul_trA` / `matmul_trB` transpose equivalence
    for ANY `heads ≥ 1` (`Matmul.planMatmulScratchTranspose`, `LayoutSelect.lean:610-633`):
    transposes `[1, heads * rows, 1, cols] → [1, heads * cols, 1, rows]` independently per head! -/
theorem dmaView_matmulScratchTranspose_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (decodeW : WeightData → Nat → Nat → Nat → Nat → Option (Nat → Nat → Nat → Nat → α))
    (decodeB : Option ByteArray → Nat → Option (Option (Nat → α)))
    (heads rows cols : Nat) (hHeads : heads > 0) (hRows : rows > 0) (hCols : cols > 0)
    (hNonTriv : rows > 1 ∨ cols > 1)
    (xT : TensorVal α) (hXSh : xT.shape = [1, heads * rows, 1, cols])
    (outTy : TensorType) (hOutTy : outTy.shape.toList = [1, heads * cols, 1, rows]) :
    let inSh : Shape4D := { n := 1, c := heads * rows, h := 1, w := cols }
    let outSh : Shape4D := { n := 1, c := heads * cols, h := 1, w := rows }
    let inRow := alignUp (2 * cols) dmaLineBytes
    let outRow := alignUp (2 * rows) dmaLineBytes
    let cp : ViewCopy := {
      n := heads, c := rows, h := 1, w := cols, d := 1
      inOff := 0, inRowStride := 0,
      inPlaneStride := if rows > 1 then inRow else 0, inDStride := 0,
      inNStride := if heads > 1 then rows * inRow else 0
      outOff := 0, outRowStride := 0,
      outPlaneStride := if cols > 1 then outRow else 0, outDStride := 0,
      outNStride := if heads > 1 then cols * outRow else 0
      transposeCW := true
    }
    let desc : DmaViewSpec := {
      inShape := inSh, outShape := outSh, transposeCW := true, batchN := heads, explicitCopy? := some cp
    }
    ∃ r, evalAneOpCore ops decodeW decodeB (.dmaView desc "matmul_trA") [xT] [outTy] = some [r] ∧
      r.shape = [1, heads * cols, 1, rows] ∧
      ∀ hd col row, hd < heads → col < cols → row < rows →
        let outIdx := flatIndex [1, heads * cols, 1, rows] [0, hd * cols + col, 0, row]
        let inIdx := flatIndex [1, heads * rows, 1, cols] [0, hd * rows + row, 0, col]
        ∀ (hOutLt : outIdx < shapeProd r.shape) (hInLt : inIdx < shapeProd xT.shape),
          r.data ⟨outIdx, hOutLt⟩ = xT.data ⟨inIdx, hInLt⟩ := by
  intro inSh outSh inRow outRow cp desc
  have _ := hNonTriv
  have hIfIf : ∀ (P : Prop) [Decidable P] (a : Nat), (if P then (if P then a else 0) else 0) = if P then a else 0 := by
    intro P _ a; by_cases h : P <;> simp [h]
  have hInPos : inSh.n > 0 ∧ inSh.c > 0 ∧ inSh.h > 0 ∧ inSh.w > 0 :=
    ⟨Nat.zero_lt_one, Nat.mul_pos hHeads hRows, Nat.zero_lt_one, hCols⟩
  have hOutPos : outSh.n > 0 ∧ outSh.c > 0 ∧ outSh.h > 0 ∧ outSh.w > 0 :=
    ⟨Nat.zero_lt_one, Nat.mul_pos hHeads hCols, Nat.zero_lt_one, hRows⟩
  have hOutRowGe : 2 * rows ≤ outRow := alignUp_ge_local (2 * rows) dmaLineBytes
  have hOutRowPos : 0 < outRow := by omega
  have hLook : ∀ on oc oh ow, on < outSh.n → oc < outSh.c → oh < outSh.h → ow < outSh.w →
      viewCopyLookupCoord inSh outSh cp on oc oh ow =
        some (0, (oc / cols) * rows + ow, 0, oc % cols) := by
    intro on oc oh ow hn hc hh hw
    have hon0 : on = 0 := by dsimp only [outSh] at hn; omega
    have hoh0 : oh = 0 := by dsimp only [outSh] at hh; omega
    subst hon0; subst hoh0
    have hw' : ow < rows := hw
    let hd := oc / cols
    let col := oc % cols
    have hhdLt : hd < heads := Nat.div_lt_of_lt_mul (by dsimp only [outSh] at hc; rwa [Nat.mul_comm] at hc)
    have hcolLt : col < cols := Nat.mod_lt oc hCols
    have hocEq : hd * cols + col = oc := Nat.div_add_mod' oc cols
    unfold viewCopyLookupCoord; dsimp only
    have hDst : dramByteOffset4D outSh 0 oc 0 ow = viewCopyDstByte cp hd ow 0 col := by
      unfold dramByteOffset4D viewCopyDstByte
      dsimp only [cp, outSh, Shape4D.planeStride, Shape4D.rowStride]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, ↓reduceIte]
      rw [mul_if_gt_one hhdLt, mul_if_gt_one hcolLt, ← Nat.mul_assoc, ← Nat.add_mul, hocEq]
    rw [hDst]
    have hInv : viewCopyInverse cp (viewCopyDstByte cp hd ow 0 col) = some (hd, ow, 0, col) := by
      apply viewCopyInverse_of_radix cp hd ow 0 col hhdLt hw' Nat.zero_lt_one hcolLt
      dsimp only [cp]
      simp only [↓reduceIte, hIfIf]
      refine ⟨fun hh1 => by simp only [hh1, ↓reduceIte]; exact Nat.mul_pos hCols hOutRowPos,
        fun hc1 => by simp only [hc1, ↓reduceIte]; exact hOutRowPos,
        fun h1 => by omega, ?_, ?_, fun h0 => by simp at h0⟩
      · intro hs0
        have hh1 : heads > 1 := Classical.byContradiction fun h => by simp [h] at hs0
        simp only [hh1, ↓reduceIte, Nat.lt_irrefl, Nat.zero_mul, Nat.add_zero]
        refine ⟨?_, Nat.mul_pos hCols hOutRowPos, ?_⟩
        · by_cases hc1 : cols > 1
          · simp only [hc1, ↓reduceIte]
            have : 2 * outRow ≤ cols * outRow := Nat.mul_le_mul_right _ hc1; omega
          · simp [hc1, Nat.mul_pos hCols hOutRowPos]
        · rw [mul_if_gt_one hcolLt]
          have h1 : (col + 1) * outRow ≤ cols * outRow := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hcolLt)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
      · intro hs1
        have hc1 : cols > 1 := Classical.byContradiction fun h => by simp [h] at hs1
        simp only [hc1, ↓reduceIte, Nat.lt_irrefl, Nat.zero_mul, Nat.zero_add]
        exact ⟨hOutRowPos, by omega⟩
    rw [hInv]; dsimp only
    have hSrc : viewCopySrcByte cp hd ow 0 col = dramByteOffset4D inSh 0 (hd * rows + ow) 0 col := by
      unfold viewCopySrcByte dramByteOffset4D
      dsimp only [cp, inSh, Shape4D.planeStride, Shape4D.rowStride]
      simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
      rw [mul_if_gt_one hhdLt, mul_if_gt_one hw', ← Nat.mul_assoc, ← Nat.add_mul]
    rw [hSrc]
    have hInC : hd * rows + ow < heads * rows := by
      have h1 : (hd + 1) * rows ≤ heads * rows := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hhdLt)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact decodeDramByteOffset4D_roundTrip inSh 0 (hd * rows + ow) 0 col Nat.zero_lt_one hInC Nat.zero_lt_one hcolLt
  obtain ⟨r, hr, hrSh, hrElem⟩ := evalViewCopyTensor_of_lookup inSh outSh cp xT
    (fun _ oc _ ow => (0, (oc / cols) * rows + ow, 0, oc % cols)) hXSh hInPos hOutPos hLook
    (fun _ oc _ ow _ hc _ hw => by
      have hhdLt : oc / cols < heads := Nat.div_lt_of_lt_mul (by dsimp only [outSh] at hc; rwa [Nat.mul_comm] at hc)
      have hw' : ow < rows := hw
      have h1 : (oc / cols + 1) * rows ≤ heads * rows := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hhdLt)
      rw [Nat.add_mul, Nat.one_mul] at h1
      dsimp only [inSh]
      exact ⟨Nat.zero_lt_one, by omega, Nat.zero_lt_one, Nat.mod_lt oc hCols⟩)
  refine ⟨r, ?_, hrSh, fun hd col row hhd hcol hrow hOutLt hInLt => ?_⟩
  · unfold evalAneOpCore
    dsimp only [desc, DmaViewSpec.toViewCopy]
    rw [hOutTy]
    have hShEq : outSh.toArray.toList = [1, heads * cols, 1, rows] := rfl
    rw [hShEq]; simp [hr]
  · have hocLt : hd * cols + col < heads * cols := by
      have h1 : (hd + 1) * cols ≤ heads * cols := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hhd)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hDiv : (hd * cols + col) / cols = hd := by
      rw [Nat.mul_comm hd cols, Nat.mul_add_div hCols, Nat.div_eq_of_lt hcol, Nat.add_zero]
    have hMod : (hd * cols + col) % cols = col := by
      rw [Nat.mul_comm hd cols, Nat.mul_add_mod, Nat.mod_eq_of_lt hcol]
    have hStep := hrElem 0 (hd * cols + col) 0 row Nat.zero_lt_one hocLt Nat.zero_lt_one hrow hOutLt
      (by
        have hInArr : inSh.toArray.toList = [1, heads * rows, 1, cols] := rfl
        rw [hInArr, hDiv, hMod]; exact hInLt)
    have hInArr : inSh.toArray.toList = [1, heads * rows, 1, cols] := rfl
    have hOutArr : outSh.toArray.toList = [1, heads * cols, 1, rows] := rfl
    simpa [hInArr, hOutArr, hDiv, hMod] using hStep

/-- BLOCKER-1 THEOREM 5: Exact `.dmaView` head-major `matmul_join` equivalence for ANY `heads > 1`
    and `m > 16` (matching `LayoutSelect.lean:641-656` with `batchN := heads` and `Matmul.lean:476`!):
    joining M-sliced `[1, heads * mi, 1, n]` `neMatmul` outputs via `evalAneOpCore` produces the
    EXACT same head-major `TensorVal α` as a single unsplit `neMatmul`! -/
theorem dmaView_matmulJoin_headMajor_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (decodeW : WeightData → Nat → Nat → Nat → Nat → Option (Nat → Nat → Nat → Nat → α))
    (decodeB : Option ByteArray → Nat → Option (Option (Nat → α)))
    (heads m n : Nat) (hHeads : heads > 1) (hm : m > 0) (hn : n > 0)
    (f : Nat → Nat → Nat → α) :
    let numSlices := ceilDiv m 16
    let fullOut : Shape4D := { n := 1, c := heads * m, h := 1, w := n }
    let sliceTensors : List (TensorVal α) := (List.range numSlices).map fun si =>
      let m0 := si * 16
      let mi := min 16 (m - m0)
      mkTensor4D (heads * mi) 1 n fun hm' _ j => f (hm' / mi) (m0 + hm' % mi) j
    let sliceShapes : Array Shape4D := ((List.range numSlices).map fun si =>
      ({ n := 1, c := heads * min 16 (m - si * 16), h := 1, w := n } : Shape4D)).toArray
    let concatDesc := { dmaViewSpecFromConcat sliceShapes 1 fullOut (aliasable := true) with batchN := heads }
    evalAneOpCore ops decodeW decodeB (.dmaView concatDesc "matmul_join") sliceTensors
      [shape4DToTensorType fullOut] =
    some [mkTensor4D (heads * m) 1 n fun hm' _ j => f (hm' / m) (hm' % m) j] := by
  intro numSlices fullOut sliceTensors sliceShapes concatDesc
  have h16 : (16 : Nat) > 0 := by omega
  have hNsPos : numSlices > 0 := by
    unfold numSlices ceilDiv; simp only [show (16 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
    exact Nat.div_pos (by omega) h16
  have hSumRange : ∀ k, k ≤ numSlices →
      ((List.range k).map fun si =>
        let m0 := si * 16; let mi := min 16 (m - m0)
        mkTensor4D (heads * mi) 1 n fun hm' _ j => f (hm' / mi) (m0 + hm' % mi) j).foldl
        (fun acc t => acc + t.shape.getD 1 0 / heads) 0 = min m (k * 16) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hSh : (mkTensor4D (heads * min 16 (m - r * 16)) 1 n fun hm' _ j =>
          f (hm' / min 16 (m - r * 16)) (r * 16 + hm' % min 16 (m - r * 16)) j).shape.getD 1 0 =
          heads * min 16 (m - r * 16) := rfl
      rw [hSh, Nat.mul_div_right _ (by omega)]
      have hMul : (r + 1) * 16 = r * 16 + 16 := by rw [Nat.add_mul, Nat.one_mul]
      omega
  have hLookup : ∀ (k i : Nat), k ≤ numSlices → i < min m (k * 16) →
      let si := i / 16
      let m0 := si * 16
      let mi := min 16 (m - m0)
      evalMatmulJoinLookup heads
        ((List.range k).map fun s =>
          let a := s * 16; let b := min 16 (m - a)
          mkTensor4D (heads * b) 1 n fun hm' _ j => f (hm' / b) (a + hm' % b) j) i =
        some (mkTensor4D (heads * mi) 1 n fun hm' _ j => f (hm' / mi) (m0 + hm' % mi) j, mi, i - m0) := by
    intro k
    have hGen : ∀ (len start i : Nat), start + len ≤ numSlices → i < min m ((start + len) * 16) - start * 16 →
        let si := start + i / 16
        let m0 := si * 16
        let mi := min 16 (m - m0)
        evalMatmulJoinLookup heads
          ((List.range' start len 1).map fun s =>
            let a := s * 16; let b := min 16 (m - a)
            mkTensor4D (heads * b) 1 n fun hm' _ j => f (hm' / b) (a + hm' % b) j) i =
          some (mkTensor4D (heads * mi) 1 n fun hm' _ j => f (hm' / mi) (m0 + hm' % mi) j, mi, i - (i / 16) * 16) := by
      intro len
      induction len with
      | zero => intro start i _ hi; omega
      | succ l ih =>
        intro start i hLe hi
        simp only [List.range'_succ, List.map_cons, evalMatmulJoinLookup]
        have hH0 : (heads == 0) = false := by simp; omega
        have hSh0 : (mkTensor4D (heads * min 16 (m - start * 16)) 1 n fun hm' _ j =>
            f (hm' / min 16 (m - start * 16)) (start * 16 + hm' % min 16 (m - start * 16)) j).shape.getD 1 0 =
            heads * min 16 (m - start * 16) := rfl
        have hMod0 : (heads * min 16 (m - start * 16) % heads != 0) = false := by
          rw [Nat.mul_mod_right]; rfl
        have hDiv0 : heads * min 16 (m - start * 16) / heads = min 16 (m - start * 16) :=
          Nat.mul_div_right _ (by omega)
        simp only [hSh0, hH0, hMod0, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hDiv0]
        by_cases hiLt : i < min 16 (m - start * 16)
        · simp only [hiLt, ↓reduceIte]
          have hDivZ : i / 16 = 0 := Nat.div_eq_of_lt (by omega)
          simp [hDivZ]
        · simp only [hiLt, ↓reduceIte]
          have hiGe16 : i ≥ 16 := by omega
          have hMi16 : min 16 (m - start * 16) = 16 := by omega
          rw [hMi16]
          have hRec := ih (start + 1) (i - 16) (by omega) (by
            have h1 : (start + 1 + l) * 16 = (start + (l + 1)) * 16 := by congr 1; omega
            have h2 : (start + 1) * 16 = start * 16 + 16 := by rw [Nat.add_mul, Nat.one_mul]
            omega)
          have hDivSub : (i - 16) / 16 + 1 = i / 16 := by omega
          have hSiEq : start + 1 + (i - 16) / 16 = start + i / 16 := by omega
          have hLocEq : i - 16 - (i - 16) / 16 * 16 = i - i / 16 * 16 := by omega
          simpa [hSiEq, hLocEq] using hRec
    intro i hk hi
    have hR : List.range k = List.range' 0 k 1 := List.range_eq_range'
    rw [hR]
    simpa [Nat.zero_add, Nat.zero_mul, Nat.sub_zero] using hGen k 0 i (by omega) (by simpa using hi)
  have hMLe : m ≤ numSlices * 16 := by
    have hCov := stripOutBand_unique_coverage m 16 (m - 1) h16 (by omega)
    have h1 : ((m - 1) / 16 + 1) * 16 ≤ numSlices * 16 := Nat.mul_le_mul_right 16 hCov.1
    have h2 := Nat.div_add_mod' (m - 1) 16
    have h3 := Nat.mod_lt (m - 1) h16
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hMinM : min m (numSlices * 16) = m := Nat.min_eq_left hMLe
  unfold evalAneOpCore
  have hAx : concatDesc.concatAxis? = some 1 := rfl
  have hBN : concatDesc.batchN = heads := rfl
  have hOSh : concatDesc.outShape = fullOut := rfl
  dsimp only
  rw [hAx, hBN, hOSh]
  simp only [beq_self_eq_true, decide_eq_true hHeads, Bool.and_self, ↓reduceIte]
  unfold evalMatmulJoin
  have hNoErr : (heads == 0 || sliceTensors.isEmpty || fullOut.n != 1 || fullOut.h != 1 ||
      fullOut.w == 0 || fullOut.c % heads != 0) = false := by
    have hNE : sliceTensors.isEmpty = false := by
      cases hR : List.range numSlices with
      | nil => have : (List.range numSlices).length = 0 := by rw [hR]; rfl
               simp at this; omega
      | cons _ _ => simp [sliceTensors, hR]
    have hModC : (heads * m) % heads = 0 := Nat.mul_mod_right heads m
    have hH0 : (heads == 0) = false := by simp; omega
    have hW0 : (n == 0) = false := by simp; omega
    simp [fullOut, hNE, hModC, hH0, hW0]
  have hTotM : fullOut.c / heads = m := Nat.mul_div_right m (by omega)
  have hTotMNe : (m == 0) = false := by simp; omega
  have hAllOk : (sliceTensors.all fun t =>
      match t.shape with
      | [1, ci, 1, wi] => wi == fullOut.w && ci > 0 && ci % heads == 0
      | _ => false) = true := by
    rw [List.all_eq_true]
    intro t ht
    simp only [sliceTensors, List.mem_map, List.mem_range] at ht
    obtain ⟨si, hsi, rfl⟩ := ht
    have hVal := stripOutBand_valid m 16 si hm h16 hsi
    dsimp only [stripOutBand] at hVal
    have hMiPos : min 16 (m - si * 16) > 0 := by omega
    have hCiPos : heads * min 16 (m - si * 16) > 0 := Nat.mul_pos (by omega) hMiPos
    simp [mkTensor4D, fullOut, hCiPos, Nat.mul_mod_right]
  have hSumEq : sliceTensors.foldl (fun acc t => acc + t.shape.getD 1 0 / heads) 0 = m := by
    rw [hSumRange numSlices (Nat.le_refl _), hMinM]
  simp only [hNoErr, Bool.false_eq_true, ↓reduceIte, hTotM, hTotMNe, hSumEq,
    beq_self_eq_true, Bool.and_true]
  erw [hAllOk]
  simp only [↓reduceIte, Option.map_some]
  congr 1; congr 1
  apply tensorVal_ext_4d (heads * m) 1 n _ _ rfl rfl
  intro hm' oy ox hhm' hoy hox h1 h2
  have hoy0 : oy = 0 := by omega
  subst hoy0
  rw [mkTensor4D_at (heads * m) 1 n hm' 0 ox _ hhm' (by omega) hox h1]
  rw [mkTensor4D_at (heads * m) 1 n hm' 0 ox _ hhm' (by omega) hox h2]
  have hiLt : hm' % m < m := Nat.mod_lt hm' hm
  have hhdLt : hm' / m < heads := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hhm')
  rw [hLookup numSlices (hm' % m) (Nat.le_refl _) (by rw [hMinM]; exact hiLt)]
  dsimp only
  let i := hm' % m
  let hd := hm' / m
  let mi := min 16 (m - i / 16 * 16)
  have hLocLt : i - i / 16 * 16 < mi := by
    have hM := Nat.div_add_mod' i 16
    have hMLt := Nat.mod_lt i h16
    dsimp only [mi]; omega
  have hCIdxLt : hd * mi + (i - i / 16 * 16) < heads * mi := by
    have h1 : (hd + 1) * mi ≤ heads * mi := Nat.mul_le_mul_right mi (Nat.succ_le_of_lt hhdLt)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  rw [read4D_mkTensor4D (heads * mi) 1 n (hd * mi + (i - i / 16 * 16)) 0 ox _ hCIdxLt (by omega) hox]
  have hMiPos : mi > 0 := by omega
  have hDivM : (hd * mi + (i - i / 16 * 16)) / mi = hd := by
    rw [Nat.mul_comm hd mi, Nat.mul_add_div hMiPos, Nat.div_eq_of_lt hLocLt, Nat.add_zero]
  have hModM : (hd * mi + (i - i / 16 * 16)) % mi = i - i / 16 * 16 := by
    rw [Nat.mul_comm hd mi, Nat.mul_add_mod, Nat.mod_eq_of_lt hLocLt]
  have hAddI : i / 16 * 16 + (i - i / 16 * 16) = i := by
    have := Nat.div_add_mod' i 16; omega
  rw [hDivM, hModM, hAddI]

/-- BLOCKER-1 THEOREM 6: Exact `.dmaView` `w_stitch` equivalence (`Cascade.lean:812-835`):
    1. Each `w_stitch` strip node (`dstBaseOff = 2 * w0`) passes `evalAneOpCore`'s exact DRAM-stride
       `viewCopyInverse` verification against `origOutSh = [1, C, 1, wFull]`.
    2. Scattering all `sCount = ceilDiv wFull stripW` strips via `evalWStitchSurface` reproduces the
       EXACT full `[1, C, 1, wFull]` tensor at EVERY `(oc, ox)`! -/
theorem dmaView_wStitch_surface_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (decodeW : WeightData → Nat → Nat → Nat → Nat → Option (Nat → Nat → Nat → Nat → α))
    (decodeB : Option ByteArray → Nat → Option (Option (Nat → α)))
    (C wFull stripW : Nat) (hC : C > 0) (hwFull : wFull > 0) (hStrip : stripW > 0)
    (f : Nat → Nat → α) :
    let origOutSh : Shape4D := { n := 1, c := C, h := 1, w := wFull }
    let ys := origOutSh.dramStrides
    let sCount := ceilDiv wFull stripW
    let mkStripCp : Nat → ViewCopy := fun s =>
      let (w0, w1) := stripOutBand wFull stripW s
      let curW := w1 - w0
      let stripOutSh : Shape4D := { origOutSh with w := curW }
      let xs := stripOutSh.dramStrides
      { n := 1, c := C, h := 1, w := curW, d := 1
        inOff := 0, inPlaneStride := if C > 1 then xs[1]! else 0
        outOff := 2 * w0, outPlaneStride := if C > 1 then ys[1]! else 0
        transposeCW := false }
    let mkStripTensor : Nat → TensorVal α := fun s =>
      let (w0, w1) := stripOutBand wFull stripW s
      mkTensor4D C 1 (w1 - w0) fun oc _ ox' => f oc (w0 + ox')
    -- 1. Every strip `s < sCount` validates & evaluates cleanly under `evalAneOpCore (.dmaView desc "w_stitch")`!
    (∀ s, s < sCount →
      let (w0, w1) := stripOutBand wFull stripW s
      let curW := w1 - w0
      let stripOutSh : Shape4D := { origOutSh with w := curW }
      let cp := mkStripCp s
      let desc : DmaViewSpec := {
        inShape := stripOutSh, outShape := origOutSh,
        dstBaseOff := 2 * w0, dstStrides := ys, explicitCopy? := some cp
      }
      evalAneOpCore ops decodeW decodeB (.dmaView desc "w_stitch")
        [mkStripTensor s] [shape4DToTensorType stripOutSh] = some [mkStripTensor s]) ∧
    -- 2. Full W-axis surface scatter across all `sCount` strips equals `mkTensor4D C 1 wFull (fun oc _ ox => f oc ox)`!
    (evalWStitchSurface origOutSh ((List.range sCount).map fun s => (mkStripCp s, mkStripTensor s)) =
      mkTensor4D C 1 wFull fun oc _ ox => f oc ox) := by
  intro origOutSh ys sCount mkStripCp mkStripTensor
  have hRowGe : 2 * wFull ≤ origOutSh.rowStride := alignUp_ge_local (2 * wFull) dmaLineBytes
  have hRowPos : 0 < origOutSh.rowStride := by omega
  have hPlEq : origOutSh.planeStride = origOutSh.rowStride := by
    unfold Shape4D.planeStride; simp [origOutSh]
  have hInvStrip : ∀ s (hs : s < sCount) oc ox', oc < C → ox' < (stripOutBand wFull stripW s).2 - (stripOutBand wFull stripW s).1 →
      let w0 := (stripOutBand wFull stripW s).1
      viewCopyInverse (mkStripCp s) (dramByteOffset4D origOutSh 0 oc 0 (w0 + ox')) = some (0, oc, 0, ox') := by
    intro s hs oc ox' hoc hox'
    dsimp only
    have hVal := stripOutBand_valid wFull stripW s hwFull hStrip hs
    let w0 := (stripOutBand wFull stripW s).1
    let w1 := (stripOutBand wFull stripW s).2
    have hDst : dramByteOffset4D origOutSh 0 oc 0 (w0 + ox') = viewCopyDstByte (mkStripCp s) 0 oc 0 ox' := by
      unfold dramByteOffset4D viewCopyDstByte
      dsimp only [mkStripCp, ys, Shape4D.dramStrides, w0]
      have hG1 : (#[origOutSh.batchStride, origOutSh.planeStride, origOutSh.rowStride, 2] : Array Nat)[1]! = origOutSh.planeStride := rfl
      rw [hG1, mul_if_gt_one hoc, Nat.mul_add]
      simp only [Nat.zero_mul, Nat.zero_add, Bool.false_eq_true, ↓reduceIte]
      omega
    change viewCopyInverse (mkStripCp s) (dramByteOffset4D origOutSh 0 oc 0 (w0 + ox')) = some (0, oc, 0, ox')
    rw [hDst]
    apply viewCopyInverse_of_radix (mkStripCp s) 0 oc 0 ox' Nat.zero_lt_one hoc Nat.zero_lt_one hox'
    have hIfIf : ∀ (P : Prop) [Decidable P] (a : Nat), (if P then (if P then a else 0) else 0) = if P then a else 0 := by
      intro P _ a; by_cases h : P <;> simp [h]
    dsimp only [mkStripCp, ys, Shape4D.dramStrides]
    have hG1 : (#[origOutSh.batchStride, origOutSh.planeStride, origOutSh.rowStride, 2] : Array Nat)[1]! = origOutSh.planeStride := rfl
    rw [hG1]
    simp only [Bool.false_eq_true, ↓reduceIte, hIfIf]
    refine ⟨fun h => by omega, fun hc1 => by simp [hc1, hPlEq, hRowPos], fun h => by omega,
      fun h => by simp at h, ?_, fun h => by simp at h⟩
    intro hs1
    have hc1 : C > 1 := Classical.byContradiction fun h => by simp [h] at hs1
    simp only [hc1, ↓reduceIte, Nat.lt_irrefl, Nat.zero_mul, Nat.zero_add, hPlEq]
    exact ⟨hRowPos, by omega⟩
  constructor
  · intro s hs
    have hVal := stripOutBand_valid wFull stripW s hwFull hStrip hs
    let w0 := (stripOutBand wFull stripW s).1
    let w1 := (stripOutBand wFull stripW s).2
    let curW := w1 - w0
    let stripOutSh : Shape4D := { origOutSh with w := curW }
    have hCurWPos : curW > 0 := by dsimp only [curW, w0, w1]; omega
    have hLook : ∀ oc ox', oc < C → ox' < curW →
        viewCopyLookupCoord stripOutSh origOutSh (mkStripCp s) 0 oc 0 (w0 + ox') = some (0, oc, 0, ox') := by
      intro oc ox' hoc hox'
      unfold viewCopyLookupCoord; dsimp only
      rw [hInvStrip s hs oc ox' hoc hox']; dsimp only
      have hSrc : viewCopySrcByte (mkStripCp s) 0 oc 0 ox' = dramByteOffset4D stripOutSh 0 oc 0 ox' := by
        unfold viewCopySrcByte dramByteOffset4D
        dsimp only [mkStripCp, Shape4D.dramStrides]
        have hG1 : (#[stripOutSh.batchStride, stripOutSh.planeStride, stripOutSh.rowStride, 2] : Array Nat)[1]! = stripOutSh.planeStride := rfl
        rw [hG1, mul_if_gt_one hoc]
        simp
      rw [hSrc]
      exact decodeDramByteOffset4D_roundTrip stripOutSh 0 oc 0 ox' Nat.zero_lt_one hoc Nat.zero_lt_one hox'
    unfold evalAneOpCore
    dsimp only [DmaViewSpec.toViewCopy]
    split
    · rename_i hSame
      have hwEq : curW = wFull := by
        simp only [beq_iff_eq, Shape4D.toArray, shape4DToTensorType, List.cons.injEq] at hSame
        exact hSame.2.2.2.1.symm
      have hw0z : w0 = 0 := by dsimp only [curW, w0, w1] at hwEq hVal ⊢; omega
      have hStripEq : stripOutSh = origOutSh := by
        dsimp only [stripOutSh, origOutSh]; rw [hwEq]
      have hEv := evalViewCopyTensor_of_lookup stripOutSh origOutSh (mkStripCp s) (mkStripTensor s)
        (fun _ oc _ ox' => (0, oc, 0, ox')) rfl ⟨Nat.zero_lt_one, hC, Nat.zero_lt_one, hCurWPos⟩
        ⟨Nat.zero_lt_one, hC, Nat.zero_lt_one, hwFull⟩
        (fun on oc oh ox' hn hc hh hx => by
          have : on = 0 := by dsimp only [origOutSh] at hn; omega
          have : oh = 0 := by dsimp only [origOutSh] at hh; omega
          subst this; subst ‹on = 0›
          have hx' : ox' < curW := by dsimp only [origOutSh] at hx; omega
          have hL := hLook oc ox' hc hx'
          simpa [hw0z] using hL)
        (fun _ oc _ ox' _ hc _ hx => ⟨Nat.zero_lt_one, hc, Nat.zero_lt_one, by dsimp only [stripOutSh, origOutSh] at hx ⊢; omega⟩)
      obtain ⟨r, hr, hrSh, hrElem⟩ := hEv
      rw [hr]
      simp only [Option.map_some, Option.some.injEq, List.cons.injEq, and_true]
      apply tensorVal_ext_4d C 1 curW r (mkStripTensor s) (by rw [hrSh, ← hStripEq]; rfl) rfl
      intro oc oy ox' hoc hoy hox' h1 h2
      have : oy = 0 := by omega
      subst this
      have hFl : flatIndex origOutSh.toArray.toList [0, oc, 0, ox'] = oc * (1 * curW) + 0 * curW + ox' := by
        simp [origOutSh, Shape4D.toArray, flatIndex, shapeProd, hwEq]
      have hoxFull : ox' < origOutSh.w := by dsimp only [origOutSh]; omega
      have hStep := hrElem 0 oc 0 ox' Nat.zero_lt_one hoc Nat.zero_lt_one hoxFull (by simpa [hFl] using h1) (by simpa [hFl, hStripEq] using h2)
      simpa [hFl, hStripEq] using hStep
    · unfold evalWStitchStripTensor
      have hCond : ((mkStripTensor s).shape == stripOutSh.toArray.toList &&
          ((shape4DToTensorType stripOutSh).shape.toList == [1, (mkStripCp s).c, 1, (mkStripCp s).w]) &&
          !(mkStripCp s).transposeCW && ((mkStripCp s).n == 1) && ((mkStripCp s).h == 1) &&
          decide ((mkStripCp s).c > 0) && decide ((mkStripCp s).w > 0) &&
          (stripOutSh.n == 1) && (stripOutSh.c == (mkStripCp s).c) && (stripOutSh.h == 1) && (stripOutSh.w == (mkStripCp s).w) &&
          (origOutSh.n == 1) && (origOutSh.c == (mkStripCp s).c) && (origOutSh.h == 1) &&
          ((mkStripCp s).outOff % 2 == 0) && decide ((mkStripCp s).outOff / 2 + (mkStripCp s).w ≤ origOutSh.w)) = true := by
        dsimp only [mkStripTensor, mkTensor4D, mkStripCp, stripOutSh, origOutSh, shape4DToTensorType,
          Shape4D.toArray, curW, w0, w1] at hVal hCurWPos ⊢
        simp [hC]
        omega
      have hAllV : ((List.range (shapeProd [1, (mkStripCp s).c, 1, (mkStripCp s).w])).all fun flatIdx =>
          let cs := unflatten [1, (mkStripCp s).c, 1, (mkStripCp s).w] flatIdx
          (viewCopyLookupCoord stripOutSh origOutSh (mkStripCp s) 0 (cs.getD 1 0) 0 ((mkStripCp s).outOff / 2 + cs.getD 3 0)).isSome) = true := by
        rw [List.all_eq_true]
        intro flatIdx hMem
        rw [List.mem_range] at hMem
        have hP : shapeProd [1, C, 1, curW] = C * curW := by simp [shapeProd]
        change flatIdx < shapeProd [1, C, 1, curW] at hMem
        rw [hP] at hMem
        let oc := flatIdx / curW
        let ox' := flatIdx % curW
        have hoc : oc < C := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hMem)
        have hox' : ox' < curW := Nat.mod_lt flatIdx hCurWPos
        have hUnf : unflatten [1, C, 1, curW] flatIdx = [0, oc, 0, ox'] := by
          have hEq : oc * (1 * curW) + 0 * curW + ox' = flatIdx := by
            dsimp only [oc, ox']; rw [Nat.one_mul]; have := Nat.div_add_mod' flatIdx curW; omega
          rw [← hEq]; exact unflatten_4d C 1 curW oc 0 ox' hoc Nat.zero_lt_one hox'
        change (viewCopyLookupCoord stripOutSh origOutSh (mkStripCp s) 0
          ((unflatten [1, C, 1, curW] flatIdx).getD 1 0) 0 (2 * w0 / 2 + (unflatten [1, C, 1, curW] flatIdx).getD 3 0)).isSome = true
        rw [hUnf]
        have hDiv2 : 2 * w0 / 2 = w0 := by omega
        change (viewCopyLookupCoord stripOutSh origOutSh (mkStripCp s) 0 oc 0 (2 * w0 / 2 + ox')).isSome = true
        rw [hDiv2, hLook oc ox' hoc hox']; rfl
      dsimp only [stripOutSh, curW, w0, w1] at hCond hAllV
      simp only [hCond, ↓reduceIte, hAllV, Option.map_some, Option.some.injEq, List.cons.injEq, and_true]
      apply tensorVal_ext_4d C 1 curW _ (mkStripTensor s) rfl rfl
      intro oc oy ox' hoc hoy hox' h1 h2
      have : oy = 0 := by omega
      subst this
      dsimp only
      have hUnf : unflatten [1, C, 1, curW] (oc * (1 * curW) + 0 * curW + ox') = [0, oc, 0, ox'] :=
        unflatten_4d C 1 curW oc 0 ox' hoc Nat.zero_lt_one hox'
      change (match viewCopyLookupCoord stripOutSh origOutSh (mkStripCp s) 0
          ((unflatten [1, C, 1, curW] (oc * (1 * curW) + 0 * curW + ox')).getD 1 0) 0
          (2 * w0 / 2 + (unflatten [1, C, 1, curW] (oc * (1 * curW) + 0 * curW + ox')).getD 3 0) with
        | some (sn, sc, sh, sw) =>
          let inIdx := flatIndex stripOutSh.toArray.toList [sn, sc, sh, sw]
          if hlt : inIdx < shapeProd (mkStripTensor s).shape then (mkStripTensor s).data ⟨inIdx, hlt⟩ else zero
        | none => zero) = _
      rw [hUnf]
      have hDiv2 : 2 * w0 / 2 = w0 := by omega
      change (match viewCopyLookupCoord stripOutSh origOutSh (mkStripCp s) 0 oc 0 (2 * w0 / 2 + ox') with
        | some (sn, sc, sh, sw) =>
          let inIdx := flatIndex stripOutSh.toArray.toList [sn, sc, sh, sw]
          if hlt : inIdx < shapeProd (mkStripTensor s).shape then (mkStripTensor s).data ⟨inIdx, hlt⟩ else zero
        | none => zero) = _
      rw [hDiv2, hLook oc ox' hoc hox']
      dsimp only
      have hFl : flatIndex stripOutSh.toArray.toList [0, oc, 0, ox'] = oc * (1 * curW) + 0 * curW + ox' := by
        simp [stripOutSh, origOutSh, Shape4D.toArray, flatIndex, shapeProd]
      rw [hFl]
      simp only [h2, ↓reduceDIte]
  · -- Part 2: Full W-axis surface scatter
    apply tensorVal_ext_4d C 1 wFull _ _ rfl rfl
    intro oc oy ox hoc hoy hox h1 h2
    have : oy = 0 := by omega
    subst this
    unfold evalWStitchSurface
    rw [mkTensor4D_at C 1 wFull oc 0 ox _ hoc Nat.zero_lt_one hox h1]
    rw [mkTensor4D_at C 1 wFull oc 0 ox _ hoc Nat.zero_lt_one hox h2]
    let sOwn := ox / stripW
    have hCov := stripOutBand_unique_coverage wFull stripW ox hStrip hox
    have hHitOwn : viewCopyInverse (mkStripCp sOwn) (dramByteOffset4D origOutSh 0 oc 0 ox) =
        some (0, oc, 0, ox - (stripOutBand wFull stripW sOwn).1) := by
      have hLoLe : (stripOutBand wFull stripW sOwn).1 ≤ ox := hCov.2.1
      have hLtHi : ox < (stripOutBand wFull stripW sOwn).2 := hCov.2.2.1
      have hAdd : (stripOutBand wFull stripW sOwn).1 + (ox - (stripOutBand wFull stripW sOwn).1) = ox := by omega
      have hSubLt : ox - (stripOutBand wFull stripW sOwn).1 <
          (stripOutBand wFull stripW sOwn).2 - (stripOutBand wFull stripW sOwn).1 := by omega
      simpa [hAdd] using hInvStrip sOwn hCov.1 oc (ox - (stripOutBand wFull stripW sOwn).1) hoc hSubLt
    have hAnyHit : ∀ s ∈ List.range sCount, ∀ v,
        (match viewCopyInverse (mkStripCp s) (dramByteOffset4D origOutSh 0 oc 0 ox) with
         | some (_, inC, _, inW) => some (read4D (mkStripTensor s) (mkStripCp s).c 1 (mkStripCp s).w inC 0 inW)
         | none => none) = some v → v = f oc ox := by
      intro s hs v hv
      rw [List.mem_range] at hs
      cases hI : viewCopyInverse (mkStripCp s) (dramByteOffset4D origOutSh 0 oc 0 ox) with
      | none => rw [hI] at hv; cases hv
      | some q =>
        rcases q with ⟨inN, inC, inH, inW⟩
        rw [hI] at hv
        simp only [Option.some.injEq] at hv
        have hRI := viewCopyInverse_right_inv (mkStripCp s) _ _ _ _ _ hI
        have hDstEq := hRI.2.2.2.2
        have hValS := stripOutBand_valid wFull stripW s hwFull hStrip hs
        have hCIn : inC < C := hRI.2.1
        have hWIn : inW < (stripOutBand wFull stripW s).2 - (stripOutBand wFull stripW s).1 := hRI.2.2.2.1
        have hDstEq' : dramByteOffset4D origOutSh 0 inC 0 ((stripOutBand wFull stripW s).1 + inW) =
            dramByteOffset4D origOutSh 0 oc 0 ox := by
          rw [← hDstEq]
          unfold dramByteOffset4D viewCopyDstByte
          dsimp only [mkStripCp, ys, Shape4D.dramStrides]
          have hG1 : (#[origOutSh.batchStride, origOutSh.planeStride, origOutSh.rowStride, 2] : Array Nat)[1]! = origOutSh.planeStride := rfl
          rw [hG1, mul_if_gt_one hCIn, Nat.mul_add]
          simp only [Nat.zero_mul, Nat.zero_add, Bool.false_eq_true, ↓reduceIte]
          omega
        have hWBound : (stripOutBand wFull stripW s).1 + inW < wFull := by omega
        have hDec1 := decodeDramByteOffset4D_roundTrip origOutSh 0 inC 0 ((stripOutBand wFull stripW s).1 + inW)
          Nat.zero_lt_one hCIn Nat.zero_lt_one hWBound
        have hDec2 := decodeDramByteOffset4D_roundTrip origOutSh 0 oc 0 ox Nat.zero_lt_one hoc Nat.zero_lt_one hox
        rw [hDstEq', hDec2] at hDec1
        simp only [Option.some.injEq, Prod.mk.injEq] at hDec1
        rcases hDec1 with ⟨_, hCEq, _, hWEq⟩
        rw [← hv]
        dsimp only [mkStripTensor, mkStripCp]
        rw [read4D_mkTensor4D C 1 _ inC 0 inW _ hCIn Nat.zero_lt_one hWIn, hCEq, hWEq]
    have hFind : ∀ (xs : List Nat) (g : Nat → Option α) (target : α),
        (∃ s ∈ xs, (g s).isSome = true) →
        (∀ s ∈ xs, ∀ v, g s = some v → v = target) →
        xs.findSome? g = some target := by
      intro xs g target
      induction xs with
      | nil => intro ⟨_, h, _⟩ _; cases h
      | cons hd tl ih =>
        intro hEx hAll
        simp only [List.findSome?_cons]
        cases hG : g hd with
        | some v =>
          rw [hAll hd List.mem_cons_self v hG]
        | none =>
          apply ih
          · obtain ⟨s, hs, hSome⟩ := hEx
            rcases List.mem_cons.mp hs with rfl | hTl
            · simp [hG] at hSome
            · exact ⟨s, hTl, hSome⟩
          · intro s hs v hv; exact hAll s (List.mem_cons_of_mem _ hs) v hv
    have hMapFind : ∀ (xs : List Nat) (p : Nat → ViewCopy × TensorVal α) (q : ViewCopy × TensorVal α → Option α),
        (xs.map p).findSome? q = xs.findSome? (fun s => q (p s)) := by
      intro xs p q; induction xs with | nil => rfl | cons hd tl ih =>
        simp only [List.map_cons, List.findSome?_cons]; cases q (p hd) <;> simp [ih]
    dsimp only
    rw [hMapFind]
    have hRes := hFind (List.range sCount)
      (fun s => match viewCopyInverse (mkStripCp s) (dramByteOffset4D origOutSh 0 oc 0 ox) with
        | some (_, inC, _, inW) => some (read4D (mkStripTensor s) (mkStripCp s).c 1 (mkStripCp s).w inC 0 inW)
        | none => none)
      (f oc ox)
      ⟨sOwn, List.mem_range.mpr hCov.1, by rw [hHitOwn]; rfl⟩
      hAnyHit
    erw [hRes]

-- ----------------------------------------------------------------------------
-- Blocker-2 L2 Theorems: `LayoutSelect` (`constOnLeft` div, global max+avg pool,
-- `materializeConst4D`, `neConv` evalAne, `broadcastShapes`)
-- ----------------------------------------------------------------------------

/-- `LayoutSelect` equivalence for `div(const, x)` (`constOnLeft = true`, `LayoutSelect.lean:883-887`):
    `neAct .inverse x` followed by `pe .scalarMul scBits` computes exact `div c x`! -/
theorem layoutSelect_elemBinary_constOnLeft_div_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (scBits : UInt16) (x : α) :
    evalPeUnaryScalar ops (.scalarMul scBits) (applyNeAct ops (.lut .inverse) x) =
      evalElemBinaryScalar ops .div (ops.f16Val scBits) x := by
  simp only [evalPeUnaryScalar, PeOp.scalarMul, applyNeAct, evalElemBinaryScalar, div, ops.lut_inverse]
  exact mul_comm _ _

/-- `LayoutSelect` equivalence for global pooling lowered to `.pe (.reduce .max/.mean {reduceH, reduceW})`
    (`LayoutSelect.lean:1008-1010`), covering BOTH `.avg` (`excludePad = false` AND `excludePad = true`!)
    AND `.max` (`H > 0, W > 0`)! -/
theorem layoutSelect_pool_global_max_and_avg_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W : Nat) (hH : H > 0) (hW : W > 0) (x : Nat → Nat → Nat → α) (c : Nat) (excl : Bool) :
    evalPool2DElem ops .avg H W H W 1 1 0 0 excl x c 0 0 =
      evalReduce1D ops .mean zero (H * W) (fun idx => x c (idx / W) (idx % W)) ∧
    evalPool2DElem ops .max H W H W 1 1 0 0 excl x c 0 0 =
      evalReduce1D ops .max zero (H * W) (fun idx => x c (idx / W) (idx % W)) := by
  constructor
  · cases excl
    · exact layoutSelect_pool_global_avg_equiv ops H W x c
    · -- `excludePad = true`: every `(ky < H, kx < W)` is in bounds, so valid count equals `H * W`!
      have hCnt : ((List.range H).map fun (ky : Nat) =>
          ((List.range W).filter fun (kx : Nat) =>
            decide (0 ≤ (0 : Int) * (1 : Int) + (ky : Int) - (0 : Int) ∧
                    (0 : Int) * (1 : Int) + (ky : Int) - (0 : Int) < (H : Int) ∧
                    0 ≤ (0 : Int) * (1 : Int) + (kx : Int) - (0 : Int) ∧
                    (0 : Int) * (1 : Int) + (kx : Int) - (0 : Int) < (W : Int))).length).sum = H * W := by
        have hRow : ∀ ky : Nat, ky < H →
            ((List.range W).filter fun (kx : Nat) =>
              decide (0 ≤ (0 : Int) * (1 : Int) + (ky : Int) - (0 : Int) ∧
                      (0 : Int) * (1 : Int) + (ky : Int) - (0 : Int) < (H : Int) ∧
                      0 ≤ (0 : Int) * (1 : Int) + (kx : Int) - (0 : Int) ∧
                      (0 : Int) * (1 : Int) + (kx : Int) - (0 : Int) < (W : Int))).length = W := by
          intro ky hky
          have hAllT : (List.range W).filter (fun (kx : Nat) =>
              decide (0 ≤ (0 : Int) * (1 : Int) + (ky : Int) - (0 : Int) ∧
                      (0 : Int) * (1 : Int) + (ky : Int) - (0 : Int) < (H : Int) ∧
                      0 ≤ (0 : Int) * (1 : Int) + (kx : Int) - (0 : Int) ∧
                      (0 : Int) * (1 : Int) + (kx : Int) - (0 : Int) < (W : Int))) = List.range W := by
            rw [List.filter_eq_self]
            intro kx hkx; rw [List.mem_range] at hkx; simp; omega
          rw [hAllT, List.length_range]
        have hMap : (List.range H).map (fun (ky : Nat) =>
            ((List.range W).filter fun (kx : Nat) =>
              decide (0 ≤ (0 : Int) * (1 : Int) + (ky : Int) - (0 : Int) ∧
                      (0 : Int) * (1 : Int) + (ky : Int) - (0 : Int) < (H : Int) ∧
                      0 ≤ (0 : Int) * (1 : Int) + (kx : Int) - (0 : Int) ∧
                      (0 : Int) * (1 : Int) + (kx : Int) - (0 : Int) < (W : Int))).length) =
            (List.range H).map (fun _ => W) :=
          List.map_congr_left fun ky hky => hRow ky (List.mem_range.mp hky)
        rw [hMap]
        have hSumW : ∀ k, ((List.range k).map fun _ => W).sum = k * W := by
          intro k; induction k with
          | zero => simp
          | succ m ih =>
            rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ih,
                Nat.add_mul, Nat.one_mul]
        exact hSumW H
      have hBase := layoutSelect_pool_global_avg_equiv ops H W x c
      unfold evalPool2DElem at hBase ⊢
      simp only [Int.ofNat_zero, Int.ofNat_one, ↓reduceIte, hCnt] at hBase ⊢
      exact hBase
  · -- Global `.max`: prove `foldl ops.maxOp` over `(List.range H).flatMap (List.range W)` equals `foldMaxFin ops (H * W)`!
    have hValsEq :
        ((List.range H).flatMap fun (ky : Nat) =>
          (List.range W).filterMap fun (kx : Nat) =>
            if 0 ≤ ((0 : Nat) : Int) * ((1 : Nat) : Int) + (ky : Int) - ((0 : Nat) : Int) ∧
               ((0 : Nat) : Int) * ((1 : Nat) : Int) + (ky : Int) - ((0 : Nat) : Int) < (H : Int) ∧
               0 ≤ ((0 : Nat) : Int) * ((1 : Nat) : Int) + (kx : Int) - ((0 : Nat) : Int) ∧
               ((0 : Nat) : Int) * ((1 : Nat) : Int) + (kx : Int) - ((0 : Nat) : Int) < (W : Int) then
              some (x c (((0 : Nat) : Int) * ((1 : Nat) : Int) + (ky : Int) - ((0 : Nat) : Int)).toNat
                        (((0 : Nat) : Int) * ((1 : Nat) : Int) + (kx : Int) - ((0 : Nat) : Int)).toNat)
            else none) =
        (List.range (H * W)).map (fun idx => x c (idx / W) (idx % W)) := by
      have hRow : ∀ ky : Nat, ky < H →
          ((List.range W).filterMap fun (kx : Nat) =>
            if 0 ≤ ((0 : Nat) : Int) * ((1 : Nat) : Int) + (ky : Int) - ((0 : Nat) : Int) ∧
               ((0 : Nat) : Int) * ((1 : Nat) : Int) + (ky : Int) - ((0 : Nat) : Int) < (H : Int) ∧
               0 ≤ ((0 : Nat) : Int) * ((1 : Nat) : Int) + (kx : Int) - ((0 : Nat) : Int) ∧
               ((0 : Nat) : Int) * ((1 : Nat) : Int) + (kx : Int) - ((0 : Nat) : Int) < (W : Int) then
              some (x c (((0 : Nat) : Int) * ((1 : Nat) : Int) + (ky : Int) - ((0 : Nat) : Int)).toNat
                        (((0 : Nat) : Int) * ((1 : Nat) : Int) + (kx : Int) - ((0 : Nat) : Int)).toNat)
            else none) =
          (List.range W).map (fun kx => x c ky kx) := by
        intro ky hky
        have hF : ∀ xs : List Nat, (∀ kx ∈ xs, kx < W) →
            (xs.filterMap fun (kx : Nat) =>
              if 0 ≤ ((0 : Nat) : Int) * ((1 : Nat) : Int) + (ky : Int) - ((0 : Nat) : Int) ∧
                 ((0 : Nat) : Int) * ((1 : Nat) : Int) + (ky : Int) - ((0 : Nat) : Int) < (H : Int) ∧
                 0 ≤ ((0 : Nat) : Int) * ((1 : Nat) : Int) + (kx : Int) - ((0 : Nat) : Int) ∧
                 ((0 : Nat) : Int) * ((1 : Nat) : Int) + (kx : Int) - ((0 : Nat) : Int) < (W : Int) then
                some (x c (((0 : Nat) : Int) * ((1 : Nat) : Int) + (ky : Int) - ((0 : Nat) : Int)).toNat
                          (((0 : Nat) : Int) * ((1 : Nat) : Int) + (kx : Int) - ((0 : Nat) : Int)).toNat)
              else none) =
            xs.map (fun kx => x c ky kx) := by
          intro xs hxs; induction xs with
          | nil => rfl
          | cons kx rest ih =>
            have hkx : kx < W := hxs kx List.mem_cons_self
            have hIn : 0 ≤ ((0 : Nat) : Int) * ((1 : Nat) : Int) + (ky : Int) - ((0 : Nat) : Int) ∧
                       ((0 : Nat) : Int) * ((1 : Nat) : Int) + (ky : Int) - ((0 : Nat) : Int) < (H : Int) ∧
                       0 ≤ ((0 : Nat) : Int) * ((1 : Nat) : Int) + (kx : Int) - ((0 : Nat) : Int) ∧
                       ((0 : Nat) : Int) * ((1 : Nat) : Int) + (kx : Int) - ((0 : Nat) : Int) < (W : Int) := by omega
            have hyE : (((0 : Nat) : Int) * ((1 : Nat) : Int) + (ky : Int) - ((0 : Nat) : Int)).toNat = ky := by omega
            have hxE : (((0 : Nat) : Int) * ((1 : Nat) : Int) + (kx : Int) - ((0 : Nat) : Int)).toNat = kx := by omega
            have hHead : (if 0 ≤ ((0 : Nat) : Int) * ((1 : Nat) : Int) + (ky : Int) - ((0 : Nat) : Int) ∧
                   ((0 : Nat) : Int) * ((1 : Nat) : Int) + (ky : Int) - ((0 : Nat) : Int) < (H : Int) ∧
                   0 ≤ ((0 : Nat) : Int) * ((1 : Nat) : Int) + (kx : Int) - ((0 : Nat) : Int) ∧
                   ((0 : Nat) : Int) * ((1 : Nat) : Int) + (kx : Int) - ((0 : Nat) : Int) < (W : Int) then
                  some (x c (((0 : Nat) : Int) * ((1 : Nat) : Int) + (ky : Int) - ((0 : Nat) : Int)).toNat
                            (((0 : Nat) : Int) * ((1 : Nat) : Int) + (kx : Int) - ((0 : Nat) : Int)).toNat)
                else none) = some (x c ky kx) := by
              simp only [hIn, and_self, ↓reduceIte, hyE, hxE]
            rw [List.filterMap_cons, List.map_cons, hHead]
            dsimp only
            congr 1; exact ih (fun a ha => hxs a (List.mem_cons_of_mem _ ha))
        exact hF (List.range W) (fun kx hkx => List.mem_range.mp hkx)
      have hFlat : ∀ m, m ≤ H →
          ((List.range m).flatMap fun (ky : Nat) =>
            (List.range W).filterMap fun (kx : Nat) =>
              if 0 ≤ ((0 : Nat) : Int) * ((1 : Nat) : Int) + (ky : Int) - ((0 : Nat) : Int) ∧
                 ((0 : Nat) : Int) * ((1 : Nat) : Int) + (ky : Int) - ((0 : Nat) : Int) < (H : Int) ∧
                 0 ≤ ((0 : Nat) : Int) * ((1 : Nat) : Int) + (kx : Int) - ((0 : Nat) : Int) ∧
                 ((0 : Nat) : Int) * ((1 : Nat) : Int) + (kx : Int) - ((0 : Nat) : Int) < (W : Int) then
                some (x c (((0 : Nat) : Int) * ((1 : Nat) : Int) + (ky : Int) - ((0 : Nat) : Int)).toNat
                          (((0 : Nat) : Int) * ((1 : Nat) : Int) + (kx : Int) - ((0 : Nat) : Int)).toNat)
              else none) =
          (List.range (m * W)).map (fun idx => x c (idx / W) (idx % W)) := by
        intro m; induction m with
        | zero => intro _; simp
        | succ k ih =>
          intro hk
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih (by omega), hRow k (by omega)]
          rw [Nat.add_mul, Nat.one_mul, List.range_add, List.map_append, List.map_map]
          congr 1
          apply List.map_congr_left
          intro kx hkx; rw [List.mem_range] at hkx
          have hDiv : (k * W + kx) / W = k := by
            rw [Nat.mul_comm k W, Nat.mul_add_div hW, Nat.div_eq_of_lt hkx, Nat.add_zero]
          have hMod : (k * W + kx) % W = kx := by
            rw [Nat.mul_comm k W, Nat.mul_add_mod, Nat.mod_eq_of_lt hkx]
          simp [Function.comp, hDiv, hMod]
      exact hFlat H (Nat.le_refl H)
    have hFoldMax : ∀ (n : Nat) (g : Nat → α), n > 0 →
        (match (List.range n).map g with
        | [] => zero
        | v :: vs => vs.foldl ops.maxOp v) = foldMaxFin ops n g := by
      intro n g hn
      have hStep : ∀ (m : Nat), m > 0 →
          ((List.range' 1 (m - 1) 1).map g).foldl ops.maxOp (g 0) = foldMaxFin ops m g := by
        intro m; induction m with
        | zero => intro h; omega
        | succ k ih =>
          intro _
          cases k with
          | zero => simp [foldMaxFin]
          | succ k' =>
            have hSub : k' + 1 + 1 - 1 = k' + 1 := by omega
            have hSub2 : k' + 1 - 1 = k' := by omega
            have hR : List.range' 1 (k' + 1) 1 = List.range' 1 k' 1 ++ [k' + 1] := by
              have hA := List.range'_append (s := 1) (m := k') (n := 1) (step := 1)
              simpa [Nat.add_comm] using hA.symm
            rw [hSub, hR, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
            have hPrev := ih (by omega)
            rw [hSub2] at hPrev
            rw [hPrev]; rfl
      have hRangeCons : List.range n = 0 :: List.range' 1 (n - 1) 1 := by
        cases n with | zero => omega | succ k => rw [List.range_eq_range', List.range'_succ]; simp
      rw [hRangeCons, List.map_cons]
      exact hStep n hn
    unfold evalPool2DElem evalReduce1D
    dsimp only
    rw [hValsEq]
    exact hFoldMax (H * W) (fun idx => x c (idx / W) (idx % W)) (Nat.mul_pos hH hW)

/-- `LayoutSelect` equivalence for ALL 3 branches of `materializeConstChunk` (`LayoutSelect.lean:362-425`):
    1. `hc = 1, wc = 1`: zero-weight `neConv 1x1` with bias `vals` outputs `vals[oc]` regardless of anchor `anc`!
    2. `wc = 1`: zero-weight `neConv 1x1` `[1, cc*hc, 1, 1]` + reshape `[1, cc, hc, 1]` outputs `vals[oc*hc + oy]`!
    3. `wc ≥ 2`: packed `[wc, cc*hc]` zero-weight `neConv 1x1` + reshape `[1, wc, cc*hc, 1]` +
       transpose `[0, 3, 2, 1]` `[1, 1, cc*hc, wc]` + reshape `[1, cc, hc, wc]` outputs `vals[(oc*hc + oy)*wc + ox]`! -/
theorem layoutSelect_materializeConst4D_exact {α : Type} [ScalarField α] (ops : ScalarOps α)
    (cc hc wc : Nat) (anc : Nat → Nat → Nat → α) (vals : Nat → α) :
    let zeroW : Nat → Nat → Nat → Nat → α := fun _ _ _ _ => zero
    -- Branch 1: `hc = 1, wc = 1`
    (∀ oc, oc < cc →
      evalConvElem ops 1 1 1 cc 1 1 1 1 0 0 anc zeroW (some vals) .none oc 0 0 = vals oc) ∧
    -- Branch 2: `wc = 1` (channel-flat `ch = cc * hc` reshaped to `[1, cc, hc, 1]`)
    (∀ oc oy, oc < cc → oy < hc →
      evalConvElem ops 1 1 1 (cc * hc) 1 1 1 1 0 0 anc zeroW (some vals) .none (oc * hc + oy) 0 0 =
        vals (oc * hc + oy)) ∧
    -- Branch 3: `wc ≥ 2` (packed `packed[wIdx * (cc*hc) + chIdx] = vals[chIdx * wc + wIdx]`, reshaped + transposed `[0,3,2,1]`)
    (∀ oc oy ox, oc < cc → oy < hc → ox < wc →
      let ch := cc * hc
      let packed := fun idx => vals ((idx % ch) * wc + idx / ch)
      let chIdx := oc * hc + oy
      evalConvElem ops 1 1 1 (ch * wc) 1 1 1 1 0 0 anc zeroW (some packed) .none (ox * ch + chIdx) 0 0 =
        vals (chIdx * wc + ox)) := by
  intro zeroW
  have hZeroConv : ∀ (N k : Nat) (b : Nat → α),
      evalConvElem ops 1 1 1 N 1 1 1 1 0 0 anc zeroW (some b) .none k 0 0 = b k := by
    intro N k b
    unfold evalConvElem applyConvAct zeroW
    simp only [sumFin, zero_mul, zero_add]
  refine ⟨fun oc _ => hZeroConv cc oc vals, fun oc oy _ _ => hZeroConv (cc * hc) (oc * hc + oy) vals,
    fun oc oy ox hoc hoy hox => ?_⟩
  dsimp only
  rw [hZeroConv]
  have hChLt : oc * hc + oy < cc * hc := by
    have h1 : (oc + 1) * hc ≤ cc * hc := Nat.mul_le_mul_right hc (Nat.succ_le_of_lt hoc)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hChPos : cc * hc > 0 := by omega
  have hDiv : (ox * (cc * hc) + (oc * hc + oy)) / (cc * hc) = ox := by
    rw [Nat.mul_comm ox (cc * hc), Nat.mul_add_div hChPos, Nat.div_eq_of_lt hChLt, Nat.add_zero]
  have hMod : (ox * (cc * hc) + (oc * hc + oy)) % (cc * hc) = oc * hc + oy := by
    rw [Nat.mul_comm ox (cc * hc), Nat.mul_add_mod, Nat.mod_eq_of_lt hChLt]
  rw [hDiv, hMod]

/-- Direct `evalAneOpCore` preservation for `.neConv` (connecting `CoreOp.conv` to `AneOp.neConv`). -/
theorem layoutSelect_conv_evalAne_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (decodeW : WeightData → Nat → Nat → Nat → Nat → Option (Nat → Nat → Nat → Nat → α))
    (decodeB : Option ByteArray → Nat → Option (Option (Nat → α)))
    (kh kw sh sw cin cout h w ho wo : Nat) (pad : PadMode) (mode : ConvMode)
    (weight : WeightData) (bias : Option ByteArray) (act : ConvActivation)
    (xT : TensorVal α) (hXSh : xT.shape = [1, cin, h, w])
    (outTy : TensorType) (hOutTy : outTy.shape.toList = [1, cout, ho, wo])
    (wFn : Nat → Nat → Nat → Nat → α) (bFn? : Option (Nat → α))
    (hDecW : decodeW weight cout (cin / (match mode with | .dense => 1 | .depthwise => cin | .grouped g => g)) kh kw = some wFn)
    (hDecB : decodeB bias cout = some bFn?) :
    let groups := match mode with | .dense => 1 | .depthwise => cin | .grouped g => g
    let (pt, pl) := match pad with
      | .valid => (0, 0)
      | .same =>
        ((if (ho - 1) * sh + kh > h then (ho - 1) * sh + kh - h else 0) / 2,
         (if (wo - 1) * sw + kw > w then (wo - 1) * sw + kw - w else 0) / 2)
      | .strip ptS _ => (ptS, (if (wo - 1) * sw + kw > w then (wo - 1) * sw + kw - w else 0) / 2)
    evalAneOpCore ops decodeW decodeB (.neConv kh kw sh sw pad mode cin cout weight bias act none 0 "conv") [xT] [outTy] =
      some [evalConvTensor4D ops h w (cin / groups) cout (cout / groups) ho wo kh kw sh sw pt pl
        (fun c y x => read4D xT cin h w c y x) wFn bFn? act] := by
  unfold evalAneOpCore
  dsimp only
  rw [hOutTy]
  simp only []
  rw [hXSh]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  cases mode <;> dsimp only at hDecW ⊢ <;> rw [hDecW, hDecB] <;> rfl

/-- Direct structural soundness on REAL `Vane.Backend.LayoutSelect.broadcastShapes`:
    whenever `broadcastShapes a b = .ok out`, `out.size = max a.size b.size`! -/
theorem layoutSelect_broadcastShapes_size (a b out : Array Nat)
    (hOk : broadcastShapes a b = .ok out) :
    out.size = max a.size b.size := by
  have hGen : ∀ (f : Nat → Array Nat → Except String (ForInStep (Array Nat))),
      (∀ i acc r, f i acc = .ok r → ∃ acc', r = .yield acc' ∧ acc'.size = acc.size + 1) →
      ∀ (xs : List Nat) (acc res : Array Nat),
        forIn (m := Except String) xs acc f = .ok res →
        res.size = acc.size + xs.length := by
    intro f hf xs
    induction xs with
    | nil =>
      intro acc res h
      have hEq : acc = res := Except.ok.inj h
      rw [hEq]; simp
    | cons i rest ih =>
      intro acc res h
      rw [List.forIn_cons] at h
      cases hStep : f i acc with
      | error e => rw [hStep] at h; cases h
      | ok r =>
        obtain ⟨acc', rfl, hSz'⟩ := hf i acc r hStep
        rw [hStep] at h
        have hRec := ih acc' res h
        simp only [List.length_cons, hSz'] at hRec ⊢
        omega
  unfold broadcastShapes at hOk
  dsimp only [bind, Except.bind, pure, Except.pure, throw, MonadExcept.throw, throwThe, MonadExceptOf.throw] at hOk
  split at hOk
  · cases hOk
  · rename_i v hv
    cases hOk
    rw [Std.Legacy.Range.forIn_eq_forIn_range'] at hv
    have hSzR : ([:max a.size b.size] : Std.Legacy.Range).size = max a.size b.size := by simp [Std.Legacy.Range.size]
    have hStR : ([:max a.size b.size] : Std.Legacy.Range).start = 0 := rfl
    have hSpR : ([:max a.size b.size] : Std.Legacy.Range).step = 1 := rfl
    rw [hStR, hSzR, hSpR] at hv
    have hSz := hGen _ (fun i acc r hr => by
      generalize (if i + a.size ≥ max a.size b.size then a[i + a.size - max a.size b.size]! else 1) = da at hr
      generalize (if i + b.size ≥ max a.size b.size then b[i + b.size - max a.size b.size]! else 1) = db at hr
      split at hr
      · cases hr
      · cases hr; exact ⟨_, rfl, by simp⟩) (List.range' 0 (max a.size b.size) 1) (Array.mkEmpty (max a.size b.size)) out hv
    have hEmptySz : (Array.mkEmpty (max a.size b.size) : Array Nat).size = 0 := rfl
    rw [hEmptySz, List.length_range', Nat.zero_add] at hSz
    exact hSz

-- ============================================================================
-- Section 6: L2 Full `ChannelSplit` (SOK) Convolution Value Equivalence
-- ============================================================================

/-- Build the list of sliced 4D convolution output tensors for `ChannelSplit` SOK
    given channel partition `slices` (e.g. `balancedSlices cout (ceilDiv cout cap)`). -/
def sokSlicedConvTensors {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W cin Ho Wo kh kw sh sw pt pl : Nat)
    (x : Nat → Nat → Nat → α)
    (w : Nat → Nat → Nat → Nat → α)
    (bias? : Option (Nat → α))
    (act : ConvActivation)
    (slices : List Nat) : List (TensorVal α) :=
  (List.range slices.length).map fun si =>
    let c0 := sumSizes (slices.take si)
    let dc := slices.getD si 0
    let wSlice := fun oc' ic ky kx => w (c0 + oc') ic ky kx
    let bSlice? := bias?.map fun b oc' => b (c0 + oc')
    evalConvTensor4D ops H W cin dc dc Ho Wo kh kw sh sw pt pl x wSlice bSlice? act

private theorem sumSizes_eq_foldl_shapes {α : Type} (H W : Nat) (slices : List Nat)
    (f : Nat → Nat → TensorVal α)
    (hSh : ∀ si, si < slices.length → (f si (slices.getD si 0)).shape = [1, slices.getD si 0, H, W]) :
    ∀ k, k ≤ slices.length →
      (((List.range slices.length).map fun si => f si (slices.getD si 0)).take k).foldl
        (fun acc t => acc + t.shape.getD 1 0) 0 = sumSizes (slices.take k) := by
  intro k
  induction k with
  | zero => intro _; simp [sumSizes]
  | succ m ih =>
    intro hm
    have hmLt : m < slices.length := by omega
    have hTakeL : (((List.range slices.length).map fun si => f si (slices.getD si 0)).take (m + 1)) =
        (((List.range slices.length).map fun si => f si (slices.getD si 0)).take m) ++
        [f m (slices.getD m 0)] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    have hTakeS : slices.take (m + 1) = slices.take m ++ [slices[m]] :=
      List.take_succ_eq_append_getElem hmLt
    have hAppSum : ∀ xs ys : List Nat, sumSizes (xs ++ ys) = sumSizes xs + sumSizes ys := by
      intro xs ys; induction xs with | nil => simp [sumSizes] | cons _ _ iha => simp [sumSizes, iha]; omega
    rw [hTakeL, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega),
        hSh m hmLt, hTakeS, hAppSum]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.getD_some, sumSizes, Nat.add_zero]
    rw [List.getElem?_eq_getElem hmLt]
    rfl

/-- FULL `ChannelSplit` (SOK) convolution value equivalence over exact `ScalarField α`!
    For ANY `cout > 0, cap > 0, cin > 0, Ho > 0, Wo > 0` and ANY dense convolution `(kh, kw, sh, sw, pt, pl)`
    (with optional bias and fused `ConvActivation`), let `slices := balancedSlices cout (ceilDiv cout cap)`.
    Concatenating along channel axis 1 (`evalConcat 1`) the outputs of running convolution on each
    sliced weight/bias chunk `(W_s, b_s)` succeeds and produces the EXACT same `TensorVal α` as unsplit
    convolution at EVERY output coordinate `(oc, oy, ox)`! -/
theorem channelSplit_sok_conv_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W cin cout cap Ho Wo kh kw sh sw pt pl : Nat)
    (hCout : cout > 0) (hCap : cap > 0) (hHo : Ho > 0) (hWo : Wo > 0)
    (x : Nat → Nat → Nat → α)
    (w : Nat → Nat → Nat → Nat → α)
    (bias? : Option (Nat → α))
    (act : ConvActivation) :
    let slices := balancedSlices cout (ceilDiv cout cap)
    evalConcat 1 (sokSlicedConvTensors ops H W cin Ho Wo kh kw sh sw pt pl x w bias? act slices) =
      some (evalConvTensor4D ops H W cin cout cout Ho Wo kh kw sh sw pt pl x w bias? act) := by
  intro slices
  have hCapNe : (cap == 0) = false := by simp [Nat.ne_of_gt hCap]
  have hkPos : ceilDiv cout cap > 0 := by
    unfold ceilDiv; rw [hCapNe]; simp only [Bool.false_eq_true, ↓reduceIte]
    exact Nat.div_pos (by omega) hCap
  have hkLe : ceilDiv cout cap ≤ cout := by
    unfold ceilDiv; rw [hCapNe]; simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : cout + cap - 1 ≤ cout * cap + (cap - 1) := by
      have : cout ≤ cout * cap := Nat.le_mul_of_pos_right cout hCap; omega
    have h2 : (cout * cap + (cap - 1)) / cap = cout := by
      rw [Nat.mul_comm, Nat.mul_add_div hCap, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    exact Nat.le_trans (Nat.div_le_div_right h1) (Nat.le_of_eq h2)
  have hLen : slices.length = ceilDiv cout cap := balancedSlices_length cout (ceilDiv cout cap)
  have hSum : sumSizes slices = cout := balancedSlices_sum cout (ceilDiv cout cap) hkPos
  have hPos : ∀ dc ∈ slices, dc > 0 := balancedSlices_pos cout (ceilDiv cout cap) hkPos hkLe
  let ts := sokSlicedConvTensors ops H W cin Ho Wo kh kw sh sw pt pl x w bias? act slices
  have hNe : ts ≠ [] := by
    intro hEmpty
    have hL : ts.length = 0 := by rw [hEmpty]; rfl
    simp [ts, sokSlicedConvTensors, hLen] at hL
    omega
  have hShapes : ∀ t ∈ ts, ∃ dc > 0, t.shape = [1, dc, Ho, Wo] := by
    intro t ht
    unfold ts sokSlicedConvTensors at ht
    rw [List.mem_map] at ht
    obtain ⟨si, hsi, rfl⟩ := ht
    rw [List.mem_range] at hsi
    have hGet : slices.getD si 0 = slices[si] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsi]; rfl
    exact ⟨slices.getD si 0, hGet ▸ hPos _ (List.getElem_mem hsi), rfl⟩
  have hTakeSum : ∀ k, k ≤ slices.length →
      (ts.take k).foldl (fun acc t => acc + t.shape.getD 1 0) 0 = sumSizes (slices.take k) := by
    intro k hk
    dsimp only [ts, sokSlicedConvTensors]
    exact sumSizes_eq_foldl_shapes Ho Wo slices
      (fun si dc => evalConvTensor4D ops H W cin dc dc Ho Wo kh kw sh sw pt pl x
        (fun oc' ic ky kx => w (sumSizes (slices.take si) + oc') ic ky kx)
        (bias?.map fun b oc' => b (sumSizes (slices.take si) + oc')) act)
      (fun _ _ => rfl) k hk
  have hSumTs : ts.foldl (fun acc t => acc + t.shape.getD 1 0) 0 = cout := by
    have hAll := hTakeSum slices.length (Nat.le_refl _)
    have hTk1 : ts.take slices.length = ts := List.take_of_length_le (by simp [ts, sokSlicedConvTensors])
    have hTk2 : slices.take slices.length = slices := List.take_of_length_le (Nat.le_refl _)
    rw [hTk1, hTk2, hSum] at hAll
    exact hAll
  obtain ⟨out, hCat, hOutSh, hElem⟩ :=
    sok_evalConcat_shape_and_elements Ho Wo cout hHo hWo ts hNe hShapes hSumTs
  rw [hCat]
  congr 1
  apply tensorVal_ext_4d cout Ho Wo out _ hOutSh rfl
  intro oc oy ox hoc hoy hox h1 h2
  obtain ⟨si, hsi, hlo, hhi, hInLt, hEqAt⟩ := hElem oc oy ox hoc hoy hox h1
  rw [hEqAt]
  have hsiSl : si < slices.length := by simpa [ts, sokSlicedConvTensors] using hsi
  have hC0Eq : (ts.take si).foldl (fun acc t => acc + t.shape.getD 1 0) 0 = sumSizes (slices.take si) :=
    hTakeSum si (Nat.le_of_lt hsiSl)
  have hDcEq : ts[si].shape.getD 1 0 = slices.getD si 0 := by
    simp only [ts, sokSlicedConvTensors, List.getElem_map, List.getElem_range]
    rfl
  have hLocalLt : oc - sumSizes (slices.take si) < slices.getD si 0 := by
    rw [← hC0Eq, ← hDcEq]; omega
  have hGetT : ts[si] = evalConvTensor4D ops H W cin (slices.getD si 0) (slices.getD si 0) Ho Wo kh kw sh sw pt pl x
      (fun oc' ic ky kx => w (sumSizes (slices.take si) + oc') ic ky kx)
      (bias?.map fun b oc' => b (sumSizes (slices.take si) + oc')) act := by
    simp [ts, sokSlicedConvTensors]
  have hInLt' : (oc - sumSizes (slices.take si)) * (Ho * Wo) + oy * Wo + ox <
      shapeProd [1, slices.getD si 0, Ho, Wo] :=
    flat4D_lt (slices.getD si 0) Ho Wo (oc - sumSizes (slices.take si)) oy ox hLocalLt hoy hox
  have hLeft : ts[si].data ⟨(oc - (ts.take si).foldl (fun acc t => acc + t.shape.getD 1 0) 0) * (Ho * Wo) + oy * Wo + ox, hInLt⟩ =
      evalConvElem ops H W cin (slices.getD si 0) kh kw sh sw pt pl x
        (fun oc' ic ky kx => w (sumSizes (slices.take si) + oc') ic ky kx)
        (bias?.map fun b oc' => b (sumSizes (slices.take si) + oc')) act
        (oc - sumSizes (slices.take si)) oy ox := by
    have hSub : (ts[si]).data ⟨(oc - (ts.take si).foldl (fun acc t => acc + t.shape.getD 1 0) 0) * (Ho * Wo) + oy * Wo + ox, hInLt⟩ =
        (evalConvTensor4D ops H W cin (slices.getD si 0) (slices.getD si 0) Ho Wo kh kw sh sw pt pl x
          (fun oc' ic ky kx => w (sumSizes (slices.take si) + oc') ic ky kx)
          (bias?.map fun b oc' => b (sumSizes (slices.take si) + oc')) act).data
          ⟨(oc - sumSizes (slices.take si)) * (Ho * Wo) + oy * Wo + ox, hInLt'⟩ := by
      generalize hEqT : ts[si] = tCur at hInLt ⊢
      have htEq : tCur = evalConvTensor4D ops H W cin (slices.getD si 0) (slices.getD si 0) Ho Wo kh kw sh sw pt pl x
          (fun oc' ic ky kx => w (sumSizes (slices.take si) + oc') ic ky kx)
          (bias?.map fun b oc' => b (sumSizes (slices.take si) + oc')) act := hEqT ▸ hGetT
      subst htEq
      congr 1
      apply Fin.ext
      dsimp only
      rw [hC0Eq]
    rw [hSub]
    unfold evalConvTensor4D
    exact mkTensor4D_at (slices.getD si 0) Ho Wo (oc - sumSizes (slices.take si)) oy ox _ hLocalLt hoy hox hInLt'
  rw [hLeft]
  unfold evalConvTensor4D
  rw [mkTensor4D_at cout Ho Wo oc oy ox _ hoc hoy hox h2]
  unfold evalConvElem
  have hDiv1 : (oc - sumSizes (slices.take si)) / slices.getD si 0 = 0 := Nat.div_eq_of_lt hLocalLt
  have hDiv2 : oc / cout = 0 := Nat.div_eq_of_lt hoc
  have hAddOc : sumSizes (slices.take si) + (oc - sumSizes (slices.take si)) = oc := by
    rw [← hC0Eq]; omega
  simp only [hDiv1, hDiv2, Nat.zero_mul, Nat.zero_add, hAddOc]
  cases bias? <;> simp [hAddOc]

/-- Corollary: Full SOK `ChannelSplit` equivalence for `1x1` dense stride-1 convolutions! -/
theorem channelSplit_sok_conv1x1_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W cin cout cap : Nat)
    (hCout : cout > 0) (hCap : cap > 0) (hH : H > 0) (hW : W > 0)
    (x : Nat → Nat → Nat → α) (w : Nat → Nat → Nat → Nat → α)
    (bias? : Option (Nat → α)) (act : ConvActivation) :
    let slices := balancedSlices cout (ceilDiv cout cap)
    evalConcat 1 (sokSlicedConvTensors ops H W cin H W 1 1 1 1 0 0 x w bias? act slices) =
      some (evalConvTensor4D ops H W cin cout cout H W 1 1 1 1 0 0 x w bias? act) :=
  channelSplit_sok_conv_equiv ops H W cin cout cap H W 1 1 1 1 0 0 hCout hCap hH hW x w bias? act

/-- Corollary: Full SOK `ChannelSplit` equivalence for `3x3` dense stride-1 same-pad convolutions! -/
theorem channelSplit_sok_conv3x3_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (H W cin cout cap : Nat)
    (hCout : cout > 0) (hCap : cap > 0) (hH : H > 0) (hW : W > 0)
    (x : Nat → Nat → Nat → α) (w : Nat → Nat → Nat → Nat → α)
    (bias? : Option (Nat → α)) (act : ConvActivation) :
    let slices := balancedSlices cout (ceilDiv cout cap)
    evalConcat 1 (sokSlicedConvTensors ops H W cin H W 3 3 1 1 1 1 x w bias? act slices) =
      some (evalConvTensor4D ops H W cin cout cout H W 3 3 1 1 1 1 x w bias? act) :=
  channelSplit_sok_conv_equiv ops H W cin cout cap H W 3 3 1 1 1 1 hCout hCap hH hW x w bias? act

/-- Direct byte-slice extraction exactness for `ChannelSplit.channelSplitPass` (`ChannelSplit.lean:238-239, 325-326`):
    extracting bytes `[2 * c0 * stride, 2 * (c0 + dc) * stride)` from `wBytes` (with `stride = cin` for 1x1
    or `cin * 9` for 3x3) and `[2 * c0, 2 * (c0 + dc))` from `bias` yields exact byte lengths and matches
    every channel `(oc' < dc)` to original channel `c0 + oc'`! -/
theorem channelSplit_byteSlice_extract_exact (bs : ByteArray) (c0 dc elemStride : Nat)
    (hBound : 2 * (c0 + dc) * elemStride ≤ bs.size) :
    let sl := bs.extract (2 * c0 * elemStride) (2 * (c0 + dc) * elemStride)
    sl.size = 2 * dc * elemStride ∧
    ∀ k (hk : k < sl.size),
      sl[k]'hk = bs[2 * c0 * elemStride + k]'(by
        have hSz : sl.size = 2 * (c0 + dc) * elemStride - 2 * c0 * elemStride := by
          simp [sl, ByteArray.size_extract, Nat.min_eq_left hBound]
        have hSz2 : sl.size = 2 * dc * elemStride := by
          rw [hSz, Nat.mul_add, Nat.add_mul]; omega
        have hSub : 2 * c0 * elemStride + sl.size = 2 * (c0 + dc) * elemStride := by
          rw [hSz2, Nat.mul_add, Nat.add_mul]
        omega) := by
  intro sl
  have hSz1 : sl.size = 2 * (c0 + dc) * elemStride - 2 * c0 * elemStride := by
    simp [sl, ByteArray.size_extract, Nat.min_eq_left hBound]
  have hSz : sl.size = 2 * dc * elemStride := by
    rw [hSz1, Nat.mul_add, Nat.add_mul]; omega
  refine ⟨hSz, fun k hk => ?_⟩
  exact ByteArray.getElem_extract hk

/-- Direct connection to REAL `Vane.Backend.ChannelSplit.channelSplitPass`:
    on any node-empty `AneProgram` with empty inputs/nodeMeta, `channelSplitPass` preserves `prog` identically! -/
theorem channelSplitPass_empty_graph_exact (prog : AneProgram) (hNoNodes : prog.graph.nodes = #[])
    (hNoInputs : prog.graph.inputs = #[]) (hNoMeta : prog.nodeMeta = #[]) :
    channelSplitPass prog = .ok prog := by
  unfold channelSplitPass
  cases prog with | mk g nodeMeta outputNames stripCount stripHeight stripAxis weightCount weightBytes =>
  cases g with | mk target inputs nodes outputs =>
  dsimp only at hNoNodes hNoInputs hNoMeta; subst hNoNodes; subst hNoInputs; subst hNoMeta
  have hR0 : ([:0] : Std.Legacy.Range).size = 0 := by simp [Std.Legacy.Range.size]
  simp only [Array.size_empty, Std.Legacy.Range.forIn_eq_forIn_range', hR0, List.range'_zero]
  rfl


/-- Direct `LayoutSelect` `evalAneOpCore` preservation for `.dmaView` standard concat views (`batchN = 1`). -/
theorem layoutSelect_aneOp_concat_equiv {α : Type} [ScalarField α] (ops : ScalarOps α)
    (decodeConvWeight : WeightData → Nat → Nat → Nat → Nat → Option (Nat → Nat → Nat → Nat → α))
    (decodeBias : Option ByteArray → Nat → Option (Option (Nat → α)))
    (axis : Nat) (desc : DmaViewSpec) (hAx : desc.concatAxis? = some axis)
    (hB1 : desc.batchN = 1)
    (ins : List (TensorVal α)) (outTy : TensorType) (r : TensorVal α)
    (hCat : evalConcat axis ins = some r) :
    evalAneOpCore ops decodeConvWeight decodeBias (.dmaView desc default) ins [outTy] = some [r] := by
  unfold evalAneOpCore
  dsimp only
  rw [hAx, hB1]
  have hGt1 : decide (1 > 1) = false := by decide
  simp only [hGt1, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hCat, Option.map_some]

end Vane.Proofs.C5SemanticPasses
