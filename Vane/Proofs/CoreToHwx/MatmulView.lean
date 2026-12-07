module

public import Vane.Backend.ValidateCoreToAne

public section

/-!
# CoreIR → `DagAneNode` Semantic Equivalence & Matcher Specs for `reshape`, `transpose`, `matmul`

Helper submodule for `Vane.Proofs.CoreToHwx` proving:
1. Decidable matcher specifications: `matchesCoreReshape_spec`, `matchesCoreTranspose_spec`,
   `matchesCoreMatmulTr_spec`, `matchesCoreNeMatmul_spec`, `matchesCoreMatmulJoin_spec`.
2. `permsEquivOnDims` soundness (`permsEquivOnDims_transposeReadCoord`).
3. Pure semantic equivalence of `evalReshape`, `evalTranspose`, and `evalCoreMatmulVal`
   (both 4D and head-stacked modes, optional `packA`/`packB`, `trA`/`trB`, single-slice or
   multi-slice `buildMatmulSliceNodes` + `matmulJoin`, optional `unpack`) against the extracted
   `DagAneNode` sequence from `buildCoreMatmulDagNodes`.
-/

namespace Vane.Proofs

open Vane.Float16
open Vane.Pe
open Vane.IR
open Vane.Backend.ValidateCoreToAne
open Vane.Spec
open Vane.Spec.Machine

-- ============================================================================
-- 1. Local Arithmetic, `neNorm`, and Permutation Helpers
-- ============================================================================

private theorem flat2d_lt {a b c d : Nat} (ha : a < c) (hb : b < d) : a * d + b < c * d :=
  calc a * d + b < a * d + d := Nat.add_lt_add_left hb _
    _ = (a + 1) * d := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ c * d := Nat.mul_le_mul_right d ha

private theorem flat2d_div {a b d : Nat} (hb : b < d) : (a * d + b) / d = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) hb),
    Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem flat2d_mod {a b d : Nat} (hb : b < d) : (a * d + b) % d = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private theorem mul_div_lt {x a b : Nat} (h : x < a * b) : x / b < a :=
  Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ h)

private theorem div_mul_decomp {x r c ci : Nat} (hr : 0 < r) (hci : ci < c) :
    (x * c + ci) / (r * c) = x / r ∧ (x * c + ci) % (r * c) = (x % r) * c + ci := by
  have h1 : x * c + ci = (x / r) * (r * c) + ((x % r) * c + ci) := by
    have hrec : x / r * r + x % r = x := by rw [Nat.mul_comm, Nat.div_add_mod]
    calc x * c + ci = (x / r * r + x % r) * c + ci := by rw [hrec]
      _ = x / r * (r * c) + (x % r * c + ci) := by rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  have hlt := flat2d_lt (Nat.mod_lt x hr) hci
  rw [h1]
  exact ⟨flat2d_div hlt, flat2d_mod hlt⟩

private theorem tensorVal_eq_of_dims {d1 d2 : TensorDims} {tv : TensorVal UInt16}
    (hd : d1 = d2) (h1 : logicalToDims? tv.shape = some d1) (h2 : logicalToDims? tv.shape = some d2)
    {ch1 : Fin d1.c} {r1 : Fin d1.h} {col1 : Fin d1.w}
    {ch2 : Fin d2.c} {r2 : Fin d2.h} {col2 : Fin d2.w}
    (hc : ch1.val = ch2.val) (hr : r1.val = r2.val) (hw : col1.val = col2.val) :
    tensorValToTensorLogical d1 tv h1 ch1 r1 col1 = tensorValToTensorLogical d2 tv h2 ch2 r2 col2 := by
  subst hd
  cases Fin.ext hc; cases Fin.ext hr; cases Fin.ext hw
  rfl

theorem neNorm_idem_mv (u : UInt16) : neNorm (neNorm u) = neNorm u := by
  unfold neNorm
  by_cases h1 : u == 0x8000
  · simp [h1]
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (u &&& 0x7c00) == 0x7c00
    · have h2eq : u &&& 0x7c00 = 0x7c00 := beq_iff_eq.mp h2
      have hfc : (u &&& 0xfc00) &&& 0x7c00 = 0x7c00 := by rw [UInt16.and_assoc]; exact h2eq
      have hne : u &&& 0xfc00 ≠ 0x8000 := fun heq => by
        have hc := congrArg (· &&& 0x7c00) heq; rw [hfc] at hc; cases hc
      have hfc2 : (u &&& 0xfc00) &&& 0xfc00 = u &&& 0xfc00 := by rw [UInt16.and_assoc]; rfl
      simp [h2, beq_eq_false_iff_ne.mpr hne, hfc, hfc2]
    · simp [h1, h2]

theorem validPerm4_cases_mv {perm : Array Nat}
    (hSz : perm.size = 4) (h0 : perm[0]! = 0) (hV : isValidPerm perm = true) :
    perm = #[0, 1, 2, 3] ∨ perm = #[0, 1, 3, 2] ∨ perm = #[0, 2, 1, 3] ∨
    perm = #[0, 2, 3, 1] ∨ perm = #[0, 3, 1, 2] ∨ perm = #[0, 3, 2, 1] := by
  rcases perm with ⟨l⟩
  match l with
  | [a, b, c, d] =>
    have ha0 : a = 0 := by simpa using h0
    subst ha0
    simp only [isValidPerm, Bool.and_eq_true, Array.all_eq_true, decide_eq_true_eq] at hV
    have hb : b < 4 := by simpa using hV.1 1 (by simp)
    have hc : c < 4 := by simpa using hV.1 2 (by simp)
    have hd : d < 4 := by simpa using hV.1 3 (by simp)
    have hnd := hV.2; simp [listNodupB] at hnd
    match b, c, d with
    | 1, 2, 3 => exact Or.inl rfl
    | 1, 3, 2 => exact Or.inr (Or.inl rfl)
    | 2, 1, 3 => exact Or.inr (Or.inr (Or.inl rfl))
    | 2, 3, 1 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 3, 1, 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | 3, 2, 1 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    | 0, _, _ | _, 0, _ | _, _, 0
    | 1, 1, _ | 1, _, 1 | _, 1, 1
    | 2, 2, _ | 2, _, 2 | _, 2, 2
    | 3, 3, _ | 3, _, 3 | _, 3, 3
    | _ + 4, _, _ | _, _ + 4, _ | _, _, _ + 4 => exfalso; omega
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hSz

theorem permsEquivOnDims_transposeReadCoord
    {inDims outDims : TensorDims} {p1 p2 : Array Nat}
    (hEq : permsEquivOnDims inDims p1 p2 = true)
    (hOutC : outDims.c = dimAt inDims p1[1]!)
    (hOutH : outDims.h = dimAt inDims p1[2]!)
    (hOutW : outDims.w = dimAt inDims p1[3]!)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    transposeReadCoord p1 ch.val r.val col.val 1 = transposeReadCoord p2 ch.val r.val col.val 1 ∧
    transposeReadCoord p1 ch.val r.val col.val 2 = transposeReadCoord p2 ch.val r.val col.val 2 ∧
    transposeReadCoord p1 ch.val r.val col.val 3 = transposeReadCoord p2 ch.val r.val col.val 3 := by
  unfold permsEquivOnDims at hEq
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_cons, List.all_nil, Bool.and_true,
    Bool.or_eq_true, decide_eq_true_eq] at hEq
  rcases hEq with ⟨⟨⟨⟨⟨⟨hSz1, hSz2⟩, h01⟩, h02⟩, hV1⟩, hV2⟩, hA1, hA2, hA3⟩
  have h1 := validPerm4_cases_mv hSz1 h01 hV1
  have h2 := validPerm4_cases_mv hSz2 h02 hV2
  have hchLt := ch.isLt; have hrLt := r.isLt; have hcolLt := col.isLt
  rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  · simp [dimAt, transposeReadCoord] at hA1 hA2 hA3 hOutC hOutH hOutW ⊢
    repeat (first | constructor | omega)

-- ============================================================================
-- 2. Matcher Specifications (`matchesCore*_spec`)
-- ============================================================================

theorem matchesCoreReshape_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aApplyNorm : Bool} {cn : DagAneNode}
    (h : matchesCoreReshape rel aIn aInDims aOutDims aApplyNorm cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .reshape cIn cn.outId aInDims aOutDims aApplyNorm := by
  cases cn with
  | reshape cIn' _ _ _ _ =>
    simp only [matchesCoreReshape, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hInRel, hid⟩, hod⟩, rfl⟩
    rw [tensorDims_eq_of_beq hid, tensorDims_eq_of_beq hod]
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreReshape] at h

theorem matchesCoreTranspose_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aInDims aOutDims : TensorDims} {aPerm : Array Nat} {cn : DagAneNode}
    (h : matchesCoreTranspose rel aIn aInDims aOutDims aPerm cn = true) :
    ∃ cIn cPerm, isRelated rel aIn cIn = true ∧
      permsEquivOnDims aInDims aPerm cPerm = true ∧
      cn = .transpose cIn cn.outId aInDims aOutDims cPerm := by
  cases cn with
  | transpose cIn' _ _ _ cPerm =>
    simp only [matchesCoreTranspose, Bool.and_eq_true] at h
    rcases h with ⟨⟨⟨hInRel, hid⟩, hod⟩, hpEq⟩
    rw [tensorDims_eq_of_beq hid, tensorDims_eq_of_beq hod]
    exact ⟨cIn', cPerm, hInRel, hpEq, rfl⟩
  | _ => simp [matchesCoreTranspose] at h

theorem matchesCoreMatmulTr_spec {rel : List (ValueId × ValueId)} {aIn : ValueId}
    {aHeads aRows aCols : Nat} {cn : DagAneNode}
    (h : matchesCoreMatmulTr rel aIn aHeads aRows aCols cn = true) :
    ∃ cIn, isRelated rel aIn cIn = true ∧
      cn = .matmulTr cIn cn.outId aHeads aRows aCols := by
  cases cn with
  | matmulTr cIn' _ _ _ _ =>
    simp only [matchesCoreMatmulTr, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨hInRel, rfl⟩, rfl⟩, rfl⟩
    exact ⟨cIn', hInRel, rfl⟩
  | _ => simp [matchesCoreMatmulTr] at h

theorem matchesCoreNeMatmul_spec {rel : List (ValueId × ValueId)} {aA aB : ValueId}
    {aHeads aM aK aN aM0 aTotalM : Nat} {aScaleBits : UInt16} {cn : DagAneNode}
    (h : matchesCoreNeMatmul rel aA aB aHeads aM aK aN aM0 aTotalM aScaleBits cn = true) :
    ∃ cA cB, isRelated rel aA cA = true ∧ isRelated rel aB cB = true ∧
      cn = .neMatmul cA cB cn.outId aHeads aM aK aN aM0 aTotalM aScaleBits := by
  cases cn with
  | neMatmul cA' cB' _ _ _ _ _ _ _ _ =>
    simp only [matchesCoreNeMatmul, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hARel, hBRel⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨cA', cB', hARel, hBRel, rfl⟩
  | _ => simp [matchesCoreNeMatmul] at h

theorem matchesCoreMatmulJoin_spec {rel : List (ValueId × ValueId)} {aInIds : List ValueId}
    {aHeads aTotalM aN : Nat} {aSliceMs : List Nat} {cn : DagAneNode}
    (h : matchesCoreMatmulJoin rel aInIds aHeads aTotalM aN aSliceMs cn = true) :
    ∃ cInIds, allRelated rel aInIds cInIds = true ∧
      cn = .matmulJoin cInIds cn.outId aHeads aTotalM aN aSliceMs := by
  cases cn with
  | matmulJoin cInIds _ _ _ _ _ =>
    simp only [matchesCoreMatmulJoin, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨hAllR, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨cInIds, hAllR, rfl⟩
  | _ => simp [matchesCoreMatmulJoin] at h

-- ============================================================================
-- 3. `CoreNodeSatisfied` Predicates for the 5 New Node Constructors
-- ============================================================================

theorem tensorValToTensorLogical_tensorToTensorVal (d : TensorDims)
    (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w) (t : Tensor UInt16 d) :
    tensorValToTensorLogical d (tensorToTensorVal d t) (logicalToDims_of_4D hPos) = t := by
  funext ch r col
  exact tensorToTensorVal_data_flatIdx4D d t ch r col

@[expose] def CoreMatmulJoinInputs (cEnv : Env UInt16) (heads n : Nat) :
    List ValueId → List Nat → List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n }) → Prop
  | [], [], [] => True
  | v :: vs, mi :: ms, ⟨mi', t⟩ :: ts =>
    mi' = mi ∧
    (∃ (tVal : TensorVal UInt16) (hsh : logicalToDims? tVal.shape = some { c := heads * mi', h := 1, w := n }),
      cEnv v = some tVal ∧
      ∀ ch r col, t ch r col = tensorValToTensorLogical { c := heads * mi', h := 1, w := n } tVal hsh ch r col) ∧
    CoreMatmulJoinInputs cEnv heads n vs ms ts
  | _, _, _ => False

theorem coreMatmulJoinInputs_of_agree {cEnv1 cEnv2 : Env UInt16} {heads n : Nat} :
    ∀ {vs : List ValueId} {ms : List Nat}
      {ts : List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n })},
      CoreMatmulJoinInputs cEnv1 heads n vs ms ts →
      (∀ v ∈ vs, cEnv2 v = cEnv1 v) →
      CoreMatmulJoinInputs cEnv2 heads n vs ms ts
  | [], [], [], _, _ => trivial
  | v :: vs, mi :: ms, ⟨mi', t⟩ :: ts, ⟨hmi, ⟨tVal, hsh, h1, heq⟩, hrest⟩, hAgree =>
    ⟨hmi, ⟨tVal, hsh, by rw [hAgree v (List.mem_cons_self ..)]; exact h1, heq⟩,
      coreMatmulJoinInputs_of_agree hrest (fun w hw => hAgree w (List.mem_cons_of_mem _ hw))⟩
  | [], [], _ :: _, h, _ | [], _ :: _, [], h, _ | _ :: _, [], [], h, _
  | [], _ :: _, _ :: _, h, _ | _ :: _, [], _ :: _, h, _ | _ :: _, _ :: _, [], h, _ => False.elim h

theorem evalMatmulJoinPixel_of_allRelated
    {rel : List (ValueId × ValueId)} {vEnv : DagEnv} {cEnvFinal : Env UInt16}
    (hRel : ∀ aVid cVid, isRelated rel aVid cVid = true →
      ∀ d t, lookupDagVal vEnv aVid = some ⟨d, t⟩ →
        ∃ (cVal : TensorVal UInt16) (hsh : logicalToDims? cVal.shape = some d),
          cEnvFinal cVid = some cVal ∧
          ∀ (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w),
            t ch r col = tensorValToTensorLogical d cVal hsh ch r col) :
    ∀ {heads n : Nat} {aInIds cInIds : List ValueId} {sliceMs : List Nat}
      {tsA tsC : List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n })},
      allRelated rel aInIds cInIds = true →
      lookupDagMatmulJoinInputs vEnv heads n aInIds sliceMs = some tsA →
      CoreMatmulJoinInputs cEnvFinal heads n cInIds sliceMs tsC →
      ∀ bi row (ni : Fin n),
        evalMatmulJoinPixel heads n tsA bi row ni = evalMatmulJoinPixel heads n tsC bi row ni
  | _, _, [], [], [], [], [], _, _, _, _, _, _ => rfl
  | heads, n, a :: as, c :: cs, mi :: ms, tsA, tsC, hAllR, hLuA, hCmi, bi, row, ni => by
    simp only [allRelated, Bool.and_eq_true] at hAllR
    unfold lookupDagMatmulJoinInputs at hLuA
    cases hLu0 : lookupDagVal vEnv a with
    | none => simp [hLu0] at hLuA
    | some val0 =>
      rcases val0 with ⟨dA0, tA0⟩
      cases hLuRest : lookupDagMatmulJoinInputs vEnv heads n as ms with
      | none => simp [hLu0, hLuRest] at hLuA
      | some tsARest =>
        simp only [hLu0, hLuRest] at hLuA
        split at hLuA
        · rename_i hCond0; subst hCond0; cases hLuA
          cases tsC with
          | nil => exact False.elim hCmi
          | cons elemC tsCRest =>
            rcases elemC with ⟨miC, tC0⟩
            rcases hCmi with ⟨rfl, ⟨cVal0, hsh0, hcEnv0, htC0Eq⟩, hCmiRest⟩
            obtain ⟨cVal0', hsh0', hcEnv0', htA0Eq⟩ :=
              hRel a c hAllR.1 { c := heads * miC, h := 1, w := n } tA0 hLu0
            obtain rfl := Option.some.inj (hcEnv0'.symm.trans hcEnv0)
            unfold evalMatmulJoinPixel
            by_cases hc : row < miC ∧ bi < heads
            · simp only [hc, and_self, ↓reduceDIte]
              have hIdx := flat2d_lt hc.2 hc.1
              rw [htA0Eq ⟨bi * miC + row, hIdx⟩ ⟨0, Nat.zero_lt_one⟩ ni,
                  htC0Eq ⟨bi * miC + row, hIdx⟩ ⟨0, Nat.zero_lt_one⟩ ni]
            · simp only [hc, ↓reduceDIte]
              exact evalMatmulJoinPixel_of_allRelated hRel hAllR.2 hLuRest hCmiRest bi (row - miC) ni
        · cases hLuA
  | _, _, [], _ :: _, _, _, _, hAllR, _, _, _, _, _ | _, _, _ :: _, [], _, _, _, hAllR, _, _, _, _, _ => by
    cases hAllR
  | _, _, _ :: _, _ :: _, [], _, _, _, hLuA, _, _, _, _ => by cases hLuA
  | _, _, [], [], _ :: _, _, _, _, hLuA, _, _, _, _ => by cases hLuA
  | _, _, [], [], [], _ :: _, _, _, hLuA, _, _, _, _ => by cases hLuA
  | _, _, [], [], [], [], _ :: _, _, _, hCmi, _, _, _ => False.elim hCmi

@[expose] def ReshapeSatisfied (cEnv : Env UInt16) (cIn cOut : ValueId)
    (inDims outDims : TensorDims) (applyNorm : Bool) : Prop :=
  ∃ (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w)
    (txVal tyVal : TensorVal UInt16)
    (hx : logicalToDims? txVal.shape = some inDims)
    (hy : logicalToDims? tyVal.shape = some outDims),
    cEnv cIn = some txVal ∧
    cEnv cOut = some tyVal ∧
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
      let inHw := inDims.h * inDims.w
      have hInHwPos : 0 < inHw := Nat.mul_pos hInPos.2.1 hInPos.2.2
      have hFlatLt : flat < inDims.c * inHw := by
        have hA : ch.val * outDims.h + r.val < outDims.c * outDims.h := by
          have h2 : (ch.val + 1) * outDims.h ≤ outDims.c * outDims.h := Nat.mul_le_mul_right _ ch.isLt
          rw [Nat.add_mul, Nat.one_mul] at h2; omega
        have hB : (ch.val * outDims.h + r.val + 1) * outDims.w ≤ outDims.c * outDims.h * outDims.w :=
          Nat.mul_le_mul_right _ hA
        rw [Nat.add_mul, Nat.one_mul] at hB
        have hcol := col.isLt
        have hAssoc : inDims.c * inHw = inDims.c * inDims.h * inDims.w := (Nat.mul_assoc ..).symm
        omega
      let v := tensorValToTensorLogical inDims txVal hx
        ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
        ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos)⟩
        ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hInPos.2.2⟩
      tensorValToTensorLogical outDims tyVal hy ch r col = if applyNorm then neNorm v else v

@[expose] def TransposeSatisfied (cEnv : Env UInt16) (cIn cOut : ValueId)
    (inDims outDims : TensorDims) (perm : Array Nat) : Prop :=
  ∃ (txVal tyVal : TensorVal UInt16)
    (hx : logicalToDims? txVal.shape = some inDims)
    (hy : logicalToDims? tyVal.shape = some outDims),
    cEnv cIn = some txVal ∧
    cEnv cOut = some tyVal ∧
    ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      let inC := transposeReadCoord perm ch.val r.val col.val 1
      let inH := transposeReadCoord perm ch.val r.val col.val 2
      let inW := transposeReadCoord perm ch.val r.val col.val 3
      tensorValToTensorLogical outDims tyVal hy ch r col =
        if hc : inC < inDims.c ∧ inH < inDims.h ∧ inW < inDims.w then
          tensorValToTensorLogical inDims txVal hx ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨inW, hc.2.2⟩
        else 0x0000

@[expose] def MatmulTrSatisfied (cEnv : Env UInt16) (cIn cOut : ValueId) (heads rows cols : Nat) : Prop :=
  ∃ (hPos : 0 < heads ∧ 0 < rows ∧ 0 < cols)
    (txVal tyVal : TensorVal UInt16)
    (hx : logicalToDims? txVal.shape = some { c := heads * rows, h := 1, w := cols })
    (hy : logicalToDims? tyVal.shape = some { c := heads * cols, h := 1, w := rows }),
    cEnv cIn = some txVal ∧
    cEnv cOut = some tyVal ∧
    ∀ (outCh : Fin (heads * cols)) (r : Fin 1) (outW : Fin rows),
      let bi := outCh.val / cols
      let ci := outCh.val % cols
      let ri := outW.val
      have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads cols ▸ (outCh.isLt : outCh.val < heads * cols))
      have hci : ci < cols := Nat.mod_lt _ hPos.2.2
      have hri : ri < rows := outW.isLt
      have hInCh : bi * rows + ri < heads * rows :=
        calc bi * rows + ri < bi * rows + rows := Nat.add_lt_add_left hri _
          _ = (bi + 1) * rows := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * rows := Nat.mul_le_mul_right rows hbi
      tensorValToTensorLogical { c := heads * cols, h := 1, w := rows } tyVal hy outCh r outW =
        neNorm (tensorValToTensorLogical { c := heads * rows, h := 1, w := cols } txVal hx
          ⟨bi * rows + ri, hInCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ci, hci⟩)

@[expose] def NeMatmulSatisfied (cEnv : Env UInt16) (cA cB cOut : ValueId)
    (heads m k n m0 totalM : Nat) (scaleBits : UInt16) : Prop :=
  ∃ (hPos : 0 < heads ∧ 0 < m ∧ m0 + m ≤ totalM)
    (taVal tbVal tyVal : TensorVal UInt16)
    (ha : logicalToDims? taVal.shape = some { c := heads * totalM, h := 1, w := k })
    (hb : logicalToDims? tbVal.shape = some { c := heads * k, h := 1, w := n })
    (hy : logicalToDims? tyVal.shape = some { c := heads * m, h := 1, w := n }),
    cEnv cA = some taVal ∧
    cEnv cB = some tbVal ∧
    cEnv cOut = some tyVal ∧
    ∀ (outCh : Fin (heads * m)) (r : Fin 1) (ni : Fin n),
      let bi := outCh.val / m
      let mi := outCh.val % m
      have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads m ▸ (outCh.isLt : outCh.val < heads * m))
      have hmi : mi < m := Nat.mod_lt _ hPos.2.1
      have hm0mi : m0 + mi < totalM := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hmi m0) hPos.2.2
      have hACh : bi * totalM + (m0 + mi) < heads * totalM :=
        calc bi * totalM + (m0 + mi) < bi * totalM + totalM := Nat.add_lt_add_left hm0mi _
          _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * totalM := Nat.mul_le_mul_right totalM hbi
      tensorValToTensorLogical { c := heads * m, h := 1, w := n } tyVal hy outCh r ni =
        evalNeMatmulCell k scaleBits
          (fun ki =>
            if hki : ki < k then
              tensorValToTensorLogical { c := heads * totalM, h := 1, w := k } taVal ha
                ⟨bi * totalM + (m0 + mi), hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩
            else 0x0000)
          (fun ki =>
            if hki : ki < k then
              have hBCh : bi * k + ki < heads * k :=
                calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                  _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                  _ ≤ heads * k := Nat.mul_le_mul_right k hbi
              tensorValToTensorLogical { c := heads * k, h := 1, w := n } tbVal hb
                ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
            else 0x0000)

@[expose] def MatmulJoinSatisfied (cEnv : Env UInt16) (cInIds : List ValueId) (cOut : ValueId)
    (heads totalM n : Nat) (sliceMs : List Nat) : Prop :=
  ∃ (_hTotPos : 0 < totalM)
    (tyVal : TensorVal UInt16)
    (hy : logicalToDims? tyVal.shape = some { c := heads * totalM, h := 1, w := n })
    (ts : List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n })),
    cEnv cOut = some tyVal ∧
    CoreMatmulJoinInputs cEnv heads n cInIds sliceMs ts ∧
    ∀ (outCh : Fin (heads * totalM)) (r : Fin 1) (ni : Fin n),
      tensorValToTensorLogical { c := heads * totalM, h := 1, w := n } tyVal hy outCh r ni =
        evalMatmulJoinPixel heads n ts (outCh.val / totalM) (outCh.val % totalM) ni

-- ============================================================================
-- 4. Semantic Equivalence of `evalReshape` and `evalTranspose`
-- ============================================================================

theorem flatIdx4D_recomb (d : TensorDims) (hPos : 0 < d.c ∧ 0 < d.h ∧ 0 < d.w)
    {flat : Nat} (hLt : flat < d.c * (d.h * d.w)) :
    flatIdx4D d (flat / (d.h * d.w)) ((flat % (d.h * d.w)) / d.w) ((flat % (d.h * d.w)) % d.w) = flat := by
  have _ := hPos; have _ := hLt
  unfold flatIdx4D
  have h1 : (flat % (d.h * d.w)) / d.w * d.w + (flat % (d.h * d.w)) % d.w = flat % (d.h * d.w) := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have h2 : flat / (d.h * d.w) * (d.h * d.w) + flat % (d.h * d.w) = flat := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  omega

theorem evalReshape_pixel_eq
    {inDims outDims : TensorDims} {targetShape : Array Nat}
    {txVal tyVal : TensorVal UInt16}
    (hInPos : 0 < inDims.c ∧ 0 < inDims.h ∧ 0 < inDims.w)
    (hCount : inDims.c * inDims.h * inDims.w = outDims.c * outDims.h * outDims.w)
    (hx : logicalToDims? txVal.shape = some inDims)
    (hy : logicalToDims? tyVal.shape = some outDims)
    (hEv : evalReshape targetShape txVal = some tyVal)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    let flat := (ch.val * outDims.h + r.val) * outDims.w + col.val
    let inHw := inDims.h * inDims.w
    have hInHwPos : 0 < inHw := Nat.mul_pos hInPos.2.1 hInPos.2.2
    have hFlatLt : flat < inDims.c * inHw := by
      have hA : ch.val * outDims.h + r.val < outDims.c * outDims.h := by
        have h2 : (ch.val + 1) * outDims.h ≤ outDims.c * outDims.h := Nat.mul_le_mul_right _ ch.isLt
        rw [Nat.add_mul, Nat.one_mul] at h2; omega
      have hB : (ch.val * outDims.h + r.val + 1) * outDims.w ≤ outDims.c * outDims.h * outDims.w :=
        Nat.mul_le_mul_right _ hA
      rw [Nat.add_mul, Nat.one_mul] at hB
      have hcol := col.isLt
      have hAssoc : inDims.c * inHw = inDims.c * inDims.h * inDims.w := (Nat.mul_assoc ..).symm
      omega
    tensorValToTensorLogical outDims tyVal hy ch r col =
      tensorValToTensorLogical inDims txVal hx
        ⟨flat / inHw, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
        ⟨(flat % inHw) / inDims.w, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact Nat.mod_lt _ hInHwPos)⟩
        ⟨(flat % inHw) % inDims.w, Nat.mod_lt _ hInPos.2.2⟩ := by
  unfold evalReshape at hEv
  split at hEv
  · split at hEv
    · simp only [Option.some.injEq] at hEv; subst hEv
      dsimp only [tensorValToTensorLogical]; congr 1; apply Fin.ext; dsimp only
      have hFlatEq : flatIdx4D outDims ch.val r.val col.val =
          (ch.val * outDims.h + r.val) * outDims.w + col.val := by
        unfold flatIdx4D; rw [Nat.add_mul, Nat.mul_assoc]
      have hFlatLt : (ch.val * outDims.h + r.val) * outDims.w + col.val < inDims.c * (inDims.h * inDims.w) := by
        rw [← Nat.mul_assoc, hCount]; exact flat2d_lt (flat2d_lt ch.isLt r.isLt) col.isLt
      rw [hFlatEq, flatIdx4D_recomb inDims hInPos hFlatLt]
    · cases hEv
  · cases hEv

private theorem unflatten_flatIdx4D_mv (d : TensorDims) (ch : Fin d.c) (r : Fin d.h) (col : Fin d.w) :
    unflatten [1, d.c, d.h, d.w] (flatIdx4D d ch.val r.val col.val) = [0, ch.val, r.val, col.val] := by
  have hidxLt : flatIdx4D d ch.val r.val col.val < d.c * (d.h * d.w) := by
    simpa [shapeProd, Nat.one_mul, Nat.mul_one] using flatIdx4D_lt d ch r col
  have hremLt := flat2d_lt r.isLt col.isLt
  have hflatEq : flatIdx4D d ch.val r.val col.val = ch.val * (d.h * d.w) + (r.val * d.w + col.val) := by
    unfold flatIdx4D; rw [Nat.add_assoc]
  simp only [unflatten, shapeProd, Nat.mul_one, Nat.div_eq_of_lt hidxLt, Nat.mod_eq_of_lt hidxLt]
  rw [hflatEq]
  simp only [flat2d_div hremLt, flat2d_mod hremLt, flat2d_div col.isLt, flat2d_mod col.isLt, Nat.div_one]

theorem unflatten_flatIdx4D_3d_mv {h0 r0 c0 : Nat} (bi : Fin h0) (ri : Fin r0) (ci : Fin c0) :
    unflatten [h0, r0, c0] (flatIdx4D { c := h0 * r0, h := 1, w := c0 } (bi.val * r0 + ri.val) 0 ci.val) =
      [bi.val, ri.val, ci.val] := by
  have hremLt := flat2d_lt ri.isLt ci.isLt
  have hFlatEq : flatIdx4D { c := h0 * r0, h := 1, w := c0 } (bi.val * r0 + ri.val) 0 ci.val =
      bi.val * (r0 * c0) + (ri.val * c0 + ci.val) := by
    unfold flatIdx4D; dsimp only
    rw [Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
  simp only [unflatten, shapeProd, Nat.mul_one, hFlatEq,
    flat2d_div hremLt, flat2d_mod hremLt, flat2d_div ci.isLt, flat2d_mod ci.isLt, Nat.div_one]

theorem unflatten_flatIdx4D_2d_mv {c0 : Nat} (ci : Fin c0) :
    unflatten [1, c0] (flatIdx4D { c := c0, h := 1, w := 1 } ci.val 0 0) = [0, ci.val] := by
  have hFlat : flatIdx4D { c := c0, h := 1, w := 1 } ci.val 0 0 = ci.val := by simp [flatIdx4D]
  rw [hFlat]
  simp [unflatten, shapeProd, Nat.div_eq_of_lt ci.isLt, Nat.mod_eq_of_lt ci.isLt]

private theorem evalTranspose_pixel_general
    {inDims outDims : TensorDims} {perm : Array Nat} {txVal tyVal : TensorVal UInt16}
    (hxL : logicalToDims? txVal.shape = some inDims)
    (hyL : logicalToDims? tyVal.shape = some outDims)
    (hEv : evalTranspose perm txVal = some tyVal)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w)
    (outCoords inCoords : List Nat)
    (hUnf : unflatten tyVal.shape (flatIdx4D outDims ch.val r.val col.val) = outCoords)
    (hMap : (List.range txVal.shape.length).map (fun a => outCoords.getD ((invPerm perm).getD a 0) 0) = inCoords)
    (inCh : Fin inDims.c) (inR : Fin inDims.h) (inCol : Fin inDims.w)
    (hFlat : flatIndex txVal.shape inCoords = flatIdx4D inDims inCh.val inR.val inCol.val) :
    tensorValToTensorLogical outDims tyVal hyL ch r col =
      tensorValToTensorLogical inDims txVal hxL inCh inR inCol := by
  unfold evalTranspose at hEv
  split at hEv
  · dsimp only at hEv
    split at hEv
    · simp only [Option.some.injEq] at hEv; subst hEv
      have hFlt : flatIndex txVal.shape inCoords < shapeProd txVal.shape :=
        hFlat ▸ flatIdx4D_lt_of_logicalToDims hxL inCh inR inCol
      dsimp only [tensorValToTensorLogical]
      rw [hUnf, hMap]
      simp only [hFlt, ↓reduceDIte]
      congr 1; exact Fin.ext hFlat
    · cases hEv
  · cases hEv

theorem evalTranspose_pixel_eq
    {inDims outDims : TensorDims} {perm : Array Nat}
    {txVal tyVal : TensorVal UInt16}
    (hx : txVal.shape = [1, inDims.c, inDims.h, inDims.w])
    (hy : tyVal.shape = [1, outDims.c, outDims.h, outDims.w])
    (hxL : logicalToDims? txVal.shape = some inDims)
    (hyL : logicalToDims? tyVal.shape = some outDims)
    (hSz : perm.size = 4) (h0 : perm[0]! = 0) (hV : isValidPerm perm = true)
    (hOutC : outDims.c = dimAt inDims perm[1]!)
    (hOutH : outDims.h = dimAt inDims perm[2]!)
    (hOutW : outDims.w = dimAt inDims perm[3]!)
    (hEv : evalTranspose perm txVal = some tyVal)
    (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w) :
    let inC := transposeReadCoord perm ch.val r.val col.val 1
    let inH := transposeReadCoord perm ch.val r.val col.val 2
    let inW := transposeReadCoord perm ch.val r.val col.val 3
    tensorValToTensorLogical outDims tyVal hyL ch r col =
      if hc : inC < inDims.c ∧ inH < inDims.h ∧ inW < inDims.w then
        tensorValToTensorLogical inDims txVal hxL ⟨inC, hc.1⟩ ⟨inH, hc.2.1⟩ ⟨inW, hc.2.2⟩
      else 0x0000 := by
  have hCases := validPerm4_cases_mv hSz h0 hV
  have hBounds : transposeReadCoord perm ch.val r.val col.val 1 < inDims.c ∧
      transposeReadCoord perm ch.val r.val col.val 2 < inDims.h ∧
      transposeReadCoord perm ch.val r.val col.val 3 < inDims.w := by
    have := ch.isLt; have := r.isLt; have := col.isLt
    rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp [dimAt, transposeReadCoord] at hOutC hOutH hOutW ⊢; omega
  simp only [hBounds, and_self, ↓reduceDIte]
  exact evalTranspose_pixel_general hxL hyL hEv ch r col
    [0, ch.val, r.val, col.val]
    [0, transposeReadCoord perm ch.val r.val col.val 1,
        transposeReadCoord perm ch.val r.val col.val 2,
        transposeReadCoord perm ch.val r.val col.val 3]
    (by rw [hy]; exact unflatten_flatIdx4D_mv outDims ch r col)
    (by rw [hx]; rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)
    ⟨_, hBounds.1⟩ ⟨_, hBounds.2.1⟩ ⟨_, hBounds.2.2⟩
    (by rw [hx]; simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
        rw [Nat.add_assoc])

theorem evalTranspose_2d_id_pixel_eq
    {c0 : Nat} {txVal tyVal : TensorVal UInt16}
    (hx : txVal.shape = [1, c0]) (hy : tyVal.shape = [1, c0])
    (hxL : logicalToDims? txVal.shape = some { c := c0, h := 1, w := 1 })
    (hyL : logicalToDims? tyVal.shape = some { c := c0, h := 1, w := 1 })
    (hEv : evalTranspose #[0, 1] txVal = some tyVal)
    (ch : Fin c0) (r : Fin 1) (col : Fin 1) :
    tensorValToTensorLogical { c := c0, h := 1, w := 1 } tyVal hyL ch r col =
      tensorValToTensorLogical { c := c0, h := 1, w := 1 } txVal hxL ch r col := by
  have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
  have hcol0 : col.val = 0 := Nat.lt_one_iff.mp col.isLt
  exact evalTranspose_pixel_general hxL hyL hEv ch r col [0, ch.val] [0, ch.val]
    (by rw [hy, hr0, hcol0]; exact unflatten_flatIdx4D_2d_mv ch)
    (by rw [hx]; rfl) ch r col
    (by rw [hx, hr0, hcol0]; simp [flatIndex, shapeProd, flatIdx4D])

theorem evalTranspose_3d_id_pixel_eq
    {h0 r0 c0 : Nat} {txVal tyVal : TensorVal UInt16}
    (hx : txVal.shape = [h0, r0, c0]) (hy : tyVal.shape = [h0, r0, c0])
    (hxL : logicalToDims? txVal.shape = some { c := h0 * r0, h := 1, w := c0 })
    (hyL : logicalToDims? tyVal.shape = some { c := h0 * r0, h := 1, w := c0 })
    (hEv : evalTranspose #[0, 1, 2] txVal = some tyVal)
    (ch : Fin (h0 * r0)) (r : Fin 1) (col : Fin c0) :
    tensorValToTensorLogical { c := h0 * r0, h := 1, w := c0 } tyVal hyL ch r col =
      tensorValToTensorLogical { c := h0 * r0, h := 1, w := c0 } txVal hxL ch r col := by
  have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
  have hRPos : 0 < r0 := Nat.pos_of_ne_zero fun h => by have := ch.isLt; simp [h] at this
  have hRec : ch.val / r0 * r0 + ch.val % r0 = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
  exact evalTranspose_pixel_general hxL hyL hEv ch r col
    [ch.val / r0, ch.val % r0, col.val] [ch.val / r0, ch.val % r0, col.val]
    (by rw [hy, hr0]; have h0' := unflatten_flatIdx4D_3d_mv ⟨ch.val / r0, mul_div_lt ch.isLt⟩ ⟨ch.val % r0, Nat.mod_lt _ hRPos⟩ col; rwa [hRec] at h0')
    (by rw [hx]; rfl) ch r col
    (by rw [hx, hr0]; simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
        rw [← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.add_mul, hRec])

theorem evalTranspose_3d_021_pixel_eq
    {h0 r0 c0 : Nat} {txVal tyVal : TensorVal UInt16}
    (hx : txVal.shape = [h0, r0, c0]) (hy : tyVal.shape = [h0, c0, r0])
    (hxL : logicalToDims? txVal.shape = some { c := h0 * r0, h := 1, w := c0 })
    (hyL : logicalToDims? tyVal.shape = some { c := h0 * c0, h := 1, w := r0 })
    (hEv : evalTranspose #[0, 2, 1] txVal = some tyVal)
    (bi : Fin h0) (ci : Fin c0) (ri : Fin r0) :
    have hOutCh : bi.val * c0 + ci.val < h0 * c0 :=
      calc bi.val * c0 + ci.val < bi.val * c0 + c0 := Nat.add_lt_add_left ci.isLt _
        _ = (bi.val + 1) * c0 := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ h0 * c0 := Nat.mul_le_mul_right c0 bi.isLt
    have hInCh : bi.val * r0 + ri.val < h0 * r0 :=
      calc bi.val * r0 + ri.val < bi.val * r0 + r0 := Nat.add_lt_add_left ri.isLt _
        _ = (bi.val + 1) * r0 := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ h0 * r0 := Nat.mul_le_mul_right r0 bi.isLt
    tensorValToTensorLogical { c := h0 * c0, h := 1, w := r0 } tyVal hyL ⟨bi.val * c0 + ci.val, hOutCh⟩ ⟨0, Nat.zero_lt_one⟩ ri =
      tensorValToTensorLogical { c := h0 * r0, h := 1, w := c0 } txVal hxL ⟨bi.val * r0 + ri.val, hInCh⟩ ⟨0, Nat.zero_lt_one⟩ ci :=
  evalTranspose_pixel_general hxL hyL hEv ⟨bi.val * c0 + ci.val, flat2d_lt bi.isLt ci.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ri
    [bi.val, ci.val, ri.val] [bi.val, ri.val, ci.val]
    (by rw [hy]; exact unflatten_flatIdx4D_3d_mv bi ci ri)
    (by rw [hx]; rfl) ⟨bi.val * r0 + ri.val, flat2d_lt bi.isLt ri.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ci
    (by rw [hx]; simp only [flatIndex, shapeProd, flatIdx4D, Nat.mul_one, Nat.one_mul, Nat.zero_mul, Nat.add_zero]
        rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc])

-- ============================================================================
-- 5. `parseCoreMatmulMode?`, `buildMatmulSliceNodes`, & `buildCoreMatmulDagNodes`
-- ============================================================================

private theorem f16IsFinite_of_not_bad {s : UInt16} {b : Bool}
    (h : ¬((!f16IsFinite s || b) = true)) :
    f16IsFinite s = true := by
  cases hf : f16IsFinite s with | true => rfl | false => simp [hf] at h

theorem parseCoreMatmulMode_props
    {trA trB : Bool} {scaleBits : UInt16} {aD bD outD : TensorDims}
    {is4D : Bool} {heads m k n : Nat}
    (haPos : 0 < aD.c ∧ 0 < aD.h ∧ 0 < aD.w)
    (hbPos : 0 < bD.c ∧ 0 < bD.h ∧ 0 < bD.w)
    (h : parseCoreMatmulMode? trA trB scaleBits aD bD outD = some (is4D, heads, m, k, n)) :
    f16IsFinite scaleBits = true ∧
    0 < heads ∧ 0 < m ∧ 0 < k ∧ 0 < n ∧
    (let rA := if trA then k else m
     let cA := if trA then m else k
     let rB := if trB then n else k
     let cB := if trB then k else n
     if is4D then
       aD = { c := heads, h := rA, w := cA } ∧
       bD = { c := heads, h := rB, w := cB } ∧
       outD = { c := heads, h := m, w := n }
     else
       aD = { c := heads * rA, h := 1, w := cA } ∧
       bD = { c := heads * rB, h := 1, w := cB } ∧
       outD = { c := heads * m, h := 1, w := n }) := by
  unfold parseCoreMatmulMode? at h
  split at h
  · cases h
  · rename_i hScOk
    have hFin := f16IsFinite_of_not_bad hScOk
    cases htrA : trA <;> cases htrB : trB <;>
      simp only [htrA, htrB, Bool.not_true, Bool.not_false,
        Bool.and_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
    all_goals
      split at h
      · split at h
        · rename_i hCond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
          rcases hCond with ⟨⟨⟨⟨⟨hCab, hKeq⟩, hOc⟩, hOh⟩, hOw⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hHp, _⟩, hMp⟩, _⟩, hKp⟩, _⟩, hNp⟩, _⟩, _⟩, _⟩, _⟩⟩
          refine ⟨hFin, hHp, hMp, hKp, hNp, ?_⟩; cases aD; cases bD; cases outD; simp_all
        · cases h
      · rename_i hNot4D
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hNot4D
        have haH1 : aD.h = 1 := by omega
        have hbH1 : bD.h = 1 := by omega
        split at h
        · rename_i h' m' k' n' hDims
          split at h
          · rename_i hCond
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
            rcases hCond with ⟨⟨⟨hOc, hOh⟩, hOw⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hHp, _⟩, hMp⟩, _⟩, hKp⟩, _⟩, hNp⟩, _⟩, _⟩, _⟩, _⟩⟩
            split at hDims
            · rename_i hD1
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hD1
              first
              | (split at hDims
                 · rename_i hD2
                   simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hD2
                   have hBcEq : bD.c / aD.w * aD.w = bD.c := by
                     have := Nat.div_add_mod bD.c aD.w; rw [hD1.2, Nat.add_zero] at this; rwa [Nat.mul_comm]
                   have hAcEq : bD.c / aD.w * (aD.c / (bD.c / aD.w)) = aD.c := by
                     have := Nat.div_add_mod aD.c (bD.c / aD.w); rw [hD2.2, Nat.add_zero] at this; exact this
                   simp only [Option.some.injEq, Prod.mk.injEq] at hDims
                   rcases hDims with ⟨rfl, rfl, rfl, rfl⟩
                   refine ⟨hFin, hHp, hMp, hKp, hNp, ?_⟩; cases aD; cases bD; cases outD; simp_all
                 · cases hDims)
              | (simp only [Option.some.injEq, Prod.mk.injEq] at hDims
                 rcases hDims with ⟨rfl, rfl, rfl, rfl⟩
                 refine ⟨hFin, hHp, hMp, hKp, hNp, ?_⟩; cases aD; cases bD; cases outD; simp_all)
            · cases hDims
          · cases h
        · cases h

theorem parseCoreMatmulModeLogical_props
    {trA trB : Bool} {scaleBits : UInt16} {aSh bSh outSh : List Nat} {aD bD outD : TensorDims}
    {is4D : Bool} {heads m k n : Nat}
    (haPos : 0 < aD.c ∧ 0 < aD.h ∧ 0 < aD.w)
    (hbPos : 0 < bD.c ∧ 0 < bD.h ∧ 0 < bD.w)
    (h : parseCoreMatmulModeLogical? trA trB scaleBits aSh bSh outSh aD bD outD = some (is4D, heads, m, k, n)) :
    f16IsFinite scaleBits = true ∧
    0 < heads ∧ 0 < m ∧ 0 < k ∧ 0 < n ∧
    (let rA := if trA then k else m
     let cA := if trA then m else k
     let rB := if trB then n else k
     let cB := if trB then k else n
     if is4D then
       aD = { c := heads, h := rA, w := cA } ∧
       bD = { c := heads, h := rB, w := cB } ∧
       outD = { c := heads, h := m, w := n }
     else
       aD = { c := heads * rA, h := 1, w := cA } ∧
       bD = { c := heads * rB, h := 1, w := cB } ∧
       outD = { c := heads * m, h := 1, w := n }) := by
  unfold parseCoreMatmulModeLogical? at h
  split at h
  · cases h
  · rename_i hScOk
    have hFin := f16IsFinite_of_not_bad hScOk
    split at h
    · cases trA <;> cases trB <;> (
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i hCond
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
          rcases hCond with ⟨⟨⟨⟨⟨⟨⟨⟨hHab, hKeq⟩, hOh⟩, hOm⟩, hOn⟩, haD⟩, hbD⟩, houtD⟩,
            ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hHp, _⟩, hMp⟩, _⟩, hKp⟩, _⟩, hNp⟩, _⟩, _⟩, _⟩, _⟩⟩
          have haD' := tensorDims_eq_of_beq haD
          have hbD' := tensorDims_eq_of_beq hbD
          have houtD' := tensorDims_eq_of_beq houtD
          exact ⟨hFin, hHp, hMp, hKp, hNp, by simp_all⟩
        · cases h)
    · exact parseCoreMatmulMode_props haPos hbPos h
    · cases h

/-- Satisfaction predicate for the 4 node kinds emitted by `buildCoreMatmulDagNodes`. -/
@[expose] def MatmulSubNodeSatisfied (cEnv : Env UInt16) : DagAneNode → Prop
  | .reshape cIn cOut inD outD an => ReshapeSatisfied cEnv cIn cOut inD outD an
  | .matmulTr cIn cOut h r c => MatmulTrSatisfied cEnv cIn cOut h r c
  | .neMatmul cA cB cOut h m k n m0 tot sc => NeMatmulSatisfied cEnv cA cB cOut h m k n m0 tot sc
  | .matmulJoin cIns cOut h tot n ms => MatmulJoinSatisfied cEnv cIns cOut h tot n ms
  | _ => False

theorem matmulSubNodeSatisfied_of_agree {cEnv1 cEnv2 : Env UInt16} {cn : DagAneNode}
    (hsat : MatmulSubNodeSatisfied cEnv1 cn)
    (hOut : cEnv2 cn.outId = cEnv1 cn.outId)
    (hIn : ∀ v ∈ cn.inIds, cEnv2 v = cEnv1 v) :
    MatmulSubNodeSatisfied cEnv2 cn := by
  cases cn with
  | reshape cIn cOut inD outD an =>
    dsimp only [DagAneNode.outId] at hOut
    rcases hsat with ⟨hp, hc, tx, ty, hx, hy, h1, h2, heq⟩
    exact ⟨hp, hc, tx, ty, hx, hy, by rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1, by rw [hOut]; exact h2, heq⟩
  | matmulTr cIn cOut h r c =>
    dsimp only [DagAneNode.outId] at hOut
    rcases hsat with ⟨hp, tx, ty, hx, hy, h1, h2, heq⟩
    exact ⟨hp, tx, ty, hx, hy, by rw [hIn cIn (by simp [DagAneNode.inIds])]; exact h1, by rw [hOut]; exact h2, heq⟩
  | neMatmul cA cB cOut h m k n m0 tot sc =>
    dsimp only [DagAneNode.outId] at hOut
    rcases hsat with ⟨hp, ta, tb, ty, ha, hb, hy, h1, h2, h3, heq⟩
    exact ⟨hp, ta, tb, ty, ha, hb, hy,
      by rw [hIn cA (by simp [DagAneNode.inIds])]; exact h1,
      by rw [hIn cB (by simp [DagAneNode.inIds])]; exact h2,
      by rw [hOut]; exact h3, heq⟩
  | matmulJoin cIns cOut h tot n ms =>
    dsimp only [DagAneNode.outId] at hOut
    rcases hsat with ⟨hp, ty, hy, ts, h1, h2, heq⟩
    exact ⟨hp, ty, hy, ts, by rw [hOut]; exact h1, coreMatmulJoinInputs_of_agree h2 hIn, heq⟩
  | _ => exact False.elim hsat

private theorem evalNeMatmulCell_congr_mv {k : Nat} {sc : UInt16}
    {a1 a2 b1 b2 : Nat → UInt16}
    (ha : ∀ ki < k, a1 ki = a2 ki) (hb : ∀ ki < k, b1 ki = b2 ki) :
    evalNeMatmulCell k sc a1 b1 = evalNeMatmulCell k sc a2 b2 := by
  unfold evalNeMatmulCell
  have hFold : ∀ (l : List Nat) (acc : MacAcc), (∀ ki ∈ l, ki < k) →
      l.foldl (fun a ki => macAdd a (macProd (a1 ki) (b1 ki))) acc =
      l.foldl (fun a ki => macAdd a (macProd (a2 ki) (b2 ki))) acc := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro acc hlt
      simp only [List.foldl_cons]
      have hx := hlt x (List.mem_cons_self ..)
      rw [ha x hx, hb x hx]
      exact ih _ (fun y hy => hlt y (List.mem_cons_of_mem _ hy))
  rw [hFold (List.range k) { val := 0, posInf := false, negInf := false } (fun _ => List.mem_range.mp)]

private theorem envSet_ne {env : Env UInt16} {k v : Nat} {val : TensorVal UInt16} (h : v ≠ k) :
    Env.set env k val v = env v := by
  simp [Env.set, beq_false_of_ne h]

private theorem envSet_eq {env : Env UInt16} {k : Nat} {val : TensorVal UInt16} :
    Env.set env k val k = some val := by
  simp [Env.set]

/-- Soundness of `buildMatmulSliceNodes`: constructs an extended environment on `[nextId, nextId + rem)`
    satisfying every slice `.neMatmul` node and producing `CoreMatmulJoinInputs` whose
    `evalMatmulJoinPixel` matches the full matmul tensor on `[si * 16, min totalM ((si + rem) * 16))`. -/
theorem buildMatmulSliceNodes_sound
    {curA curB : Nat} {heads totalM k n : Nat} {scaleBits : UInt16}
    {taVal tbVal : TensorVal UInt16}
    (hPos : 0 < heads ∧ 0 < totalM ∧ 0 < k ∧ 0 < n)
    (ha : logicalToDims? taVal.shape = some { c := heads * totalM, h := 1, w := k })
    (hb : logicalToDims? tbVal.shape = some { c := heads * k, h := 1, w := n }) :
    let ta := tensorValToTensorLogical { c := heads * totalM, h := 1, w := k } taVal ha
    let tb := tensorValToTensorLogical { c := heads * k, h := 1, w := n } tbVal hb
    let fullT (bi row : Nat) (ni : Fin n) : UInt16 :=
      if h : bi < heads ∧ row < totalM then
        have hACh : bi * totalM + row < heads * totalM :=
          calc bi * totalM + row < bi * totalM + totalM := Nat.add_lt_add_left h.2 _
            _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ heads * totalM := Nat.mul_le_mul_right totalM h.1
        evalNeMatmulCell k scaleBits
          (fun ki => if hki : ki < k then ta ⟨bi * totalM + row, hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
          (fun ki => if hki : ki < k then
            have hBCh : bi * k + ki < heads * k :=
              calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ heads * k := Nat.mul_le_mul_right k h.1
            tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
          else 0x0000)
      else 0x0000
    ∀ (rem si nextId : Nat) (cEnv0 : Env UInt16),
      curA < nextId → curB < nextId →
      cEnv0 curA = some taVal → cEnv0 curB = some tbVal →
      (rem = 0 ∨ (si + rem - 1) * 16 < totalM) →
      let res := buildMatmulSliceNodes curA curB heads totalM k n scaleBits si rem nextId
      res.2.2.2 = nextId + rem ∧
      (∀ v ∈ res.2.1, nextId ≤ v ∧ v < nextId + rem) ∧
      ∃ (cEnv1 : Env UInt16) (ts : List ((mi : Nat) × Tensor UInt16 { c := heads * mi, h := 1, w := n })),
        (∀ v < nextId, cEnv1 v = cEnv0 v) ∧
        (∀ cn ∈ res.1,
          MatmulSubNodeSatisfied cEnv1 cn ∧
          nextId ≤ cn.outId ∧ cn.outId < nextId + rem ∧
          cn.inIds = [curA, curB]) ∧
        CoreMatmulJoinInputs cEnv1 heads n res.2.1 res.2.2.1 ts ∧
        (∀ (bi : Fin heads) (remM : Nat) (ni : Fin n),
          si * 16 + remM < totalM → remM < rem * 16 →
          evalMatmulJoinPixel heads n ts bi.val remM ni = fullT bi.val (si * 16 + remM) ni) := by
  intro ta tb fullT rem
  induction rem with
  | zero =>
    intro si nextId cEnv0 _ _ _ _ _
    refine ⟨by simp [buildMatmulSliceNodes], (fun _ hm => by cases hm), cEnv0, [],
      (fun _ _ => rfl), (fun _ hm => by cases hm), trivial, (fun _ _ _ _ hlt => by omega)⟩
  | succ rem' ih =>
    intro si nextId cEnv0 hALt hBLt hAEnv hBEnv hLim
    have hM0Lt : si * 16 < totalM := by
      rcases hLim with h0 | hlt
      · omega
      · exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right 16 (by omega)) hlt
    let m0 := si * 16
    let mi := min 16 (totalM - m0)
    have hmiPos : 0 < mi := by dsimp only [mi]; omega
    have hmiBound : m0 + mi ≤ totalM := by dsimp only [mi]; omega
    let sliceT : Tensor UInt16 { c := heads * mi, h := 1, w := n } := fun outCh _ ni =>
      let bi := outCh.val / mi
      let mi' := outCh.val % mi
      have hbi : bi < heads := mul_div_lt outCh.isLt
      have hmi' : mi' < mi := Nat.mod_lt _ hmiPos
      evalNeMatmulCell k scaleBits
        (fun ki => if hki : ki < k then ta ⟨bi * totalM + (m0 + mi'), flat2d_lt hbi (by omega)⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
        (fun ki => if hki : ki < k then tb ⟨bi * k + ki, flat2d_lt hbi hki⟩ ⟨0, Nat.zero_lt_one⟩ ni else 0x0000)
    have hSlicePos : 0 < heads * mi ∧ 0 < 1 ∧ 0 < n := ⟨Nat.mul_pos hPos.1 hmiPos, Nat.zero_lt_one, hPos.2.2.2⟩
    let tvSlice := tensorToTensorVal { c := heads * mi, h := 1, w := n } sliceT
    have htvSliceLog : logicalToDims? tvSlice.shape = some { c := heads * mi, h := 1, w := n } :=
      logicalToDims_of_4D hSlicePos
    let cEnvMid := Env.set cEnv0 nextId tvSlice
    have hAMid : cEnvMid curA = some taVal := by dsimp only [cEnvMid]; rw [envSet_ne (by omega)]; exact hAEnv
    have hBMid : cEnvMid curB = some tbVal := by dsimp only [cEnvMid]; rw [envSet_ne (by omega)]; exact hBEnv
    have hLimRest : rem' = 0 ∨ (si + 1 + rem' - 1) * 16 < totalM := by
      cases rem' with
      | zero => exact Or.inl rfl
      | succ r'' =>
        rcases hLim with h0 | hlt
        · omega
        · exact Or.inr (show si + 1 + (r'' + 1) - 1 = si + (r'' + 1 + 1) - 1 by omega ▸ hlt)
    obtain ⟨hNidRest, hIdsRest, cEnv1, tsRest, hPresRest, hNodesRest, hJoinRest, hPixRest⟩ :=
      ih (si + 1) (nextId + 1) cEnvMid (by omega) (by omega) hAMid hBMid hLimRest
    have hSelfEnv : cEnv1 nextId = some tvSlice := by rw [hPresRest nextId (Nat.lt_succ_self _)]; exact envSet_eq
    have hAEnv1 : cEnv1 curA = some taVal := by rw [hPresRest curA (by omega)]; exact hAMid
    have hBEnv1 : cEnv1 curB = some tbVal := by rw [hPresRest curB (by omega)]; exact hBMid
    dsimp only [buildMatmulSliceNodes]
    have hAddEq : nextId + 1 + rem' = nextId + (rem' + 1) := by omega
    refine ⟨by rw [hNidRest, hAddEq], ?_, cEnv1, ⟨mi, sliceT⟩ :: tsRest, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _)⟩
      · have hR := hIdsRest v hv'
        exact ⟨Nat.le_trans (Nat.le_succ _) hR.1, hAddEq ▸ hR.2⟩
    · intro v hv; rw [hPresRest v (by omega)]; exact envSet_ne (by omega)
    · intro cn hcn
      rcases List.mem_cons.mp hcn with rfl | hcn'
      · refine ⟨⟨⟨hPos.1, hmiPos, hmiBound⟩, taVal, tbVal, tvSlice, ha, hb, htvSliceLog, hAEnv1, hBEnv1, hSelfEnv,
            fun _ _ _ => by rw [tensorValToTensorLogical_tensorToTensorVal _ hSlicePos]⟩,
          Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos _), rfl⟩
      · have ⟨hsat, hlo, hhi, hins⟩ := hNodesRest cn hcn'
        exact ⟨hsat, Nat.le_trans (Nat.le_succ _) hlo, hAddEq ▸ hhi, hins⟩
    · exact ⟨rfl, ⟨tvSlice, htvSliceLog, hSelfEnv, fun _ _ _ => by rw [tensorValToTensorLogical_tensorToTensorVal _ hSlicePos]⟩, hJoinRest⟩
    · intro bi remM ni hTotLt hRemLt
      unfold evalMatmulJoinPixel
      by_cases hlt : remM < mi
      · simp only [hlt, bi.isLt, and_self, ↓reduceDIte, sliceT, fullT, hTotLt,
          flat2d_div hlt, flat2d_mod hlt, m0]
      · have hc : ¬(remM < mi ∧ bi.val < heads) := fun h => hlt h.1
        simp only [hc, ↓reduceDIte]
        have hmiEq16 : mi = 16 := by dsimp only [mi]; omega
        simpa [show (si + 1) * 16 + (remM - mi) = si * 16 + remM by omega] using
          hPixRest bi (remM - mi) ni (by omega) (by omega)

-- Private stage helpers for `buildCoreMatmulDagNodes_sound`

private def NodeOk (cEnv : Env UInt16) (nid synthBase aId bId outId : Nat) (cn : DagAneNode) : Prop :=
  MatmulSubNodeSatisfied cEnv cn ∧
  cn.outId < nid ∧ (cn.outId < synthBase → cn.outId = outId) ∧
  (∀ v ∈ cn.inIds, v < nid ∧ (v < synthBase → v = aId ∨ v = bId))

private theorem nodeOk_mono {cEnv1 cEnv2 : Env UInt16} {nid1 nid2 synthBase aId bId outId : Nat}
    {ns : List DagAneNode} (hle : nid1 ≤ nid2) (hAg : ∀ v < nid1, cEnv2 v = cEnv1 v)
    (hAll : ∀ cn ∈ ns, NodeOk cEnv1 nid1 synthBase aId bId outId cn) :
    ∀ cn ∈ ns, NodeOk cEnv2 nid2 synthBase aId bId outId cn := fun cn hcn => by
  have ⟨hsat, hoLt, hoBase, hins⟩ := hAll cn hcn
  exact ⟨matmulSubNodeSatisfied_of_agree hsat (hAg cn.outId hoLt) (fun v hv => hAg v (hins v hv).1),
    Nat.lt_of_lt_of_le hoLt hle, hoBase, fun v hv => ⟨Nat.lt_of_lt_of_le (hins v hv).1 hle, (hins v hv).2⟩⟩

private def rawMatmulIn (is4D : Bool) (rX : Nat) (xDims : TensorDims)
    (tx : Tensor UInt16 xDims) (bi ri ci : Nat) : UInt16 :=
  if is4D then
    if hc : bi < xDims.c ∧ ri < xDims.h ∧ ci < xDims.w then
      tx ⟨bi, hc.1⟩ ⟨ri, hc.2.1⟩ ⟨ci, hc.2.2⟩
    else 0x0000
  else
    if hc : bi * rX + ri < xDims.c ∧ 0 < xDims.h ∧ ci < xDims.w then
      tx ⟨bi * rX + ri, hc.1⟩ ⟨0, hc.2.1⟩ ⟨ci, hc.2.2⟩
    else 0x0000

private theorem packMatmulInput_sound
    {is4D : Bool} {heads rX cX xId nid synthBase aId bId outId : Nat}
    {xDims : TensorDims} {txVal : TensorVal UInt16} {cEnv0 : Env UInt16}
    (hHPos : 0 < heads) (hrPos : 0 < rX) (hcPos : 0 < cX)
    (hxPos : 0 < xDims.c ∧ 0 < xDims.h ∧ 0 < xDims.w)
    (hxSh : logicalToDims? txVal.shape = some xDims)
    (hxMode : if is4D then xDims = { c := heads, h := rX, w := cX } else xDims = { c := heads * rX, h := 1, w := cX })
    (hBaseLe : synthBase ≤ nid) (hxLt : xId < synthBase) (hxIsAB : xId = aId ∨ xId = bId)
    (hxEnv : cEnv0 xId = some txVal) :
    let packFlag := is4D && rX != 1
    let nodes : List DagAneNode :=
      if packFlag then [.reshape xId nid xDims { c := heads * rX, h := 1, w := cX } true] else []
    let curX : Nat := if packFlag then nid else xId
    let nid' : Nat := if packFlag then nid + 1 else nid
    ∃ (cEnv1 : Env UInt16) (tv1 : TensorVal UInt16)
      (hsh1 : logicalToDims? tv1.shape = some { c := heads * rX, h := 1, w := cX }),
      nid ≤ nid' ∧ curX < nid' ∧ (curX < synthBase → curX = xId) ∧
      (∀ v < nid, cEnv1 v = cEnv0 v) ∧
      cEnv1 curX = some tv1 ∧
      (∀ (ch : Fin (heads * rX)) (r : Fin 1) (ci : Fin cX),
        tensorValToTensorLogical { c := heads * rX, h := 1, w := cX } tv1 hsh1 ch r ci =
          let v := rawMatmulIn is4D rX xDims (tensorValToTensorLogical xDims txVal hxSh) (ch.val / rX) (ch.val % rX) ci.val
          if packFlag then neNorm v else v) ∧
      (∀ cn ∈ nodes, NodeOk cEnv1 nid' synthBase aId bId outId cn) := by
  intro packFlag nodes curX nid'
  have hPos1 : 0 < heads * rX ∧ 0 < 1 ∧ 0 < cX := ⟨Nat.mul_pos hHPos hrPos, Nat.zero_lt_one, hcPos⟩
  by_cases hP : packFlag = true
  · have h4 : is4D = true := (Bool.and_eq_true .. |>.mp hP).1
    have hxEq : xDims = { c := heads, h := rX, w := cX } := by simpa [h4] using hxMode
    let t1 : Tensor UInt16 { c := heads * rX, h := 1, w := cX } := fun ch _ ci =>
      neNorm (rawMatmulIn is4D rX xDims (tensorValToTensorLogical xDims txVal hxSh) (ch.val / rX) (ch.val % rX) ci.val)
    let tv1 := tensorToTensorVal { c := heads * rX, h := 1, w := cX } t1
    have hsh1 : logicalToDims? tv1.shape = some { c := heads * rX, h := 1, w := cX } := logicalToDims_of_4D hPos1
    let cEnv1 := Env.set cEnv0 nid tv1
    refine ⟨cEnv1, tv1, hsh1, by simp [nid', hP], by simp [curX, nid', hP],
      fun hc => by simp [curX, hP] at hc; omega,
      fun v hv => envSet_ne (by omega),
      by simp [curX, hP, cEnv1, envSet_eq],
      fun ch r ci => by rw [tensorValToTensorLogical_tensorToTensorVal _ hPos1]; simp [t1, hP],
      fun cn hcn => ?_⟩
    simp only [nodes, hP, ↓reduceIte, List.mem_singleton] at hcn; subst hcn
    refine ⟨⟨hxPos, by rw [hxEq]; simp [Nat.mul_one], txVal, tv1, hxSh, hsh1,
        by dsimp only [cEnv1]; rw [envSet_ne (by omega)]; exact hxEnv,
        by dsimp only [cEnv1]; exact envSet_eq, fun ch r ci => ?_⟩,
      by simp [DagAneNode.outId, nid', hP], fun hc => by dsimp only [DagAneNode.outId] at hc; exact absurd hc (Nat.not_lt_of_ge hBaseLe),
      fun v hv => by simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv
                     exact ⟨by dsimp only [nid']; simp only [hP, ↓reduceIte]; exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hxLt hBaseLe), fun _ => hxIsAB⟩⟩
    rw [tensorValToTensorLogical_tensorToTensorVal _ hPos1]
    dsimp only [t1, rawMatmulIn]
    have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
    have hFlat : (ch.val * 1 + r.val) * cX + ci.val = ch.val * cX + ci.val := by simp only [hr0, Nat.mul_one, Nat.add_zero]
    have ⟨hDiv1, hMod1⟩ := div_mul_decomp (x := ch.val) hrPos ci.isLt
    have hDiv2 := flat2d_div (a := ch.val % rX) ci.isLt
    have hMod2 := flat2d_mod (a := ch.val % rX) ci.isLt
    have hBnd : ch.val / rX < xDims.c ∧ ch.val % rX < xDims.h ∧ ci.val < xDims.w := by
      rw [hxEq]; exact ⟨mul_div_lt ch.isLt, Nat.mod_lt _ hrPos, ci.isLt⟩
    have hxH : xDims.h = rX := by rw [hxEq]
    have hxW : xDims.w = cX := by rw [hxEq]
    simp only [h4, ↓reduceIte]
    rw [dite_eq_left hBnd]
    simp only [hFlat, hxH, hxW, hDiv1, hMod1, hDiv2, hMod2]
  · have hxEq : xDims = { c := heads * rX, h := 1, w := cX } := by
      cases h4 : is4D with
      | false => simpa [h4] using hxMode
      | true =>
        have hr1 : rX = 1 := by simp [packFlag, h4] at hP; exact hP
        simp only [h4, ↓reduceIte] at hxMode; rw [hxMode, hr1, Nat.mul_one]
    have hsh1 : logicalToDims? txVal.shape = some { c := heads * rX, h := 1, w := cX } := by rw [hxSh, hxEq]
    refine ⟨cEnv0, txVal, hsh1, by simp [nid', hP], by simp [curX, nid', hP]; omega,
      fun _ => by simp [curX, hP], fun _ _ => rfl, by simp [curX, hP, hxEnv], ?_,
      fun cn hcn => by simp [nodes, hP] at hcn⟩
    intro ch r ci
    simp only [hP, rawMatmulIn]
    have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
    cases h4 : is4D with
    | false =>
      have hRec : ch.val / rX * rX + ch.val % rX = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
      have hBnd : ch.val / rX * rX + ch.val % rX < xDims.c ∧ 0 < xDims.h ∧ ci.val < xDims.w := by
        rw [hRec, hxEq]; exact ⟨ch.isLt, Nat.zero_lt_one, ci.isLt⟩
      simp only [Bool.false_eq_true, ↓reduceIte, hBnd, and_self, ↓reduceDIte]
      exact tensorVal_eq_of_dims hxEq.symm hsh1 hxSh hRec.symm hr0 rfl
    | true =>
      have hr1 : rX = 1 := by simp [packFlag, h4] at hP; exact hP
      have hDiv1 : ch.val / rX = ch.val := (congrArg (ch.val / ·) hr1).trans (Nat.div_one _)
      have hMod1 : ch.val % rX = 0 := (congrArg (ch.val % ·) hr1).trans (Nat.mod_one _)
      have hBnd : ch.val / rX < xDims.c ∧ ch.val % rX < xDims.h ∧ ci.val < xDims.w := by
        rw [hxEq, hDiv1, hMod1]; exact ⟨ch.isLt, Nat.zero_lt_one, ci.isLt⟩
      simp only [↓reduceIte, hBnd, and_self, ↓reduceDIte]
      exact tensorVal_eq_of_dims hxEq.symm hsh1 hxSh hDiv1.symm (hr0.trans hMod1.symm) rfl

private theorem trMatmulInput_sound
    {tr packFlag : Bool} {heads outR outC rIn cIn curIn nid synthBase aId bId outId origId : Nat}
    {raw : Nat → Nat → Nat → UInt16}
    {tvIn : TensorVal UInt16} {cEnv0 : Env UInt16}
    (hHPos : 0 < heads) (hRPos : 0 < outR) (hCPos : 0 < outC)
    (hrIn : rIn = if tr then outC else outR) (hcIn : cIn = if tr then outR else outC)
    (hshIn : logicalToDims? tvIn.shape = some { c := heads * rIn, h := 1, w := cIn })
    (hBaseLe : synthBase ≤ nid) (hInLt : curIn < nid) (hInBase : curIn < synthBase → curIn = origId)
    (hOrigAB : origId = aId ∨ origId = bId) (hEnvIn : cEnv0 curIn = some tvIn)
    (hValIn : ∀ (ch : Fin (heads * rIn)) (r : Fin 1) (ci : Fin cIn),
      tensorValToTensorLogical { c := heads * rIn, h := 1, w := cIn } tvIn hshIn ch r ci =
        let v := raw (ch.val / rIn) (ch.val % rIn) ci.val
        if packFlag then neNorm v else v) :
    let nodes : List DagAneNode := if tr then [.matmulTr curIn nid heads outC outR] else []
    let curOut : Nat := if tr then nid else curIn
    let nid' : Nat := if tr then nid + 1 else nid
    ∃ (cEnv1 : Env UInt16) (tvOut : TensorVal UInt16)
      (hshOut : logicalToDims? tvOut.shape = some { c := heads * outR, h := 1, w := outC }),
      nid ≤ nid' ∧ curOut < nid' ∧ (curOut < synthBase → curOut = origId) ∧
      (∀ v < nid, cEnv1 v = cEnv0 v) ∧
      cEnv1 curOut = some tvOut ∧
      (∀ (bi : Fin heads) (ri : Fin outR) (ci : Fin outC),
        tensorValToTensorLogical { c := heads * outR, h := 1, w := outC } tvOut hshOut
          ⟨bi.val * outR + ri.val, flat2d_lt bi.isLt ri.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ci =
          let v := raw bi.val (if tr then ci.val else ri.val) (if tr then ri.val else ci.val)
          if packFlag || tr then neNorm v else v) ∧
      (∀ cn ∈ nodes, NodeOk cEnv1 nid' synthBase aId bId outId cn) := by
  intro nodes curOut nid'
  cases tr with
  | true =>
    simp only [↓reduceIte] at hrIn hcIn; subst rIn; subst cIn
    have hPosOut : 0 < heads * outR ∧ 0 < 1 ∧ 0 < outC := ⟨Nat.mul_pos hHPos hRPos, Nat.zero_lt_one, hCPos⟩
    let tOut : Tensor UInt16 { c := heads * outR, h := 1, w := outC } := fun outCh _ ci =>
      neNorm (tensorValToTensorLogical { c := heads * outC, h := 1, w := outR } tvIn hshIn
        ⟨outCh.val / outR * outC + ci.val, flat2d_lt (mul_div_lt outCh.isLt) ci.isLt⟩
        ⟨0, Nat.zero_lt_one⟩ ⟨outCh.val % outR, Nat.mod_lt _ hRPos⟩)
    let tvOut := tensorToTensorVal { c := heads * outR, h := 1, w := outC } tOut
    have hshOut : logicalToDims? tvOut.shape = some { c := heads * outR, h := 1, w := outC } := logicalToDims_of_4D hPosOut
    let cEnv1 := Env.set cEnv0 nid tvOut
    refine ⟨cEnv1, tvOut, hshOut, by simp [nid'], by simp [curOut, nid'],
      fun hc => by dsimp only [curOut] at hc; simp only [↓reduceIte] at hc; omega,
      fun v hv => envSet_ne (by omega), by dsimp only [curOut, cEnv1]; simp only [↓reduceIte]; exact envSet_eq,
      ?_, fun cn hcn => ?_⟩
    · intro bi ri ci
      rw [tensorValToTensorLogical_tensorToTensorVal _ hPosOut]
      dsimp only [tOut]
      simp only [flat2d_div ri.isLt, flat2d_mod ri.isLt]
      rw [hValIn ⟨bi.val * outC + ci.val, flat2d_lt bi.isLt ci.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ri]
      simp only [flat2d_div ci.isLt, flat2d_mod ci.isLt, Bool.or_true, ↓reduceIte]
      cases packFlag <;> simp [neNorm_idem_mv]
    · simp only [nodes, ↓reduceIte, List.mem_singleton] at hcn; subst hcn
      refine ⟨⟨⟨hHPos, hCPos, hRPos⟩, tvIn, tvOut, hshIn, hshOut,
          by dsimp only [cEnv1]; rw [envSet_ne (by omega)]; exact hEnvIn,
          by dsimp only [cEnv1]; exact envSet_eq,
          fun _ _ _ => by rw [tensorValToTensorLogical_tensorToTensorVal _ hPosOut]⟩,
        by simp [DagAneNode.outId, nid'],
        fun hc => by dsimp only [DagAneNode.outId] at hc; exact absurd hc (Nat.not_lt_of_ge hBaseLe),
        fun v hv => by simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv
                       exact ⟨by dsimp only [nid']; simp only [↓reduceIte]; exact Nat.lt_succ_of_lt hInLt, fun h => by rw [hInBase h]; exact hOrigAB⟩⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrIn hcIn; subst rIn; subst cIn
    refine ⟨cEnv0, tvIn, hshIn, by simp [nid'], by simp [curOut, nid', hInLt],
      fun hc => by dsimp only [curOut] at hc ⊢; simp only [Bool.false_eq_true, ↓reduceIte] at hc ⊢; exact hInBase hc,
      fun _ _ => rfl, by dsimp only [curOut]; simp only [Bool.false_eq_true, ↓reduceIte]; exact hEnvIn, ?_,
      fun cn hcn => by simp [nodes] at hcn⟩
    intro bi ri ci
    rw [hValIn ⟨bi.val * outR + ri.val, flat2d_lt bi.isLt ri.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ci]
    simp only [flat2d_div ri.isLt, flat2d_mod ri.isLt, Bool.or_false, Bool.false_eq_true, ↓reduceIte]

private theorem prod3_ite {α β γ : Type} (c : Prop) [Decidable c] (a1 a2 : α) (b1 b2 : β) (c1 c2 : γ) :
    (if c then (a1, b1, c1) else (a2, b2, c2)) =
    (if c then a1 else a2, if c then b1 else b2, if c then c1 else c2) := by
  by_cases h : c <;> simp [h]

/-- Full soundness of `buildCoreMatmulDagNodes` against `evalCoreMatmulVal` over 3D and 4D shapes
    (allowing cross-rank aliased input tensors `taVal`/`tbVal` that agree pixel-for-pixel with the
    CoreIR inputs `taOrig`/`tbOrig`). -/
theorem buildCoreMatmulDagNodes_sound
    {aId bId outId synthBase nextSynthId : Nat}
    {aDims bDims outDims : TensorDims} {outTy : TensorType}
    {is4D trA trB : Bool} {heads m k n : Nat} {scaleBits : UInt16}
    {taVal tbVal taOrig tbOrig tyVal : TensorVal UInt16} {envBase : Env UInt16}
    (haPos : 0 < aDims.c ∧ 0 < aDims.h ∧ 0 < aDims.w)
    (hbPos : 0 < bDims.c ∧ 0 < bDims.h ∧ 0 < bDims.w)
    (haSh : logicalToDims? taVal.shape = some aDims)
    (hbSh : logicalToDims? tbVal.shape = some bDims)
    (haOrig : logicalToDims? taOrig.shape = some aDims)
    (hbOrig : logicalToDims? tbOrig.shape = some bDims)
    (hAPix : ∀ ch r col, tensorValToTensorLogical aDims taVal haSh ch r col =
      tensorValToTensorLogical aDims taOrig haOrig ch r col)
    (hBPix : ∀ ch r col, tensorValToTensorLogical bDims tbVal hbSh ch r col =
      tensorValToTensorLogical bDims tbOrig hbOrig ch r col)
    (hySh : logicalToDims? tyVal.shape = some outDims)
    (hOutTy : outTy.dtype = .fp16 ∧ logicalToDims? outTy.shape.toList = some outDims ∧ tyVal.shape = outTy.shape.toList)
    (hMode : parseCoreMatmulModeLogical? trA trB scaleBits taOrig.shape tbOrig.shape outTy.shape.toList aDims bDims outDims =
      some (is4D, heads, m, k, n))
    (hEval : evalCoreMatmulVal trA trB scaleBits taOrig tbOrig outTy = some [tyVal])
    (hBaseLe : synthBase ≤ nextSynthId)
    (hALt : aId < synthBase) (hBLt : bId < synthBase) (hOutLt : outId < synthBase)
    (hAEnv : envBase aId = some taVal) (hBEnv : envBase bId = some tbVal) (hOutEnv : envBase outId = some tyVal) :
    let res := buildCoreMatmulDagNodes aId bId outId aDims bDims outDims is4D trA trB heads m k n scaleBits nextSynthId
    ∃ cEnvExt' : Env UInt16,
      nextSynthId ≤ res.2 ∧
      (∀ v < nextSynthId, cEnvExt' v = envBase v) ∧
      (∀ cn ∈ res.1,
        MatmulSubNodeSatisfied cEnvExt' cn ∧
        cn.outId < res.2 ∧
        (cn.outId < synthBase → cn.outId = outId) ∧
        (∀ v ∈ cn.inIds, v < res.2 ∧ (v < synthBase → v = aId ∨ v = bId))) := by
  have ⟨_, hHPos, hMPos, hKPos, hNPos, hDimsMode⟩ := parseCoreMatmulModeLogical_props haPos hbPos hMode
  let rA := if trA then k else m
  let cA := if trA then m else k
  let rB := if trB then n else k
  let cB := if trB then k else n
  have hrAPos : 0 < rA := by cases trA <;> simpa [rA]
  have hcAPos : 0 < cA := by cases trA <;> simpa [cA]
  have hrBPos : 0 < rB := by cases trB <;> simpa [rB]
  have hcBPos : 0 < cB := by cases trB <;> simpa [cB]
  let rawA := rawMatmulIn is4D rA aDims (tensorValToTensorLogical aDims taVal haSh)
  let rawB := rawMatmulIn is4D rB bDims (tensorValToTensorLogical bDims tbVal hbSh)
  let normA : Bool := (is4D && rA != 1) || trA
  let normB : Bool := (is4D && rB != 1) || trB
  let readA (bi mi ki : Nat) : UInt16 :=
    let v := rawA bi (if trA then ki else mi) (if trA then mi else ki)
    if normA then neNorm v else v
  let readB (bi ni ki : Nat) : UInt16 :=
    let v := rawB bi (if trB then ni else ki) (if trB then ki else ni)
    if normB then neNorm v else v
  have hAMode : if is4D then aDims = { c := heads, h := rA, w := cA } else aDims = { c := heads * rA, h := 1, w := cA } := by
    cases h4 : is4D <;> simp only [h4, Bool.false_eq_true, ↓reduceIte] at hDimsMode ⊢ <;> exact hDimsMode.1
  have hBMode : if is4D then bDims = { c := heads, h := rB, w := cB } else bDims = { c := heads * rB, h := 1, w := cB } := by
    cases h4 : is4D <;> simp only [h4, Bool.false_eq_true, ↓reduceIte] at hDimsMode ⊢ <;> exact hDimsMode.2.1
  have hOutMode : if is4D then outDims = { c := heads, h := m, w := n } else outDims = { c := heads * m, h := 1, w := n } := by
    cases h4 : is4D <;> simp only [h4, Bool.false_eq_true, ↓reduceIte] at hDimsMode ⊢ <;> exact hDimsMode.2.2
  have hTyPixel : ∀ (ch : Fin outDims.c) (r : Fin outDims.h) (col : Fin outDims.w),
      tensorValToTensorLogical outDims tyVal hySh ch r col =
        evalNeMatmulCell k scaleBits
          (readA (if is4D then ch.val else ch.val / m) (if is4D then r.val else ch.val % m))
          (readB (if is4D then ch.val else ch.val / m) col.val) := by
    intro ch r col
    have hNormAEq : ((is4D && aDims.h != 1) || trA) = normA := by
      cases h4 : is4D <;> simp [normA, h4]
      rw [show aDims = _ from by simpa [h4] using hAMode]
    have hNormBEq : ((is4D && bDims.h != 1) || trB) = normB := by
      cases h4 : is4D <;> simp [normB, h4]
      rw [show bDims = _ from by simpa [h4] using hBMode]
    have houtW_eq_n : outDims.w = n := by
      cases h4 : is4D <;> simp only [h4, Bool.false_eq_true, ↓reduceIte] at hOutMode <;> rw [hOutMode]
    have hRBEq : (if trB then outDims.w else k) = rB := by cases trB <;> simp [rB, houtW_eq_n]
    have hFp16F : (outTy.dtype != .fp16) = false := by rw [hOutTy.1]; rfl
    unfold evalCoreMatmulVal at hEval
    simp only [hFp16F, Bool.false_eq_true, ↓reduceIte] at hEval
    split at hEval
    · rename_i aD' bD' outD' hA' hB' hOut'
      obtain rfl := Option.some.inj (haOrig.symm.trans hA')
      obtain rfl := Option.some.inj (hbOrig.symm.trans hB')
      obtain rfl := Option.some.inj (hOutTy.2.1.symm.trans hOut')
      rw [hMode] at hEval
      simp only [Option.some.injEq, List.cons.injEq, and_true] at hEval
      have hEq := congrFun (congrFun (congrFun (congrArg (fun tv =>
        if h : logicalToDims? tv.shape = some outDims then tensorValToTensorLogical outDims tv h else fun _ _ _ => 0) hEval) ch) r) col
      change (if h : logicalToDims? outTy.shape.toList = some outDims then
          tensorValToTensorLogical outDims (tensorToTensorValLogical outTy.shape.toList outDims hOut' _) h
        else fun _ _ _ => 0) ch r col =
        (if h : logicalToDims? tyVal.shape = some outDims then tensorValToTensorLogical outDims tyVal h else fun _ _ _ => 0) ch r col at hEq
      simp only [hySh, hOut', ↓reduceDIte, tensorValToTensorLogical_tensorToTensorValLogical] at hEq
      rw [← hEq]
      apply evalNeMatmulCell_congr_mv
      · intro ki _; simp only [readA, rawA, rawMatmulIn, hNormAEq]
        cases is4D <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> simp [rA, hAPix]
      · intro ki _; simp only [readB, rawB, rawMatmulIn, hNormBEq, hRBEq]
        cases is4D <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> split <;> simp [rB, hBPix]
    · rename_i hN
      exact False.elim (hN aDims bDims outDims haOrig hbOrig hOutTy.2.1)
  -- Stages 1–4: packA, packB, trA, trB
  let packAFlag := is4D && rA != 1
  let packANodes : List DagAneNode := if packAFlag then [.reshape aId nextSynthId aDims { c := heads * rA, h := 1, w := cA } true] else []
  let curA1 := if packAFlag then nextSynthId else aId
  let nid1 := if packAFlag then nextSynthId + 1 else nextSynthId
  obtain ⟨cEnv1, tvA1, hshA1, (hNid1Ge : nextSynthId ≤ nid1), (hCurA1Lt : curA1 < nid1),
      (hCurA1Base : curA1 < synthBase → curA1 = aId), hPres1, (hEnvA1 : cEnv1 curA1 = some tvA1), hValA1,
      (hSat1 : ∀ cn ∈ packANodes, NodeOk cEnv1 nid1 synthBase aId bId outId cn)⟩ :=
    packMatmulInput_sound (nid := nextSynthId) (aId := aId) (bId := bId) (outId := outId)
      hHPos hrAPos hcAPos haPos haSh hAMode hBaseLe hALt (Or.inl rfl) hAEnv
  let packBFlag := is4D && rB != 1
  let packBNodes : List DagAneNode := if packBFlag then [.reshape bId nid1 bDims { c := heads * rB, h := 1, w := cB } true] else []
  let curB1 := if packBFlag then nid1 else bId
  let nid2 := if packBFlag then nid1 + 1 else nid1
  have hBEnv1 : cEnv1 bId = some tbVal := by rw [hPres1 bId (by omega)]; exact hBEnv
  obtain ⟨cEnv2, tvB1, hshB1, (hNid2Ge : nid1 ≤ nid2), (hCurB1Lt : curB1 < nid2),
      (hCurB1Base : curB1 < synthBase → curB1 = bId), hPres2, (hEnvB1 : cEnv2 curB1 = some tvB1), hValB1,
      (hSat2 : ∀ cn ∈ packBNodes, NodeOk cEnv2 nid2 synthBase aId bId outId cn)⟩ :=
    packMatmulInput_sound (nid := nid1) (aId := aId) (bId := bId) (outId := outId)
      hHPos hrBPos hcBPos hbPos hbSh hBMode (Nat.le_trans hBaseLe hNid1Ge) hBLt (Or.inr rfl) hBEnv1
  let trANodes : List DagAneNode := if trA then [.matmulTr curA1 nid2 heads k m] else []
  let curA2 := if trA then nid2 else curA1
  let nid3 := if trA then nid2 + 1 else nid2
  have hEnvA1_2 : cEnv2 curA1 = some tvA1 := by rw [hPres2 curA1 hCurA1Lt]; exact hEnvA1
  obtain ⟨cEnv3, tvA2, hshA2, (hNid3Ge : nid2 ≤ nid3), (hCurA2Lt : curA2 < nid3),
      (hCurA2Base : curA2 < synthBase → curA2 = aId), hPres3, (hEnvA2 : cEnv3 curA2 = some tvA2), hValA2,
      (hSat3 : ∀ cn ∈ trANodes, NodeOk cEnv3 nid3 synthBase aId bId outId cn)⟩ :=
    trMatmulInput_sound (tr := trA) (packFlag := packAFlag) (outR := m) (outC := k) (nid := nid2)
      (aId := aId) (bId := bId) (outId := outId) (origId := aId) (raw := rawA)
      hHPos hMPos hKPos rfl rfl hshA1 (by omega) (by omega) hCurA1Base (Or.inl rfl) hEnvA1_2 hValA1
  let trBNodes : List DagAneNode := if trB then [.matmulTr curB1 nid3 heads n k] else []
  let curB2 := if trB then nid3 else curB1
  let nid4 := if trB then nid3 + 1 else nid3
  have hEnvB1_3 : cEnv3 curB1 = some tvB1 := by rw [hPres3 curB1 hCurB1Lt]; exact hEnvB1
  obtain ⟨cEnv4, tvB2, hshB2, (hNid4Ge : nid3 ≤ nid4), (hCurB2Lt : curB2 < nid4),
      (hCurB2Base : curB2 < synthBase → curB2 = bId), hPres4, (hEnvB2 : cEnv4 curB2 = some tvB2), hValB2,
      (hSat4 : ∀ cn ∈ trBNodes, NodeOk cEnv4 nid4 synthBase aId bId outId cn)⟩ :=
    trMatmulInput_sound (tr := trB) (packFlag := packBFlag) (outR := k) (outC := n) (nid := nid3)
      (aId := aId) (bId := bId) (outId := outId) (origId := bId) (raw := rawB)
      hHPos hKPos hNPos rfl rfl hshB1 (by omega) (by omega) hCurB1Base (Or.inr rfl) hEnvB1_3 hValB1
  have hEnvA2_4 : cEnv4 curA2 = some tvA2 := by rw [hPres4 curA2 hCurA2Lt]; exact hEnvA2
  have hPres4Base : ∀ v < nextSynthId, cEnv4 v = envBase v := fun v hv => by
    rw [hPres4 v (by omega), hPres3 v (by omega), hPres2 v (by omega), hPres1 v hv]
  have hOutEnv4 : cEnv4 outId = some tyVal := by rw [hPres4Base outId (by omega)]; exact hOutEnv
  -- Stage 5: mmNodes (single `.neMatmul` or multi-slice + `.matmulJoin`)
  let needUnpack := is4D && m != 1
  have hPosMm : 0 < heads * m ∧ 0 < 1 ∧ 0 < n := ⟨Nat.mul_pos hHPos hMPos, Nat.zero_lt_one, hNPos⟩
  let tMm : Tensor UInt16 { c := heads * m, h := 1, w := n } := fun outCh _ ni =>
    let bi := outCh.val / m; let mi := outCh.val % m
    have hbi : bi < heads := mul_div_lt outCh.isLt
    evalNeMatmulCell k scaleBits
      (fun ki => if hki : ki < k then tensorValToTensorLogical { c := heads * m, h := 1, w := k } tvA2 hshA2
          ⟨bi * m + mi, flat2d_lt hbi (Nat.mod_lt _ hMPos)⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
      (fun ki => if hki : ki < k then tensorValToTensorLogical { c := heads * k, h := 1, w := n } tvB2 hshB2
          ⟨bi * k + ki, flat2d_lt hbi hki⟩ ⟨0, Nat.zero_lt_one⟩ ni else 0x0000)
  have hTMmEqRead : ∀ (outCh : Fin (heads * m)) (r : Fin 1) (ni : Fin n),
      tMm outCh r ni = evalNeMatmulCell k scaleBits
        (readA (outCh.val / m) (outCh.val % m)) (readB (outCh.val / m) ni.val) := fun outCh r ni => by
    apply evalNeMatmulCell_congr_mv
    · intro ki hki; simp only [hki, ↓reduceDIte]
      exact hValA2 ⟨outCh.val / m, mul_div_lt outCh.isLt⟩ ⟨outCh.val % m, Nat.mod_lt _ hMPos⟩ ⟨ki, hki⟩
    · intro ki hki; simp only [hki, ↓reduceDIte]
      exact hValB2 ⟨outCh.val / m, mul_div_lt outCh.isLt⟩ ⟨ki, hki⟩ ni
  have hChooseMm : ∀ (cEnvPre : Env UInt16) (nidPre : Nat),
      synthBase ≤ nidPre → cEnvPre outId = some tyVal →
      let mmId := if needUnpack then nidPre else outId
      let nidNext := if needUnpack then nidPre + 1 else nidPre
      ∃ (cEnvOut : Env UInt16) (tvOut : TensorVal UInt16)
        (hshOut : logicalToDims? tvOut.shape = some { c := heads * m, h := 1, w := n }),
        nidPre ≤ nidNext ∧ mmId < nidNext ∧ (needUnpack = true → synthBase ≤ mmId) ∧
        (mmId < synthBase → mmId = outId) ∧
        (∀ v < nidPre, cEnvOut v = cEnvPre v) ∧
        cEnvOut mmId = some tvOut ∧
        (∀ (outCh : Fin (heads * m)) (r : Fin 1) (ni : Fin n),
          tensorValToTensorLogical { c := heads * m, h := 1, w := n } tvOut hshOut outCh r ni = tMm outCh r ni) := by
    intro cEnvPre nidPre hPreGe hOutPre
    cases hNU : needUnpack with
    | true =>
      simp only [↓reduceIte]
      let tvMm := tensorToTensorVal { c := heads * m, h := 1, w := n } tMm
      refine ⟨Env.set cEnvPre nidPre tvMm, tvMm, logicalToDims_of_4D hPosMm,
        Nat.le_succ _, Nat.lt_succ_self _, fun _ => hPreGe, fun hc => by omega,
        fun v hv => envSet_ne (by omega), envSet_eq,
        fun _ _ _ => by rw [tensorValToTensorLogical_tensorToTensorVal _ hPosMm]⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hOutD : outDims = { c := heads * m, h := 1, w := n } := by
        cases h4 : is4D with
        | false => simpa [h4] using hOutMode
        | true =>
          have hm1 : m = 1 := by simp [needUnpack, h4] at hNU; exact hNU
          simp only [h4, ↓reduceIte] at hOutMode; rw [hOutMode, hm1, Nat.mul_one]
      have hySh' : logicalToDims? tyVal.shape = some { c := heads * m, h := 1, w := n } := by rw [hySh, hOutD]
      refine ⟨cEnvPre, tyVal, hySh', Nat.le_refl _, by omega, (fun hc => False.elim hc),
        fun _ => trivial, fun _ _ => rfl, hOutPre, fun outCh r ni => ?_⟩
      rw [tensorVal_eq_of_dims hOutD.symm hySh' hySh (ch2 := ⟨outCh.val, hOutD ▸ outCh.isLt⟩)
            (r2 := ⟨r.val, hOutD ▸ r.isLt⟩) (col2 := ⟨ni.val, hOutD ▸ ni.isLt⟩) rfl rfl rfl,
          hTyPixel, hTMmEqRead outCh r ni]
      cases h4 : is4D with
      | false => simp only [Bool.false_eq_true, ↓reduceIte]
      | true =>
        have hm1 : m = 1 := by simp [needUnpack, h4] at hNU; exact hNU
        simp only [↓reduceIte, hm1, Nat.div_one, Nat.mod_one, Nat.lt_one_iff.mp r.isLt]
  let mmRes :=
    if m <= 16 then
      let mmId := if needUnpack then nid4 else outId
      let nidNext := if needUnpack then nid4 + 1 else nid4
      ([DagAneNode.neMatmul curA2 curB2 mmId heads m k n 0 m scaleBits], mmId, nidNext)
    else
      let numSlices := Vane.Tiling.ceilDiv m 16
      let (slNodes, slIds, slMs, nidS) :=
        buildMatmulSliceNodes curA2 curB2 heads m k n scaleBits 0 numSlices nid4
      let mmId := if needUnpack then nidS else outId
      let nidNext := if needUnpack then nidS + 1 else nidS
      (slNodes ++ [.matmulJoin slIds mmId heads m n slMs], mmId, nidNext)
  have hStage5 : ∃ (cEnv5 : Env UInt16) (tvMm : TensorVal UInt16)
      (hshMm : logicalToDims? tvMm.shape = some { c := heads * m, h := 1, w := n }),
      nid4 ≤ mmRes.2.2 ∧ mmRes.2.1 < mmRes.2.2 ∧ (needUnpack = true → synthBase ≤ mmRes.2.1) ∧
      (∀ v < nid4, cEnv5 v = cEnv4 v) ∧
      cEnv5 mmRes.2.1 = some tvMm ∧
      (∀ (outCh : Fin (heads * m)) (r : Fin 1) (ni : Fin n),
        tensorValToTensorLogical { c := heads * m, h := 1, w := n } tvMm hshMm outCh r ni = tMm outCh r ni) ∧
      (∀ cn ∈ mmRes.1, NodeOk cEnv5 mmRes.2.2 synthBase aId bId outId cn) := by
    have hCurA2Lt4 : curA2 < nid4 := Nat.lt_of_lt_of_le hCurA2Lt hNid4Ge
    have hBaseLe4 : synthBase ≤ nid4 := by omega
    by_cases hm16 : m ≤ 16
    · simp only [mmRes, hm16, ↓reduceIte]
      obtain ⟨cEnv5, tvMm, hshMm, hNidLe, hMmLt, hMmGe, hMmBase, hPres5, hEnvMm, hValMm⟩ :=
        hChooseMm cEnv4 nid4 hBaseLe4 hOutEnv4
      refine ⟨cEnv5, tvMm, hshMm, hNidLe, hMmLt, hMmGe, hPres5, hEnvMm, hValMm, fun cn hcn => ?_⟩
      simp only [List.mem_singleton] at hcn; subst hcn
      refine ⟨⟨⟨hHPos, hMPos, by omega⟩, tvA2, tvB2, tvMm, hshA2, hshB2, hshMm,
          by rw [hPres5 curA2 hCurA2Lt4]; exact hEnvA2_4,
          by rw [hPres5 curB2 hCurB2Lt]; exact hEnvB2, hEnvMm, fun outCh r ni => by
            rw [hValMm outCh r ni]; apply evalNeMatmulCell_congr_mv
            · intro ki hki; simp only [hki, ↓reduceDIte, Nat.zero_add]
            · intro ki hki; simp only [hki, ↓reduceDIte]⟩,
        hMmLt, hMmBase, fun v hv => by
          simp only [DagAneNode.inIds, List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨Nat.lt_of_lt_of_le hCurA2Lt4 hNidLe, fun h => Or.inl (hCurA2Base h)⟩
          · exact ⟨Nat.lt_of_lt_of_le hCurB2Lt hNidLe, fun h => Or.inr (hCurB2Base h)⟩⟩
    · simp only [mmRes, hm16, ↓reduceIte]
      have hCeilLim : Vane.Tiling.ceilDiv m 16 = 0 ∨ (0 + Vane.Tiling.ceilDiv m 16 - 1) * 16 < m := by
        unfold Vane.Tiling.ceilDiv; simp only [show (16 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]; exact Or.inr (by omega)
      have hCeilCover : m ≤ Vane.Tiling.ceilDiv m 16 * 16 := by
        unfold Vane.Tiling.ceilDiv; simp only [show (16 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]; omega
      let slRes := buildMatmulSliceNodes curA2 curB2 heads m k n scaleBits 0 (Vane.Tiling.ceilDiv m 16) nid4
      obtain ⟨hNidSEq, hSlIdsRange, cEnvS, tsSl, hPresS, hSlNodesSat, hJoinInputsS, hJoinPixS⟩ :=
        buildMatmulSliceNodes_sound (curA := curA2) (curB := curB2) (heads := heads) (totalM := m)
          (k := k) (n := n) (scaleBits := scaleBits) ⟨hHPos, hMPos, hKPos, hNPos⟩ hshA2 hshB2
          (Vane.Tiling.ceilDiv m 16) 0 nid4 cEnv4 hCurA2Lt4 hCurB2Lt hEnvA2_4 hEnvB2 hCeilLim
      have hSlNidEq : slRes.2.2.2 = nid4 + Vane.Tiling.ceilDiv m 16 := hNidSEq
      have hSlNidGe4 : nid4 ≤ slRes.2.2.2 := hSlNidEq.symm ▸ Nat.le_add_right _ _
      have hOutEnvS : cEnvS outId = some tyVal := by rw [hPresS outId (by omega)]; exact hOutEnv4
      obtain ⟨cEnv5, tvMm, hshMm, hNidLe, hMmLt, hMmGe, hMmBase, hPres5S, hEnvMm, hValMm⟩ :=
        hChooseMm cEnvS slRes.2.2.2 (by omega) hOutEnvS
      have hSlNodesOk : ∀ cn ∈ slRes.1, NodeOk cEnvS slRes.2.2.2 synthBase aId bId outId cn := fun cn hSl => by
        have ⟨hsat, hlo, hhi, hins⟩ := hSlNodesSat cn hSl
        refine ⟨hsat, hSlNidEq.symm ▸ hhi, fun hc => absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe4 hlo)), fun v hv => by
          rw [hins] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl
          · exact ⟨Nat.lt_of_lt_of_le hCurA2Lt4 hSlNidGe4, fun h => Or.inl (hCurA2Base h)⟩
          · exact ⟨Nat.lt_of_lt_of_le hCurB2Lt hSlNidGe4, fun h => Or.inr (hCurB2Base h)⟩⟩
      refine ⟨cEnv5, tvMm, hshMm, Nat.le_trans hSlNidGe4 hNidLe, hMmLt, hMmGe,
        fun v hv => by rw [hPres5S v (by omega), hPresS v hv], hEnvMm, hValMm, fun cn hcn => ?_⟩
      rcases List.mem_append.mp hcn with hSl | hJn
      · exact nodeOk_mono hNidLe hPres5S hSlNodesOk cn hSl
      · simp only [List.mem_singleton] at hJn; subst hJn
        refine ⟨⟨hMPos, tvMm, hshMm, tsSl, hEnvMm,
            coreMatmulJoinInputs_of_agree hJoinInputsS (fun v hv => hPres5S v (hSlNidEq.symm ▸ (hSlIdsRange v hv).2)),
            fun outCh r ni => by
              rw [hValMm outCh r ni]
              have hbi : outCh.val / m < heads := mul_div_lt outCh.isLt
              have hmi : outCh.val % m < m := Nat.mod_lt _ hMPos
              have h1 := hJoinPixS ⟨outCh.val / m, hbi⟩ (outCh.val % m) ni (by omega) (by omega)
              simp only [Nat.zero_mul, Nat.zero_add, hbi, hmi, and_self, ↓reduceDIte] at h1
              exact h1.symm⟩,
          hMmLt, hMmBase, fun v hv => by
            have hRange := hSlIdsRange v hv
            exact ⟨Nat.lt_of_lt_of_le (hSlNidEq.symm ▸ hRange.2) hNidLe,
              fun hc => absurd hc (Nat.not_lt_of_ge (Nat.le_trans hBaseLe4 hRange.1))⟩⟩
  obtain ⟨cEnv5, tvMm, hshMm, hNid5Ge, hMmOutLt, hMmOutGe, hPres5, hEnvMm, hValMm, hSat5⟩ := hStage5
  -- Combine Stages 1–6 into `cEnv5`
  have hPres5_all : ∀ v < nextSynthId, cEnv5 v = envBase v := fun v hv => by
    rw [hPres5 v (by omega), hPres4Base v hv]
  have hSat1_5 := nodeOk_mono (cEnv2 := cEnv5) (nid2 := mmRes.2.2) (by omega)
    (fun v hv => by rw [hPres5 v (by omega), hPres4 v (by omega), hPres3 v (by omega), hPres2 v hv]) hSat1
  have hSat2_5 := nodeOk_mono (cEnv2 := cEnv5) (nid2 := mmRes.2.2) (by omega)
    (fun v hv => by rw [hPres5 v (by omega), hPres4 v (by omega), hPres3 v hv]) hSat2
  have hSat3_5 := nodeOk_mono (cEnv2 := cEnv5) (nid2 := mmRes.2.2) (by omega)
    (fun v hv => by rw [hPres5 v (by omega), hPres4 v hv]) hSat3
  have hSat4_5 := nodeOk_mono (cEnv2 := cEnv5) (nid2 := mmRes.2.2) hNid5Ge hPres5 hSat4
  let unpackNodes : List DagAneNode :=
    if needUnpack then [.reshape mmRes.2.1 outId { c := heads * m, h := 1, w := n } outDims false] else []
  have hSat6_5 : ∀ cn ∈ unpackNodes, NodeOk cEnv5 mmRes.2.2 synthBase aId bId outId cn := fun cn hcn => by
    cases hNU : needUnpack with
    | false => simp [unpackNodes, hNU] at hcn
    | true =>
      simp only [unpackNodes, hNU, ↓reduceIte, List.mem_singleton] at hcn; subst hcn
      have h4 : is4D = true := (Bool.and_eq_true .. |>.mp hNU).1
      have hOut4D : outDims = { c := heads, h := m, w := n } := by simpa [h4] using hOutMode
      have hOutEnv5 : cEnv5 outId = some tyVal := by rw [hPres5_all outId (by omega)]; exact hOutEnv
      refine ⟨⟨hPosMm, by rw [hOut4D]; simp [Nat.mul_one], tvMm, tyVal, hshMm, hySh,
          hEnvMm, hOutEnv5, fun ch r col => ?_⟩,
        by dsimp only [DagAneNode.outId]; exact Nat.lt_of_lt_of_le hOutLt (by omega), fun _ => rfl,
        fun v hv => by simp only [DagAneNode.inIds, List.mem_singleton] at hv; subst hv
                       exact ⟨hMmOutLt, fun hc => absurd hc (Nat.not_lt_of_ge (hMmOutGe hNU))⟩⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hTyPixel ch r col, hValMm, hTMmEqRead _ ⟨0, Nat.zero_lt_one⟩ _]
      have hOutH : outDims.h = m := by rw [hOut4D]
      have hOutW : outDims.w = n := by rw [hOut4D]
      have hrLtM : r.val < m := hOutH ▸ r.isLt
      have hcolLtN : col.val < n := hOutW ▸ col.isLt
      have hDivN : ((ch.val * outDims.h + r.val) * outDims.w + col.val) / (1 * n) = ch.val * m + r.val := by
        simpa [hOutH, hOutW, Nat.one_mul] using flat2d_div (a := ch.val * m + r.val) hcolLtN
      have hModN : ((ch.val * outDims.h + r.val) * outDims.w + col.val) % (1 * n) = col.val := by
        simpa [hOutH, hOutW, Nat.one_mul] using flat2d_mod (a := ch.val * m + r.val) hcolLtN
      simp only [h4, ↓reduceIte, hDivN, hModN, flat2d_div hrLtM, flat2d_mod hrLtM, Nat.mod_eq_of_lt hcolLtN]
  have hBuildEq : buildCoreMatmulDagNodes aId bId outId aDims bDims outDims is4D trA trB heads m k n scaleBits nextSynthId =
      (packANodes ++ packBNodes ++ trANodes ++ trBNodes ++ mmRes.1 ++ unpackNodes, mmRes.2.2) := by
    unfold buildCoreMatmulDagNodes
    dsimp only [packANodes, curA1, nid1, packBNodes, curB1, nid2, trANodes, curA2, nid3, trBNodes, curB2, nid4,
      mmRes, unpackNodes, packAFlag, packBFlag, needUnpack, rA, cA, rB, cB]
    simp only [prod3_ite]
  rw [hBuildEq]
  refine ⟨cEnv5, by omega, hPres5_all, fun cn hcn => ?_⟩
  simp only [List.mem_append] at hcn
  rcases hcn with (((((h1 | h2) | h3) | h4) | h5) | h6)
  · exact hSat1_5 cn h1
  · exact hSat2_5 cn h2
  · exact hSat3_5 cn h3
  · exact hSat4_5 cn h4
  · exact hSat5 cn h5
  · exact hSat6_5 cn h6

end Vane.Proofs
