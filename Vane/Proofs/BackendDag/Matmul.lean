module

public import Vane.Proofs.BackendDag.Core
import all Vane.Backend.ValidateDag

public section

/-!
# Soundness of Verified NE MatMul Validators (`validateDagNeMatmulRaw`, `validateDagNeMatmulSingle`, `validateMatmulSlices`)

Proves soundness of both single-slice and multi-slice `.neMatmul` + `.matmulJoin` validation
against `Vane.Spec.Machine.stepNeMatmul`:
- `neNorm_evalNeMatmulCell`
- `validateDagNeMatmulRaw_sound`
- `validateDagNeMatmulSingle_sound`
- `validateMatmulSlices_sound`
-/

namespace Vane.Proofs

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.Lut
open Vane.Pe
open Vane.Pool
open Vane.IR
open Vane.Ane
open Vane.Backend.ValidatePe
open Vane.Backend.ValidateNeAct
open Vane.Backend.ValidateDag
open Vane.Spec
open Vane.Spec.Machine

-- ============================================================================
-- 1. `evalNeMatmulCell` Normalization, Congruence & Arithmetic/Monad Helpers
-- ============================================================================

theorem neNorm_evalNeMatmulCell (k : Nat) (scaleBits : UInt16)
    (readA readB : Nat → UInt16) :
    neNorm (evalNeMatmulCell k scaleBits readA readB) = evalNeMatmulCell k scaleBits readA readB := by
  unfold evalNeMatmulCell
  exact neNorm_nePoolScaleMul _ _

private theorem evalNeMatmulCell_congr {k : Nat} {scaleBits : UInt16}
    {readA1 readA2 readB1 readB2 : Nat → UInt16}
    (hA : ∀ ki < k, readA1 ki = readA2 ki)
    (hB : ∀ ki < k, readB1 ki = readB2 ki) :
    evalNeMatmulCell k scaleBits readA1 readB1 = evalNeMatmulCell k scaleBits readA2 readB2 := by
  unfold evalNeMatmulCell
  have hFold :
      List.foldl (fun acc ki => macAdd acc (macProd (readA1 ki) (readB1 ki)))
        { val := 0, posInf := false, negInf := false } (List.range k) =
      List.foldl (fun acc ki => macAdd acc (macProd (readA2 ki) (readB2 ki)))
        { val := 0, posInf := false, negInf := false } (List.range k) :=
    list_foldl_congr fun _ ki hki => by
      have hlt : ki < k := List.mem_range.mp hki
      rw [hA ki hlt, hB ki hlt]
  rw [hFold]

private theorem mul_add_lt_mul {a b c d : Nat} (ha : a < b) (hc : c < d) :
    a * d + c < b * d :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hc _)
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right d ha)

private theorem mul_mod_zero_of_right {a b d : Nat} (h : b % d = 0) :
    (a * b) % d = 0 := by
  rw [Nat.mul_mod, h]; simp

private theorem mod64_of_mod_alignUp64 {x w : Nat} (h : x % alignUp (2 * w) 64 = 0) :
    x % 64 = 0 := by
  have hdm := Nat.div_add_mod x (alignUp (2 * w) 64)
  rw [h, Nat.add_zero] at hdm; rw [← hdm, Nat.mul_comm]; exact mul_mod_zero_of_right (alignUp64_dvd _)

private theorem mul_eq_of_eq_one_or_eq {x d a b : Nat} (hx : x < d) (h : d = 1 ∨ a = b) :
    x * a = x * b := by
  rcases h with rfl | rfl
  · have : x = 0 := by omega
    simp [this]
  · rfl

private theorem alignUp64_add_mul64_mm (a m : Nat) (hm : m % 64 = 0) :
    alignUp (a + m) 64 = alignUp a 64 + m := by
  unfold alignUp
  simp only [show (64 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte,
    show (a + m) % 64 = a % 64 by omega]
  split <;> omega

private theorem canonChw_h1_extent {base c w : Nat} (hc : 0 < c) :
    (MemPort.mk .chw base (alignUp (2 * w) 64) (alignUp (2 * w) 64)).extent c 1 w =
      c * alignUp (2 * w) 64 := by
  unfold MemPort.extent; dsimp only
  simp only [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
  rw [alignUp64_add_mul64_mm _ _ (mul_mod_zero_of_right (alignUp64_dvd _))]
  cases c with | zero => omega | succ c' => simp [Nat.succ_mul, Nat.add_comm]

private theorem ex_ite_bool_val_k {α β : Type} {c : Bool} {e : String} {v : α}
    {k : α → Except String β} {r : β}
    (h : (if c = true then (Except.error e >>= k) else (pure v >>= k)) = .ok r) :
    c = false ∧ k v = .ok r := by
  cases c with
  | true => simp only [bind, Except.bind] at h; cases h
  | false => simp only [Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h; exact ⟨rfl, h⟩

private theorem ex_ite_prop_val_k {α β : Type} {p : Prop} [Decidable p] {e : String} {v : α}
    {k : α → Except String β} {r : β}
    (h : (if p then (Except.error e >>= k) else (pure v >>= k)) = .ok r) :
    ¬p ∧ k v = .ok r := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte, bind, Except.bind] at h; cases h
  · simp only [hp, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h; exact ⟨hp, h⟩

private theorem ex_ite_1_3_ok {β : Type} {c : Bool}
    {a b1 b2 b3 : Except String Unit} {k : Unit → Except String β} {r : β}
    (h : (if c = true then a >>= k else b1 >>= fun _ => b2 >>= fun _ => b3 >>= k) = .ok r) :
    ((c = true ∧ a = .ok ()) ∨ (c = false ∧ b1 = .ok () ∧ b2 = .ok () ∧ b3 = .ok ())) ∧ k () = .ok r := by
  cases c with
  | true =>
    obtain ⟨⟨⟩, ha, hk⟩ := except_bind_ok_dag h; exact ⟨Or.inl ⟨rfl, ha⟩, hk⟩
  | false =>
    obtain ⟨⟨⟩, h1, h⟩ := except_bind_ok_dag h
    obtain ⟨⟨⟩, h2, h⟩ := except_bind_ok_dag h
    obtain ⟨⟨⟩, h3, hk⟩ := except_bind_ok_dag h
    exact ⟨Or.inr ⟨rfl, h1, h2, h3⟩, hk⟩

-- ============================================================================
-- 2. `NeMatmulDstPort` Decoding, Coord-Inverse, Disjointness & Write Lemmas
-- ============================================================================

/-- Invariant guaranteed by `decodeNeMatmulDstPort info ws b m n = .ok dst`. -/
def NeMatmulDstPortValid (dst : NeMatmulDstPort) (_b m n : Nat) : Prop :=
  dst.base % 64 = 0 ∧
  (∀ a sp, dst.target ≠ .inputSurf a sp) ∧
  if dst.isL2 then
    dst.target = .l2 ∧
    dst.mStride = 2 * alignUp n 8 ∧
    dst.nStride = m * dst.mStride
  else
    dst.target ≠ .l2 ∧
    alignUp (2 * n) 64 ≤ dst.mStride ∧ dst.mStride % 64 = 0 ∧
    m * dst.mStride ≤ dst.nStride ∧ dst.nStride % 64 = 0

private theorem decodeNeMatmulDstPort_valid {info : HwxInfo} {ws : Array DecodedWrite}
    {b m n : Nat} {dst : NeMatmulDstPort}
    (hOk : decodeNeMatmulDstPort info ws b m n = .ok dst) :
    NeMatmulDstPortValid dst b m n := by
  unfold decodeNeMatmulDstPort at hOk
  obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨mode, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
  have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
  cases hModeL2 : (mode == portModeL2) with
  | true =>
    simp only [hModeL2, ↓reduceIte] at hOk
    have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
    obtain ⟨wBase, _, hOk⟩ := except_bind_ok_dag hOk
    have ⟨hBaseModB, hOk⟩ := ex_ite_bind_err_dag hOk
    have hBaseMod : wBase.toNat % 64 = 0 := by simpa [bne_iff_ne] using hBaseModB
    split at hOk
    all_goals
      first | (have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk) | (have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk)
      cases hRow : ws.find? (·.byteAddr == regResRowStride) <;> simp only [hRow] at hOk
      all_goals
        repeat have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
        have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
        cases hOk; exact ⟨hBaseMod, fun _ _ => by simp, rfl, rfl, rfl⟩
  | false =>
    simp only [hModeL2, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hModeDma : (mode == portModeDma) with
    | false => simp only [hModeDma, Bool.false_eq_true, ↓reduceIte, unsupported] at hOk; cases hOk
    | true =>
      simp only [hModeDma, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
      cases hLo : ws.find? (·.byteAddr == regResBaseLo) with | none => simp [hLo] at hOk | some wLo =>
      cases hHi : ws.find? (·.byteAddr == regResBaseHi) with | none => simp [hLo, hHi] at hOk | some wHi =>
      cases hSl : wLo.barSlot with | none => simp [hLo, hHi, hSl] at hOk | some slot =>
      simp only [hLo, hHi, hSl] at hOk
      have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
      have ⟨hBaseModB, hOk⟩ := ex_ite_bind_err_dag hOk
      have hBaseMod : ((wHi.value.toNat <<< 32) ||| wLo.value.toNat) % 64 = 0 := by
        simpa [bne_iff_ne] using hBaseModB
      cases hDr : ws.find? (·.byteAddr == regResDmaRowStride) <;> simp only [hDr] at hOk
      all_goals
        try have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
        cases hwp : ws.find? (·.byteAddr == regResDmaPlaneStride) <;> simp only [hwp] at hOk
        all_goals
          first
          | (have ⟨hPlF, hOk⟩ := ex_ite_bool_val_k hOk
             simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq, Nat.not_lt] at hPlF)
          | (have ⟨_, hOk⟩ := ex_ite_prop_val_k hOk)
          cases hwn : ws.find? (·.byteAddr == regResDmaNStride) <;> simp only [hwn] at hOk
          all_goals
            first
            | (have ⟨hNF, hOk⟩ := ex_ite_bool_val_k hOk
               simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, bne_eq_false_iff_eq, Nat.not_lt] at hNF)
            | (have ⟨_, hOk⟩ := ex_ite_prop_val_k hOk)
            obtain ⟨bt, _, hOk⟩ := except_bind_ok_dag hOk
            cases bt with
            | surface _ | scratch _ =>
              try simp only [unsupported] at hOk
              repeat have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
              have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
              cases hOk
              refine ⟨hBaseMod, fun _ _ => by simp, by simp, ?_, ?_, ?_, ?_⟩ <;>
                first
                | exact hPlF.1 | exact hPlF.2 | exact hNF.1 | exact Nat.le_refl _ | exact alignUp64_dvd _
                | exact mul_mod_zero_of_right hPlF.2 | exact mul_mod_zero_of_right (alignUp64_dvd _)
                | exact mod64_of_mod_alignUp64 hNF.2
            | kernel _ => simp only [unsupported] at hOk; cases hOk
            | configZero => cases hOk

private theorem decodeNeMatmulSrcPort_l2 {info : HwxInfo} {ws : Array DecodedWrite}
    {b k n : Nat} {src : NeMatmulSrcPort}
    (hOk : decodeNeMatmulSrcPort info ws b k n = .ok src) (hL2 : src.isL2 = true) :
    src.target = .l2 ∧ src.nStride = k * src.kStride := by
  unfold decodeNeMatmulSrcPort at hOk
  obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨mode, _, hOk⟩ := except_bind_ok_dag hOk
  obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
  have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
  cases hM : (mode == portModeL2) with
  | true =>
    simp only [hM, ↓reduceIte] at hOk
    have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
    obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
    have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
    split at hOk
    all_goals
      first | (have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk) | (have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk)
      cases hRow : ws.find? (·.byteAddr == regSrc1RowStride) <;> simp only [hRow] at hOk
      all_goals
        repeat have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
        have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
        cases hOk; exact ⟨rfl, rfl⟩
  | false =>
    simp only [hM, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hD : (mode == portModeDma) with
    | false => simp only [hD, Bool.false_eq_true, ↓reduceIte, unsupported] at hOk; cases hOk
    | true =>
      simp only [hD, ↓reduceIte] at hOk
      obtain ⟨_, _, hOk⟩ := except_bind_ok_dag hOk
      have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
      cases hLo : ws.find? (·.byteAddr == regSrc1BaseLo) with | none => simp [hLo] at hOk | some wLo =>
      cases hHi : ws.find? (·.byteAddr == regSrc1BaseHi) with | none => simp [hLo, hHi] at hOk | some wHi =>
      cases hSl : wLo.barSlot with | none => simp [hLo, hHi, hSl] at hOk | some slot =>
      simp only [hLo, hHi, hSl] at hOk
      have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
      have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
      cases hSr : ws.find? (·.byteAddr == regSrc1DmaRowStride) <;> simp only [hSr] at hOk
      all_goals
        try have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
        cases hwp : ws.find? (·.byteAddr == regSrc1DmaPlaneStride) <;> simp only [hwp] at hOk
        all_goals
          first | (have ⟨_, hOk⟩ := ex_ite_bool_val_k hOk) | (have ⟨_, hOk⟩ := ex_ite_prop_val_k hOk)
          cases hwn : ws.find? (·.byteAddr == regSrc1DmaNStride) <;> simp only [hwn] at hOk
          all_goals
            first | (have ⟨_, hOk⟩ := ex_ite_bool_val_k hOk) | (have ⟨_, hOk⟩ := ex_ite_prop_val_k hOk)
            obtain ⟨bt, _, hOk⟩ := except_bind_ok_dag hOk
            cases bt with
            | surface _ | scratch _ =>
              try simp only [unsupported] at hOk
              repeat have ⟨_, hOk⟩ := ex_ite_bind_err_dag hOk
              have ⟨_, hOk⟩ := ex_ite_prop_bind_err_dag hOk
              cases hOk; simp at hL2
            | kernel _ => simp only [unsupported] at hOk; cases hOk
            | configZero => cases hOk

private theorem decodeNeMatmulDstStage_none_of_l2 {target : Target} {ws : Array DecodedWrite}
    {dst : NeMatmulDstPort} {m n : Nat} {ctrl : NeMatmulCtrl} {r? : Option L2Range}
    (hOk : decodeNeMatmulDstStage target ws dst m n ctrl = .ok r?)
    (hL2 : dst.target = .l2) : r? = none := by
  unfold decodeNeMatmulDstStage at hOk; rw [hL2] at hOk; cases hOk; rfl

private theorem neMatmulDstPort_even_and_bounds {dst : NeMatmulDstPort} {b m n bi mi ni : Nat}
    (hV : NeMatmulDstPortValid dst b m n)
    (hbi : bi < b) (hmi : mi < m) (hni : ni < n) :
    dst.offset bi mi ni % 2 = 0 ∧
    (dst.base + dst.extent b m n) % 2 = 0 ∧
    dst.offset bi mi ni + 1 < dst.base + dst.extent b m n ∧
    dst.coordOf b m n (dst.offset bi mi ni) = some (bi, mi, ni) := by
  rcases hV with ⟨hBase64, _, hMode⟩
  have hStrides : dst.mStride % 2 = 0 ∧ dst.nStride % 2 = 0 ∧
      2 * n ≤ dst.mStride ∧ m * dst.mStride ≤ dst.nStride ∧
      dst.extent b m n % 2 = 0 ∧
      bi * dst.nStride + mi * dst.mStride + 2 * ni + 1 < dst.extent b m n := by
    cases hL2 : dst.isL2 with
    | true =>
      simp only [hL2, ↓reduceIte] at hMode
      rcases hMode with ⟨_, hmSt, hnSt⟩
      have hGe8 := alignUp8_ge_dag n
      have hExtGe := alignUp64_ge (b * (m * (2 * alignUp n 8)))
      have hExt64 := alignUp64_dvd (b * (m * (2 * alignUp n 8)))
      have h1 : mi * dst.mStride + (2 * ni + 1) < m * dst.mStride := mul_add_lt_mul hmi (by omega)
      have h2 : bi * (m * dst.mStride) + (mi * dst.mStride + 2 * ni + 1) < b * (m * dst.mStride) :=
        mul_add_lt_mul hbi (by omega)
      have hm2 : dst.mStride % 2 = 0 := by omega
      refine ⟨hm2, hnSt ▸ mul_mod_zero_of_right hm2, by omega, by omega,
        by unfold NeMatmulDstPort.extent; simp [hL2]; omega, ?_⟩
      unfold NeMatmulDstPort.extent; simp only [hL2, ↓reduceIte]
      rw [hnSt]; rw [hmSt] at h2 ⊢; omega
    | false =>
      simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hMode
      rcases hMode with ⟨_, hmGe, hm64, hnGe, hn64⟩
      have hRowGe := alignUp64_ge (2 * n)
      have hRow64 := alignUp64_dvd (2 * n)
      have h1 : bi * dst.nStride ≤ (b - 1) * dst.nStride := Nat.mul_le_mul_right _ (by omega)
      have h2 : mi * dst.mStride ≤ (m - 1) * dst.mStride := Nat.mul_le_mul_right _ (by omega)
      have ha := mul_mod_zero_of_right (a := b - 1) (show dst.nStride % 2 = 0 by omega)
      have hb := mul_mod_zero_of_right (a := m - 1) (show dst.mStride % 2 = 0 by omega)
      refine ⟨by omega, by omega, by omega, hnGe, ?_, ?_⟩ <;>
        (unfold NeMatmulDstPort.extent; simp only [hL2, Bool.false_eq_true, ↓reduceIte]; omega)
  rcases hStrides with ⟨hm2, hn2, hmGe, hnGe, hExt2, hOffLt⟩
  have hOffEv : dst.offset bi mi ni % 2 = 0 := by
    unfold NeMatmulDstPort.offset
    have ha := mul_mod_zero_of_right (a := bi) hn2
    have hb := mul_mod_zero_of_right (a := mi) hm2
    omega
  refine ⟨hOffEv, by omega, by unfold NeMatmulDstPort.offset; omega, ?_⟩
  unfold NeMatmulDstPort.coordOf NeMatmulDstPort.offset
  have hNotLt : ¬(dst.base + bi * dst.nStride + mi * dst.mStride + 2 * ni < dst.base) := by omega
  have hSub : dst.base + bi * dst.nStride + mi * dst.mStride + 2 * ni - dst.base =
      bi * dst.nStride + (mi * dst.mStride + 2 * ni) := by omega
  have hRem1Lt : mi * dst.mStride + 2 * ni < dst.nStride :=
    Nat.lt_of_lt_of_le (mul_add_lt_mul hmi (by omega)) hnGe
  have ⟨hDivN, hModN⟩ := div_mod_linear (a := bi) hRem1Lt
  have ⟨hDivM, hModM⟩ := div_mod_linear (a := mi) (show 2 * ni < dst.mStride by omega)
  simp only [hNotLt, ↓reduceIte, hSub, hDivN, hModN, hDivM, hModM, hbi, hmi, hni,
    Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by omega : 0 < 2), and_self]

private theorem neMatmulDstPort_disjoint_outside {dst : NeMatmulDstPort} {b m n byteOff : Nat}
    (hV : NeMatmulDstPortValid dst b m n)
    (hDisj : byteOff < dst.base ∨ dst.base + dst.extent b m n ≤ byteOff) :
    dst.coordOf b m n byteOff = none ∧ dst.inWrittenRow b m n byteOff = false := by
  by_cases hlt : byteOff < dst.base
  · simp [NeMatmulDstPort.coordOf, NeMatmulDstPort.inWrittenRow, hlt]
  · have hge : dst.base + dst.extent b m n ≤ byteOff := hDisj.resolve_left hlt
    rcases hV with ⟨_, _, hMode⟩
    have hj := Nat.div_add_mod (byteOff - dst.base) dst.nStride
    have hrem := Nat.div_add_mod ((byteOff - dst.base) % dst.nStride) dst.mStride
    rw [Nat.mul_comm dst.nStride] at hj
    rw [Nat.mul_comm dst.mStride] at hrem
    cases hL2 : dst.isL2 with
    | true =>
      simp only [hL2, ↓reduceIte] at hMode
      rcases hMode with ⟨_, hmSt, hnSt⟩
      have hGe8 := alignUp8_ge_dag n
      have hExtGe := alignUp64_ge (b * (m * (2 * alignUp n 8)))
      have hInRowF : dst.inWrittenRow b m n byteOff = false := by
        unfold NeMatmulDstPort.inWrittenRow
        simp only [hlt, hL2, ↓reduceIte, decide_eq_false_iff_not]; omega
      refine ⟨?_, hInRowF⟩
      unfold NeMatmulDstPort.coordOf; simp only [hlt, ↓reduceIte]
      split
      · rename_i hc; rcases hc with ⟨hbi, hmi, _, hni⟩
        have h1 : (byteOff - dst.base) % dst.nStride < m * dst.mStride := by
          rw [← hrem]; exact mul_add_lt_mul hmi (by omega)
        have h2 : byteOff - dst.base < b * dst.nStride := by
          rw [← hj]; exact mul_add_lt_mul hbi (by omega)
        unfold NeMatmulDstPort.extent at hge; simp only [hL2, ↓reduceIte] at hge
        rw [hnSt, hmSt] at h2; omega
      · rfl
    | false =>
      simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hMode
      rcases hMode with ⟨_, hmGe, _, hnGe, _⟩
      have hRowGe := alignUp64_ge (2 * n)
      have hNo : ¬((byteOff - dst.base) / dst.nStride < b ∧
          (byteOff - dst.base) % dst.nStride / dst.mStride < m ∧
          (byteOff - dst.base) % dst.nStride % dst.mStride < alignUp (2 * n) 64) := by
        rintro ⟨hbi, hmi, hxb⟩
        have h1 : (byteOff - dst.base) / dst.nStride * dst.nStride ≤ (b - 1) * dst.nStride :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (byteOff - dst.base) % dst.nStride / dst.mStride * dst.mStride ≤ (m - 1) * dst.mStride :=
          Nat.mul_le_mul_right _ (by omega)
        unfold NeMatmulDstPort.extent at hge; simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hge
        omega
      constructor
      · unfold NeMatmulDstPort.coordOf; simp only [hlt, ↓reduceIte]
        split
        · rename_i hc; exact absurd ⟨hc.1, hc.2.1, by omega⟩ hNo
        · rfl
      · unfold NeMatmulDstPort.inWrittenRow
        simp only [hlt, hL2, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_false_iff,
          decide_eq_false_iff_not]
        by_cases h1 : (byteOff - dst.base) / dst.nStride < b
        · by_cases h2 : (byteOff - dst.base) % dst.nStride / dst.mStride < m
          · exact Or.inr (fun h3 => hNo ⟨h1, h2, h3⟩)
          · exact Or.inl (Or.inr h2)
        · exact Or.inl (Or.inl h1)

private theorem read_writeNeMatmulDstRegion_same (buf : Surface UInt16) {dst : NeMatmulDstPort}
    {b m n bi mi ni : Nat}
    (hV : NeMatmulDstPortValid dst b m n)
    (hbi : bi < b) (hmi : mi < m) (hni : ni < n)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeNeMatmulDstRegion buf dst b m n (dst.extent b m n) val).getD (dst.offset bi mi ni / 2) none =
      val bi mi ni := by
  have ⟨hEv, hExtEv, hLt, hCo⟩ := neMatmulDstPort_even_and_bounds hV hbi hmi hni
  have hIdxLt : dst.offset bi mi ni / 2 < max buf.size ((dst.base + dst.extent b m n) / 2) := by omega
  have hMul : 2 * (dst.offset bi mi ni / 2) = dst.offset bi mi ni := by omega
  rw [Array.getD_eq_getD_getElem?]
  simp only [writeNeMatmulDstRegion, Array.getElem?_ofFn, hIdxLt, ↓reduceDIte, Option.getD_some,
    hMul, hCo]

private theorem read_writeNeMatmulDstRegion_outside_cell (buf : Surface UInt16)
    {dst : NeMatmulDstPort} {b m n byteOff : Nat}
    (hbEv : byteOff % 2 = 0)
    (hCo : dst.coordOf b m n byteOff = none)
    (hRow : dst.inWrittenRow b m n byteOff = false)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeNeMatmulDstRegion buf dst b m n (dst.extent b m n) val).getD (byteOff / 2) none =
      buf.getD (byteOff / 2) none := by
  have hMul : 2 * (byteOff / 2) = byteOff := by omega
  rw [Array.getD_eq_getD_getElem?]
  by_cases hlt : byteOff / 2 < max buf.size ((dst.base + dst.extent b m n) / 2)
  · simp only [writeNeMatmulDstRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some,
      hMul, hCo, hRow, Bool.false_eq_true, ↓reduceIte]
  · simp only [writeNeMatmulDstRegion, Array.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_none]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)]; rfl

private theorem read_writeNeMatmulDstRegion_disjoint (buf : Surface UInt16)
    {dst : NeMatmulDstPort} {b m n byteOff : Nat}
    (hV : NeMatmulDstPortValid dst b m n)
    (hbEv : byteOff % 2 = 0)
    (hDisj : byteOff < dst.base ∨ dst.base + dst.extent b m n ≤ byteOff)
    (val : Nat → Nat → Nat → Option UInt16) :
    (writeNeMatmulDstRegion buf dst b m n (dst.extent b m n) val).getD (byteOff / 2) none =
      buf.getD (byteOff / 2) none := by
  have ⟨hCo, hRow⟩ := neMatmulDstPort_disjoint_outside hV hDisj
  exact read_writeNeMatmulDstRegion_outside_cell buf hbEv hCo hRow val

/-- Key inter-slice preservation lemma: a DMA matmul slice writing rows `[m0, m0 + m)` of every
    head into `parentBase` preserves any earlier row `row' < m0` of ANY head `bi' < heads`,
    even when `heads ≥ 2` and `byteOff` falls inside `[dst.base, dst.base + dst.extent)`. -/
private theorem neMatmulDstPort_disjoint_earlier_row {dst : NeMatmulDstPort}
    {heads m n m0 totalM parentBase bi' row' col' : Nat}
    (hV : NeMatmulDstPortValid dst heads m n)
    (hDma : dst.isL2 = false)
    (hBase : dst.base = parentBase + m0 * alignUp (2 * n) 64)
    (hMSt : m = 1 ∨ dst.mStride = alignUp (2 * n) 64)
    (hNSt : heads = 1 ∨ dst.nStride = totalM * alignUp (2 * n) 64)
    (hmPos : 0 < m) (hBound : m0 + m ≤ totalM)
    (hbi' : bi' < heads) (hrow' : row' < m0) (hcol' : col' < n) :
    let rowBN := alignUp (2 * n) 64
    let byteOff := parentBase + (bi' * totalM + row') * rowBN + 2 * col'
    dst.coordOf heads m n byteOff = none ∧ dst.inWrittenRow heads m n byteOff = false := by
  intro rowBN byteOff
  have hRowGe : 2 * n ≤ rowBN := alignUp64_ge _
  have hRowPos : 0 < rowBN := by omega
  rcases hV with ⟨_, _, hMode⟩
  simp only [hDma, Bool.false_eq_true, ↓reduceIte] at hMode
  rcases hMode with ⟨_, hmGe, _, _, _⟩
  by_cases hbi0 : bi' = 0
  · have hlt : byteOff < dst.base := by
      dsimp only [byteOff, rowBN]
      rw [hbi0, Nat.zero_mul, Nat.zero_add, hBase]
      have := mul_add_lt_mul hrow' (show 2 * col' < alignUp (2 * n) 64 by omega)
      omega
    simp [NeMatmulDstPort.coordOf, NeMatmulDstPort.inWrittenRow, hlt]
  · have hNStEq : dst.nStride = totalM * rowBN := hNSt.resolve_left (by omega)
    have hGeBase : dst.base ≤ byteOff := by
      dsimp only [byteOff, rowBN]; rw [hBase]
      have h2 : totalM ≤ bi' * totalM := Nat.le_mul_of_pos_left totalM (by omega)
      have h3 : m0 * alignUp (2 * n) 64 ≤ (bi' * totalM + row') * alignUp (2 * n) 64 :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    have hNotLt : ¬(byteOff < dst.base) := by omega
    have hjEq : byteOff - dst.base =
        (bi' - 1) * (totalM * rowBN) + ((totalM - m0 + row') * rowBN + 2 * col') := by
      have h1 : bi' * totalM = (bi' - 1) * totalM + totalM := by
        cases bi' with | zero => omega | succ b' => simp [Nat.succ_mul]
      have h2 : (bi' * totalM + row') * rowBN =
          m0 * rowBN + ((bi' - 1) * (totalM * rowBN) + (totalM - m0 + row') * rowBN) := by
        rw [← Nat.mul_assoc (bi' - 1), ← Nat.add_mul, ← Nat.add_mul]
        congr 1; omega
      dsimp only [byteOff]; rw [h2, hBase]; dsimp only [rowBN]; omega
    have hRem1Lt : (totalM - m0 + row') * rowBN + 2 * col' < totalM * rowBN :=
      mul_add_lt_mul (by omega) (by omega)
    have hModN : (byteOff - dst.base) % dst.nStride = (totalM - m0 + row') * rowBN + 2 * col' := by
      rw [hNStEq, hjEq]; exact (div_mod_linear (a := bi' - 1) hRem1Lt).2
    have hNo : ¬((byteOff - dst.base) % dst.nStride / dst.mStride < m ∧
        (byteOff - dst.base) % dst.nStride % dst.mStride < rowBN) := by
      rw [hModN]
      rcases hMSt with rfl | hMEq
      · rintro ⟨hdiv, hmod⟩
        have hdiv0 : ((totalM - m0 + row') * rowBN + 2 * col') / dst.mStride = 0 := Nat.lt_one_iff.mp hdiv
        have hdm := Nat.div_add_mod ((totalM - m0 + row') * rowBN + 2 * col') dst.mStride
        have hml := Nat.mod_lt ((totalM - m0 + row') * rowBN + 2 * col') (Nat.lt_of_lt_of_le hRowPos hmGe)
        rw [hdiv0, Nat.mul_zero, Nat.zero_add] at hdm
        rw [Nat.mod_eq_of_lt (by omega)] at hmod
        have hGeRow : rowBN ≤ (totalM - m0 + row') * rowBN := Nat.le_mul_of_pos_left rowBN (by omega)
        omega
      · rintro ⟨hdiv, _⟩
        rw [hMEq, (div_mod_linear (a := totalM - m0 + row') (show 2 * col' < rowBN by omega)).1] at hdiv
        omega
    constructor
    · unfold NeMatmulDstPort.coordOf; simp only [hNotLt, ↓reduceIte]
      split
      · rename_i hc; exact absurd ⟨hc.2.1, by omega⟩ hNo
      · rfl
    · unfold NeMatmulDstPort.inWrittenRow
      simp only [hNotLt, hDma, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      by_cases h2 : (byteOff - dst.base) % dst.nStride / dst.mStride < m
      · exact Or.inr (fun h3 => hNo ⟨h2, h3⟩)
      · exact Or.inl (Or.inr h2)

private theorem readBuf_poisonL2_of_ne {st : ProgState} {stages : List L2Range} {t : MemTarget}
    (hne : t ≠ .l2) :
    ({ st with l2 := poisonRanges st.l2 stages } : ProgState).readBuf t = st.readBuf t := by
  cases t with | l2 => exact absurd rfl hne | inputSurf _ _ | outputSurf _ _ | scratch _ => rfl

/-- Shared buffer-write, output-preservation, and live-region frame lemma for any
    `ProgState.writeNeMatmulBuf` step followed by L2 stage poisoning. -/
private theorem writeNeMatmulBuf_effects
    {st stRaw : ProgState} {out0 : ValidatedSurface}
    {dst : NeMatmulDstPort} {heads m n : Nat}
    {val : Nat → Nat → Nat → Option UInt16} {stages : List L2Range}
    {boundReg : MemRegion} {boundD : TensorDims}
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hDstV : NeMatmulDstPortValid dst heads m n)
    (hOutMatch : (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true)
    (hTgt : dst.target = boundReg.target)
    (hRange : boundReg.port.base ≤ dst.base ∧
      dst.base + dst.extent heads m n ≤ boundReg.port.base + boundReg.port.extent boundD.c boundD.h boundD.w)
    (hWb : st.writeNeMatmulBuf dst heads m n val = .ok stRaw) :
    let st1 : ProgState := { stRaw with l2 := poisonRanges stRaw.l2 stages }
    (∃ y1, st1.outputs = #[(out0, y1)]) ∧
    st1.inputs = st.inputs ∧
    ((∀ a sp, dst.target ≠ .outputSurf a sp) → st1.outputs = st.outputs) ∧
    (∀ y0, st.outputs = #[(out0, y0)] →
      ((∀ a sp, dst.target ≠ .outputSurf a sp) ∧ st1.outputs = #[(out0, y0)]) ∨
      (∃ sp, dst.target = .outputSurf out0.sect.addr sp ∧
        st1.outputs = #[(out0, writeNeMatmulDstRegion y0 dst heads m n (dst.extent heads m n) val)])) ∧
    (∃ buf0, st.readBuf dst.target = .ok buf0 ∧
      stRaw.readBuf dst.target = .ok (writeNeMatmulDstRegion buf0 dst heads m n (dst.extent heads m n) val)) ∧
    (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
      regionDisjointFromWrite boundReg boundD liveReg liveD = true →
      (liveReg.target = .l2 →
        ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
      RegionMatches st1 liveReg liveD liveT) := by
  intro st1
  have hPresBuf : ∀ (buf : Surface UInt16) (liveReg : MemRegion) (liveD : TensorDims)
      (liveT : Tensor UInt16 liveD),
      RegionValid liveReg liveD →
      (∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        buf.getD (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col)) →
      (boundReg.port.base + boundReg.port.extent boundD.c boundD.h boundD.w ≤ liveReg.port.base ∨
        liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w ≤ boundReg.port.base) →
      ∀ (ch : Fin liveD.c) (r : Fin liveD.h) (col : Fin liveD.w),
        (writeNeMatmulDstRegion buf dst heads m n (dst.extent heads m n) val).getD
          (liveReg.port.offset ch.val r.val col.val / 2) none = some (liveT ch r col) := by
    intro buf liveReg liveD liveT hLiveV hElem hDisjRange ch r col
    have hbEv := memPort_offset_even hLiveV.2.2.2 ch.val r.val col.val
    have ⟨hbLo, hbHi⟩ := memPort_offset_bounds hLiveV.2.2.2 ch.isLt r.isLt col.isLt
    have hDisjB : liveReg.port.offset ch.val r.val col.val < dst.base ∨
        dst.base + dst.extent heads m n ≤ liveReg.port.offset ch.val r.val col.val := by omega
    rw [read_writeNeMatmulDstRegion_disjoint buf hDstV hbEv hDisjB]
    exact hElem ch r col
  rcases hOuts with ⟨y0, hy0⟩
  cases ht : dst.target with
  | inputSurf a sp => exact absurd ht (hDstV.2.1 a sp)
  | l2 =>
    unfold ProgState.writeNeMatmulBuf at hWb; rw [ht] at hWb; cases hWb
    refine ⟨⟨y0, hy0⟩, rfl, fun _ => rfl, fun y' hy' => Or.inl ⟨fun _ _ => by simp, hy'⟩,
      ⟨st.l2, rfl, rfl⟩, ?_⟩
    intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    apply regionMatches_poisonL2 hLiveV _ hStDisj
    rcases hLiveM with ⟨buf, hRead, hElem⟩
    cases hlt : liveReg.target with
    | inputSurf _ _ | outputSurf _ _ | scratch _ =>
      exact ⟨buf, by simpa [ProgState.readBuf, hlt] using hRead, hElem⟩
    | l2 =>
      simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
      unfold regionDisjointFromWrite at hDisj
      simp only [← hTgt, ht, hlt, targetsAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.or_eq_true, decide_eq_true_eq] at hDisj
      exact ⟨_, by dsimp only [ProgState.readBuf]; rw [hlt], hPresBuf st.l2 liveReg liveD liveT hLiveV hElem hDisj⟩
  | scratch scSz =>
    unfold ProgState.writeNeMatmulBuf at hWb; rw [ht] at hWb; cases hWb
    refine ⟨⟨y0, by simp [st1, hy0]⟩, rfl, fun _ => rfl, fun y' hy' => Or.inl ⟨fun _ _ => by simp, hy'⟩,
      ⟨st.scratch, rfl, rfl⟩, ?_⟩
    intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    apply regionMatches_poisonL2 hLiveV _ hStDisj
    rcases hLiveM with ⟨buf, hRead, hElem⟩
    cases hlt : liveReg.target with
    | inputSurf _ _ | outputSurf _ _ | l2 =>
      exact ⟨buf, by simpa [ProgState.readBuf, hlt] using hRead, hElem⟩
    | scratch sc2 =>
      simp only [ProgState.readBuf, hlt, Except.ok.injEq] at hRead; subst hRead
      unfold regionDisjointFromWrite at hDisj
      simp only [← hTgt, ht, hlt, targetsAlias, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Bool.or_eq_true, decide_eq_true_eq] at hDisj
      exact ⟨_, by dsimp only [ProgState.readBuf]; rw [hlt], hPresBuf st.scratch liveReg liveD liveT hLiveV hElem hDisj⟩
  | outputSurf addr sp =>
    simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
    have hAny : (#[(out0, y0)] : Array (ValidatedSurface × Surface UInt16)).any
        (fun p => p.1.sect.addr == out0.sect.addr) = true := by simp
    unfold ProgState.writeNeMatmulBuf at hWb
    rw [ht, hy0] at hWb; dsimp only at hWb; rw [hAny] at hWb
    simp only [↓reduceIte, Array.map_singleton, beq_self_eq_true, Except.ok.injEq] at hWb
    subst hWb
    refine ⟨⟨_, rfl⟩, rfl, fun hne => absurd rfl (hne _ _),
      fun y' hy' => Or.inr ⟨sp, rfl, by rw [hy0] at hy'; have hEq : y0 = y' := (by simpa using hy'); rw [← hEq]⟩,
      ⟨y0, by simp [ProgState.readBuf, hy0], by simp [ProgState.readBuf]⟩, ?_⟩
    intro liveReg liveD liveT hLiveV hLiveM hDisj hStDisj
    apply regionMatches_poisonL2 hLiveV _ hStDisj
    rcases hLiveM with ⟨buf, hRead, hElem⟩
    cases hlt : liveReg.target with
    | inputSurf _ _ | l2 | scratch _ =>
      exact ⟨buf, by simpa [ProgState.readBuf, hlt] using hRead, hElem⟩
    | outputSurf a2 sp2 =>
      by_cases ha : a2 = out0.sect.addr
      · subst ha
        simp only [ProgState.readBuf, hlt, hy0, beq_self_eq_true, Array.find?_singleton,
          ↓reduceIte, Except.ok.injEq] at hRead; subst hRead
        unfold regionDisjointFromWrite at hDisj
        simp only [← hTgt, ht, hlt, targetsAlias, beq_self_eq_true, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hDisj
        exact ⟨_, by dsimp only [ProgState.readBuf]; rw [hlt]; simp only [Array.find?_singleton, beq_self_eq_true, ↓reduceIte],
          hPresBuf y0 liveReg liveD liveT hLiveV hElem hDisj⟩
      · simp only [ProgState.readBuf, hlt, hy0, Array.find?_singleton,
          beq_eq_false_iff_ne.mpr (Ne.symm ha)] at hRead
        cases hRead

-- ============================================================================
-- 3. `validateDagNeMatmulRaw_sound`
-- ============================================================================

theorem validateDagNeMatmulRaw_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId : Nat}
    {ws : Array DecodedWrite}
    {heads m k n m0 totalM : Nat} {scaleBits : UInt16}
    {aReg bReg : MemRegion} {dst : NeMatmulDstPort} {stages : List L2Range}
    {st : ProgState}
    {ta : Tensor UInt16 { c := heads * totalM, h := 1, w := k }}
    {tb : Tensor UInt16 { c := heads * k, h := 1, w := n }}
    (hPos : 0 < heads ∧ 0 < m ∧ 0 < k ∧ 0 < n ∧ m0 + m ≤ totalM)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hAM : RegionMatches st aReg { c := heads * totalM, h := 1, w := k } ta)
    (hBM : RegionMatches st bReg { c := heads * k, h := 1, w := n } tb)
    (hVal : validateDagNeMatmulRaw info out0 totalTasks taskId ws heads m k n m0 totalM scaleBits
      aReg bReg = .ok (dst, stages)) :
    let cellVal (bi mi ni : Nat) : UInt16 :=
      if h : bi < heads ∧ mi < m ∧ ni < n then
        have hACh : bi * totalM + (m0 + mi) < heads * totalM :=
          calc bi * totalM + (m0 + mi) < bi * totalM + totalM := Nat.add_lt_add_left (by omega) _
            _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
            _ ≤ heads * totalM := Nat.mul_le_mul_right totalM h.1
        evalNeMatmulCell k scaleBits
          (fun ki => if hki : ki < k then ta ⟨bi * totalM + (m0 + mi), hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
          (fun ki => if hki : ki < k then
            have hBCh : bi * k + ki < heads * k :=
              calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ heads * k := Nat.mul_le_mul_right k h.1
            tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ni, h.2.2⟩
          else 0x0000)
      else 0x0000
    NeMatmulDstPortValid dst heads m n ∧
    (match dst.target with | .outputSurf addr _ => addr == out0.sect.addr | _ => true) = true ∧
    (dst.target = .l2 → ∀ r ∈ stages,
      r.disjoint { lo := dst.base, hi := dst.base + dst.extent heads m n } = true) ∧
    ∃ stRaw,
      st.writeNeMatmulBuf dst heads m n (fun bi mi ni => some (cellVal bi mi ni)) = .ok stRaw ∧
      Machine.stepNeMatmul info totalTasks taskId ws st =
        .ok { stRaw with l2 := poisonRanges stRaw.l2 stages } := by
  intro cellVal
  rcases hPos with ⟨hHPos, hMPos, hKPos, hNPos, hM0B⟩
  unfold validateDagNeMatmulRaw at hVal
  obtain ⟨_, hKnown, hVal1⟩ := except_bind_ok_dag hVal; have hKnown := requireNone_ok_dag hKnown
  obtain ⟨_, hReloc, hVal2⟩ := except_bind_ok_dag hVal1; have hReloc := requireNone_ok_dag hReloc
  obtain ⟨⟨db, dm, dk, dn⟩, hDims, hVal3⟩ := except_bind_ok_dag hVal2; dsimp only at hVal3
  obtain ⟨_, hDimsEq, hVal4⟩ := except_bind_ok_dag hVal3
  have hDimsEq := guardOk_ok_dag hDimsEq
  simp only [Bool.and_eq_true, beq_iff_eq] at hDimsEq
  rcases hDimsEq with ⟨⟨⟨hdb, hdm⟩, hdk⟩, hdn⟩
  subst db dm dk dn
  obtain ⟨ctrl, hCtrl, hVal⟩ := except_bind_ok_dag hVal4
  obtain ⟨_, hScEq, hVal⟩ := except_bind_ok_dag hVal
  have hScEq : ctrl.scaleBits = scaleBits := beq_iff_eq.mp (guardOk_ok_dag hScEq)
  obtain ⟨_, hSrc2, hVal⟩ := except_bind_ok_dag hVal
  have hSrc2Val : ∀ s2, ws.find? (·.byteAddr == regSrc2Cfg) = some s2 → s2.value = src2CfgValue := by
    intro s2 hs2; unfold checkDisabledSrc2 at hSrc2; simp only [hs2] at hSrc2
    exact beq_iff_eq.mp (guardOk_ok_dag hSrc2)
  obtain ⟨kern, hDecKern, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨src, hDecSrc, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨dst', hDecDst, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, _, hVal⟩ := except_bind_ok_dag hVal
  obtain ⟨_, hCanonA, hVal⟩ := except_bind_ok_dag hVal; have hCanonA := guardOk_ok_dag hCanonA
  obtain ⟨_, hKernMatch, hVal⟩ := except_bind_ok_dag hVal
  have hKernMatch := guardOk_ok_dag hKernMatch
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hKernMatch
  have hKernTgt : kern.target = aReg.target := memTarget_eq_of_beq (by simpa using hKernMatch.1.1.1)
  have hKernBase : kern.base = aReg.port.base + m0 * surfRow { c := heads * totalM, h := 1, w := k } :=
    hKernMatch.1.1.2
  have hKernChunk : kern.chunkSize = surfRow { c := heads * totalM, h := 1, w := k } := hKernMatch.1.2
  have hKernBatch : heads = 1 ∨ kern.batchStride = totalM * surfRow { c := heads * totalM, h := 1, w := k } :=
    hKernMatch.2
  obtain ⟨hSrcCond, hTail⟩ := ex_ite_1_3_ok hVal
  obtain ⟨_, hOutMatch, hTail⟩ := except_bind_ok_dag hTail; have hOutMatch := guardOk_ok_dag hOutMatch
  obtain ⟨_, hDisj, hTail⟩ := except_bind_ok_dag hTail
  obtain ⟨srcStage?, hDecSrcSt, hTail⟩ := except_bind_ok_dag hTail
  obtain ⟨dstStage?, hDecDstSt, hTail⟩ := except_bind_ok_dag hTail
  obtain ⟨_, hL2Ok, hPure⟩ := except_bind_ok_dag hTail
  cases hPure
  have ⟨bBuf, hReadB, hElemB⟩ :
      ∃ bBuf, st.readBuf src.target = .ok bBuf ∧
        ∀ (bi : Fin heads) (ki : Fin k) (ni : Fin n),
          bBuf.getD (src.offset bi.val ki.val ni.val / 2) none =
            some (tb ⟨bi.val * k + ki.val, mul_add_lt_mul bi.isLt ki.isLt⟩ ⟨0, Nat.zero_lt_one⟩ ni) := by
    rcases hSrcCond with ⟨hSrcL2, hL2Match⟩ | ⟨_, _, hCanonB, hSrcMatch⟩
    · have hL2Match := guardOk_ok_dag hL2Match
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hL2Match
      have hbTgt : bReg.target = .l2 := memTarget_eq_of_beq (by simpa using hL2Match.1.1.1)
      have ⟨hSrcTgt, hSrcNSt⟩ := decodeNeMatmulSrcPort_l2 hDecSrc hSrcL2
      rcases hBM with ⟨bBuf, hReadB0, hElemB0⟩
      refine ⟨bBuf, by rw [hSrcTgt, ← hbTgt]; exact hReadB0, fun bi ki ni => ?_⟩
      have hOff : src.offset bi.val ki.val ni.val = bReg.port.offset (bi.val * k + ki.val) 0 ni.val := by
        unfold NeMatmulSrcPort.offset MemPort.offset
        rw [hL2Match.1.2, hSrcNSt,
          mul_eq_of_eq_one_or_eq (mul_add_lt_mul bi.isLt ki.isLt) hL2Match.2,
          Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.mul_assoc]
        omega
      rw [hOff]; exact hElemB0 ⟨bi.val * k + ki.val, _⟩ ⟨0, Nat.zero_lt_one⟩ ni
    · have hCanonB := guardOk_ok_dag hCanonB
      have hSrcMatch := guardOk_ok_dag hSrcMatch
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSrcMatch
      have hSrcTgt : src.target = bReg.target := memTarget_eq_of_beq (by simpa using hSrcMatch.1.1.1)
      rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hCanonB) hBM with ⟨bBuf, hReadB0, hElemB0⟩
      refine ⟨bBuf, by rw [hSrcTgt]; exact hReadB0, fun bi ki ni => ?_⟩
      have hOff : src.offset bi.val ki.val ni.val =
          ({ layout := .chw, base := bReg.port.base,
             chanStride := surfRow { c := heads * k, h := 1, w := n },
             rowStride := surfRow { c := heads * k, h := 1, w := n } } : MemPort).offset
            (bi.val * k + ki.val) 0 ni.val := by
        unfold NeMatmulSrcPort.offset MemPort.offset; dsimp only
        rw [hSrcMatch.1.1.2,
          mul_eq_of_eq_one_or_eq bi.isLt hSrcMatch.2,
          mul_eq_of_eq_one_or_eq ki.isLt hSrcMatch.1.2,
          Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.mul_assoc]
        omega
      rw [hOff]; exact hElemB0 ⟨bi.val * k + ki.val, _⟩ ⟨0, Nat.zero_lt_one⟩ ni
  have hDstV := decodeNeMatmulDstPort_valid hDecDst
  rcases memRegionEquiv_regionMatches (memRegionEquiv_symm hCanonA) hAM with ⟨aBuf, hReadA0, hElemA0⟩
  have hReadA : st.readBuf kern.target = .ok aBuf := by rw [hKernTgt]; exact hReadA0
  have hElemA : ∀ (bi : Fin heads) (mi : Fin m) (ki : Fin k),
      aBuf.getD (kern.offset bi.val mi.val ki.val / 2) none =
        some (ta ⟨bi.val * totalM + (m0 + mi.val), mul_add_lt_mul bi.isLt (by omega)⟩ ⟨0, Nat.zero_lt_one⟩ ki) := by
    intro bi mi ki
    have hOff : kern.offset bi.val mi.val ki.val =
        ({ layout := .chw, base := aReg.port.base,
           chanStride := surfRow { c := heads * totalM, h := 1, w := k },
           rowStride := surfRow { c := heads * totalM, h := 1, w := k } } : MemPort).offset
          (bi.val * totalM + (m0 + mi.val)) 0 ki.val := by
      unfold NeMatmulKernPort.offset MemPort.offset; dsimp only
      rw [hKernBase, hKernChunk, mul_eq_of_eq_one_or_eq bi.isLt hKernBatch,
        Nat.zero_mul, Nat.add_zero, Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
      omega
    rw [hOff]; exact hElemA0 ⟨bi.val * totalM + (m0 + mi.val), _⟩ ⟨0, Nat.zero_lt_one⟩ ki
  have hAllA : allCoords heads m k (fun bi mi ki => (aBuf.getD (kern.offset bi mi ki / 2) none).isSome) = true :=
    allCoords_true_dag heads m k _ fun bi hbi mi hmi ki hki => by
      rw [hElemA ⟨bi, hbi⟩ ⟨mi, hmi⟩ ⟨ki, hki⟩]; rfl
  have hAllB : allCoords heads k n (fun bi ki ni => (bBuf.getD (src.offset bi ki ni / 2) none).isSome) = true :=
    allCoords_true_dag heads k n _ fun bi hbi ki hki ni hni => by
      rw [hElemB ⟨bi, hbi⟩ ⟨ki, hki⟩ ⟨ni, hni⟩]; rfl
  have hWbEq :
      st.writeNeMatmulBuf dst heads m n (fun bi mi ni =>
        some (evalNeMatmulCell k ctrl.scaleBits
          (fun ki => (aBuf.getD (kern.offset bi mi ki / 2) none).getD 0x0000)
          (fun ki => (bBuf.getD (src.offset bi ki ni / 2) none).getD 0x0000))) =
      st.writeNeMatmulBuf dst heads m n (fun bi mi ni => some (cellVal bi mi ni)) := by
    have hRegEq : ∀ buf,
        writeNeMatmulDstRegion buf dst heads m n (dst.extent heads m n) (fun bi mi ni =>
          some (evalNeMatmulCell k ctrl.scaleBits
            (fun ki => (aBuf.getD (kern.offset bi mi ki / 2) none).getD 0x0000)
            (fun ki => (bBuf.getD (src.offset bi ki ni / 2) none).getD 0x0000))) =
        writeNeMatmulDstRegion buf dst heads m n (dst.extent heads m n)
          (fun bi mi ni => some (cellVal bi mi ni)) := by
      intro buf; unfold writeNeMatmulDstRegion; congr 1; funext i
      cases hCo : dst.coordOf heads m n (2 * i.val) with
      | none => rfl
      | some triple =>
        rcases triple with ⟨bi, mi, ni⟩
        have hBounds : bi < heads ∧ mi < m ∧ ni < n := by
          unfold NeMatmulDstPort.coordOf at hCo
          split at hCo
          · cases hCo
          · dsimp only at hCo
            split at hCo
            · rename_i hc; cases hCo; exact ⟨hc.1, hc.2.1, hc.2.2.2⟩
            · cases hCo
        dsimp only [cellVal]
        rw [dite_eq_left_of_eq_true (eq_true hBounds), hScEq]
        congr 1
        exact evalNeMatmulCell_congr
          (fun ki hki => by rw [hElemA ⟨bi, hBounds.1⟩ ⟨mi, hBounds.2.1⟩ ⟨ki, hki⟩]; simp [hki])
          (fun ki hki => by rw [hElemB ⟨bi, hBounds.1⟩ ⟨ki, hki⟩ ⟨ni, hBounds.2.2⟩]; simp [hki])
    unfold ProgState.writeNeMatmulBuf
    cases dst.target with
    | inputSurf _ _ => rfl
    | outputSurf _ _ | l2 | scratch _ => simp only [hRegEq]
  have ⟨stRaw, hWb⟩ : ∃ stRaw, st.writeNeMatmulBuf dst heads m n (fun bi mi ni => some (cellVal bi mi ni)) = .ok stRaw := by
    rcases hOuts with ⟨y0, hy0⟩
    cases ht : dst.target with
    | inputSurf a sp => exact absurd ht (hDstV.2.1 a sp)
    | outputSurf addr sp =>
      simp only [ht, beq_iff_eq] at hOutMatch; subst hOutMatch
      have hAny : (#[(out0, y0)] : Array (ValidatedSurface × Surface UInt16)).any
          (fun p => p.1.sect.addr == out0.sect.addr) = true := by simp
      exact ⟨_, by unfold ProgState.writeNeMatmulBuf; rw [ht, hy0]; dsimp only; rw [hAny]; rfl⟩
    | l2 | scratch _ => exact ⟨_, by unfold ProgState.writeNeMatmulBuf; rw [ht]⟩
  have hDstStageDisj : dst.target = .l2 → ∀ r ∈ srcStage?.toList ++ dstStage?.toList,
      r.disjoint { lo := dst.base, hi := dst.base + dst.extent heads m n } = true := by
    intro hL2 r hr
    have hDstNone := decodeNeMatmulDstStage_none_of_l2 hDecDstSt hL2
    subst hDstNone
    simp only [Option.toList_none, List.append_nil] at hr
    cases hss : srcStage? with
    | none => simp [hss] at hr
    | some s =>
      simp only [hss, Option.toList_some, List.mem_singleton] at hr; subst hr
      have hSplit :
          neMatmulL2Accesses src dst heads m k n (some r) none =
          ((match src.target with
            | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent heads k n }, isWrite := false }]
            | _ => []) ++ [L2Access.mk r true]) ++
          [{ range := { lo := dst.base, hi := dst.base + dst.extent heads m n }, isWrite := true }] := by
        simp [neMatmulL2Accesses, hL2, List.append_assoc]; rfl
      rw [hss, hSplit] at hL2Ok
      exact checkIntraTaskL2_append hL2Ok (List.mem_append_right _ (List.mem_singleton_self _))
        (List.mem_singleton_self _) (Or.inl rfl)
  refine ⟨hDstV, hOutMatch, hDstStageDisj, stRaw, hWb, ?_⟩
  unfold Machine.stepNeMatmul
  cases hs2 : ws.find? (·.byteAddr == regSrc2Cfg) with
  | none =>
    simp only [hKnown, hReloc, hDims, hCtrl, hDecKern, hDecSrc, hDecDst, hDisj, hDecSrcSt,
      hDecDstSt, hL2Ok, hReadA, hAllA, hReadB, hAllB, Bool.not_true, Bool.false_eq_true,
      ↓reduceIte, bind, Except.bind, pure, Except.pure, hWbEq, hWb]
  | some s2 =>
    have hv := hSrc2Val s2 hs2
    simp only [hKnown, hReloc, hDims, hCtrl, hv, bne_self_eq_false, hDecKern, hDecSrc, hDecDst,
      hDisj, hDecSrcSt, hDecDstSt, hL2Ok, hReadA, hAllA, hReadB, hAllB, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure, hWbEq, hWb]

-- ============================================================================
-- 4. `validateDagNeMatmulSingle_sound`
-- ============================================================================

private theorem canonChw_h1_inWrittenRow_false_imp_disjoint {base c w b : Nat}
    (hcPos : 0 < c) (hwPos : 0 < w)
    (hRowF : (MemPort.mk .chw base (alignUp (2 * w) 64) (alignUp (2 * w) 64)).inWrittenRow
      c 1 w ((MemPort.mk .chw base (alignUp (2 * w) 64) (alignUp (2 * w) 64)).extent c 1 w) b = false) :
    b < base ∨ base + (MemPort.mk .chw base (alignUp (2 * w) 64) (alignUp (2 * w) 64)).extent c 1 w ≤ b := by
  by_cases hlt : b < base
  · exact Or.inl hlt
  · right
    by_cases hGe : base + (MemPort.mk .chw base (alignUp (2 * w) 64) (alignUp (2 * w) 64)).extent c 1 w ≤ b
    · exact hGe
    · exfalso
      have hRowW := alignUp64_ge (2 * w)
      have hRowPos : 0 < alignUp (2 * w) 64 := by omega
      have hExtEq := canonChw_h1_extent (base := base) (w := w) hcPos
      have hchLt : (b - base) / alignUp (2 * w) 64 < c :=
        Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
      have hremLt : (b - base) % alignUp (2 * w) 64 < alignUp (2 * w) 64 := Nat.mod_lt _ hRowPos
      have hdiv0 := Nat.div_eq_of_lt hremLt
      have hmod0 := Nat.mod_eq_of_lt hremLt
      have hNotGe : ¬(b ≥ base + (MemPort.mk .chw base (alignUp (2 * w) 64) (alignUp (2 * w) 64)).extent c 1 w) := by omega
      unfold MemPort.inWrittenRow at hRowF
      simp only [hlt, hNotGe, hchLt, hdiv0, hmod0, Nat.zero_lt_one, hremLt,
        decide_true, Bool.and_self] at hRowF
      cases hRowF

theorem validateDagNeMatmulSingle_sound
    {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId : Nat}
    {ws : Array DecodedWrite}
    {heads m k n : Nat} {scaleBits : UInt16}
    {aReg bReg dstReg : MemRegion} {stages : List L2Range}
    {st : ProgState}
    {ta : Tensor UInt16 { c := heads * m, h := 1, w := k }}
    {tb : Tensor UInt16 { c := heads * k, h := 1, w := n }}
    (hPos : 0 < heads ∧ 0 < m ∧ 0 < k ∧ 0 < n)
    (hOuts : ∃ y, st.outputs = #[(out0, y)])
    (hAM : RegionMatches st aReg { c := heads * m, h := 1, w := k } ta)
    (hBM : RegionMatches st bReg { c := heads * k, h := 1, w := n } tb)
    (hVal : validateDagNeMatmulSingle info out0 totalTasks taskId ws heads m k n scaleBits aReg bReg =
      .ok (dstReg, stages)) :
    let outDims : TensorDims := { c := heads * m, h := 1, w := n }
    let outT : Tensor UInt16 outDims := fun outCh _ ni =>
      let bi := outCh.val / m
      let mi := outCh.val % m
      have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
      have hmi : mi < m := Nat.mod_lt _ hPos.2.1
      have hACh : bi * m + mi < heads * m :=
        calc bi * m + mi < bi * m + m := Nat.add_lt_add_left hmi _
          _ = (bi + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * m := Nat.mul_le_mul_right m hbi
      evalNeMatmulCell k scaleBits
        (fun ki => if hki : ki < k then ta ⟨bi * m + mi, hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
        (fun ki => if hki : ki < k then
          have hBCh : bi * k + ki < heads * k :=
            calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
              _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * k := Nat.mul_le_mul_right k hbi
          tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
        else 0x0000)
    RegionValid dstReg outDims ∧
    TensorNormed outDims outT ∧
    ∃ st', Machine.stepNeMatmul info totalTasks taskId ws st = .ok st' ∧
      (∃ y', st'.outputs = #[(out0, y')]) ∧
      RegionMatches st' dstReg outDims outT ∧
      OutputsPreservedOutside out0 dstReg outDims st st' ∧
      (∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
        regionDisjointFromWrite dstReg outDims liveReg liveD = true →
        (liveReg.target = .l2 →
          ∀ r ∈ stages,
            r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
        RegionMatches st' liveReg liveD liveT) := by
  intro outDims outT
  rcases hPos with ⟨hHPos, hMPos, hKPos, hNPos⟩
  unfold validateDagNeMatmulSingle at hVal
  obtain ⟨⟨dst, stages'⟩, hRaw, hAfter⟩ := except_bind_ok_dag hVal; dsimp only at hAfter
  obtain ⟨hDstPortV, hOutMatch, hDstStageDisj, stRaw, hWb, hStepRaw⟩ :=
    validateDagNeMatmulRaw_sound ⟨hHPos, hMPos, hKPos, hNPos, by omega⟩ hOuts hAM hBM hRaw
  let cellVal : Nat → Nat → Nat → UInt16 := fun bi mi ni =>
    if h : bi < heads ∧ mi < m ∧ ni < n then
      evalNeMatmulCell k scaleBits
        (fun ki => if hki : ki < k then ta ⟨bi * m + (0 + mi), mul_add_lt_mul h.1 (by omega)⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
        (fun ki => if hki : ki < k then tb ⟨bi * k + ki, mul_add_lt_mul h.1 hki⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ni, h.2.2⟩ else 0x0000)
    else 0x0000
  have hCellEq : ∀ (outCh : Fin outDims.c) (r : Fin outDims.h) (ni : Fin outDims.w),
      cellVal (outCh.val / m) (outCh.val % m) ni.val = outT outCh r ni := by
    intro outCh r ni
    have hbi : outCh.val / m < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
    have hmi : outCh.val % m < m := Nat.mod_lt _ hMPos
    have hni : ni.val < n := ni.isLt
    simp only [cellVal, outT, hbi, hmi, hni, and_self, ↓reduceDIte]
    exact evalNeMatmulCell_congr
      (fun ki hki => by simp only [hki, ↓reduceDIte, Nat.zero_add])
      (fun ki hki => by simp only [hki, ↓reduceDIte, Fin.eta])
  have hOutNorm : TensorNormed outDims outT := fun _ _ _ => neNorm_evalNeMatmulCell _ _ _ _
  have hOutPos : 0 < outDims.c ∧ 0 < outDims.h ∧ 0 < outDims.w :=
    ⟨Nat.mul_pos hHPos hMPos, Nat.zero_lt_one, hNPos⟩
  -- Unify L2 vs DMA destination geometry
  have ⟨hDstV, hTgtEq, hBaseEq, hExtEq, hOffEq, hOutPresDisj⟩ :
      RegionValid dstReg outDims ∧
      dst.target = dstReg.target ∧
      dstReg.port.base = dst.base ∧
      dst.extent heads m n = dstReg.port.extent outDims.c outDims.h outDims.w ∧
      (∀ (outCh : Fin outDims.c) (r : Fin outDims.h) (ni : Fin outDims.w),
        dstReg.port.offset outCh.val r.val ni.val = dst.offset (outCh.val / m) (outCh.val % m) ni.val) ∧
      (∀ b, dst.target ≠ .l2 → dstReg.port.inWrittenRow outDims.c outDims.h outDims.w
        (dstReg.port.extent outDims.c outDims.h outDims.w) b = false →
        b < dst.base ∨ dst.base + dst.extent heads m n ≤ b) ∧
      stages' = stages := by
    cases hL2 : dst.isL2 with
    | true =>
      simp only [hL2, ↓reduceIte, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hAfter
      rcases hAfter with ⟨rfl, rfl⟩
      rcases hDstPortV with ⟨hBase64, _, hMode⟩
      simp only [hL2, ↓reduceIte] at hMode
      rcases hMode with ⟨hTgtL2, hmSt, hnSt⟩
      have hGe8 := alignUp8_ge_dag n
      have hDvd8 := alignUp8_dvd_dag n
      have hm16 : dst.mStride % 16 = 0 := by rw [hmSt]; omega
      refine ⟨⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2,
          ⟨hBase64, hm16, mul_mod_zero_of_right hm16, by dsimp only [outDims]; rw [hmSt]; omega, Nat.le_refl _⟩⟩,
        hTgtL2, rfl,
        by unfold NeMatmulDstPort.extent MemPort.extent; simp only [hL2, ↓reduceIte, outDims, hmSt, Nat.one_mul, Nat.mul_assoc],
        fun outCh r ni => by
          have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
          have hRec : outCh.val / m * m + outCh.val % m = outCh.val := by rw [Nat.mul_comm, Nat.div_add_mod]
          unfold MemPort.offset NeMatmulDstPort.offset
          simp only [hr0, Nat.zero_mul, Nat.add_zero, hnSt]
          calc dst.base + outCh.val * dst.mStride + 2 * ni.val
              = dst.base + (outCh.val / m * m + outCh.val % m) * dst.mStride + 2 * ni.val := by rw [hRec]
            _ = dst.base + outCh.val / m * (m * dst.mStride) + outCh.val % m * dst.mStride + 2 * ni.val := by
                rw [Nat.add_mul, Nat.mul_assoc]; omega,
        fun _ hNe => absurd hTgtL2 hNe, rfl⟩
    | false =>
      simp only [hL2, Bool.false_eq_true, ↓reduceIte] at hAfter
      obtain ⟨_, hStOk, hPure⟩ := except_bind_ok_dag hAfter
      have hStOk := guardOk_ok_dag hStOk
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hStOk
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
      rcases hPure with ⟨rfl, rfl⟩
      have hr64 : surfRow outDims % 64 = 0 := alignUp64_dvd _
      have hExt : dst.extent heads m n =
          (MemPort.mk .chw dst.base (surfRow outDims) (surfRow outDims)).extent outDims.c outDims.h outDims.w := by
        dsimp only [outDims, surfRow] at hStOk ⊢
        rw [canonChw_h1_extent hOutPos.1]
        unfold NeMatmulDstPort.extent; simp only [hL2, Bool.false_eq_true, ↓reduceIte]
        rw [mul_eq_of_eq_one_or_eq (by omega : m - 1 < m) hStOk.1,
            mul_eq_of_eq_one_or_eq (by omega : heads - 1 < heads) hStOk.2]
        have h1 : (heads - 1) * (m * alignUp (2 * n) 64) + (m - 1) * alignUp (2 * n) 64 + alignUp (2 * n) 64 =
            ((heads - 1) * m + (m - 1) + 1) * alignUp (2 * n) 64 := by
          rw [← Nat.mul_assoc, Nat.add_mul, Nat.add_mul, Nat.one_mul]
        rw [h1]; congr 1
        dsimp only [outDims]
        cases heads with | zero => omega | succ h' => simp [Nat.succ_mul]; omega
      refine ⟨⟨hOutPos.1, hOutPos.2.1, hOutPos.2.2, ⟨hDstPortV.1, hr64, hr64, alignUp64_ge _, by simp [outDims]⟩⟩,
        rfl, rfl, hExt,
        fun outCh r ni => by
          have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
          have hbi : outCh.val / m < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
          have hmi : outCh.val % m < m := Nat.mod_lt _ hMPos
          have hRec : outCh.val / m * m + outCh.val % m = outCh.val := by rw [Nat.mul_comm, Nat.div_add_mod]
          unfold MemPort.offset NeMatmulDstPort.offset
          simp only [hr0, Nat.zero_mul, Nat.add_zero]
          rw [mul_eq_of_eq_one_or_eq hbi hStOk.2, mul_eq_of_eq_one_or_eq hmi hStOk.1]
          calc dst.base + outCh.val * surfRow outDims + 2 * ni.val
              = dst.base + (outCh.val / m * m + outCh.val % m) * surfRow outDims + 2 * ni.val := by rw [hRec]
            _ = dst.base + outCh.val / m * (m * surfRow outDims) + outCh.val % m * surfRow outDims + 2 * ni.val := by
                rw [Nat.add_mul, Nat.mul_assoc]; omega,
        fun b _ hRowF => by
          dsimp only [outDims, surfRow] at hRowF hExt
          have hDisj0 := canonChw_h1_inWrittenRow_false_imp_disjoint hOutPos.1 hNPos hRowF
          rwa [← hExt] at hDisj0, rfl⟩
  rcases hOutPresDisj with ⟨hOutPresDisj, rfl⟩
  obtain ⟨hOuts1, hIn1, hNoOut1, hOutShape, ⟨buf0, _, hReadRaw⟩, hFrame⟩ :=
    writeNeMatmulBuf_effects hOuts hDstPortV hOutMatch hTgtEq
      (by rw [hBaseEq, ← hExtEq]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩) hWb
  have hDstMRaw : RegionMatches stRaw dstReg outDims outT := by
    refine ⟨_, hTgtEq ▸ hReadRaw, fun outCh r ni => ?_⟩
    have hbi : outCh.val / m < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
    have hmi : outCh.val % m < m := Nat.mod_lt _ hMPos
    rw [hOffEq outCh r ni, read_writeNeMatmulDstRegion_same buf0 hDstPortV hbi hmi ni.isLt]
    exact congrArg some (hCellEq outCh r ni)
  have hStageDisjDst : dstReg.target = .l2 → ∀ r ∈ stages',
      r.disjoint { lo := dstReg.port.base, hi := dstReg.port.base + dstReg.port.extent outDims.c outDims.h outDims.w } = true := by
    intro hL2 r hr
    rw [hBaseEq, ← hExtEq]
    exact hDstStageDisj (hTgtEq.trans hL2) r hr
  refine ⟨hDstV, hOutNorm, _, hStepRaw, hOuts1,
    regionMatches_poisonL2 hDstV hDstMRaw hStageDisjDst,
    ⟨hIn1, fun hne => hNoOut1 (fun a sp heq => hne a sp (hTgtEq.symm.trans heq)),
      fun y1 y2 hy1 hy2 b hbEv _ hRowF => by
        rcases hOutShape y1 hy1 with ⟨_, hy2'⟩ | ⟨sp, hOutEq, hy2'⟩
        · rw [hy2'] at hy2; have : y1 = y2 := by simpa using hy2
          rw [this]
        · rw [hy2'] at hy2
          have h2 : writeNeMatmulDstRegion y1 dst heads m n (dst.extent heads m n)
              (fun bi mi ni => some (cellVal bi mi ni)) = y2 := by
            simp only [Array.mk.injEq, List.cons.injEq, Prod.mk.injEq, true_and, and_true] at hy2
            exact hy2
          rw [← h2]
          exact read_writeNeMatmulDstRegion_disjoint y1 hDstPortV hbEv
            (hOutPresDisj b (by rw [hOutEq]; simp) hRowF) _⟩,
    hFrame⟩

-- ============================================================================
-- 5. Multi-Slice MatMul (`splitMatmulSliceGroup` + `validateMatmulSlices_sound`)
-- ============================================================================

/-- Partition invariant for a list of matmul row-slices `(sliceOutId, m0, mi)` covering `[curM0, totalM)`. -/
@[expose] def MatmulSlicePartition (curM0 totalM : Nat) : List (ValueId × Nat × Nat) → Prop
  | [] => curM0 = totalM
  | (_, m0, mi) :: rest =>
    m0 = curM0 ∧ 1 ≤ mi ∧ mi ≤ 16 ∧ curM0 + mi ≤ totalM ∧ MatmulSlicePartition (curM0 + mi) totalM rest

private theorem matmulSlicePartition_snoc {curM0 mEnd : Nat}
    {xs : List (ValueId × Nat × Nat)} {s : ValueId × Nat × Nat}
    (hPart : MatmulSlicePartition curM0 mEnd xs)
    (hm0 : s.2.1 = mEnd) (hmi1 : 1 ≤ s.2.2) (hmi16 : s.2.2 ≤ 16) :
    MatmulSlicePartition curM0 (mEnd + s.2.2) (xs ++ [s]) := by
  induction xs generalizing curM0 with
  | nil =>
    unfold MatmulSlicePartition at hPart ⊢
    rcases s with ⟨id, m0, mi⟩; dsimp only at hm0 hmi1 hmi16 ⊢
    unfold MatmulSlicePartition
    exact ⟨by omega, hmi1, hmi16, by omega, by omega⟩
  | cons x rest ih =>
    rcases x with ⟨id, m0, mi⟩
    rcases hPart with ⟨rfl, h1, h16, hB, hR⟩
    exact ⟨rfl, h1, h16, by omega, ih hR⟩

/-- Pure structural/semantic specification of `splitMatmulSliceGroup`. -/
theorem splitMatmulSliceGroup_props
    {aId bId : ValueId} {heads k n totalM : Nat} {scaleBits : UInt16} :
    ∀ {expM0 : Nat} {acc : List (ValueId × Nat × Nat)} {nds remNds : List DagAneNode}
      {slices : List (ValueId × Nat × Nat)} {joinOutId : ValueId},
      MatmulSlicePartition 0 expM0 acc.reverse →
      splitMatmulSliceGroup aId bId heads k n totalM scaleBits expM0 acc nds =
        some (slices, joinOutId, remNds) →
      ∃ preSlices : List (ValueId × Nat × Nat),
        slices = acc.reverse ++ preSlices ∧
        slices.length ≥ 2 ∧
        MatmulSlicePartition 0 totalM slices ∧
        nds = (preSlices.map fun s =>
          DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits) ++
          (.matmulJoin (slices.map (·.1)) joinOutId heads totalM n (slices.map (·.2.2)) :: remNds)
  | _, _, [], _, _, _, _, h => by simp [splitMatmulSliceGroup] at h
  | expM0, acc, nd :: rest, remNds, slices, joinOutId, hAccPart, h => by
    cases nd with
    | neMatmul aId' bId' sOutId heads' mi k' n' m0' totalM' sc' =>
      unfold splitMatmulSliceGroup at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha', hb'⟩, hh'⟩, hk'⟩, hn'⟩, ht'⟩, hs'⟩, hm0'⟩, hmi1⟩, hmi16⟩, _⟩
        subst aId' bId' heads' k' n' totalM' sc' m0'
        have hAccPart' : MatmulSlicePartition 0 (expM0 + mi) ((sOutId, expM0, mi) :: acc).reverse := by
          rw [List.reverse_cons]
          exact matmulSlicePartition_snoc (s := (sOutId, expM0, mi)) hAccPart rfl hmi1 hmi16
        obtain ⟨preRest, hSlEq, hLen, hPart, hRestEq⟩ := splitMatmulSliceGroup_props hAccPart' h
        exact ⟨(sOutId, expM0, mi) :: preRest, by rw [hSlEq, List.reverse_cons, List.append_assoc]; rfl,
          hLen, hPart, by rw [hRestEq]; rfl⟩
      · cases h
    | matmulJoin jInIds jOutId jHeads jTotalM jN jSliceMs =>
      unfold splitMatmulSliceGroup at h; dsimp only at h
      split at h
      · rename_i hc; cases h
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        rcases hc with ⟨⟨⟨⟨⟨⟨hEnd, hLen⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
        exact ⟨[], by simp, hLen, hEnd ▸ hAccPart, rfl⟩
      · cases h
    | _ => simp [splitMatmulSliceGroup] at h

private theorem dagNodesValid_append_split :
    ∀ {l1 l2 : List DagAneNode} {se0 se2 : List (ValueId × TensorDims)},
      DagNodesValid se0 (l1 ++ l2) se2 →
      ∃ se1, DagNodesValid se0 l1 se1 ∧ DagNodesValid se1 l2 se2
  | [], _, se0, _, h => ⟨se0, rfl, h⟩
  | _ :: _, _, _, _, ⟨hx, hrest⟩ => by
    obtain ⟨se1, h1, h2⟩ := dagNodesValid_append_split hrest
    exact ⟨se1, ⟨hx, h1⟩, h2⟩

private theorem evalDagNodes_append :
    ∀ {l1 l2 : List DagAneNode} {ve0 ve1 : DagEnv},
      evalDagNodes ve0 l1 = some ve1 →
      evalDagNodes ve0 (l1 ++ l2) = evalDagNodes ve1 l2
  | [], _, _, _, h => by cases h; rfl
  | x :: xs, l2, ve0, ve1, h => by
    unfold evalDagNodes at h
    cases hx : evalDagNode ve0 x with
    | none => simp [hx] at h
    | some ve' =>
      simp only [hx] at h
      rw [List.cons_append]
      change (match evalDagNode ve0 x with | none => none | some env' => evalDagNodes env' (xs ++ l2)) = _
      rw [hx]
      exact evalDagNodes_append h

private theorem dagNodesValid_neMatmul_not_mem {aId bId v : ValueId}
    {heads k n totalM : Nat} {scaleBits : UInt16} :
    ∀ {l : List (ValueId × Nat × Nat)} {se se' : List (ValueId × TensorDims)},
      DagNodesValid se (l.map fun s => DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits) se' →
      (lookupShape se v).isSome = true →
      ∀ s' ∈ l, s'.1 ≠ v
  | [], _, _, _, _, _, hm => by cases hm
  | x :: xs, se, se', ⟨hxV, hxsV⟩, hSome, s', hm => by
    have hxNe : x.1 ≠ v := fun hEq => by subst hEq; rw [hxV.2.2.2.2.2.2.2.1] at hSome; cases hSome
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hxNe
    · exact dagNodesValid_neMatmul_not_mem hxsV
        (by unfold lookupShape; simp [DagAneNode.outId, beq_eq_false_iff_ne.mpr hxNe, hSome]) s' hm'

/-- Pure mathematical evaluation of the slice-run + `.matmulJoin` produces the exact full
    `heads × totalM × n` matmul tensor. -/
theorem evalDagNodes_matmulSliceGroup
    {aId bId joinOutId : ValueId} {heads k n totalM : Nat} {scaleBits : UInt16}
    {ta : Tensor UInt16 { c := heads * totalM, h := 1, w := k }}
    {tb : Tensor UInt16 { c := heads * k, h := 1, w := n }}
    (hPos : 0 < heads ∧ 0 < totalM ∧ 0 < k ∧ 0 < n) :
    ∀ {sEnv sEnvAfter : List (ValueId × TensorDims)} {vEnv : DagEnv}
      {slices : List (ValueId × Nat × Nat)},
      let sliceNodes := slices.map fun s =>
        DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits
      let joinNode := DagAneNode.matmulJoin (slices.map (·.1)) joinOutId heads totalM n (slices.map (·.2.2))
      DagNodesValid sEnv (sliceNodes ++ [joinNode]) sEnvAfter →
      (∀ v, (lookupDagVal vEnv v).isSome = (lookupShape sEnv v).isSome) →
      lookupDagVal vEnv aId = some ⟨{ c := heads * totalM, h := 1, w := k }, ta⟩ →
      lookupDagVal vEnv bId = some ⟨{ c := heads * k, h := 1, w := n }, tb⟩ →
      MatmulSlicePartition 0 totalM slices →
      ∃ vEnvMid,
        let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
        let fullOutT : Tensor UInt16 outDims := fun outCh _ ni =>
          let bi := outCh.val / totalM
          let row := outCh.val % totalM
          have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
          have hrow : row < totalM := Nat.mod_lt _ hPos.2.1
          have hACh : bi * totalM + row < heads * totalM :=
            calc bi * totalM + row < bi * totalM + totalM := Nat.add_lt_add_left hrow _
              _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * totalM := Nat.mul_le_mul_right totalM hbi
          evalNeMatmulCell k scaleBits
            (fun ki => if hki : ki < k then ta ⟨bi * totalM + row, hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
            (fun ki => if hki : ki < k then
              have hBCh : bi * k + ki < heads * k :=
                calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
                  _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
                  _ ≤ heads * k := Nat.mul_le_mul_right k hbi
              tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
            else 0x0000)
        evalDagNodes vEnv (sliceNodes ++ [joinNode]) = some ((joinOutId, ⟨outDims, fullOutT⟩) :: vEnvMid) ∧
        (∀ v, (lookupDagVal ((joinOutId, ⟨outDims, fullOutT⟩) :: vEnvMid) v).isSome =
          (lookupShape sEnvAfter v).isSome) ∧
        (∀ v, (∀ s ∈ slices, s.1 ≠ v) → joinOutId ≠ v →
          lookupDagVal ((joinOutId, ⟨outDims, fullOutT⟩) :: vEnvMid) v = lookupDagVal vEnv v) := by
  intro sEnv sEnvAfter vEnv slices sliceNodes joinNode hValid hDom hLuA hLuB hPart
  let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
  let fullOutT : Tensor UInt16 outDims := fun outCh _ ni =>
    let bi := outCh.val / totalM
    let row := outCh.val % totalM
    have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
    have hrow : row < totalM := Nat.mod_lt _ hPos.2.1
    evalNeMatmulCell k scaleBits
      (fun ki => if hki : ki < k then ta ⟨bi * totalM + row, mul_add_lt_mul hbi hrow⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
      (fun ki => if hki : ki < k then tb ⟨bi * k + ki, mul_add_lt_mul hbi hki⟩ ⟨0, Nat.zero_lt_one⟩ ni else 0x0000)
  have hEvalSlices :
      ∀ {curM0 : Nat} {sl : List (ValueId × Nat × Nat)}
        {se0 se1 : List (ValueId × TensorDims)} {ve0 : DagEnv},
        DagNodesValid se0 (sl.map fun s => DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits) se1 →
        (∀ v, (lookupDagVal ve0 v).isSome = (lookupShape se0 v).isSome) →
        lookupDagVal ve0 aId = some ⟨{ c := heads * totalM, h := 1, w := k }, ta⟩ →
        lookupDagVal ve0 bId = some ⟨{ c := heads * k, h := 1, w := n }, tb⟩ →
        MatmulSlicePartition curM0 totalM sl →
        ∃ ve1 ts,
          evalDagNodes ve0 (sl.map fun s => DagAneNode.neMatmul aId bId s.1 heads s.2.2 k n s.2.1 totalM scaleBits) = some ve1 ∧
          (∀ v, (lookupDagVal ve1 v).isSome = (lookupShape se1 v).isSome) ∧
          (∀ v, (∀ s ∈ sl, s.1 ≠ v) → lookupDagVal ve1 v = lookupDagVal ve0 v) ∧
          lookupDagMatmulJoinInputs ve1 heads n (sl.map (·.1)) (sl.map (·.2.2)) = some ts ∧
          (∀ (bi : Fin heads) (remM : Nat) (hrem : curM0 + remM < totalM) (ni : Fin n),
            evalMatmulJoinPixel heads n ts bi.val remM ni =
              fullOutT ⟨bi.val * totalM + (curM0 + remM), mul_add_lt_mul bi.isLt hrem⟩ ⟨0, Nat.zero_lt_one⟩ ni) := by
    intro curM0 sl
    induction sl generalizing curM0 with
    | nil =>
      intro se0 se1 ve0 hV hD _ _ hP
      dsimp only [List.map, DagNodesValid] at hV; dsimp only [MatmulSlicePartition] at hP; subst hV
      exact ⟨ve0, [], rfl, hD, fun _ _ => rfl, rfl, fun _ _ hrem => by omega⟩
    | cons s rest ih =>
      rcases s with ⟨sOutId, m0, mi⟩
      intro se0 se1 ve0 ⟨hNdV, hRestV⟩ hD hA hB ⟨hm0Eq, hmi1, _, hBound, hPRest⟩
      subst m0
      have hFreshV : lookupDagVal ve0 sOutId = none := lookupDagVal_none_of_shape_none hD hNdV.2.2.2.2.2.2.2.1
      have hNeA : sOutId ≠ aId := fun hEq => by subst hEq; rw [hFreshV] at hA; cases hA
      have hNeB : sOutId ≠ bId := fun hEq => by subst hEq; rw [hFreshV] at hB; cases hB
      let sliceT : Tensor UInt16 { c := heads * mi, h := 1, w := n } := fun outCh _ ni =>
        let bi := outCh.val / mi
        let mi' := outCh.val % mi
        have hbi : bi < heads := Nat.div_lt_of_lt_mul (Nat.mul_comm heads mi ▸ outCh.isLt)
        have hmi' : mi' < mi := Nat.mod_lt _ (by omega)
        evalNeMatmulCell k scaleBits
          (fun ki => if hki : ki < k then ta ⟨bi * totalM + (curM0 + mi'), mul_add_lt_mul hbi (by omega)⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
          (fun ki => if hki : ki < k then tb ⟨bi * k + ki, mul_add_lt_mul hbi hki⟩ ⟨0, Nat.zero_lt_one⟩ ni else 0x0000)
      have hEv1 : evalDagNode ve0 (.neMatmul aId bId sOutId heads mi k n curM0 totalM scaleBits) =
          some ((sOutId, ⟨{ c := heads * mi, h := 1, w := n }, sliceT⟩) :: ve0) := by
        have hc : ({ c := heads * totalM, h := 1, w := k } : TensorDims) = { c := heads * totalM, h := 1, w := k } ∧
            ({ c := heads * k, h := 1, w := n } : TensorDims) = { c := heads * k, h := 1, w := n } ∧
            0 < heads ∧ 0 < mi ∧ curM0 + mi ≤ totalM := ⟨rfl, rfl, hPos.1, by omega, hBound⟩
        dsimp only [evalDagNode]; rw [hA, hB]; dsimp only
        rw [dite_eq_left_of_eq_true (eq_true hc)]
      have hD1 : ∀ v, (lookupDagVal ((sOutId, ⟨{ c := heads * mi, h := 1, w := n }, sliceT⟩) :: ve0) v).isSome =
          (lookupShape ((sOutId, { c := heads * mi, h := 1, w := n }) :: se0) v).isSome := fun v => by
        unfold lookupDagVal lookupShape; by_cases hv : sOutId == v <;> simp [hv, hD v]
      have hA1 : lookupDagVal ((sOutId, ⟨{ c := heads * mi, h := 1, w := n }, sliceT⟩) :: ve0) aId =
          some ⟨{ c := heads * totalM, h := 1, w := k }, ta⟩ := by
        unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNeA, hA]
      have hB1 : lookupDagVal ((sOutId, ⟨{ c := heads * mi, h := 1, w := n }, sliceT⟩) :: ve0) bId =
          some ⟨{ c := heads * k, h := 1, w := n }, tb⟩ := by
        unfold lookupDagVal; simp [beq_eq_false_iff_ne.mpr hNeB, hB]
      obtain ⟨ve1, tsRest, hEvRest, hD1', hPresRest, hLuRest, hPixRest⟩ := ih hRestV hD1 hA1 hB1 hPRest
      have hNotInRest : ∀ s' ∈ rest, s'.1 ≠ sOutId :=
        dagNodesValid_neMatmul_not_mem hRestV (by simp [lookupShape, DagAneNode.outId, DagAneNode.outDims])
      have hLuS0 : lookupDagVal ve1 sOutId = some ⟨{ c := heads * mi, h := 1, w := n }, sliceT⟩ := by
        rw [hPresRest sOutId hNotInRest]; simp [lookupDagVal]
      refine ⟨ve1, ⟨mi, sliceT⟩ :: tsRest,
        by rw [List.map_cons]
           change (match evalDagNode ve0 (.neMatmul aId bId sOutId heads mi k n curM0 totalM scaleBits) with
             | none => none | some env' => evalDagNodes env' _) = some ve1
           rw [hEv1]; exact hEvRest,
        hD1',
        fun v hAllNe => by
          rw [hPresRest v (fun s' hs' => hAllNe s' (List.mem_cons_of_mem _ hs'))]
          have hNe0 : sOutId ≠ v := hAllNe (sOutId, curM0, mi) (List.mem_cons_self ..)
          change (if (sOutId == v) = true then _ else lookupDagVal ve0 v) = lookupDagVal ve0 v
          simp [beq_eq_false_iff_ne.mpr hNe0],
        by simp [List.map, lookupDagMatmulJoinInputs, hLuS0, hLuRest],
        fun bi remM hrem ni => by
          unfold evalMatmulJoinPixel
          by_cases hlt : remM < mi
          · rw [dite_eq_left_of_eq_true (eq_true ⟨hlt, bi.isLt⟩)]
            have ⟨hDivMi, hModMi⟩ := div_mod_linear (a := bi.val) hlt
            have ⟨hDivTot, hModTot⟩ := div_mod_linear (a := bi.val) hrem
            simp only [sliceT, fullOutT, hDivMi, hModMi, hDivTot, hModTot]
          · rw [dite_eq_right_of_eq_false (eq_false fun h => hlt h.1)]
            simpa [show (curM0 + mi) + (remM - mi) = curM0 + remM by omega] using
              hPixRest bi (remM - mi) (by omega) ni⟩
  obtain ⟨sEnvMid, hSlValid, ⟨_, hAfterEq⟩⟩ := dagNodesValid_append_split hValid
  dsimp only [DagNodesValid] at hAfterEq
  obtain ⟨vEnvMid, ts, hEvSl, hDomMid, hPresSl, hLuJoin, hPixJoin⟩ :=
    hEvalSlices hSlValid hDom hLuA hLuB hPart
  have hEvJoin : evalDagNode vEnvMid joinNode = some ((joinOutId, ⟨outDims, fullOutT⟩) :: vEnvMid) := by
    dsimp only [joinNode, evalDagNode]
    rw [hLuJoin]; simp only [hPos.2.1, ↓reduceDIte]
    have hFunEq : (fun (outCh : Fin outDims.c) (_ : Fin outDims.h) (ni : Fin outDims.w) =>
        evalMatmulJoinPixel heads n ts (outCh.val / totalM) (outCh.val % totalM) ni) = fullOutT := by
      funext outCh r ni
      have hbi : outCh.val / totalM < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
      have hrow : outCh.val % totalM < totalM := Nat.mod_lt _ hPos.2.1
      have hRec : outCh.val / totalM * totalM + (0 + outCh.val % totalM) = outCh.val := by
        simp only [Nat.zero_add]; rw [Nat.mul_comm, Nat.div_add_mod]
      have h1 := hPixJoin ⟨outCh.val / totalM, hbi⟩ (outCh.val % totalM) (by omega) ni
      have hChEq : (⟨outCh.val / totalM * totalM + (0 + outCh.val % totalM),
          mul_add_lt_mul hbi (by omega)⟩ : Fin outDims.c) = outCh := Fin.ext hRec
      have hrEq : (⟨0, Nat.zero_lt_one⟩ : Fin outDims.h) = r := Fin.ext (Nat.lt_one_iff.mp r.isLt).symm
      rw [h1, hChEq, hrEq]
    rw [hFunEq]
  refine ⟨vEnvMid,
    by rw [evalDagNodes_append hEvSl]; simp only [evalDagNodes, hEvJoin]; rfl,
    fun v => by
      rw [hAfterEq]; unfold lookupDagVal lookupShape
      by_cases hv : joinOutId == v <;> simp [hv, hDomMid v, joinNode, DagAneNode.outId, DagAneNode.outDims],
    fun v hNotSl hNeJoin => by
      change (if (joinOutId == v) = true then some ⟨outDims, fullOutT⟩ else lookupDagVal vEnvMid v) = lookupDagVal vEnv v
      simp only [beq_eq_false_iff_ne.mpr hNeJoin, Bool.false_eq_true, ↓reduceIte]
      exact hPresSl v hNotSl⟩

private theorem dmaSlice_range_in_parent {dst : NeMatmulDstPort}
    {heads mi n curM0 totalM parentBase : Nat}
    (hPos : 0 < heads ∧ 0 < totalM ∧ 0 < n) (hmiPos : 0 < mi) (hBound : curM0 + mi ≤ totalM)
    (hDstDma : dst.isL2 = false)
    (hDstBase : dst.base = parentBase + curM0 * alignUp (2 * n) 64)
    (hDstMSt : mi = 1 ∨ dst.mStride = alignUp (2 * n) 64)
    (hDstNSt : heads = 1 ∨ dst.nStride = totalM * alignUp (2 * n) 64) :
    let rowBN := alignUp (2 * n) 64
    let parentPort : MemPort := { layout := .chw, base := parentBase, chanStride := rowBN, rowStride := rowBN }
    parentBase ≤ dst.base ∧
    dst.base + dst.extent heads mi n ≤ parentBase + parentPort.extent (heads * totalM) 1 n := by
  intro rowBN parentPort
  have hExtParent : parentPort.extent (heads * totalM) 1 n = heads * totalM * rowBN :=
    canonChw_h1_extent (Nat.mul_pos hPos.1 hPos.2.1)
  have hExtSlice : dst.extent heads mi n = (heads - 1) * (totalM * rowBN) + (mi - 1) * rowBN + rowBN := by
    unfold NeMatmulDstPort.extent
    simp only [hDstDma, Bool.false_eq_true, ↓reduceIte, rowBN]
    rw [mul_eq_of_eq_one_or_eq (by omega : heads - 1 < heads) hDstNSt,
        mul_eq_of_eq_one_or_eq (by omega : mi - 1 < mi) hDstMSt]
  rw [hDstBase, hExtParent, hExtSlice]
  refine ⟨by omega, ?_⟩
  have h1 : (heads - 1) * (totalM * rowBN) + totalM * rowBN = heads * totalM * rowBN := by
    rw [← Nat.mul_assoc, ← Nat.add_mul]; congr 1
    cases heads with | zero => omega | succ h' => simp [Nat.succ_mul]
  have h2 : (curM0 + (mi - 1) + 1) * rowBN ≤ totalM * rowBN := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h2
  dsimp only [rowBN] at h1 h2 ⊢
  omega

private theorem frame_of_mem_loc {st st1 : ProgState}
    {boundReg reg : MemRegion} {boundD d : TensorDims} {t : Tensor UInt16 d}
    {loc : LiveLocMap} {tid1 tid2 : Nat} {stages : List L2Range}
    (hDisj : checkDisjointAll boundReg boundD tid1 loc = .ok ())
    (hStage : checkStageDisjointAll stages tid2 loc = .ok ())
    (hMem : (reg, d) ∈ loc.map (fun e => (e.2.1, e.2.2.1)))
    (hV : RegionValid reg d) (hM : RegionMatches st reg d t)
    (hFrame : ∀ liveReg liveD liveT, RegionValid liveReg liveD → RegionMatches st liveReg liveD liveT →
      regionDisjointFromWrite boundReg boundD liveReg liveD = true →
      (liveReg.target = .l2 →
        ∀ r ∈ stages,
          r.disjoint { lo := liveReg.port.base, hi := liveReg.port.base + liveReg.port.extent liveD.c liveD.h liveD.w } = true) →
      RegionMatches st1 liveReg liveD liveT) :
    RegionMatches st1 reg d t := by
  rw [List.mem_map] at hMem
  rcases hMem with ⟨⟨v, r, d', n⟩, hm, heq⟩
  simp only [Prod.mk.injEq] at heq; rcases heq with ⟨hr, hd⟩; subst r d'
  exact hFrame reg d t hV hM (checkDisjointAll_elim hDisj v reg d n hm)
    (checkStageDisjointAll_elim hStage v reg d n hm)

/-- Single DMA matmul slice step used by both slice 0 (`validateMatmulSlices_sound`) and
    subsequent slices (`validateMatmulSlicesRest_sound`). -/
private theorem neMatmul_dmaSlice_step
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId0 taskId : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap}
    {heads k n curM0 mi totalM : Nat} {scaleBits : UInt16}
    {aReg bReg : MemRegion} {parentTgt : MemTarget} {parentBase : Nat}
    {task : DecodedTask} {dst : NeMatmulDstPort} {stages : List L2Range}
    {st : ProgState}
    {ta : Tensor UInt16 { c := heads * totalM, h := 1, w := k }}
    {tb : Tensor UInt16 { c := heads * k, h := 1, w := n }}
    (hPos : 0 < heads ∧ 0 < totalM ∧ 0 < k ∧ 0 < n)
    (hmiPos : 0 < mi) (hBound : curM0 + mi ≤ totalM)
    (hNotL2 : parentTgt ≠ .l2)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hAM : RegionMatches st aReg { c := heads * totalM, h := 1, w := k } ta)
    (hBM : RegionMatches st bReg { c := heads * k, h := 1, w := n } tb)
    (hAV : RegionValid aReg { c := heads * totalM, h := 1, w := k })
    (hBV : RegionValid bReg { c := heads * k, h := 1, w := n })
    (hAMem : (aReg, { c := heads * totalM, h := 1, w := k }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)))
    (hBMem : (bReg, { c := heads * k, h := 1, w := n }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)))
    (hNodupB : decide (task.writes.map (·.byteAddr)).toList.Nodup = true)
    (hCls : classifyTask task = .neMatmul)
    (hRaw : validateDagNeMatmulRaw info out0 totalTasks taskId task.writes heads mi k n curM0 totalM
      scaleBits aReg bReg = .ok (dst, stages))
    (hDstDma : dst.isL2 = false)
    (hDstTgt : dst.target = parentTgt)
    (hDstBase : dst.base = parentBase + curM0 * alignUp (2 * n) 64)
    (hDstMSt : mi = 1 ∨ dst.mStride = alignUp (2 * n) 64)
    (hDstNSt : heads = 1 ∨ dst.nStride = totalM * alignUp (2 * n) 64)
    (hParentDisj : checkDisjointAll
      (MemRegion.mk parentTgt (MemPort.mk .chw parentBase (alignUp (2 * n) 64) (alignUp (2 * n) 64)))
      { c := heads * totalM, h := 1, w := n } taskId0 loc = .ok ())
    (hStageAll : checkStageDisjointAll stages taskId loc = .ok ())
    (hPrev : ∀ buf0, st.readBuf parentTgt = .ok buf0 →
      ∀ (bi : Fin heads) (row : Nat) (_hrow : row < curM0) (hrowTot : row < totalM) (ni : Fin n),
        buf0.getD ((MemPort.mk .chw parentBase (alignUp (2 * n) 64) (alignUp (2 * n) 64)).offset
          (bi.val * totalM + row) 0 ni.val / 2) none =
          some (evalNeMatmulCell k scaleBits
            (fun ki => if hki : ki < k then ta ⟨bi.val * totalM + row, mul_add_lt_mul bi.isLt hrowTot⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
            (fun ki => if hki : ki < k then tb ⟨bi.val * k + ki, mul_add_lt_mul bi.isLt hki⟩ ⟨0, Nat.zero_lt_one⟩ ni else 0x0000))) :
    let rowBN := alignUp (2 * n) 64
    let parentPort : MemPort := { layout := .chw, base := parentBase, chanStride := rowBN, rowStride := rowBN }
    ∃ st1 buf1,
      Machine.stepTask hwx info totalTasks taskId task st = .ok st1 ∧
      LiveStateMatch out0 vEnv loc st1 ∧
      RegionMatches st1 aReg { c := heads * totalM, h := 1, w := k } ta ∧
      RegionMatches st1 bReg { c := heads * k, h := 1, w := n } tb ∧
      st1.readBuf parentTgt = .ok buf1 ∧
      (∀ (bi : Fin heads) (row : Nat) (_hrow : row < curM0 + mi) (hrowTot : row < totalM) (ni : Fin n),
        buf1.getD (parentPort.offset (bi.val * totalM + row) 0 ni.val / 2) none =
          some (evalNeMatmulCell k scaleBits
            (fun ki => if hki : ki < k then ta ⟨bi.val * totalM + row, mul_add_lt_mul bi.isLt hrowTot⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
            (fun ki => if hki : ki < k then tb ⟨bi.val * k + ki, mul_add_lt_mul bi.isLt hki⟩ ⟨0, Nat.zero_lt_one⟩ ni else 0x0000))) ∧
      st1.inputs = st.inputs ∧
      ((∀ a sp, parentTgt ≠ .outputSurf a sp) → st1.outputs = st.outputs) := by
  intro rowBN parentPort
  let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
  obtain ⟨hDstPortV, hOutMatch, _, stRaw, hWb, hStepRaw⟩ :=
    validateDagNeMatmulRaw_sound ⟨hPos.1, hmiPos, hPos.2.2.1, hPos.2.2.2, hBound⟩ hInv.1 hAM hBM hRaw
  let st1 : ProgState := { stRaw with l2 := poisonRanges stRaw.l2 stages }
  have hStep1 : Machine.stepTask hwx info totalTasks taskId task st = .ok st1 := by
    unfold Machine.stepTask
    simp only [hNodupB, hCls, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact hStepRaw
  have hInParent := dmaSlice_range_in_parent ⟨hPos.1, hPos.2.1, hPos.2.2.2⟩ hmiPos hBound
    hDstDma hDstBase hDstMSt hDstNSt
  obtain ⟨hOuts1, hIn1, hOut1, _, ⟨buf0, hRead0, hReadRaw⟩, hFrame1⟩ :=
    writeNeMatmulBuf_effects (boundReg := { target := parentTgt, port := parentPort }) (boundD := outDims)
      hInv.1 hDstPortV hOutMatch hDstTgt hInParent hWb
  have hInv1 : LiveStateMatch out0 vEnv loc st1 :=
    ⟨hOuts1, fun vk rk dk nk hmk => by
      have ⟨hrv, tk, htk, hrm, hrn⟩ := hInv.2 vk rk dk nk hmk
      exact ⟨hrv, tk, htk,
        hFrame1 rk dk tk hrv hrm (checkDisjointAll_elim hParentDisj vk rk dk nk hmk)
          (checkStageDisjointAll_elim hStageAll vk rk dk nk hmk), hrn⟩⟩
  refine ⟨st1, _, hStep1, hInv1,
    frame_of_mem_loc hParentDisj hStageAll hAMem hAV hAM hFrame1,
    frame_of_mem_loc hParentDisj hStageAll hBMem hBV hBM hFrame1,
    by rw [readBuf_poisonL2_of_ne hNotL2, ← hDstTgt]; exact hReadRaw,
    fun bi row hrow hrowTot ni => ?_, hIn1,
    fun hne => hOut1 (fun a sp heq => hne a sp (hDstTgt.symm.trans heq))⟩
  by_cases hEarly : row < curM0
  · have hDisjEarly := neMatmulDstPort_disjoint_earlier_row hDstPortV hDstDma hDstBase hDstMSt hDstNSt
      hmiPos hBound bi.isLt hEarly ni.isLt
    have hBase64 : parentBase % 64 = 0 := by
      have h1 := hDstPortV.1; rw [hDstBase] at h1
      have h2 := mul_mod_zero_of_right (a := curM0) (alignUp64_dvd (2 * n))
      omega
    have hbEv : (parentBase + (bi.val * totalM + row) * rowBN + 2 * ni.val) % 2 = 0 := by
      have h64 : rowBN % 64 = 0 := alignUp64_dvd (2 * n)
      have h1 := mul_mod_zero_of_right (a := bi.val * totalM + row) (show rowBN % 2 = 0 by omega)
      omega
    have hOffEq : parentPort.offset (bi.val * totalM + row) 0 ni.val =
        parentBase + (bi.val * totalM + row) * rowBN + 2 * ni.val := by
      simp [parentPort, MemPort.offset]
    rw [hOffEq, read_writeNeMatmulDstRegion_outside_cell buf0 hbEv hDisjEarly.1 hDisjEarly.2, ← hOffEq]
    exact hPrev buf0 (hDstTgt ▸ hRead0) bi row hEarly hrowTot ni
  · have hmi' : row - curM0 < mi := by omega
    have hOffEq : parentPort.offset (bi.val * totalM + row) 0 ni.val =
        dst.offset bi.val (row - curM0) ni.val := by
      unfold MemPort.offset NeMatmulDstPort.offset
      simp only [parentPort, Nat.zero_mul, Nat.add_zero, hDstBase]
      rw [mul_eq_of_eq_one_or_eq bi.isLt hDstNSt, mul_eq_of_eq_one_or_eq hmi' hDstMSt]
      have hRowSplit : curM0 + (row - curM0) = row := by omega
      dsimp only [rowBN]
      calc parentBase + (bi.val * totalM + row) * alignUp (2 * n) 64 + 2 * ni.val
          = parentBase + (bi.val * totalM + (curM0 + (row - curM0))) * alignUp (2 * n) 64 + 2 * ni.val := by rw [hRowSplit]
        _ = parentBase + curM0 * alignUp (2 * n) 64 + bi.val * (totalM * alignUp (2 * n) 64) +
              (row - curM0) * alignUp (2 * n) 64 + 2 * ni.val := by
            rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]; omega
    rw [hOffEq, read_writeNeMatmulDstRegion_same buf0 hDstPortV bi.isLt hmi' ni.isLt]
    simp only [bi.isLt, hmi', ni.isLt, and_self, ↓reduceDIte, show curM0 + (row - curM0) = row by omega]

private theorem validateMatmulSlicesRest_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks taskId0 : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap}
    {heads k n totalM : Nat} {scaleBits : UInt16}
    {aReg bReg : MemRegion} {parentTgt : MemTarget} {parentBase : Nat}
    {ta : Tensor UInt16 { c := heads * totalM, h := 1, w := k }}
    {tb : Tensor UInt16 { c := heads * k, h := 1, w := n }}
    (hPos : 0 < heads ∧ 0 < totalM ∧ 0 < k ∧ 0 < n)
    (hNotL2 : parentTgt ≠ .l2)
    (hParentDisj : checkDisjointAll
      (MemRegion.mk parentTgt (MemPort.mk .chw parentBase (alignUp (2 * n) 64) (alignUp (2 * n) 64)))
      { c := heads * totalM, h := 1, w := n } taskId0 loc = .ok ()) :
    let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
    let rowBN := alignUp (2 * n) 64
    let parentPort : MemPort := { layout := .chw, base := parentBase, chanStride := rowBN, rowStride := rowBN }
    ∀ {curM0 taskId nextTaskId : Nat}
      {slices : List (ValueId × Nat × Nat)} {tasks remTasks : List DecodedTask}
      {st : ProgState} {buf0 : Surface UInt16},
      LiveStateMatch out0 vEnv loc st →
      RegionMatches st aReg { c := heads * totalM, h := 1, w := k } ta →
      RegionMatches st bReg { c := heads * k, h := 1, w := n } tb →
      RegionValid aReg { c := heads * totalM, h := 1, w := k } →
      RegionValid bReg { c := heads * k, h := 1, w := n } →
      (aReg, { c := heads * totalM, h := 1, w := k }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)) →
      (bReg, { c := heads * k, h := 1, w := n }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)) →
      MatmulSlicePartition curM0 totalM slices →
      st.readBuf parentTgt = .ok buf0 →
      (∀ (bi : Fin heads) (row : Nat) (_hrow : row < curM0) (hrowTot : row < totalM) (ni : Fin n),
        buf0.getD (parentPort.offset (bi.val * totalM + row) 0 ni.val / 2) none =
          some (evalNeMatmulCell k scaleBits
            (fun ki => if hki : ki < k then ta ⟨bi.val * totalM + row, mul_add_lt_mul bi.isLt hrowTot⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
            (fun ki => if hki : ki < k then tb ⟨bi.val * k + ki, mul_add_lt_mul bi.isLt hki⟩ ⟨0, Nat.zero_lt_one⟩ ni else 0x0000))) →
      validateMatmulSlicesRest info out0 totalTasks heads k n totalM scaleBits aReg bReg
        loc parentTgt parentBase rowBN taskId slices tasks = .ok (nextTaskId, remTasks) →
      ∃ tsConsumed stFinal bufF,
        tasks = tsConsumed ++ remTasks ∧
        nextTaskId = taskId + tsConsumed.length ∧
        Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
        LiveStateMatch out0 vEnv loc stFinal ∧
        stFinal.readBuf parentTgt = .ok bufF ∧
        (∀ (ch : Fin outDims.c) (r : Fin outDims.h) (ni : Fin outDims.w),
          bufF.getD (parentPort.offset ch.val r.val ni.val / 2) none =
            some (
              let bi := ch.val / totalM
              let row := ch.val % totalM
              have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ch.isLt)
              have hrow : row < totalM := Nat.mod_lt _ hPos.2.1
              evalNeMatmulCell k scaleBits
                (fun ki => if hki : ki < k then ta ⟨bi * totalM + row, mul_add_lt_mul hbi hrow⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
                (fun ki => if hki : ki < k then tb ⟨bi * k + ki, mul_add_lt_mul hbi hki⟩ ⟨0, Nat.zero_lt_one⟩ ni else 0x0000))) ∧
        stFinal.inputs = st.inputs ∧
        ((∀ a sp, parentTgt ≠ .outputSurf a sp) → stFinal.outputs = st.outputs) := by
  intro outDims rowBN parentPort curM0 taskId nextTaskId slices
  induction slices generalizing curM0 taskId with
  | nil =>
    intro tasks remTasks st buf0 hInv _ _ _ _ _ _ hPart hRead0 hPrev hVal
    cases hVal; dsimp only [MatmulSlicePartition] at hPart
    refine ⟨[], st, buf0, rfl, rfl, rfl, hInv, hRead0, fun ch r ni => ?_, rfl, fun _ => rfl⟩
    have hr0 : r.val = 0 := Nat.lt_one_iff.mp r.isLt
    have hbi : ch.val / totalM < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact ch.isLt)
    have hrow : ch.val % totalM < totalM := Nat.mod_lt _ hPos.2.1
    have hRec : ch.val / totalM * totalM + ch.val % totalM = ch.val := by rw [Nat.mul_comm, Nat.div_add_mod]
    simpa [hr0, hRec] using hPrev ⟨ch.val / totalM, hbi⟩ (ch.val % totalM) (hPart.symm ▸ hrow) hrow ni
  | cons s restSlices ih =>
    rcases s with ⟨sOutId, m0, mi⟩
    intro tasks remTasks st buf0 hInv hAM hBM hAV hBV hAMem hBMem hPart hRead0 hPrev hVal
    cases tasks with
    | nil => cases hVal
    | cons task restTasks =>
      rcases hPart with ⟨rfl, hmi1, _, hBound, hPartRest⟩
      unfold validateMatmulSlicesRest at hVal
      obtain ⟨_, hNodupB, hVal⟩ := except_bind_ok_dag hVal; have hNodupB := guardOk_ok_dag hNodupB
      obtain ⟨_, hClsRaw, hVal⟩ := except_bind_ok_dag hVal
      have hCls : classifyTask task = .neMatmul := taskKind_eq_of_beq (guardOk_ok_dag hClsRaw)
      obtain ⟨⟨dst, stages⟩, hRaw, hVal⟩ := except_bind_ok_dag hVal; dsimp only at hVal
      obtain ⟨_, hDstMatch, hVal⟩ := except_bind_ok_dag hVal
      have hDstMatch := guardOk_ok_dag hDstMatch
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hDstMatch
      obtain ⟨_, hStageAll, hRestVal⟩ := except_bind_ok_dag hVal
      obtain ⟨st1, buf1, hStep1, hInv1, hAM1, hBM1, hRead1, hPrev1, hIn1, hOut1⟩ :=
        neMatmul_dmaSlice_step (hwx := hwx) (taskId0 := taskId0) hPos (by omega) hBound hNotL2
          hInv hAM hBM hAV hBV hAMem hBMem hNodupB hCls hRaw hDstMatch.1.1.1.1
          (memTarget_eq_of_beq (by simpa using hDstMatch.1.1.1.2))
          hDstMatch.1.1.2 hDstMatch.1.2 hDstMatch.2 hParentDisj hStageAll
          (fun buf' hR' => by rw [hRead0, Except.ok.injEq] at hR'; subst hR'; exact hPrev)
      obtain ⟨tsRest, stFinal, bufF, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hElemF, hInF, hOutF⟩ :=
        ih hInv1 hAM1 hBM1 hAV hBV hAMem hBMem hPartRest hRead1 hPrev1 hRestVal
      exact ⟨task :: tsRest, stFinal, bufF, by simp [hTasksRest], by simp [hNextId]; omega,
        by simp only [Machine.runTasksFrom, hStep1, bind, Except.bind]; exact hRunRest,
        hInvF, hReadF, hElemF, hInF.trans hIn1, fun hne => (hOutF hne).trans (hOut1 hne)⟩

theorem validateMatmulSlices_sound
    {hwx : ByteArray} {info : HwxInfo} {out0 : ValidatedSurface} {totalTasks : Nat}
    {vEnv : DagEnv} {loc : LiveLocMap}
    {heads k n totalM : Nat} {scaleBits : UInt16}
    {aReg bReg parentReg : MemRegion} {taskId nextTaskId : Nat}
    {slices : List (ValueId × Nat × Nat)} {tasks remTasks : List DecodedTask}
    {st : ProgState} {forbidOutputSurf : Bool}
    {ta : Tensor UInt16 { c := heads * totalM, h := 1, w := k }}
    {tb : Tensor UInt16 { c := heads * k, h := 1, w := n }}
    (hPos : 0 < heads ∧ 0 < totalM ∧ 0 < k ∧ 0 < n)
    (hInv : LiveStateMatch out0 vEnv loc st)
    (hAM : RegionMatches st aReg { c := heads * totalM, h := 1, w := k } ta)
    (hBM : RegionMatches st bReg { c := heads * k, h := 1, w := n } tb)
    (hAV : RegionValid aReg { c := heads * totalM, h := 1, w := k })
    (hBV : RegionValid bReg { c := heads * k, h := 1, w := n })
    (hAMem : (aReg, { c := heads * totalM, h := 1, w := k }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)))
    (hBMem : (bReg, { c := heads * k, h := 1, w := n }) ∈ loc.map (fun e => (e.2.1, e.2.2.1)))
    (hPart : MatmulSlicePartition 0 totalM slices)
    (hVal : validateMatmulSlices info out0 totalTasks heads k n totalM scaleBits aReg bReg
      loc taskId slices tasks forbidOutputSurf = .ok (parentReg, nextTaskId, remTasks)) :
    let outDims : TensorDims := { c := heads * totalM, h := 1, w := n }
    let fullOutT : Tensor UInt16 outDims := fun outCh _ ni =>
      let bi := outCh.val / totalM
      let row := outCh.val % totalM
      have hbi : bi < heads := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact outCh.isLt)
      have hrow : row < totalM := Nat.mod_lt _ hPos.2.1
      have hACh : bi * totalM + row < heads * totalM :=
        calc bi * totalM + row < bi * totalM + totalM := Nat.add_lt_add_left hrow _
          _ = (bi + 1) * totalM := by rw [Nat.add_mul, Nat.one_mul]
          _ ≤ heads * totalM := Nat.mul_le_mul_right totalM hbi
      evalNeMatmulCell k scaleBits
        (fun ki => if hki : ki < k then ta ⟨bi * totalM + row, hACh⟩ ⟨0, Nat.zero_lt_one⟩ ⟨ki, hki⟩ else 0x0000)
        (fun ki => if hki : ki < k then
          have hBCh : bi * k + ki < heads * k :=
            calc bi * k + ki < bi * k + k := Nat.add_lt_add_left hki _
              _ = (bi + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
              _ ≤ heads * k := Nat.mul_le_mul_right k hbi
          tb ⟨bi * k + ki, hBCh⟩ ⟨0, Nat.zero_lt_one⟩ ni
        else 0x0000)
    RegionValid parentReg outDims ∧
    TensorNormed outDims fullOutT ∧
    ∃ tsConsumed stFinal,
      tasks = tsConsumed ++ remTasks ∧
      nextTaskId = taskId + tsConsumed.length ∧
      Machine.runTasksFrom hwx info totalTasks taskId tsConsumed st = .ok stFinal ∧
      LiveStateMatch out0 vEnv loc stFinal ∧
      RegionMatches stFinal parentReg outDims fullOutT ∧
      stFinal.inputs = st.inputs ∧
      (forbidOutputSurf = true → stFinal.outputs = st.outputs) := by
  intro outDims fullOutT
  unfold validateMatmulSlices at hVal
  cases slices with
  | nil => cases hVal
  | cons s0 restSlices =>
    rcases s0 with ⟨sOut0, m0, mi0⟩
    cases tasks with
    | nil => cases hVal
    | cons task0 restTasks =>
      rcases hPart with ⟨rfl, hmi1, _, hBound, hPartRest⟩
      obtain ⟨_, _, hVal⟩ := except_bind_ok_dag hVal
      obtain ⟨_, hNodupB, hVal⟩ := except_bind_ok_dag hVal; have hNodupB := guardOk_ok_dag hNodupB
      obtain ⟨_, hClsRaw, hVal⟩ := except_bind_ok_dag hVal
      have hCls : classifyTask task0 = .neMatmul := taskKind_eq_of_beq (guardOk_ok_dag hClsRaw)
      obtain ⟨⟨dst0, stages0⟩, hRaw0, hVal⟩ := except_bind_ok_dag hVal; dsimp only at hVal
      obtain ⟨_, hDmaB, hVal⟩ := except_bind_ok_dag hVal
      have hDmaB := guardOk_ok_dag hDmaB
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDmaB
      have hDst0NotL2 : dst0.target ≠ .l2 := fun hEq => by have := hDmaB.2; rw [hEq] at this; cases this
      obtain ⟨hNoOutF, hVal⟩ := guardForbidOutputSurf_ok
        (dst := { target := dst0.target, port := { layout := .chw, base := dst0.base, chanStride := 0, rowStride := 0 } })
        hVal
      obtain ⟨_, hSt0, hVal⟩ := except_bind_ok_dag hVal
      have hSt0 := guardOk_ok_dag hSt0
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hSt0
      obtain ⟨_, hDisjAll, hVal⟩ := except_bind_ok_dag hVal
      obtain ⟨_, hStage0, hVal⟩ := except_bind_ok_dag hVal
      obtain ⟨⟨nextTaskId', remTasks'⟩, hRestVal, hPure⟩ := except_bind_ok_dag hVal
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hPure
      rcases hPure with ⟨hParentEq, rfl, rfl⟩
      obtain ⟨hDst0PortV, _, _, _, _, _⟩ :=
        validateDagNeMatmulRaw_sound ⟨hPos.1, by omega, hPos.2.2.1, hPos.2.2.2, hBound⟩ hInv.1 hAM hBM hRaw0
      let rowBN := alignUp (2 * n) 64
      let parentPort : MemPort := { layout := .chw, base := dst0.base, chanStride := rowBN, rowStride := rowBN }
      have hParentV : RegionValid { target := dst0.target, port := parentPort } outDims :=
        ⟨Nat.mul_pos hPos.1 hPos.2.1, Nat.zero_lt_one, hPos.2.2.2,
          ⟨hDst0PortV.1, alignUp64_dvd _, alignUp64_dvd _, alignUp64_ge _, by simp [parentPort, outDims]⟩⟩
      obtain ⟨st1, buf1, hStep0, hInv1, hAM1, hBM1, hRead1, hPrev1, hIn1, hOut1⟩ :=
        neMatmul_dmaSlice_step (hwx := hwx) (taskId0 := taskId) hPos (by omega) hBound hDst0NotL2
          hInv hAM hBM hAV hBV hAMem hBMem hNodupB hCls hRaw0 hDmaB.1 rfl
          (by simp) hSt0.1 hSt0.2 hDisjAll hStage0 (fun _ _ _ _ h => absurd h (Nat.not_lt_zero _))
      obtain ⟨tsRest, stFinal, bufF, hTasksRest, hNextId, hRunRest, hInvF, hReadF, hElemF, hInF, hOutF⟩ :=
        validateMatmulSlicesRest_sound (hwx := hwx) (taskId0 := taskId) hPos hDst0NotL2
          hDisjAll hInv1 hAM1 hBM1 hAV hBV hAMem hBMem (by simpa using hPartRest) hRead1 hPrev1 hRestVal
      rw [← hParentEq]
      refine ⟨hParentV, fun _ _ _ => neNorm_evalNeMatmulCell _ _ _ _, task0 :: tsRest, stFinal,
        by simp [hTasksRest], by simp [hNextId]; omega,
        by simp only [Machine.runTasksFrom, hStep0, bind, Except.bind]; exact hRunRest,
        hInvF, ⟨bufF, hReadF, hElemF⟩, hInF.trans hIn1,
        fun hF => (hOutF (hNoOutF hF)).trans (hOut1 (hNoOutF hF))⟩

end Vane.Proofs
